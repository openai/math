module

public import OAI.NumberTheory.Langlands.AG.BK
public import OAI.NumberTheory.Langlands.AG.BundTensor
public import OAI.NumberTheory.Langlands.AG.ChowSegre
public import OAI.NumberTheory.Langlands.AG.QC.DualIso
public import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
public import OAI.NumberTheory.Langlands.AG.QC.TensorIso

/-! # Euler calculation in BK

If [H]+[L]=n and one is a line, Hom(H,L) has the expected Segre
series of a (co)tangent bundle on projective space and the determinant
of H has nilpotent first Chern class.
-/

@[expose] public noncomputable section
open CategoryTheory PowerSeries

namespace OAI.NumberTheory.Langlands.AG

namespace BK

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [ChernAPI k] {Y : Space k}

def seriesLift : BK Y →+ Additive (PowerSeries (A Y))ˣ :=
  lift (fun E => Additive.ofMul (totalChern_isUnit E.property).unit)
    ⟨fun {M _} e => Units.ext (totalChern_iso M.property e),
     fun {M N P f g} h => Units.ext
       (totalChern_ses M.property N.property P.property f g (fun _ x => ⟨(h x).inj,(h x).exact,(h x).surj⟩))⟩

def series (c : BK Y) : PowerSeries (A Y) := (seriesLift c).toMul.val

lemma series_add (a b : BK Y) : series (a+b) = series a * series b := by
  unfold series; rw [map_add]; rfl

lemma series_nsmul (n : ℕ) (a : BK Y) : series (n • a) = series a ^ n := by
  unfold series; rw [map_nsmul]; rfl

lemma series_cl (E : Bund Y) : series (BK.cl E) = totalChern E.obj := by
  rw [series,seriesLift,lift_cl]; rfl

lemma c1_one : c1 (QC.Line.one Y) = 0 := by
  let L := QC.Line.one Y
  have e : c1 (L.mul L) = c1 L := c1_iso (QC.tensorLid _)
  rw [c1_mul, add_eq_left] at e
  exact e

lemma series_unit : series (BK.cl (Bund.unit Y)) = 1 := by
  rw [series_cl]
  change totalChern (QC.Line.one Y).sheaf = _
  rw [totalChern_line,c1_one,map_zero,zero_mul,add_zero]

end BK
open BK

variable {k : Type} [Field k] {Y : Space k}

/-- The data of a panel for the Euler calculation. -/
structure PanelEuler (H L : Bund Y) (d : ℕ) : Prop where
  rank : (H.obj.IsLine ∧ L.obj.HasRank d) ∨ (H.obj.HasRank d ∧ L.obj.IsLine)
  add : BK.cl H + BK.cl L = (d+1) • BK.cl (Bund.unit Y)

namespace PanelEuler

private lemma hom_diag (L : Bund Y) (h : L.obj.IsLine) :
    hom (BK.cl L) (BK.cl L) = BK.cl (Bund.unit Y) := by
  rw [hom_cl]
  exact iso ((QC.dualTensorIso L L.obj).symm ≪≫ QC.Line.evalIso ⟨L.obj,h⟩)

private lemma hom_unit (L : Bund Y) :
    hom (BK.cl (Bund.unit Y)) (BK.cl L) = BK.cl L := by
  rw [hom_cl]
  let e : QC.dual (Bund.unit Y) ≅ QC.unit Y :=
    (QC.tensorRid _).symm ≪≫ (QC.Line.one Y).evalIso
  exact iso ((QC.dualTensorIso _ _).symm ≪≫ QC.tensorIso e (Iso.refl L.obj) ≪≫ QC.tensorLid _)

variable {H L : Bund Y} {d : ℕ} (p : PanelEuler H L d)
include p

lemma hom_rank : (H.homObj L).obj.HasRank d := by
  rcases p.rank with ⟨h,l⟩|⟨h,l⟩
  · simpa only [one_mul] using! QC.HasRank.homObj (E:=H) h l
  · simpa only [mul_one] using! QC.HasRank.homObj (E:=H) h l

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]

lemma neg_chern_one : chern L.obj 1 = -chern H.obj 1 := by
  have e := congrArg (fun a => coeff 1 (series a)) p.add
  rw [series_add,series_cl,series_cl,series_nsmul,series_unit,one_pow,coeff_mul,
      show Finset.antidiagonal (1:ℕ) = {(0,1),(1,0)} by decide] at e
  simp [coeff_totalChern, chern_zero H.property, chern_zero L.property] at e
  exact eq_neg_of_add_eq_zero_left e

lemma euler : ∃ M : QC.Line Y, c1 M = -chern H.obj 1 ∧
    BK.cl (H.homObj L) + BK.cl (Bund.unit Y) = (d+1) • BK.cl M.bund := by
  rw [←hom_cl]
  rcases p.rank with ⟨h,_⟩|⟨_,l⟩
  · let U : QC.Line Y := ⟨H.obj,h⟩
    have e : c1 (U.dual.mul U) = 0 := (c1_iso U.evalIso).trans c1_one
    rw [c1_mul] at e
    refine ⟨U.dual, eq_neg_of_add_eq_zero_left e, ?_⟩
    rw [← hom_diag H h, add_comm, ← map_add, p.add, map_nsmul, hom_cl]
    rfl
  · refine ⟨⟨L.obj,l⟩, p.neg_chern_one, ?_⟩
    rw [← hom_diag L l, ← AddMonoidHom.add_apply, ← map_add, p.add, map_nsmul,
      AddMonoidHom.smul_apply, hom_unit]

lemma total :
    totalChern (H.homObj L).obj = (1 + C (-chern H.obj 1) * X) ^ (d+1) := by
  obtain ⟨M,e,h⟩ := p.euler
  have t := congrArg series h
  rw [series_add, series_unit,mul_one, series_cl, series_nsmul,series_cl] at t
  rw [t,←e,← totalChern_line]

omit p in
private lemma rescale_factor {R : Type*} [CommRing R] (x : R) :
    rescale (-1) (1+C (-x)*X) = 1+C x*X := by
  have e : rescale (-1) (C x) = C x := by
    ext n; cases n <;> simp [coeff_rescale,coeff_C]
  simp [e]

lemma segre :
    segreDual (H.homObj L).obj * (1+C (chern H.obj 1) * X)^(d+1) = 1 := by
  have h := segreDual_mul (H.homObj L).property
  rw [p.total,map_pow,rescale_factor] at h
  exact h

omit p in
private lemma coeff_top {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    coeff n ((1+C x * X)^n) = x^n := by
  rw [add_comm,add_pow,map_sum, Finset.sum_eq_single n]
  · simp [mul_pow,← map_pow,coeff_X_pow]
  · intro i _ hi
    rw [one_pow,mul_one,← map_natCast C,mul_pow,← map_pow,coeff_mul_C,
      coeff_C_mul, coeff_X_pow,ite_eq_right (Ne.symm hi),mul_zero,zero_mul]
  · simp

lemma nil : (chern H.obj 1)^(d+1) = 0 := by
  have t := congrArg (coeff (d+1)) p.total
  rw [coeff_totalChern,chern_above p.hom_rank (by omega), coeff_top] at t
  rw [← neg_neg (chern H.obj 1), neg_pow, ← t,mul_zero]

end PanelEuler
end OAI.NumberTheory.Langlands.AG
