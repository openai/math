module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Colength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Within.Distance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsogenyLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FeesTotal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pole

/-!
# Compact cokernel credit and transverse pole
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open scoped Ac
variable {R : Arith} {X Y X' Y' : R.B} {ℓ : R.TorsionLength}

@[expose] public section

/-- Compact credit: compact contribution to degree of the cokernel. -/
def Credit (ℓ : R.TorsionLength) (f : Mor X Y) (c : ℝ) : Prop :=
  IsTorsion (R.obj.map f).range.quot ∧
    R.deg (R.obj.map f).range.quot - ℓ (R.obj.map f).range.quot = c

end

variable {f : Mor X Y} {c : ℝ}

public lemma Credit.unique {b} (h : ℓ.Credit f c) (k : ℓ.Credit f b) : c = b :=
  h.2.symm.trans k.2

set_option backward.isDefEq.respectTransparency.types false in
public lemma Credit.wr (hc : ℓ.Credit f c) {Z : R.B} (hz : R.rk (R.obj Z) = 1) :
    ℓ.Credit (f ▷ₐ Z) c := by
  obtain ⟨ht,hc⟩ := hc
  let F := tRight (R.obj Z)
  have : IsBundle (R.obj Z) := inferInstanceAs (IsBundle (Bundle.obj Z))
  have e : F.RightExact := (R.exact_right _).rightExact
  let V := (R.obj.map f).range
  let i : IsoA (F.sub V).quot (V.quot ⊗ₒ R.obj Z) := (e.quotComp_isIso V).iso
  have : IsTorsion (F.sub V).quot := .of_iso i
  rw [Credit, show R.obj.map (f ▷ₐ Z) = F.map (R.obj.map f) from rfl, ← e.sub_range]
  refine ⟨this,?_⟩
  change R.degLength (F.sub V).quot - ℓ (F.sub V).quot = c
  rw [R.degLength.iso i, ℓ.iso i, ℓ.tensor_right, R.degLength.tensor_right,hz,one_mul,one_mul]
  exact hc

public lemma Credit.pull {f' : Mor X' Y'} (hc : ℓ.Credit f' c)
    (u : IsoA X X') (v : IsoA Y Y') (e : f ≫ₐ v.hom = u.hom ≫ₐ f') :
    ℓ.Credit f c := by
  obtain ⟨ht,hc⟩ := hc
  have hu : (R.obj.map u.hom).Epic := (R.obj.iso u).hom_epic
  have hv : (R.obj.map v.hom).Epic := (R.obj.iso v).hom_epic
  have hv' : (R.obj.map v.hom).Monic := (R.obj.iso v).hom_monic
  rw [Credit,← hv'.pull_push (R.obj.map f).range, ← Mor.range_seq,← AF.map_seq,e,AF.map_seq,
    hu.range_seq]
  refine ⟨isTorsion_pull_quot _ _,?_⟩
  rw [ℓ.quot_pull_epic hv]
  exact (congrArg (· - _) (R.degLength.quot_pull_epic hv _)).trans hc

variable {i : IsoA (R.gen X) (R.gen Y)}

public lemma approx_pole (ℓ : R.TorsionLength) (e : R.gen.map f = i.hom) :
    IsTorsion (R.obj.map f).range.quot ∧
    (ℓ.pole (Bundle.form Y) (Bundle.form X) i.inv).toReal = ℓ (R.obj.map f).range.quot ∧
    R.deg (R.obj Y) = R.deg (R.obj X) + R.deg (R.obj.map f).range.quot := by
  let u : R.Isogeny := ⟨X,Y,f,by change (R.gen.map f).IsIso; rw [e]; exact i.hom_isIso⟩
  refine ⟨u.torsion_loss,?_,?_⟩
  · rw [← u.inv_eq (show R.gen.map f ≫ₐ i.inv = _ by rw [e]; exact i.hom_inv)]
    have h := ℓ.pole_toReal u.inv_rat
    rw [debit, u.domain_inv] at h
    exact h
  · exact R.deg_exact (show ShortExactA u.f u.f.range.proj from
      ⟨u.monic,by simp [ExactA,Mor.mem_range], u.f.range.proj_epic⟩)

public lemma Credit.loss (hc : ℓ.Credit f c) (e : R.gen.map f = i.hom) :
    (ℓ.pole (Bundle.form Y) (Bundle.form X) i.inv).toReal =
      R.deg (R.obj Y) - R.deg (R.obj X) - c := by
  obtain ⟨ht,k,d⟩ := approx_pole ℓ e
  rw [k,d,← hc.2]
  abel

public lemma Credit.within (hc : ℓ.Credit f c) (e : R.gen.map f = i.hom) :
    ℓ.Within (Bundle.form X) (Bundle.form Y) i
      ((R.deg (R.obj Y) - R.deg (R.obj X) - c) / Bundle.rank X) := by
  have hi : (Bundle.form X).Integral (Bundle.form Y) i.hom := by
    erw [Bundle.integral_form]
    exact ⟨_,e⟩
  constructor
  · rw [Form.pole_eq_zero.mpr hi]
    exact ENNReal.zero_lt_top
  · rw [ℓ.pole_eq_zero hi, zero_add, hc.loss e]
    exact le_rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
