module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Cube
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ImageAV
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Polarizations

The difference line ΔL is biadditive by the cube lemma (applied to either factor).
Restricting ΔL to the diagonal gives L + [-1]*L. In particular ample L
makes ΔL positive along the diagonal; implies finiteness of both the
polarization and nonzero multiplication maps.
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D} {f : A ⟶ D}
  {L : A.alg.X.Pic} {X : Scheme} {s : X ⟶ Sp k}

lemma picMap_zero (L : A.alg.X.Pic) (s : X ⟶ Sp k) :
    (0 : Sec A s).hom.picMap L = 0 := by
  have := (Sp k).pic_subsingleton
  rw [show (0 : Sec A s).hom = s ≫ A.zeroHom.hom from rfl, ← Scheme.Hom.picMap_picMap,
    Subsingleton.elim (A.zeroHom.hom.picMap L) 0,map_zero]

lemma Bi.Rep.polar [RigidTheory] (r : P.Rep) (hA : A.AbVar) (L : A.alg.X.Pic) :
    ∃ f : A ⟶ D, PolarEquation P L f := by
  obtain ⟨Q,hQ⟩ := Bi.realize (A := A) (B := A)
    (fun x y => (x+y).hom.picMap L - x.hom.picMap L - y.hom.picMap L)
    (by intros; simp only [map_sub, Scheme.Hom.picMap_picMap, ← map_add,Sec.pull_hom])
  have := hA.geo
  have sy {X : Scheme} {s : X ⟶ Sp k} (x y : Sec A s) : Q.eval x y = Q.eval y x := by
    rw [hQ,hQ,add_comm x,sub_right_comm]
  have bi : IsBi A A Q := by
    refine ⟨r.linear_left hA Q (by intros; simp [hQ,picMap_zero])
      (by intros; simp [hQ,picMap_zero]),?_⟩
    intro X s x y z
    rw [sy x,sy x,sy x]
    exact r.linear_left hA Q (by intros; simp [hQ,picMap_zero])
      (by intros; simp [hQ,picMap_zero]) ..
  obtain ⟨f,hf,-⟩ := r.universal Q bi
  exact ⟨f, fun x y => by rw [← hQ,← hf,Bi.eval_pull,Sec.map_id]⟩

namespace PolarEquation

variable (h : PolarEquation P L f) (bi : IsBi A D P)

include h bi

lemma cube (x y : Sec A s) :
    (x+y).hom.picMap L + (x-y).hom.picMap L =
      x.hom.picMap L + x.hom.picMap L + y.hom.picMap L + (-y).hom.picMap L := by
  have e := h x (-y)
  rw [map_neg,bi.neg_right,h, ← sub_eq_add_neg] at e
  linear_combination (norm := abel) -e

lemma diag (x : Sec A s) :
    P.eval x (Sec.map f x) = x.hom.picMap L + (-x).hom.picMap L := by
  have e := h x (-x)
  rw [map_neg,bi.neg_right,add_neg_cancel,picMap_zero] at e
  rw [← neg_inj,e]
  abel

lemma diagonal :
    (pair (𝟙 _) f).alg.hom.picMap P = L + (-𝟙 A).alg.hom.picMap L := by
  have e := h.diag bi (Sec.identity A)
  have n : -Sec.identity A = Sec.map (-𝟙 A) (Sec.identity A) := by rw [Sec.map_negHom,Sec.map_id]
  have t : (Sec.identity A).tup (Sec.map f (Sec.identity A)) =
      Sec.map (pair (𝟙 _) f) (Sec.identity A) := by rw [Sec.map_pair,Sec.map_id]
  rw [Bi.eval,t,n] at e
  simpa using e

end PolarEquation

private lemma finite_kernel_criterion {B : AGp (Sp k)} (g : A ⟶ B) (hA : A.AbVar)
    {L : A.alg.X.Line} (hl : L.IsAmple) {n : ℕ} (hn : 0 < n)
    (e : ∀ {X : Scheme} {s : X ⟶ Sp k} (x : Sec A s), Sec.map g x = 0 →
      n • (x.hom.picMap (A.alg.X.pic L) + (-x).hom.picMap (A.alg.X.pic L)) = 0) :
    IsFinite g.alg.hom := by
  have : IsIso (-𝟙 A) := ⟨-𝟙 A,by simp,by simp⟩
  have : IsProper (g.alg.hom ≫ B.alg.π) := by rw [g.alg.over]; exact hA.proper
  have := IsProper.of_comp g.alg.hom B.alg.π
  suffices ∀ {K} (i : K ⟶ A) (_ : IsKernel i g), LocallyQuasiFinite K.alg.π by
    have := (isKernel_ι g).lqf (this _ (isKernel_ι g))
    exact IsFinite.of_isProper_of_locallyQuasiFinite _
  intro K i hi
  have := hi.closed
  have : IsProper K.alg.π := MorphismProperty.of_isPullback hi.pb inferInstance
  let x := Sec.map i (Sec.identity K)
  have : IsAffineHom x.hom := by simpa [x] using (inferInstance : IsAffineHom i.alg.hom)
  have : IsAffineHom (-x).hom := by
    rw [← Sec.map_id x, ← Sec.map_negHom, Sec.map_hom]
    infer_instance
  have ha : LineBundle.IsAmple (1 : K.alg.X.Line) := by
    apply (((hl.pull_affine x.hom).mul (hl.pull_affine (-x).hom)).pow hn).of_isomorphic
    rw [← Scheme.pic_eq_zero, Scheme.pic_pow, Scheme.pic_mul,
      ← Scheme.Hom.picMap_pic, ← Scheme.Hom.picMap_pic]
    exact e x (by rw [show x = Sec.map i _ from rfl, ← Sec.map_comp,hi.comp, Sec.map_zeroHom])
  have ht := ha.isAffineOpen K.alg.π (LineBundle.reg_one _)
  rw [Scheme.unitOpen_one] at ht
  have : IsAffine K.alg.X := IsAffine.of_isIso K.alg.X.topIso.inv (h := ht)
  have : IsFinite K.alg.π := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,inferInstance⟩
  infer_instance

lemma AbVar.ample_exists (h : A.AbVar) : ∃ L : A.alg.X.Line, L.IsAmple :=
  ((isProjective_iff_exists_isAmple _).mp h.projective).2

lemma PolarEquation.finite {M : A.alg.X.Line} (h : PolarEquation P (A.alg.X.pic M) f)
    (bi : IsBi A D P) (hA : A.AbVar) (hm : M.IsAmple) :
    IsFinite f.alg.hom :=
  finite_kernel_criterion f hA hm Nat.one_pos
    (fun x hx => by rw [one_smul,← h.diag bi,hx,bi.zero_right])

lemma Bi.Rep.mul_field [RigidTheory] (r : P.Rep) (hA : A.AbVar)
    (geo : GeometricallyConnected D.alg.π) (n : ℕ) (hn : n ≠ 0) : Isogeny (n • 𝟙 A) := by
  obtain ⟨M,hm⟩ := hA.ample_exists
  obtain ⟨f,h⟩ := r.polar hA (A.alg.X.pic M)
  have b := r.bi hA geo
  exact hA.isogeny_of_finite hA.toGood _
    (finite_kernel_criterion _ hA hm (Nat.pos_of_ne_zero hn) (fun x hx => by
      rw [Sec.map_nsmulHom,Sec.map_id] at hx
      rw [← h.diag b,← b.nsmul_left,hx,b.zero_left])) le_rfl

end OAI.NumberTheory.Transcendence.AGp
