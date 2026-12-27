module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece.CuspWeights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Coat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Terrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SceneOps
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.Invariant.Basic

/-!
# A rational differential

Identify the complex form on the modular curve as given, off a
finite set, by a rational multiple of dj. Show j finite.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece

open CategoryTheory
open BSD.Common BSD.Plate Garden Polar Spray.Pin
open Filter

variable {D : ℕ} [Tall D]
    {R : Type} [CommRing R] {i : ℚ →+* R}

/-- Evaluate packets at any point. -/
def tip (x : (vine D 0).space.pt i) : Shore D →+* R :=
  ((vine D 0).space.eval x).comp (balcony D).symm.toRingHom

lemma eval_eq_tip (x : (vine D 0).space.pt i) (g) :
    (vine D 0).space.eval x g = tip x (balcony D g) := by
  change _ = (vine D 0).space.eval x ((balcony D).symm (balcony D g))
  rw [RingEquiv.symm_apply_apply]

lemma tip_root (r : ℚ →+* ℂ) (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    tip (rootPt r M z) = Shore.eval M z :=
  RingHom.ext fun a => eval_balcony _ _ hz a

lemma tip_ext {x y : (vine D 0).space.pt i} (e : tip x = tip y) : x = y :=
  Sch.eval_injective (RingHom.ext fun _ => by rw [eval_eq_tip,eval_eq_tip,e])

lemma tip_surjective : Function.Surjective (tip (D := D) (i := i)) := by
  intro f
  obtain ⟨x,e⟩ := Sch.eval_surj (X := (vine D 0).space) (f := i)
    (u := f.comp (balcony D).toRingHom) (Subsingleton.elim ..)
  refine ⟨x,RingHom.ext fun a => ?_⟩
  change (vine D 0).space.eval x ((balcony D).symm a) = f a
  rw [e,RingHom.comp_apply]
  exact congrArg f ((balcony D).apply_symm_apply _)

lemma tip_map {S : Type} [CommRing S] {j : ℚ →+* S}
    (g : R →+* S) (w : g.comp i = j) (x : (vine D 0).space.pt i) :
    tip ((vine D 0).space.map g w x) = g.comp (tip x) :=
  RingHom.ext fun _ => Sch.eval_map_apply g w x _

def staff (g : Shore D) : vine D 0 ⟶ QP.ga ℚ :=
  ⟨{ app := fun _ x => tip x g
     naturality := fun f w x => DFunLike.congr_fun (tip_map f w x) g }⟩

def garment (c d : ℕ) (P Q : Tile D) : RatForm (vine D 0) :=
  ⟨staff (Shore.j D),staff (numerator c d P Q),staff (denominator D)⟩

variable (c d : ℕ) (P Q : Tile D) (r : ℚ →+* ℂ)

lemma tip_ne {g : Shore D} (hg : g ≠ 0) :
    ∀ᶠ x : (vine D 0).space.pt r in cofinite, tip x g ≠ 0 := by
  let I := Ideal.span ({g} : Set (Shore D))
  have : Module.Finite ℚ (Shore D ⧸ I) := by
    rw [Module.finite_iff_krullDimLE_zero,
      Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
    intro J hJ
    apply hJ.1.1.isMaximal
    rintro rfl
    exact hg (hJ.1.2 (Ideal.subset_span rfl))
  rw [eventually_cofinite]
  simp only [not_not,ne_eq]
  rw [Set.finite_coe_iff.symm]
  refine Finite.of_injective (fun x =>
    Ideal.Quotient.liftₐ I (tip x.val).toRatAlgHom
      (show I ≤ RingHom.ker (tip x.val) from (Ideal.span_singleton_le_iff_mem _).mpr x.property)) ?_
  intro x y e
  exact Subtype.ext (tip_ext (RingHom.ext fun a => DFunLike.congr_fun e (Ideal.Quotient.mk I a)))

lemma garment_b :
    ∀ᶠ x : (vine D 0).space.pt r in cofinite, val (garment c d P Q).b x ≠ 0 :=
  tip_ne r (denominator_ne D)

section Finite

open Polynomial AlgebraicGeometry

private lemma finite_j (D : ℕ) [Tall D] :
    (aeval (R := ℚ) (Shore.j D)).toRingHom.Finite := by
  let : Algebra ℚ[X] (Shore D) := (aeval (R := ℚ) (Shore.j D)).toAlgebra
  let : MulSemiringAction (Label D)ᵐᵒᵖ (Shore D) :=
    { smul g f := Shore.pull g.unop f
      smul_zero _ := map_zero _
      smul_add _ := map_add _
      one_smul := Shore.pull_one
      mul_smul _ _ _ := Shore.pull_mul ..
      smul_one _ := map_one _
      smul_mul _ := map_mul _ }
  have : Finite (Label D)ᵐᵒᵖ := Finite.of_equiv (Label D) MulOpposite.opEquiv
  have : Algebra.IsInvariant ℚ[X] (Shore D) (Label D)ᵐᵒᵖ :=
    ⟨fun a ha => Shore.polynomial a (fun g => ha (.op g))⟩
  have := Algebra.IsInvariant.isIntegral ℚ[X] (Shore D) (Label D)ᵐᵒᵖ
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℚ ℚ[X] (Shore D)
  exact Algebra.IsIntegral.finite (R := ℚ[X]) (A := Shore D)

private lemma finite_probe {X Y : Sch ℚ} [X.Aff] (u : X ⟶ Y)
    (fin : IsFinite (Y.probe (u.app _ X.gpt))) : IsFinite u.scheme.left := by
  have e : X.probe X.gpt ≫ X.funcProbe = 𝟙 _ := by
    have e := (Sch.spMap_eval X.gpt).symm
    rw [Sch.eval_gpt,spMap_id] at e
    exact e
  have l : X.funcProbe ≫ X.probe X.gpt = 𝟙 _ := by
    rw [← cancel_mono X.funcProbe, Category.assoc,e,Category.id_comp,Category.comp_id]
  rw [← Category.id_comp u.scheme.left, ← l,Category.assoc,← Sch.probe_app]
  infer_instance

lemma garment_fin : IsFinite (garment c d P Q).j.hom.scheme.left := by
  let f := (balcony D).symm.toRingHom.comp (aeval (R := ℚ) (Shore.j D)).toRingHom
  have hf : f.Finite :=
    RingHom.Finite.comp (.of_surjective _ (balcony D).symm.surjective) (finite_j D)
  have e : (garment c d P Q).j.hom.app _ (vine D 0).space.gpt =
      (QP.ga ℚ).space.map f (Subsingleton.elim ..) (GeoOps.gaX ℚ) := by
    change (vine D 0).space.eval _ ((balcony D).symm (Shore.j D)) =
      (balcony D).symm (aeval (R := ℚ) (Shore.j D) Polynomial.X)
    rw [aeval_X,Sch.eval_gpt,RingHom.id_apply]
  apply finite_probe
  rw [e,Sch.probe_map]
  have : IsFinite (spMap f) := (IsFinite.SpecMap_iff _).mpr hf
  change IsFinite (spMap f ≫ (GS.Ga ℚ).space.probe (GeoOps.gaX ℚ))
  infer_instance

end Finite

open scoped BSD.Common.Analytic
open BSD.Modular GF

private abbrev dir (M : Label D) (x : Plane 0) :=
  (flat 0).D ((vine D 0).scene r).toStage ((book D 0 r).ch M) x

private lemma d_staff (M : Label D) (x : Plane 0) (hx : 0 < x.1.im) (b : Plane 0) :
    dval (staff (Shore.j D)) ((book D 0 r).ch M x) (dir r M x b) =
      rho * Mer.theta F.j.mer ⟨x.1,hx⟩ * b.1 := by
  let f := (balcony D).symm (Shore.j D)
  have e := ((book D 0 r).smoothAt M hx).dv_trans (((vine D 0).space.hol_eval r f _).smooth)
  have q : (fun y => (vine D 0).space.eval ((book D 0 r).ch M y) f) =ᶠ[nhds x]
      fun y => (F.j.mer ∘ UpperHalfPlane.ofComplex) y.1 := by
    filter_upwards [near_high hx] with y hy
    rw [book_root,eval_balcony _ _ hy,Shore.eval_eq,Shore.mer_j]
    rfl
  rw [Stage.dv_congr _ q, ← Stage.D_eq_dv,D_fst (F.hol_j ⟨x.1,hx⟩).hasDeriv] at e
  rw [Sch.dv_eval] at e
  exact (Sch.deval_apply f (dir r M x b)).symm.trans (DFunLike.congr_fun e.symm b)

lemma garment_match :
    ∀ᶠ x : (vine D 0).space.pt r in cofinite,
      ∀ v, Blade.read (coat c d P Q r x) v = (garment c d P Q).eval x v := by
  filter_upwards [garment_b c d P Q r] with y hy v
  obtain ⟨M,x,hx,rfl⟩ := (book D 0 r).onto y
  obtain ⟨b,rfl⟩ := ((book D 0 r).local_ch M x hx).choose_spec.bijective.2 v
  have e := congrArg Blade.read (coat_pull c d P Q r M x hx)
  erw [Book.pull_apply,Blade.read_pull,← map_smul,Blade.read_of] at e
  refine (DFunLike.congr_fun e b).trans ?_
  change tip _ (denominator D) ≠ 0 at hy
  change wool c d P Q M x.1 * b.1 =
    tip ((book D 0 r).ch M x) (numerator c d P Q) / tip _ (denominator D) *
      dval (staff (Shore.j D)) _ (dir r M x b)
  rw [d_staff _ _ _ hx]
  rw [book_root,tip_root _ _ hx] at hy ⊢
  rw [div_mul_eq_mul_div,eq_div_iff hy]
  linear_combination b.1 * wool_spun' c d P Q M ⟨x.1,hx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece
