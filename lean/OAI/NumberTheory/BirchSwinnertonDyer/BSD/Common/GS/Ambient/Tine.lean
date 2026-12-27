module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Storm


@[expose] public section
noncomputable section

/-! ## Base extension lemmas and finite-place pairing -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open Module

namespace Ribbon

variable {k L : Type} [Field k] [Field L] {i : k →+* L}
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module k X] [Module k Y]
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module L V] [Module L W]
    {r : X →ₛₗ[i] V} {s : Y →ₛₗ[i] W}

def Extends (r : X →ₛₗ[i] V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (b : Basis I k X) (c : Basis I L V), ∀ j, r (b j) = c j

variable (h : Extends r)
include h

lemma lift (f : X →ₛₗ[i] W) : ∃ g : V →ₗ[L] W, ∀ x, g (r x) = f x := by
  obtain ⟨I, _, b, c, e⟩ := h
  refine ⟨c.constr L (fun i => f (b i)), fun x => ?_⟩
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, map_smulₛₗ, e, Basis.constr_basis]

lemma ind (M : V → Prop) (mz : M 0) (mr : ∀ x, M (r x))
    (ma : ∀ x y, M x → M y → M (x + y))
    (ms : ∀ (c : L) x, M x → M (c • x)) (v) : M v := by
  obtain ⟨I, _, b, c, e⟩ := h
  rw [← c.sum_repr v]
  refine Finset.sum_induction _ _ ma mz (fun j _ => ?_)
  rw [← e]
  exact ms _ _ (mr _)

lemma ker (g : Extends s) (f : X →ₗ[k] Y) (o : Function.Surjective f)
    (a : V →ₗ[L] W) (sq : ∀ x, a (r x) = s (f x))
    (M : V → Prop) (mz : M 0) (mr : ∀ x, f x = 0 → M (r x))
    (ma : ∀ x y, M x → M y → M (x + y))
    (ms : ∀ (c : L) x, M x → M (c • x))
    (v) (hv : a v = 0) : M v := by
  obtain ⟨p, hp⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr o)
  obtain ⟨t, ht⟩ := lift g (r.comp p)
  suffices ∀ y, M (y - t (a y)) by simpa [hv] using this v
  refine ind h _ (by simpa) (fun x => ?_) (fun x y hx hy => ?_) (fun c x hx => ?_)
  · rw [sq, ht, LinearMap.comp_apply, ← map_sub]
    exact mr _ (by rw [map_sub, ← LinearMap.comp_apply (f := f), hp, LinearMap.id_apply, sub_self])
  · rw [map_add, map_add, add_sub_add_comm]
    exact ma _ _ hx hy
  · rw [map_smul, map_smul, ← smul_sub]
    exact ms _ _ hx

lemma liftDual (u : Dual k X) : ∃ v : Dual L V, ∀ x, v (r x) = i (u x) :=
  lift h (LinearMap.comp
    (show k →ₛₗ[i] L from { toFun := i, map_add' := map_add _, map_smul' := map_mul _ }) u)

end Ribbon

open Ribbon Hodge P4 Pool P5.Lie.Grade Playback

variable {p : Nat.Primes} (L : Base p) (A : AV ℚ)
lemma ext_upD : Extends (upD L A.toGS) :=
  ⟨_, inferInstance, _, _, fun i => (comb_apply L A.toGS i).symm⟩

abbrev alongLie : A.toGS.LieOver ℚ_[p] →ₛₗ[algebraMap ℚ_[p] L] A.toGS.LieOver L :=
  A.toGS.lieMap _ (IsScalarTower.toAlgHom ℚ ℚ_[p] L).comp_algebraMap

lemma along_lieExtend (v) :
    alongLie L A (A.toGS.lieExtend ℚ_[p] v) = A.toGS.lieExtend L v :=
  A.toGS.lieExtendOver_lieExtend ..

lemma ext_alongLie : Extends (alongLie L A) := by
  let b := finBasis ℚ A.toGS.Lie
  refine ⟨_, inferInstance, A.toGS.lieBasisOver ℚ_[p] b, A.toGS.lieBasisOver L b, fun i => ?_⟩
  rw [lieBasisOver_apply, lieBasisOver_apply, along_lieExtend]

lemma period_along (x) :
    (deRham L).period _ (upD L A.toGS x) = alongLie L A (pitch A.toGS p x) :=
  period_upD ..

lemma roof_harmony (x : A.primary.fil p) (y v)
    (hy : (deRham L).period _ y = alongLie L A.dual v) :
    (roofDR L).over A (algebraMap ℚ L) y (upD L A.toGS x) = algebraMap ℚ_[p] L (harmony A p x v) := by
  obtain ⟨u, hu⟩ := liftDual (ext_alongLie L A.dual) (harmony A p x)
  suffices h : ∀ z, (roofDR L).over A (algebraMap ℚ L) z (upD L A.toGS x) = u ((deRham L).period _ z) by
    rw [h, hy, hu]
  refine ind (ext_upD L A.dual) _ (by simp) (fun z => ?_)
    (fun z w hz hw => ?_) (fun t z hz => ?_)
  · rw [period_along, hu, harmony_chord, roof_chord]
  · rw [map_add, LinearMap.add_apply, hz, hw, map_add, map_add]
  · rw [map_smul, LinearMap.smul_apply, hz, map_smul, map_smul]

end Ambient
end BSD.Common.GS

/-! ## Finite-place second reading -/

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open Module Hodge P4 Pool P5.Lie.Grade Log Playback

variable {p : Nat.Primes} (L : Base p)
    {K : Type} [Field K] [NumberField K]
    {C : Context} (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)
    (σ : K →ₐ[ℚ] L)
    (A : AV ℚ) (v : A.dual.Lie)

private abbrev fv :=
  (readF L C).map ((P.treble A).row (Dual.eval ℚ _ v))

private def snap :=
  (readF L C).map (P.projF A.primary).rational ≫ fv L P A v

private lemma head :
    (readF L C).map (P.incF A.primary).rational ≫ snap L P A v = fv L P A v := by
  rw [snap, ← Functor.map_comp_assoc, ← rat_comp, incF_projF]
  unfold Proj.Hom.rational
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]

private lemma snap_up (x : A.primary.fil p) :
    tip L P A.toGS x ≫ snap L P A v =
      algebraMap ℚ_[p] L (harmony A p x (A.dual.toGS.lieExtend ℚ_[p] v)) • 𝟙 _ := by
  obtain ⟨y, hy⟩ := pitch_surj _ _ (A.dual.toGS.lieExtend ℚ_[p] v)
  rw [← hy, harmony_chord, tip, ← jetF_incF, Functor.map_comp, Category.assoc]
  erw [head]
  change _ ≫ (freeze L C).map (_root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Hom.toFinite _ _) = _
  rw [← Functor.map_comp, (P.reading_treble A).jet p v x y hy, freeze_smul, CategoryTheory.Functor.map_id]

private lemma snap_zero (y)
    (hy : (deRham L).period _ y = A.dual.toGS.lieExtend L v) :
    ∀ x, (deRham L).period _ x = 0 →
      (snow L P j A.toGS σ).col x ≫ snap L P A v =
        (frost L P j σ).scalar ((roofDR L).over A (algebraMap ℚ L) y x) := by
  refine Ribbon.ker (ext_upD L A) (ext_alongLie L A)
    _ (pitch_surj A.toGS p) _ (period_along L A) _
    (by rw [map_zero, map_zero, map_zero, Limits.zero_comp]) ?_ ?_ ?_
  · intro z hz
    let x : A.primary.fil p := ⟨z, (pitch_zero _ _ _).mp hz⟩
    rw [snow_up, Category.assoc, snap_up L P A v x, Linear.comp_smul]
    erw [Category.comp_id,
      ← frost_scalar]
    rw [roof_harmony L A x y (A.dual.toGS.lieExtend ℚ_[p] v) (by rw [along_lieExtend, hy])]
  · intro x z hx hz
    rw [map_add, map_add, map_add, Preadditive.add_comp, hx, hz]
  · intro t x hx
    rw [← Inlet.smul, Category.assoc, hx, Timbre.mul, map_smul, smul_eq_mul]

lemma tune_ice : (ice L P j).Tune A (roofDR L) where
  onto := (A.dual.toGS.bc _ |>.lieChart L).surjective.comp
    (Hodge.Tangent.mk_surjective _ _)
  basic σ v y hy X := by
    change X.col ≫ fv L P A v = _
    rw [← head, ← Category.assoc, X.inc]
    exact snap_zero L P j σ A v y hy X.x X.zero

open AV

lemma readFaithful (C : Context) : (readF L C).Faithful := by
  have := Raw.faithful_baseChange _ (C.R.af_injective p)
  have : (freeze L C).Faithful := Raw.faithful_baseChange _
    (Algebra.TensorProduct.includeRight_injective (RingHom.injective _))
  exact inferInstanceAs (Raw.baseChange _ ⋙ freeze L C).Faithful

variable {A} {B : AV ℚ}

lemma peal_geo (f : A.toGS.HomOver B.toGS K) (v) :
    (geoF P j f).rational ≫ peal P j B v =
      peal P j A ((dualOver f).lie v) := by
  obtain ⟨L, h⟩ := (absolute C j).split ⟨2, Nat.prime_two⟩
  exact (readFaithful L C).map_injective
    ((tune_ice L P j A).natural (tune_ice L P j B)
      (fun a => (ice_strict a P j L).fil_spans h) f v)

lemma echo_geo (f : A.toGS.HomOver B.toGS K) (x) :
    (echo P j A).col x ≫ (geoF P j f).rational =
      (echo P j B).col (edgeMap f x) := by
  refine peal_ext P j B fun v => ?_
  rw [Category.assoc, peal_geo, echo_peal, echo_peal]; rfl

end Ambient
end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
