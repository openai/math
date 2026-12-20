module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import OAI.RingTheory.FlatIdeal

/-!
# Regular global sections

`IsRegularSection s` means that the germ of `s` at every point is a
nonzerodivisor. This condition is preserved by flat pullback. It also
gives a stalkwise criterion for global divisibility by `s` and is
equivalent to schematic density of the corresponding basic open.
-/

public section

universe u

open CategoryTheory OAI.RingTheory
open _root_.AlgebraicGeometry
open scoped nonZeroDivisors

namespace OAI.AlgebraicGeometry.Foundations

section NonZeroDivisors

variable {X Y : Scheme.{u}}

/-- A global section is regular if its germ at every point is a nonzerodivisor. -/
@[expose] def IsRegularSection (s : Γ(X, ⊤)) : Prop :=
  ∀ x : X, X.presheaf.germ ⊤ x trivial s ∈ (X.presheaf.stalk x)⁰

variable {s t : Γ(X, ⊤)}

lemma IsRegularSection.of_isUnit (hs : IsUnit s) : IsRegularSection s :=
  fun _ => (hs.map _).mem_nonZeroDivisors

@[simp] lemma isRegularSection_one : IsRegularSection (1 : Γ(X, ⊤)) := .of_isUnit isUnit_one

@[simp] lemma isRegularSection_mul :
    IsRegularSection (s * t) ↔ IsRegularSection s ∧ IsRegularSection t := by
  simp only [IsRegularSection, map_mul, mul_mem_nonZeroDivisors, forall_and]

lemma IsRegularSection.mul (hs : IsRegularSection s) (ht : IsRegularSection t) :
    IsRegularSection (s * t) :=
  isRegularSection_mul.mpr ⟨hs, ht⟩

lemma IsRegularSection.of_dvd (hs : IsRegularSection s) (h : t ∣ s) : IsRegularSection t := by
  obtain ⟨_, rfl⟩ := h
  exact (isRegularSection_mul.mp hs).1

lemma IsRegularSection.pow (hs : IsRegularSection s) (n : ℕ) : IsRegularSection (s ^ n) := by
  intro x
  rw [map_pow]
  exact pow_mem (hs x) _

lemma isRegularSection_prod {ι : Type*} (I : Finset ι) (a : ι → Γ(X, ⊤)) :
    IsRegularSection (∏ i ∈ I, a i) ↔ ∀ i ∈ I, IsRegularSection (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp [Finset.prod_insert hi, ih]

lemma IsRegularSection.prod {ι : Type*} {I : Finset ι} {a : ι → Γ(X, ⊤)}
    (h : ∀ i ∈ I, IsRegularSection (a i)) :
    IsRegularSection (∏ i ∈ I, a i) := (isRegularSection_prod I a).mpr h

lemma IsRegularSection.appTop (hs : IsRegularSection s) (f : Y ⟶ X) [Flat f] :
    IsRegularSection (f.appTop s) := by
  intro y
  change Y.presheaf.germ (f ⁻¹ᵁ ⊤) _ _ (f.app ⊤ s) ∈ _
  erw [← f.germ_stalkMap_apply]
  exact FlatIdeal.map_mem_nonZeroDivisors ((Flat.iff_flat_stalkMap f).mp inferInstance y) (hs _)

lemma germ_isRegularSection_of_appTop (f : Y ⟶ X) [Flat f] (y : Y)
    (hy : Y.presheaf.germ ⊤ y trivial (f.appTop s) ∈ (Y.presheaf.stalk y)⁰) :
    X.presheaf.germ ⊤ (f y) trivial s ∈ (X.presheaf.stalk (f y))⁰ := by
  algebraize [(f.stalkMap y).hom]
  have ff : (f.stalkMap y).hom.FaithfullyFlat :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f y) (f.toLRSHom.prop y)
  apply mem_nonZeroDivisors_of_injective ff.injective
  change f.stalkMap y _ ∈ _
  erw [f.germ_stalkMap_apply]
  exact hy

lemma isRegularSection_appTop_iff (f : Y ⟶ X) [Flat f] [Surjective f] :
    IsRegularSection (f.appTop s) ↔ IsRegularSection s := by
  refine ⟨fun h x => ?_, fun h => h.appTop f⟩
  obtain ⟨y, rfl⟩ := f.surjective x
  exact germ_isRegularSection_of_appTop f y (h y)

lemma germ_ext {U : X.Opens} {a b : Γ(X, U)}
    (h : ∀ x hx, X.presheaf.germ U x hx a = X.presheaf.germ U x hx b) : a = b :=
  TopCat.Presheaf.section_ext X.sheaf _ _ _ h

lemma mem_nonZeroDivisors_of_germs {U : X.Opens} {a : Γ(X, U)}
    (h : ∀ x : X, ∀ hx : x ∈ U, X.presheaf.germ U x hx a ∈ (X.presheaf.stalk x)⁰) :
    a ∈ (Γ(X, U))⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr fun b e =>
    germ_ext fun x hx => ?_
  rw [map_zero]
  refine mem_nonZeroDivisors_iff_left.mp (h x hx) _ ?_
  rw [← map_mul, e, map_zero]

lemma IsRegularSection.mem (hs : IsRegularSection s) : s ∈ Γ(X, ⊤)⁰ :=
  mem_nonZeroDivisors_of_germs fun x _ => hs x

lemma IsRegularSection.cancel (hs : IsRegularSection s) {a b : Γ(X, ⊤)} (h : s * a = s * b) :
    a = b :=
  (mul_cancel_left_mem_nonZeroDivisors hs.mem).mp h

lemma IsRegularSection.mem_res (hs : IsRegularSection s) (U : X.Opens) :
    X.presheaf.map (homOfLE (le_top (a := U))).op s ∈ Γ(X, U)⁰ :=
  mem_nonZeroDivisors_of_germs fun x hx => by
    rw [X.presheaf.germ_res_apply]
    exact hs x

lemma mem_nonZeroDivisors_affine {U : X.Opens} {a : Γ(X, U)} (hU : IsAffineOpen U) :
    a ∈ Γ(X, U)⁰ ↔
      ∀ x : X, ∀ hx : x ∈ U, X.presheaf.germ U x hx a ∈ (X.presheaf.stalk x)⁰ := by
  refine ⟨fun h x hx => FlatIdeal.map_mem_nonZeroDivisors ?_ h, mem_nonZeroDivisors_of_germs⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.flat _ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl

lemma isRegularSection_affine [IsAffine X] : IsRegularSection s ↔ s ∈ Γ(X, ⊤)⁰ :=
  ⟨(·.mem), fun h x => (mem_nonZeroDivisors_affine (isAffineOpen_top X)).mp h x trivial⟩

lemma isRegularSection_spec {R : CommRingCat.{u}} (s : Γ(Spec R, ⊤)) :
    IsRegularSection s ↔ (Scheme.ΓSpecIso R).hom s ∈ R⁰ := by
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  rw [isRegularSection_affine]
  change _ ↔ e s ∈ R⁰
  exact ⟨fun h => mem_nonZeroDivisors_of_injective e.symm.injective (by simpa),
    mem_nonZeroDivisors_of_injective e.injective⟩

lemma dvd_iff_germs_affine {U : X.Opens} {a b : Γ(X, U)} (hU : IsAffineOpen U) :
    a ∣ b ↔ ∀ x : X, ∀ hx : x ∈ U, X.presheaf.germ U x hx a ∣ X.presheaf.germ U x hx b := by
  rw [← Ideal.mem_span_singleton, hU.mem_ideal_iff]
  simp only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]

/-- Glue solutions of a pointwise predicate on section germs under uniqueness. -/
lemma exists_section_germ {U : X.Opens}
    (P : ∀ x : X, x ∈ U → X.presheaf.stalk x → Prop)
    (uniq : ∀ x hx a b, P x hx a → P x hx b → a = b)
    (sol : ∀ x ∈ U, ∃ V : X.Opens, x ∈ V ∧ ∃ h : V ≤ U,
      ∃ a : Γ(X, V), ∀ y, ∀ hy : y ∈ V, P y (h hy) (X.presheaf.germ V y hy a)) :
    ∃ a : Γ(X, U), ∀ x hx, P x hx (X.presheaf.germ U x hx a) := by
  choose V m h a ha using fun x : U => sol x x.2
  have cover : U ≤ ⨆ i, V i :=
    fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, m ⟨x, hx⟩⟩
  have compat : X.presheaf.IsCompatible V a := by
    intro i j
    apply germ_ext
    intro x hx
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
    exact uniq _ _ _ _ (ha i x hx.1) (ha j x hx.2)
  obtain ⟨z, hz, -⟩ := X.sheaf.existsUnique_gluing' V U (fun i => homOfLE (h i)) cover a compat
  change Γ(X, U) at z
  change ∀ i, X.presheaf.map (homOfLE (h i)).op z = a i at hz
  refine ⟨z, fun x hx => ?_⟩
  let i : U := ⟨x, hx⟩
  rw [← X.presheaf.germ_res_apply (homOfLE (h i)) x (m i), hz i]
  exact ha i x (m i)

lemma dvd_iff_germs {U : X.Opens} {a b : Γ(X, U)}
    (ha : ∀ x hx, X.presheaf.germ U x hx a ∈ (X.presheaf.stalk x)⁰) :
    a ∣ b ↔ ∀ x : X, ∀ hx : x ∈ U, X.presheaf.germ U x hx a ∣ X.presheaf.germ U x hx b := by
  refine ⟨fun d _ _ => map_dvd _ d, fun d => ?_⟩
  let P := fun x hx z => X.presheaf.germ U x hx b = X.presheaf.germ U x hx a * z
  obtain ⟨z, hz⟩ := exists_section_germ P (fun x hx _ _ h h' =>
    (mul_cancel_left_mem_nonZeroDivisors (ha x hx)).mp (h.symm.trans h')) (by
      intro x hx
      obtain ⟨V, aff, mem, i⟩ := exists_isAffineOpen_mem_and_subset hx
      let r := X.presheaf.map (homOfLE (show V ≤ U from i)).op
      have : r a ∣ r b := (dvd_iff_germs_affine aff).mpr fun y hy => by
        unfold r
        rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
        exact d y (i hy)
      obtain ⟨t, ht⟩ := this
      refine ⟨V, mem, i, t, fun y hy => ?_⟩
      have e := congrArg (X.presheaf.germ V y hy) ht
      unfold r at e
      rw [map_mul, X.presheaf.germ_res_apply, X.presheaf.germ_res_apply] at e
      exact e)
  refine ⟨z, germ_ext fun x hx => ?_⟩
  rw [map_mul]
  exact hz x hx

lemma IsRegularSection.dvd_iff (hs : IsRegularSection s) :
    s ∣ t ↔ ∀ x : X, X.presheaf.germ ⊤ x trivial s ∣ X.presheaf.germ ⊤ x trivial t := by
  rw [dvd_iff_germs (fun x _ => hs x)]
  exact ⟨fun h x => h x trivial, fun h x _ => h x⟩

end NonZeroDivisors

section Density

variable {X Y : Scheme.{u}} {s : Γ(X, ⊤)}

lemma isRegularSection_iff_affine :
    IsRegularSection s ↔ ∀ U : X.Opens, IsAffineOpen U →
      X.presheaf.map (homOfLE (le_top (a := U))).op s ∈ Γ(X, U)⁰ := by
  refine ⟨fun hs U _ => hs.mem_res U, fun h x => ?_⟩
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← X.presheaf.germ_res_apply (homOfLE le_top) x hx]
  exact (mem_nonZeroDivisors_affine hU).mp (h U hU) x hx

lemma IsRegularSection.of_dominant (f : Y ⟶ X) [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    (hs : IsRegularSection (f.appTop s)) : IsRegularSection s := by
  rw [isRegularSection_iff_affine]
  intro U _
  apply mem_nonZeroDivisors_of_injective (f.app_injective U)
  rw [← CommRingCat.comp_apply, f.naturality, CommRingCat.comp_apply]
  exact hs.mem_res _

lemma IsRegularSection.dominant (hs : IsRegularSection s) :
    IsSchemeTheoreticallyDominant (X.basicOpen s).ι := by
  let f := (X.basicOpen s).ι
  constructor
  change f.ker = ⊥
  apply Scheme.IdealSheafData.ext
  funext U
  rw [f.ker_apply]
  change _ = ⊥
  apply le_bot_iff.mp
  intro a ha
  change f.app U a = 0 at ha
  let t := X.presheaf.map (homOfLE (le_top (a := U.1))).op s
  have e : X.presheaf.map (homOfLE (X.basicOpen_le t)).op a = 0 := by
    apply germ_ext
    intro x hx
    rw [X.presheaf.germ_res_apply, map_zero]
    have h := X.basicOpen_le t hx
    have hx' : x ∈ X.basicOpen s := by
      unfold t at hx
      rw [X.basicOpen_res] at hx
      exact hx.2
    change X.presheaf.germ U (f ⟨x, hx'⟩) h a = 0
    let y : ↥(X.basicOpen s).toScheme := ⟨x, hx'⟩
    have : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (X.basicOpen s).ι)
    apply (ConcreteCategory.bijective_of_isIso (f.stalkMap y)).1
    erw [f.germ_stalkMap_apply, ha, map_zero, map_zero]
  obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X U.2 a t e
  exact mem_nonZeroDivisors_iff_left.mp (pow_mem (hs.mem_res U.1) n) _ hn

lemma isRegularSection_iff_dominant :
    IsRegularSection s ↔ IsSchemeTheoreticallyDominant (X.basicOpen s).ι := by
  refine ⟨(·.dominant), fun h => .of_dominant (X.basicOpen s).ι fun x => IsUnit.mem_nonZeroDivisors ?_⟩
  rw [← Scheme.mem_basicOpen_top, ← Scheme.preimage_basicOpen_top]
  exact x.property

lemma isRegularSection_iff_dense [IsReduced X] : IsRegularSection s ↔ Dense (X.basicOpen s :
    Set X) := by
  rw [isRegularSection_iff_dominant, isSchemeTheoreticallyDominant_iff_isDominant,
    isDominant_iff, DenseRange]
  rw [Scheme.Opens.range_ι]

lemma IsRegularSection.dense (hs : IsRegularSection s) : Dense (X.basicOpen s : Set X) := by
  have := hs.dominant
  rw [← Scheme.Opens.range_ι]
  exact (X.basicOpen s).ι.denseRange

end Density

end OAI.AlgebraicGeometry.Foundations
