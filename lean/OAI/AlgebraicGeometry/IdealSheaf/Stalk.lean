module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# Stalks of ideals

For `I : X.IdealSheafData`, `stalk I x` is the extension of I evaluated on any affine
neighborhood of x. It detects support.
-/

public section

universe u

open CategoryTheory TopologicalSpace

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

namespace OAI.AlgebraicGeometry.IdealSheaf

variable {X : Scheme.{u}}

lemma exists_mem_affineOpens (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hu, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hu⟩, hx⟩

variable (I J : X.IdealSheafData)

/-- The stalk of a quasi-coherent ideal is the extension from any affine neighborhood.
Independence of the neighborhood is proved in `stalk_eq`. -/
@[expose] noncomputable def stalk (x : X) : Ideal (X.presheaf.stalk x) :=
  have h : ∃ U : X.affineOpens, x ∈ U.1 := by
    obtain ⟨_, ⟨U, hu, rfl⟩, hx, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hu⟩, hx⟩
  (I.ideal h.choose).map (X.presheaf.germ _ x h.choose_spec).hom

lemma stalk_eq {x : X} {U : X.affineOpens} (hx : x ∈ U.1) :
    stalk I x = (I.ideal U).map (X.presheaf.germ _ x hx).hom := by
  let V := (exists_mem_affineOpens x).choose
  have hxV : x ∈ V.1 := (exists_mem_affineOpens x).choose_spec
  obtain ⟨_, ⟨W₀, hw, rfl⟩, hxW, hW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (U.1 ⊓ V.1 : X.Opens) from ⟨hx, hxV⟩)
      (U.1 ⊓ V.1).isOpen
  let W : X.affineOpens := ⟨W₀, hw⟩
  have eqn {Z : X.affineOpens} (hz : W ≤ Z) :
      (I.ideal W).map (X.presheaf.germ _ x hxW).hom =
        (I.ideal Z).map (X.presheaf.germ _ x (hz hxW)).hom := by
    rw [← I.map_ideal hz, Ideal.map_map, ← CommRingCat.hom_comp]
    erw [X.presheaf.germ_res]
  have hwu : W ≤ U := fun _ h ↦ (hW h).1
  have hwv : W ≤ V := fun _ h ↦ (hW h).2
  exact (eqn hwv).symm.trans (eqn hwu)

lemma stalk_mul (x : X) : stalk (I * J) x = stalk I x * stalk J x := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx, stalk_eq _ hx, stalk_eq _ hx, ideal_mul, Pi.mul_apply, Ideal.map_mul]

lemma stalk_one (x : X) : stalk (1 : X.IdealSheafData) x = 1 := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  rw [stalk_eq _ hx]
  simp [Ideal.map_top]

lemma stalk_pow (n : ℕ) (x : X) : stalk (I ^ n) x = stalk I x ^ n := by
  induction n with
  | zero => rw [pow_zero, stalk_one, pow_zero]
  | succ n ih => rw [pow_succ, pow_succ, stalk_mul, ih]

lemma stalk_prod {ι : Type*} (t : Finset ι) (f : ι → X.IdealSheafData) (x : X) :
    stalk (∏ i ∈ t, f i) x = ∏ i ∈ t, stalk (f i) x := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, stalk_one]
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, stalk_mul, ih]

lemma mem_support_iff_stalk (x : X) : x ∈ I.support ↔ stalk I x ≠ ⊤ := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  have h : stalk I x ≠ ⊤ ↔ stalk I x ≤ IsLocalRing.maximalIdeal _ :=
    ⟨IsLocalRing.le_maximalIdeal, fun h ↦ ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top h⟩
  rw [h, stalk_eq I hx, Ideal.map_le_iff_le_comap, mem_support_iff_of_mem hx, X.mem_zeroLocus_iff]
  simp_rw [X.mem_basicOpen _ _ hx]
  exact ⟨fun h _ ha ↦ h _ ha, fun h _ ha ↦ h ha⟩

lemma stalk_eq_top_iff (x : X) : stalk I x = ⊤ ↔ x ∉ I.support := by
  rw [mem_support_iff_stalk I, not_ne_iff]

lemma mem_support_iff_map_stalk {Y : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    f y ∈ I.support ↔ (stalk I (f y)).map (f.stalkMap y).hom ≠ ⊤ := by
  rw [mem_support_iff_stalk I]
  refine ⟨fun h ↦ ?_, fun h e ↦ h (by rw [e, Ideal.map_top])⟩
  refine ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top ?_
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  exact fun hu ↦ (show ¬ IsUnit a from IsLocalRing.le_maximalIdeal h ha)
    (IsLocalHom.map_nonunit (f := (f.stalkMap y).hom) a hu)

variable {I} [IsIntegral X]

lemma genericPoint_notMem_support (hI : I ≠ ⊥) :
    genericPoint X ∉ I.support := by
  intro h
  apply hI
  apply support_eq_top_iff.mp
  exact top_unique (((genericPoint_spec X).mem_closed_set_iff I.support.isClosed).mp h)

lemma ideal_ne_bot (hI : I ≠ ⊥) (U : X.affineOpens) [Nonempty U.1] : I.ideal U ≠ ⊥ := by
  intro h
  have hx : genericPoint X ∈ U.1 := by
    obtain ⟨x, hx⟩ := Classical.choice (inferInstance : Nonempty U.1)
    exact ((genericPoint_spec X).mem_open_set_iff U.1.isOpen).mpr ⟨x, trivial, hx⟩
  apply genericPoint_notMem_support hI
  rw [mem_support_iff_stalk I, stalk_eq I hx, h, Ideal.map_bot]
  exact bot_ne_top

lemma stalk_ne_bot (hI : I ≠ ⊥) (x : X) : stalk I x ≠ ⊥ := by
  obtain ⟨U, hx⟩ := exists_mem_affineOpens x
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  rw [stalk_eq I hx, Ne, Ideal.map_eq_bot_iff_of_injective (germ_injective_of_isIntegral X x hx)]
  exact ideal_ne_bot hI U

end OAI.AlgebraicGeometry.IdealSheaf
