module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndDefs

/-! # Constructing compatible endomorphisms
An endomorphism of any slot induces one on every smaller slot.
Consequently, to construct a `TowerEnd` suffices to construct at the levels
(or any cofinal sequence).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits
namespace BSD.SharedCat

open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G : T ⥤ C} {ps qs rs ss : List (Cut T)} {p q : Cut T} {n m : ℕ}

variable [Preadditive C] [HasCokernels C]

namespace QSlot

lemma res_isQuotient (h : Restr F ps qs) : IsQuotient (QSlot F ps) qs (res F ps qs h) := by
  intro x
  constructor
  · intro p hp
    rw [(res F ps qs h).naturality]
    change _ ≫ inc (QSlot F qs) p x = 0
    rw [killed F hp x, comp_zero]
  · infer_instance
  · intro B f hf
    have hk : Kills F qs ((π F ps).app x ≫ f) := by
      intro p hp
      rw [(π F ps).naturality_assoc, hf p hp, comp_zero]
    refine ⟨desc F qs _ hk, ?_⟩
    rw [← cancel_epi ((π F ps).app x), π_res_app_assoc, π_desc]

/-- Descent of endomorphisms along a further quotient. -/
def descendAux (h : Restr F ps qs) (a : End (QSlot F ps)) : End (QSlot F qs) :=
  (res_isQuotient h).descNat (a ≫ res F ps qs h) fun x p hp => by
    rw [NatTrans.comp_app, a.naturality_assoc, (res_isQuotient h).kills x p hp, comp_zero]


@[reassoc] lemma res_descendAux (h : Restr F ps qs) (a : End (QSlot F ps)) :
    res F ps qs h ≫ descendAux h a = a ≫ res F ps qs h :=
  (res_isQuotient h).fac_descNat _ _

/-- Descent of endomorphisms along a further quotient. -/
def descend (h : Restr F ps qs) : End (QSlot F ps) →+* End (QSlot F qs) where
  toFun := descendAux h
  map_zero' := by
    apply (cancel_epi (res F ps qs h)).mp
    erw [res_descendAux, zero_comp, comp_zero]
  map_one' := by
    apply (cancel_epi (res F ps qs h)).mp
    rw [res_descendAux, End.one_def, End.one_def, Category.comp_id, Category.id_comp]
  map_add' a b := by
    apply (cancel_epi (res F ps qs h)).mp
    erw [res_descendAux, Preadditive.add_comp, Preadditive.comp_add, res_descendAux, res_descendAux]
  map_mul' a b := by
    apply (cancel_epi (res F ps qs h)).mp
    rw [res_descendAux, End.mul_def, End.mul_def, res_descendAux_assoc, res_descendAux, Category.assoc]

@[reassoc] lemma res_descend (h : Restr F ps qs) (a : End (QSlot F ps)) :
    res F ps qs h ≫ descend h a = a ≫ res F ps qs h :=
  res_descendAux h a

lemma descend_eq_iff (h : Restr F ps qs) (a : End (QSlot F ps)) (b : End (QSlot F qs)) :
    descend h a = b ↔ res F ps qs h ≫ b = a ≫ res F ps qs h := by
  rw [← res_descend, cancel_epi, eq_comm]


@[simp] lemma descend_self (a : End (QSlot F ps)) : descend (.refl F ps) a = a := by
  simp [descend_eq_iff]

@[simp] lemma descend_descend (h : Restr F ps qs) (h' : Restr F qs rs)
    (a : End (QSlot F ps)) : descend h' (descend h a) = descend (h.trans h') a := by
  symm
  rw [descend_eq_iff, ← res_comp F _ _ _ h h', Category.assoc, res_descend, res_descend_assoc]

end QSlot

namespace TowerEnd
open QSlot

@[simp] lemma descend_slot (a : TowerEnd F ps) (hq : Live F ps qs) (h : Restr F qs rs) :
    descend h (slot qs hq a) = slot rs (hq.res h) a := by
  rw [descend_eq_iff, res_slot _ _ _ hq]


/-- Glue a compatible system of endomorphisms over any directed system restricting
to each level. -/
lemma exists_cofinal {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (s : ι → List (Cut T))
    (mono : ∀ i j, i ≤ j → Restr F (s j) (s i))
    (cofinal : ∀ n, ∃ i, Restr F (s i) (level ps n))
    (f : ∀ i, End (QSlot F (s i)))
    (compat : ∀ i j h, descend (mono i j h) (f j) = f i) :
    ∃ a : TowerEnd F ps, ∀ qs h i (hi : Restr F (s i) qs),
      slot qs h a = descend hi (f i) := by
  have existsSlot (qs : List (Cut T)) (hq : Live F ps qs) :
      ∃ g, ∀ i (hi : Restr F (s i) qs), g = descend hi (f i) := by
    obtain ⟨n, hn⟩ := hq.exists_level
    obtain ⟨i, hi⟩ := cofinal n
    refine ⟨descend (hi.trans hn) (f i), fun j hj => ?_⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    rw [← compat i k hik, ← compat j k hjk, descend_descend, descend_descend]
  choose g hg using existsSlot
  refine ⟨mk g ?_, hg⟩
  intro qs rs hq hr h
  symm
  obtain ⟨n, hn⟩ := hq.exists_level
  obtain ⟨i, hi⟩ := cofinal n
  rw [← descend_eq_iff, hg _ _ i (hi.trans hn), descend_descend,
    hg _ _ i ((hi.trans hn).trans h)]

section Levels
variable (f : ∀ n : ℕ, End (QSlot F (level ps n)))
variable (compat : ∀ n m h, descend (Restr.level F ps h) (f m) = f n)
include compat

lemma exists_levels : ∃ a : TowerEnd F ps, ∀ n, atLevel n a = f n := by
  obtain ⟨a, ha⟩ := exists_cofinal (level ps) (fun _ _ h => Restr.level F ps h)
    (fun n => ⟨n, Restr.refl _ _⟩) f compat
  exact ⟨a, fun n => (ha _ _ n (.refl F _)).trans (descend_self _)⟩

/-- Extends a compatible system of endomorphisms of slots at each level. -/
def ofLevels : TowerEnd F ps :=
  (exists_levels f compat).choose

@[simp] lemma atLevel_ofLevels (n : ℕ) : atLevel n (ofLevels f compat) = f n :=
  (exists_levels f compat).choose_spec n

end Levels


section Action
variable {R : Type*} [NonAssocSemiring R] (f : ∀ n : ℕ, R →+* End (QSlot F (level ps n)))
variable (compat : ∀ n m h x, descend (Restr.level F ps h) (f m x) = f n x)
include compat

/-- Ring actions on levels give actions on towers. -/
def ofActions : R →+* TowerEnd F ps where
  toFun x := ofLevels (fun n => f n x) (fun n m h => compat n m h x)
  map_zero' := ext (by simp)
  map_one' := ext (by simp)
  map_add' _ _ := ext (by simp)
  map_mul' _ _ := ext (by simp)

@[simp] lemma atLevel_ofActions (x : R) (n : ℕ) : atLevel n (ofActions f compat x) = f n x :=
  atLevel_ofLevels _ (fun n m h => compat n m h x) n

end Action

/-- A genuine endomorphism acts on a tower. -/
def ofEnd (ps : List (Cut T)) : End F →+* TowerEnd F ps :=
  show End (QSlot F []) →+* TowerEnd F ps from {
    toFun a := mk (fun qs _ => descend (ps := []) (killed_of_subset F (List.nil_subset qs)) a)
      fun _ _ _ _ h => by rw [← res_descend, descend_descend]
    map_zero' := slot_ext (by simp)
    map_one' := slot_ext (by simp [-End.one_def])
    map_add' _ _ := slot_ext (by simp)
    map_mul' _ _ := slot_ext (by simp [-End.mul_def])
  }

lemma slot_ofEnd (a : End F) (hq : Live F ps qs) :
    slot qs hq (ofEnd ps a) = QSlot.map qs a := by
  change descend (killed_of_subset F (List.nil_subset qs)) a = _
  rw [descend_eq_iff]
  rw [← cancel_epi (π F _), π_res_assoc, π_map]
  have h := π_res F [] qs (killed_of_subset F (List.nil_subset qs))
  rw [← h]
  erw [show π F [] = (𝟙 F) from rfl, Category.id_comp, Category.id_comp]

end TowerEnd
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
