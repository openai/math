module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof.Fork
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubical rank data

Age is a distinguished coordinate, with complemented prefix cuts.
On every other coordinate there are two opposing orientations.
Opposite pieces on one coordinate that divide it at a point are
required to give disjoint lattice elements.

We derive joint splitting by all such divisions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof

open SharedCat

open Function
open scoped Classical

abbrev J := unitInterval

abbrev forward {D : Type} : D → Bool := fun _ => false
abbrev backward {D : Type} : D → Bool := fun _ => true
abbrev rev := unitInterval.symm
abbrev strip {D : Type} (i : D) (t : J) : D → J := update 1 i t

structure Mosaic (D : Type) [Fintype D] (X : Type*) [CompleteLattice X]
    [MetricSpace X] [LengthLattice X] where
  root : X
  block : J → (D → J) → (D → Bool) → X
  mono : ∀ {a b y z d e}, a ≤ b → y ≤ z → (∀ i, z i ≠ 1 → d i = e i) →
    block a y d ≤ block b z e
  full : block 1 1 forward = root
  rank : ∀ a y d, size (block a y d) = size root * a.val * ∏ i, (y i).val
  comp : ∀ a, IsComplemented (block a 1 forward)
  dis : ∀ i t, Disjoint (block 1 (strip i t) forward)
    (block 1 (strip i (rev t)) backward)

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {D : Type} [Fintype D]

namespace Mosaic

variable (M : Mosaic D X) {a : J} {y : D → J} {i : D}

omit [Fintype D] in
lemma vec_le (y : D → J) : y ≤ 1 := fun i => (y i).property.2

lemma block_root (a y d) : M.block a y d ≤ M.root := by
  rw [← M.full]
  exact M.mono a.property.2 (vec_le y) (by simp)

lemma block_full (a d) : M.block a 1 d = M.block a 1 forward :=
  le_antisymm (M.mono le_rfl le_rfl (by simp)) (M.mono le_rfl le_rfl (by simp))

def age (a) := M.block a 1 forward

lemma age_mono : Monotone M.age := fun _ _ h => M.mono h le_rfl (fun _ _ => rfl)

lemma age_top : M.age 1 = M.root := M.full

lemma age_bot : M.age 0 = ⊥ :=
  size_eq_zero.mp (by rw [age, M.rank]; simp)

lemma root_comp : IsComplemented M.root := M.full ▸ M.comp 1

def fork (i : D) (t : J) : Fork X := ⟨_, _, M.dis i t⟩

lemma l_mono (i : D) : Monotone fun t => (M.fork i t).l := by
  intro a b h
  apply M.mono le_rfl _ (fun _ _ => rfl)
  intro j
  by_cases hj : j = i
  · simpa [hj,strip]
  · simp [strip,hj]

lemma r_anti (i : D) : Antitone fun t => (M.fork i t).r := by
  intro a b h
  apply M.mono le_rfl _ (fun _ _ => rfl)
  intro j
  by_cases hj : j = i
  · simp only [strip,hj,update_self]
    exact sub_le_sub_left (show a.val ≤ b.val from h) 1
  · simp [strip,hj]


lemma rank_fill (a) (hy : y i = 1) (t) (d e) :
    size (M.block a (update y i t) d) = size (M.block a y e) * t.val := by
  have h (v : D → J) : (∏ j, (v j).val) =
      (v i).val * ∏ j ∈ Finset.univ.erase i, (v j).val :=
    (Finset.mul_prod_erase _ (fun j => (v j).val) (Finset.mem_univ i)).symm
  rw [M.rank,M.rank,h,h y,update_self,hy]
  have e : (∏ j ∈ Finset.univ.erase i, (update y i t j).val) =
      ∏ j ∈ Finset.univ.erase i, (y j).val :=
    Finset.prod_congr rfl fun _ hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [e,show (1 : J).val = 1 from rfl]
  ring

lemma fill_le (a) (hy : y i = 1) (t : J) (d c) :
    M.block a (update y i t) (update d i c) ≤ M.block a y d := by
  apply M.mono le_rfl
  · intro j
    by_cases hj : j = i
    · rw [hj,update_self,hy]; exact t.property.2
    · rw [update_of_ne hj]
  · intro j h
    exact update_of_ne (by rintro rfl; exact h hy) _ _

lemma fill_le_strip (a y i t d e) :
    M.block a (update y i t) (update d i (e i)) ≤ M.block 1 (strip i t) e := by
  apply M.mono a.property.2
  · intro j
    by_cases hj : j = i
    · simp [hj,strip]
    · simp only [strip,update_of_ne hj]
      exact (y j).property.2
  · intro j
    by_cases hj : j = i <;> simp [hj,strip]


lemma divided (a) (hy : y i = 1) (t d) :
    (M.fork i t).Splits (M.block a y d) ∧
    M.block a y d ⊓ (M.fork i t).l = M.block a (update y i t) (update d i false) ∧
    M.block a y d ⊓ (M.fork i t).r = M.block a (update y i (rev t)) (update d i true) := by
  let s := M.fork i t
  let x := M.block a (update y i t) (update d i false)
  let z := M.block a (update y i (rev t)) (update d i true)
  have hx : x ≤ s.l := M.fill_le_strip _ _ _ _ _ forward
  have hz : z ≤ s.r := M.fill_le_strip _ _ _ _ _ backward
  have e : x ⊔ z = M.block a y d := by
    apply eq_of_le_of_size_eq (sup_le (M.fill_le _ hy _ _ _) (M.fill_le _ hy _ _ _))
    rw [s.plus_size hx hz]
    unfold x z
    rw [M.rank_fill _ hy _ _ d,M.rank_fill _ hy _ _ d]
    change _ + _ * (1 - t.val) = _
    ring
  rw [← e]
  exact ⟨s.splits_pair hx hz,s.proj_left hx hz,s.proj_right hx hz⟩

lemma age_split (i t a) : (M.fork i t).Splits (M.age a) :=
  (M.divided a (y := 1) rfl t forward).1

lemma span (i t) : (M.fork i t).span = M.root := by
  apply le_antisymm (sup_le (M.block_root ..) (M.block_root ..))
  rw [← M.age_top, ← M.age_split i t 1]
  exact sup_le_sup inf_le_right inf_le_right


lemma l_split (i t j u) : (M.fork i t).Splits (M.fork j u).l := by
  by_cases hij : i = j
  · subst j
    rcases le_total t u with h|h
    · exact (M.fork i t).splits_le_l (M.l_mono i h) (by rw [M.span]; exact M.block_root ..)
    · exact (M.fork i t).splits_left (M.l_mono i h)
  exact (M.divided 1 (y := strip j u) (by simp [strip,hij]) t forward).1

lemma r_split (i t j u) : (M.fork i t).Splits (M.fork j u).r := by
  by_cases hij : i = j
  · subst j
    rcases le_total u t with h|h
    · exact (M.fork i t).splits_le_r (M.r_anti i h) (by rw [M.span]; exact M.block_root ..)
    · exact (M.fork i t).splits_right (M.r_anti i h)
  exact (M.divided 1 (y := strip j (rev u)) (by simp [strip,hij]) t backward).1

lemma mask_inf_full (a) (hy : y i = 1) (t) :
    M.block a y forward ⊓ (M.fork i t).l = M.block a (update y i t) forward := by
  rw [(M.divided a hy t forward).2.1, show false = forward i from rfl, update_eq_self]

lemma mask_inf (a y i t) :
    M.block a y forward ⊓ (M.fork i t).l = M.block a (update y i (min (y i) t)) forward := by
  have h (u) : M.block a (update y i 1) forward ⊓ (M.fork i u).l =
      M.block a (update y i u) forward := by rw [M.mask_inf_full a (update_self ..),update_idem]

  have e := h (y i)
  rw [update_eq_self] at e
  rw [← e, ← h (min (y i) t), inf_assoc]
  rcases le_total (y i) t with h|h
  · rw [inf_eq_left.mpr (M.l_mono i h),min_eq_left h]
  · rw [inf_eq_right.mpr (M.l_mono i h),min_eq_right h]

end Mosaic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof
