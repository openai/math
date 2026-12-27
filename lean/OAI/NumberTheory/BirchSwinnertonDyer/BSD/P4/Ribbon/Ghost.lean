module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape

/-!
# Patches

A patch leaves the widths on a specified region alone, resetting all
other leaves to critical at a specified place; hence a band at a distinct
place will be unaffected, even if we forget all the other spokes. This
is how we prove tameness of local moves with many passively observing
spokes in the background: in band coordinates these spokes are the
same as ghosts (forgotten).

For high sections we also patch a region on the way back from the
fully critical star. The store `bank` covers the fee both directions
for a patch at any of the three cheap places, and can be recovered
three times over from the difference in thresholds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped Classical

variable (r : Ribbon) (p : Place ℚ) (s t : Set ℝ) {i : ℝ}
  {d : Pole} {U : Set ℝ}

/-- Target widths of patch. -/
def patchWidth (i : ℝ) : ℝ :=
  if i ∈ s then r.width i else r.target i

/-- Reset leaves outside s. -/
@[simp] abbrev patch := r.reset p (r.patchWidth s)

/-- Throw leaves outside s into the ghost block, for a band calculation at v. -/
@[simp]
abbrev ghost (v : Place ℚ) (s : Set ℝ) := (r.patch v.spare s).keep s

lemma patchWidth_congr {s t : Set ℝ} (h : ∀ i ∈ r.leaves, i ∈ s ↔ i ∈ t) :
    r.patchWidth s = r.patchWidth t := by
  funext i
  by_cases hi : i ∈ r.leaves
  · simp [patchWidth, h i hi]
  · simp [patchWidth, r.target_off hi]

lemma patchWidth_mem (h : i ∈ s) : r.patchWidth s i = r.width i := ite_eq_left h


lemma patchWidth_off (h : i ∉ r.leaves) : r.patchWidth s i = r.width i := by
  simp [patchWidth,r.target_off h]

lemma patchWidth_outside (i : ℝ) (h : i ∉ r.star.face) : r.patchWidth s i = r.width i :=
  r.patchWidth_off s (fun hi => h (r.mem_leaves.mp hi).1)

@[simp] lemma patchWidth_root : r.patchWidth s r.star.root = r.width r.star.root :=
  r.patchWidth_off s (fun hi => (r.mem_leaves.mp hi).2 rfl)

lemma patchWidth_leaf (h : i ∈ r.leaves) (hi : i ∉ s) :
    r.patchWidth s i = (r.star.spoke i).mass :=
  (ite_eq_right hi).trans (r.target_leaf h)

@[simp] lemma patchWidth_univ : r.patchWidth Set.univ = r.width :=
  funext fun _ => ite_eq_left trivial

@[simp] lemma patchWidth_empty : r.patchWidth ∅ = r.target :=
  funext fun _ => ite_eq_right not_false

lemma target_patch : (r.patch p s).target = r.target := by
  funext i
  simp only [patch,target,star_reset,width_reset,leaves_reset]
  split <;> [rfl; exact r.patchWidth_off s ‹_›]

lemma patch_patch : (r.patch p s).patch p t = r.patch p (s ∩ t) := by
  have e : (r.patch p s).patchWidth t = r.patchWidth (s ∩ t) := by
    ext i
    rw [patchWidth, target_patch]
    by_cases hi : i ∈ t <;> simp [hi,patchWidth]
  rw [patch, e, patch, reset_reset]

lemma adjust_patch : (r.patch p s).adjust p = r.adjust p := by
  rw [adjust, target_patch, patch, reset_reset]


/-- Critical rectangle of a ghost is always identical to that of the original. -/
lemma rectangle_adjust_ghost :
    ((r.ghost p s).adjust p.spare).rectangle = (r.adjust p.spare).rectangle := by
  have e : (r.ghost p s).target = r.target := by
    ext i
    by_cases hi : i ∈ s
    · by_cases h : r.star.Leaf i <;> simp [hi,h,target,patchWidth]
    · simp [hi,target,patchWidth]
  rw [adjust,e]
  unfold ghost
  rw [← keep_reset, patch, reset_reset, rectangle, keep_keep, Set.inter_empty]

variable {r}

lemma Good.patch (g : r.Good d U) : (r.patch p s).Good d U :=
  g.reset _ _ (r.patchWidth_outside s)

lemma patch_nonneg (hi : i ∈ r.leaves) (h : i ∉ s) :
    0 ≤ (r.patch p s).width i := by
  rw [patch,width_reset,r.patchWidth_leaf s hi h]
  exact Spoke.mass_nonneg _

lemma Good.ghost (g : r.Good d U) : (r.ghost p s).Good d U :=
  (g.patch _ _).keep_of _ fun _ h => patch_nonneg _ _ h

variable (r)

lemma live_patch : (r.patch p s).live d = r.live d :=
  live_reset _ _ _ (r.patchWidth_outside s)

lemma live_ghost : (r.ghost p s).live d ⊆ r.live d :=
  (live_keep ..).trans (live_patch _ _ _).subset


lemma patch_self {s : Set ℝ}
    (h : ∀ i ∈ r.leaves, i ∉ s → r.width i = (r.star.spoke i).mass) :
    r.patch p s = r := by
  have e : r.patchWidth s = r.width := by
    ext i
    by_cases hi : i ∈ r.leaves
    · by_cases hs : i ∈ s
      · exact r.patchWidth_mem s hs
      exact (r.patchWidth_leaf s hi hs).trans (h i hi hs).symm
    · exact r.patchWidth_off s hi
  rw [patch,e,reset_width]

lemma Critical.patch {r : Ribbon} (h : r.Critical) : r.patch p s = r :=
  r.patch_self _ (fun i hi _ => h i hi)

lemma Reset.patch : Reset r (r.patch p s) p :=
  ⟨rfl, rfl, fun i hi => (r.reset_of_eq _ _ (r.patchWidth_off _ hi)).symm,
    fun i => by rw [Ribbon.patch,base_reset,width_reset]⟩

/-- Store for the patch resetting outside s. -/
def bank : ℝ :=
  ∑ i ∈ r.leaves, (r.star.spoke i).toll .three (r.width i - r.patchWidth s i)

lemma bank_nonneg : 0 ≤ r.bank s :=
  Finset.sum_nonneg fun _ _ => Spoke.toll_nonneg ..

@[simp] lemma bank_univ : r.bank Set.univ = 0 := by simp [bank]

lemma buffer_patch_add :
    (r.patch p s).buffer + 3 * r.bank s ≤ r.buffer := by
  rw [patch,buffer_reset,bank,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases h : i ∈ s
  · simp [r.patchWidth_mem s h]
  · rw [r.patchWidth_leaf s hi h]
    exact Spoke.cash_mass_add ..

lemma ceil_patch_add (C) :
    (r.patch p s).ceil C + 3 * r.bank s ≤ r.ceil C := by
  simp only [ceil, patch, star_reset, margin_reset, width_reset, patchWidth_root]
  rw [sub_add_eq_add_sub, add_assoc]
  exact sub_le_sub_right (by gcongr; exact r.buffer_patch_add ..) _

lemma floor_add_patch (C) :
    r.floor C + 3 * r.bank s ≤ (r.patch p s).floor C := by
  simp only [floor, patch, star_reset, margin_reset, width_reset, patchWidth_root]
  rw [sub_add_eq_add_sub]
  apply sub_le_sub_right
  linarith! only [r.buffer_patch_add p s]

private lemma toll (w : Spoke) (h : p.size ≤ 3) (a b : ℝ) :
    w.toll p (min (a-b) 0) ≤ w.toll .three (a-b) := by
  rcases le_total (a-b) 0 with h'|h'
  · rw [min_eq_left h']
    exact w.toll_mono h le_rfl
  simp [min_eq_right h',Spoke.toll_nonneg]


lemma resetFee_patch (h : p.size ≤ 3) :
    r.resetFee p (r.patch p s).width ≤ r.bank s := by
  rw [patch,width_reset]
  apply Finset.sum_le_sum
  exact fun i _ => (toll p _ h _ _).trans_eq (Spoke.toll_sub ..)

lemma resetFee_from_patch (h : p.size ≤ 3) :
    (r.patch p s).resetFee p r.width ≤ r.bank s := by
  rw [patch,resetFee_reset]
  exact Finset.sum_le_sum fun _ _ => toll p _ h _ _

/-- Additivity on going on to patch more. -/
lemma bank_patch :
    r.bank s + (r.patch p s).bank t = r.bank (s ∩ t) := by
  rw [bank,bank,bank]
  have e : (r.patch p s).patchWidth t = r.patchWidth (s ∩ t) := by
    simpa using congrArg width (patch_patch r p s t)
  rw [e]
  simp only [patch, leaves_reset, star_reset, width_reset, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [patchWidth,hi]

lemma bank_mono {s t : Set ℝ} (hst : s ⊆ t) : r.bank t ≤ r.bank s := by
  rw [←Set.inter_eq_self_of_subset_right hst, ←bank_patch r .two]
  exact le_add_of_nonneg_right (bank_nonneg ..)

/-- If we keep some leaves, their contribution to bank is unchanged. -/
lemma bank_keep :
    (r.keep t).bank s = r.bank (s ∪ tᶜ) := by
  unfold bank
  apply Finset.sum_subset_zero_on_sdiff (r.leaves_keep _)
  · intro i hi
    simp at hi
    simp [patchWidth,hi.2 hi.1]
  · intro i hi
    simp at hi
    simp [patchWidth,target,hi.1,hi.2]


lemma keep_patch :
    (r.keep t).patch p s = (r.patch p (s ∪ tᶜ)).keep t := by
  have e : (r.keep t).patchWidth s = r.patchWidth (s ∪ tᶜ) := by
    ext i
    by_cases hi : i ∈ t <;> simp [patchWidth,target,hi]
  rw [patch,e,patch,keep_reset]

/-- Removing already-critical leaves doesn't change canonical rectangle. -/
lemma ghost_empty_keep
    (h : ∀ i ∈ r.leaves, i ∉ s → r.width i = (r.star.spoke i).mass) :
    (r.keep s).ghost p ∅ = r.ghost p ∅ := by
  have z : r.ghost p s = r.keep s := by rw [ghost,r.patch_self _ h]
  rw [← z]
  simpa using r.rectangle_adjust_ghost p s

section
variable {I : Type} {u : I → ℝ} {C : Context} {x : I → Ribbon}

lemma Geo.patchWidth (h : Geo u x) (S : I → Set ℝ) :
    ExpLin (fun i : I × ℝ => u i.1) (fun i => (x i.1).patchWidth (S i.1) i.2) :=
  h.widths.ite _ h.targets

lemma Geo.patch (h : Geo u x) {v : I → Place ℚ}
    (hv : ExpLin u (fun i => (v i).size)) (S : I → Set ℝ) :
    Geo u (fun i => (x i).patch (v i) (S i)) :=
  h.reset hv (h.patchWidth S)

lemma Geo.ghost (h : Geo u x) (v : I → Place ℚ) (S : I → Set ℝ) :
    Geo u (fun i => (x i).ghost (v i) (S i)) := by
  exact (h.patch ((ExpLin.const _ 3).of_le' fun i => by
    simpa using (Nat.cast_le (α := ℝ)).mpr (Place.size_spare (v i))) S).keep S


lemma Ctrl.patch (h : Ctrl C u x) {v : I → Place ℚ}
    (hv : ExpLin u (fun i => (v i).size)) (S : I → Set ℝ) :
    Ctrl C u (fun i => (x i).patch (v i) (S i)) :=
  h.reset_of hv (h.toGeo.patchWidth S) fun i => (x i).patchWidth_outside _

lemma Ctrl.ghost (h : Ctrl C u x) (v : I → Place ℚ) (S : I → Set ℝ) :
    Ctrl C u (fun i => (x i).ghost (v i) (S i)) :=
  h.of_axes (h.toGeo.ghost v S)
    (fun i => (h.valid i).ghost _ _) (fun _ => live_ghost ..)

lemma Ctrl.bank (h : Ctrl C u x) (S : I → Set ℝ) :
    ExpLin u (fun i => (x i).bank (S i)) :=
  fringe_sum h.leaves_card.expLin <| h.toGeo.fringe.toll (.const ..)
    ((h.toGeo.widths.sub (h.toGeo.patchWidth S)).comp Subtype.val)
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
