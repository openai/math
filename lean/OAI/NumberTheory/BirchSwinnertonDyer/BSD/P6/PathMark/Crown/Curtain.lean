module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Slots

/-!
# Tensoring on a free graded basis

A `Curtain` describes a rank-graded DG left module free on "slots" *as a graded module*;
`pitch` specifies the differential on each of them. More precisely we first introduce the
data and then impose grading and square-zero conditions `Sound`. We develop explicitly the
operation of tensoring a right module with it:

* On underlying graded vector spaces one just takes a slot-indexed sum of copies of the right
  module shifted by the slots' bidegrees (`Grade.pair`). `Action.ink` models tensoring elements,
  `Action.effect` models the operation of a slot matrix (for even-degree matrices).
* `δ_slot`: differential formula with sign. `δ_ink`: it satisfies Leibniz by construction,
  even before imposing `Sound`. In particular tensoring with the regular right module gives
  the differential on the left module itself (action by ink, satisfying DG Leibniz).
* `tensor`: under `Sound`, gives a chain complex in each rank. It's enough to require
  `Sound` on slots — in particular, that pitch is closed, checked in just the left module.
* `δ_effect`: if a slot matrix commutes with the differential on free generators,
  it does on every such tensor product.

`Full` requires also that the differential is triangular (strictly dropping slot rank,
a nonnegative filtration); thus the left module is semi-free. `Full.tensor_qi`: then this
tensor product preserves quasi-isomorphisms, even with a rank bound. Explicit cone filling by
induction on slot rank.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Paint

variable {α β γ ι : Type}

/-- Data for a DG left module with graded basis `ι` (slots).
Differential conditions in `Curtain.Sound`. -/
structure Curtain (P : Alg β) (ι : Type) extends Grade ι where
  pitch : ι → Free (β × ι)

namespace Curtain

variable {P : Alg β} (C : Curtain P ι) {S : D α} (A : Action S P)

/-- Differential on the tensor product with `S`. -/
def δ : Free (α × ι) →ₗ[ℚ] Free (α × ι) :=
  slotsLift fun i => (slot i).comp S.δ + (A.ink.flip (C.pitch i)).comp S.sign

theorem δ_slot (i) (x) :
    C.δ A (slot i x) = slot i (S.δ x) + A.ink (S.sign x) (C.pitch i) :=
  slotsLift_slot ..

/-- Leibniz. Does not require `Sound`, so can be used to prove it. -/
theorem δ_ink (x z) :
    C.δ A (A.ink x z) =
      A.ink (S.δ x) z + A.ink (S.sign x) (C.δ P.reg z) := by
  induction z using slotsInd with
  | single i y =>
    rw [A.ink_slot, δ_slot, δ_slot, A.δ_act, map_add, A.sign_act, A.ink_act]
    rw [map_add, A.ink_slot, A.ink_slot, add_assoc]
  | zero => simp
  | add _ _ hv hw =>
    simp only [map_add, hv, hw]
    exact add_add_add_comm ..

theorem δ_slot_one (i) : C.δ P.reg (slot i (P.u 0)) = C.pitch i := by
  simp [δ_slot]

/-- Conditions on the differential. -/
structure Sound : Prop where
  pitch_pure (i) :
    (P.pair C.toGrade).Pure (C.pitch i) (C.rk i) (C.deg i - 1)
  δ_pitch (i) : C.δ P.reg (C.pitch i) = 0

structure Full : Prop extends C.Sound where
  rk_nonneg (i) : 0 ≤ C.rk i
  drop (i) : Along (fun j => C.rk j < C.rk i) (C.pitch i)

theorem δ_effect_of (v : ι → Free (β × ι)) {x}
    (hx : Along (fun i => C.δ P.reg (v i) = P.reg.effect v (C.pitch i)) x) :
    C.δ A (A.effect v x) = A.effect v (C.δ A x) := by
  induction hx using Over.ind with
  | atom t ht =>
    rcases t with ⟨a, i⟩
    change C.δ P.reg (v i) = P.reg.effect v (C.pitch i) at ht
    rw [← slot_dot, A.effect_slot, δ_ink, ht, δ_slot, map_add, A.effect_slot, A.effect_ink]
  | zero => simp
  | add _ _ _ _ h k => simp [h, k]
  | smul _ _ _ h => simp [h]

/-- A matrix on slots commutes with the differential on the tensor product
if this holds already on free generators in the DG left module. -/
theorem δ_effect (v : ι → Free (β × ι))
    (hv : ∀ i, C.δ P.reg (v i) = P.reg.effect v (C.pitch i)) (x) :
    C.δ A (A.effect v x) = A.effect v (C.δ A x) :=
  C.δ_effect_of A v fun _ _ => hv _

theorem δ_pure_of
    (hp : ∀ i, (P.pair C.toGrade).Pure (C.pitch i) (C.rk i) (C.deg i - 1))
    {x r d} (hx : (S.pair C.toGrade).Pure x r d) :
    (S.pair C.toGrade).Pure (C.δ A x) r (d - 1) := by
  apply hx.map
  rintro ⟨a, i⟩ ⟨rfl, rfl⟩
  rw [← slot_dot, δ_slot, Grade.pair_rk, Grade.pair_deg]
  dsimp only
  have ha := S.pure_dot a
  exact Over.add (((S.δ_pure ha).slot C.toGrade i).change rfl (by omega))
    ((A.ink_pure ha.sign (hp i)).change rfl (by omega))

theorem δ_along {L : ι → Prop} (hp : ∀ i, L i → Along L (C.pitch i))
    {x} (hx : Along L x) : Along L (C.δ A x) := by
  apply hx.map
  rintro ⟨a, i⟩ hi
  rw [← slot_dot, δ_slot]
  exact Along.add (.slot hi) (A.ink_along _ (hp i hi))

theorem δδ_slot (i) (x) :
    C.δ A (C.δ A (slot i x)) = A.ink x (C.δ P.reg (C.pitch i)) := by
  rw [δ_slot, map_add, δ_slot, δ_ink, S.δ_sign]
  simp

variable {A}

/-- Naturality, again independent of `Sound`. -/
theorem slotsMap_δ {T : D γ} {B : Action T P} {f s} (hf : A.Maps B f s) (x) :
    slotsMap f (C.δ A x) = C.δ B (slotsMap f x) := by
  induction x using slotsInd with
  | single =>
    rw [δ_slot, map_add, slotsMap_slot, hf.slotsMap_ink, slotsMap_slot, δ_slot]
    rw [hf.map_δ, hf.map_sign]
  | zero => simp
  | add _ _ h k => simp [h, k]

variable (A)

/-- Tensor `S` with `C`. -/
def tensor (h : C.Sound) : D (α × ι) where
  toGrade := S.pair C.toGrade
  δ := C.δ A
  δ_pure := C.δ_pure_of A h.pitch_pure
  δδ x := by
    induction x using slotsInd with
    | single => rw [δδ_slot, h.δ_pitch, map_zero]
    | zero => simp
    | add _ _ h k => simp [h, k]

@[simp] theorem tensor_grade (h : C.Sound) :
    (C.tensor A h).toGrade = S.pair C.toGrade := rfl

@[simp] theorem tensor_δ (h : C.Sound) :
    (C.tensor A h).δ = C.δ A := rfl

theorem δ_pure (h : C.Sound)
    {x r d} (hx : (S.pair C.toGrade).Pure x r d) :
    (S.pair C.toGrade).Pure (C.δ A x) r (d - 1) :=
  (C.tensor A h).δ_pure hx

theorem δδ (h : C.Sound) (x) : C.δ A (C.δ A x) = 0 :=
  (C.tensor A h).δδ x

variable {A}

theorem tensor_map (h : C.Sound)
    {T : D γ} {B : Action T P} {f s} (hf : A.Maps B f s) :
    (C.tensor A h).Maps (C.tensor B h) (slotsMap f) s where
  map_pure hx := hf.slotsMap_pure hx
  map_δ := C.slotsMap_δ hf

/-! ## Slot-rank filtration -/

namespace Full

variable {C} (h : C.Full) (A)

include h

/-- Correction term to the tensor differential strictly lowers slot rank. -/
theorem lower {n} {x} (hx : Along (fun i => C.rk i ≤ n) x) :
    Along (fun i => C.rk i < n) (C.δ A x - slotsMap S.δ x) := by
  change Along _ ((C.δ A - slotsMap (ι := ι) S.δ) x)
  apply hx.map
  rintro ⟨a, i⟩ hi
  rw [LinearMap.sub_apply, ← slot_dot, δ_slot, slotsMap_slot, add_sub_cancel_left]
  exact A.ink_along _ ((h.drop i).weaken fun _ hj => hj.trans_le hi)

/-- At the top rank only the untwisted differential contributes. -/
theorem coord_δ {n} {x} (hx : Along (fun i => C.rk i ≤ n) x)
    {i} (hi : n ≤ C.rk i) :
    coord i (C.δ A x) = S.δ (coord i x) := by
  have e := (h.lower A hx).coord_zero (i := i) hi.not_gt
  rwa [map_sub, sub_eq_zero, coord_slotsMap] at e

theorem δ_le {n} {x} (hx : Along (fun i => C.rk i ≤ n) x) :
    Along (fun i => C.rk i ≤ n) (C.δ A x) :=
  C.δ_along A (fun i hi => (h.drop i).weaken fun _ hj => hj.le.trans hi) hx

end Full
end Curtain

/-! ## Preservation of quasi-isomorphisms -/

namespace Curtain.Full

/-- Finite support when choosing corrections slotwise. -/
private theorem choose_slots {y : Free (α × ι)} {x : Free (γ × ι)} {L}
    (hy : Along L y) (hx : Along L x) (p : ι → Free α → Free γ → Prop)
    (hex : ∀ i, ∃ w z, p i w z)
    (hzero : ∀ i, coord i y = 0 → coord i x = 0 → p i 0 0) :
    ∃ w z, Along L w ∧ Along L z ∧ ∀ i, p i (coord i w) (coord i z) := by
  classical
  choose w z hp using hex
  let t := y.support.image Prod.snd ∪ x.support.image Prod.snd
  have ht : ∀ i ∈ t, L i := by
    intro i hi
    simp only [t, Finset.mem_union, Finset.mem_image, Finsupp.mem_support_iff] at hi
    rcases hi with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact hy a ha
    · exact hx a ha
  refine ⟨∑ i ∈ t, slot i (w i), ∑ i ∈ t, slot i (z i),
    Over.sum (fun i hi => Along.slot (ht i hi)),
    Over.sum (fun i hi => Along.slot (ht i hi)), fun i => ?_⟩
  simp only [map_sum, coord_slot, Finset.sum_ite_eq]
  split
  · exact hp i
  · rename_i hi
    have ys : Along (· ∈ t) y :=
      fun a ha => Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr ha))
    have xs : Along (· ∈ t) x :=
      fun a ha => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr ha))
    exact hzero i (ys.coord_zero hi) (xs.coord_zero hi)

variable {P : Alg β} {C : Curtain P ι} {S : D α} {T : D γ}
variable {A : Action S P} {B : Action T P} {f : Free α →ₗ[ℚ] Free γ}
variable {s r d : ℤ}

/-- Correct a cone cycle so the remainder has smaller slot rank. -/
private theorem correct (h : C.Full) (q : ∀ r' ≤ r, S.QI T f s r')
    {y x} (hy : (S.pair C.toGrade).Pure y r (d - 1))
    (hx : (T.pair C.toGrade).Pure x (r + s) d)
    (hx' : C.δ B x = slotsMap f y) (hy' : C.δ A y = 0)
    {n : ℤ} (ys : Along (fun i => C.rk i ≤ n) y) (xs : Along (fun i => C.rk i ≤ n) x) :
    ∃ w z, (S.pair C.toGrade).Pure w r d ∧
      (T.pair C.toGrade).Pure z (r + s) (d + 1) ∧
      Along (fun i => C.rk i < n) (y - C.δ A w) ∧
      Along (fun i => C.rk i < n) (x - (slotsMap f w + C.δ B z)) := by
  let p i w z := S.Pure w (r - C.rk i) (d - C.deg i) ∧
    T.Pure z (r + s - C.rk i) (d + 1 - C.deg i) ∧
    (n ≤ C.rk i → S.δ w = coord i y ∧ f w + T.δ z = coord i x)
  have hp (i) : ∃ w z, p i w z := by
    by_cases hi : n ≤ C.rk i
    · -- At top rank, the slot coefficients are a cycle in the original cone.
      have e : T.δ (coord i x) = f (coord i y) := by
        rw [← h.coord_δ B xs hi, hx', coord_slotsMap]
      have e' : S.δ (coord i y) = 0 := by rw [← h.coord_δ A ys hi, hy', map_zero]
      obtain ⟨w, z, hw, hz, he⟩ := q (r - C.rk i) (sub_le_self _ (h.rk_nonneg i))
        ((hy.coord i).change rfl (by omega)) ((hx.coord i).change (by omega) rfl) e e'
      exact ⟨w, z, hw, hz.change (by omega) (by omega), fun _ => he⟩
    · exact ⟨0, 0, .zero, .zero, fun hit => (hi hit).elim⟩
  obtain ⟨w, z, hw, hz, hslot⟩ := choose_slots ys xs p hp
    (fun i ey ex => ⟨.zero, .zero, fun _ => by simp [ey, ex]⟩)
  refine ⟨w, z, Grade.pure_coord.mpr (fun i => (hslot i).1),
    Grade.pure_coord.mpr (fun i => (hslot i).2.1), ?_, ?_⟩
  · apply Along.of_coord
    intro i hi
    have hi' : n ≤ C.rk i := not_lt.mp hi
    rw [map_sub, h.coord_δ A hw hi', ((hslot i).2.2 hi').1, sub_self]
  · apply Along.of_coord
    intro i hi
    have hi' : n ≤ C.rk i := not_lt.mp hi
    rw [map_sub, map_add, coord_slotsMap, h.coord_δ B hz hi', ((hslot i).2.2 hi').2, sub_self]

private theorem fill (h : C.Full) (hf : A.Maps B f s) (q : ∀ r' ≤ r, S.QI T f s r')
    (n : ℕ) {y x} (hy : (S.pair C.toGrade).Pure y r (d - 1))
    (hx : (T.pair C.toGrade).Pure x (r + s) d)
    (hx' : C.δ B x = slotsMap f y) (hy' : C.δ A y = 0)
    (ys : Along (fun i => C.rk i < n) y) (xs : Along (fun i => C.rk i < n) x) :
    ∃ w z, (S.pair C.toGrade).Pure w r d ∧
      (T.pair C.toGrade).Pure z (r + s) (d + 1) ∧
      C.δ A w = y ∧ slotsMap f w + C.δ B z = x := by
  induction n generalizing y x with
  | zero =>
    have ey : y = 0 := ys.eq_zero fun a ha => (h.rk_nonneg a.2).not_gt ha
    have ex : x = 0 := xs.eq_zero fun a ha => (h.rk_nonneg a.2).not_gt ha
    exact ⟨0, 0, .zero, .zero, by simp [ey, ex]⟩
  | succ n ih =>
    simp only [Nat.cast_succ, Int.lt_add_one_iff] at ys xs
    obtain ⟨w, z, hw, hz, ys', xs'⟩ := h.correct q hy hx hx' hy' ys xs
    -- The remainder is still a cone cycle.
    have e : C.δ B (x - (slotsMap f w + C.δ B z)) = slotsMap f (y - C.δ A w) := by
      rw [map_sub, hx', map_add, C.δδ B h.toSound, add_zero, map_sub, C.slotsMap_δ hf]
    have e' : C.δ A (y - C.δ A w) = 0 := by rw [map_sub, hy', C.δδ A h.toSound, sub_self]
    obtain ⟨w', z', hw', hz', ew', ez'⟩ := ih
      (hy.sub (C.δ_pure A h.toSound hw))
      (hx.sub ((hf.slotsMap_pure hw).add ((C.δ_pure B h.toSound hz).change rfl (by omega))))
      e e' ys' xs'
    refine ⟨w + w', z + z', hw.add hw', hz.add hz', ?_, ?_⟩
    · rw [map_add, ew', add_sub_cancel]
    · rw [map_add, map_add, add_add_add_comm, ez', add_sub_cancel]

/-- Tensoring with a full curtain preserves quasi-isomorphisms, even with a rank bound:
to get the claim from rank `r` to rank `r+s`, it suffices to know that the original map
is a quasi-isomorphism up to (source) rank `r`. -/
theorem tensor_qi (h : C.Full) (hf : A.Maps B f s) (q : ∀ r' ≤ r, S.QI T f s r') :
    (C.tensor A h.toSound).QI (C.tensor B h.toSound) (slotsMap f) s r := by
  intro y x d hy hx hx' hy'
  obtain ⟨n, hn⟩ := (y.support.image (fun a => C.rk a.2) ∪
    x.support.image (fun a => C.rk a.2)).exists_le
  have hn' : n < ((n.toNat + 1 : ℕ) : ℤ) := by omega
  exact h.fill hf q (n.toNat + 1) hy hx hx' hy'
    (fun _ ha => (hn _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr ha)))).trans_lt hn')
    (fun _ ha => (hn _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr ha)))).trans_lt hn')

end Curtain.Full
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
