module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Temperature
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Product

/-! Playing motions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology Thin Desk Strip
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens]

/-! Simultaneous motions of axial rods seated in a file. -/

section
variable [VerticalSystem] {V : Venue}

namespace Strip
variable {C L I : Type} [Finite L]

structure ThinRod (r : Rod V C L) : Prop where
  axial : r.x = 0
  free : r.flags = []

structure Slot (q : Quiver V C L) (r : Rod V C L) : Prop extends ThinRod r where
  mem : r ∈ q

def troupe (r : I → Rod V C L) : Quiver V C L :=
  ∑ᶠ i, {r i}

structure Seats (q : Quiver V C L) (r : I → Rod V C L) : Prop where
  sub : troupe r ≤ q
  thin (i) : ThinRod (r i)

def pitch (r : Rod V C L) (x : C → ℝ) (z : ℝ) : Pad V L :=
  axis r.code (r.y x + z)

/-- A move with optional preservation of the old site. -/
def part (r : Rod V C L) (k : Bool) (x : C → ℝ) (z : ℝ) :=
  pitch r x z ⊔ if k then pitch r x 0 else ⊥

/-- One voice. -/
def solo (q : Quiver V C L) (r : Rod V C L) (k : Bool) (x : C → ℝ) (z : ℝ) :=
  (q - {r}).board x ⊔ part r k x z

/-- Many voices. -/
def play (q : Quiver V C L) (r : I → Rod V C L) (k : I → Bool) (x : C → ℝ) (z : I → ℝ) :=
  (q - troupe r).board x ⊔ ⨆ i, part (r i) (k i) x (z i)

variable {q : Quiver V C L} {v : Rod V C L} {r : I → Rod V C L}

lemma part_no (v : Rod V C L) (x z) : part v false x z = pitch v x z := by simp [part]
lemma part_yes (v : Rod V C L) (x z) :
    part v true x z = pitch v x z ⊔ pitch v x 0 := by simp [part]
lemma part_zero (v : Rod V C L) (k x) :
    part v k x 0 = pitch v x 0 := by cases k <;> simp [part]

lemma ThinRod.pitch_eq (h : ThinRod v) (x) : pitch v x 0 = v.board x := by
  simp [pitch, v.board_axis h.axial h.free]

lemma ThinRod.rest (h : ThinRod v) (k x) : part v k x 0 = v.board x :=
  (part_zero ..).trans (h.pitch_eq x)

lemma solo_no (q : Quiver V C L) (v x z) :
    solo q v false x z = q.moved v x z := by
  rw [solo, part_no]
  rfl

omit [Finite L] in
lemma Slot.sub (h : Slot q v) : ({v} : Quiver V _ _) ≤ q := by simpa using h.mem

lemma Slot.solo_zero (h : Slot q v) (k x) : solo q v k x 0 = q.board x := by
  rw [solo, h.toThinRod.rest, ← Quiver.board_singleton, ← Quiver.board_add,
    tsub_add_cancel_of_le h.sub]

lemma Slot.solo_yes (h : Slot q v) (x z) :
    solo q v true x z = q.board x ⊔ pitch v x z := by
  rw [solo, part_yes, sup_comm (pitch v x z), ← sup_assoc, h.toThinRod.pitch_eq,
    ← Quiver.board_singleton, ← Quiver.board_add, tsub_add_cancel_of_le h.sub]

def off {I : Type} : I → Bool := fun _ ↦ false

lemma play_le (q : Quiver V C L) (r : I → Rod V C L) (k x z) :
    play q r off x z ≤ play q r k x z := by
  refine sup_le_sup le_rfl (iSup_mono fun i ↦ ?_)
  rw [off, part_no]
  exact le_sup_left

lemma play_same (q : Quiver V C L) (r : I → Rod V C L) (k x z)
    (h : ∀ i, k i = true → z i = 0) :
    play q r off x z = play q r k x z := by
  unfold play
  congr 1
  apply iSup_congr
  intro i
  cases e : k i
  · rfl
  · rw [h i e, part_zero, part_zero]

omit [Finite L] in
lemma troupe_unit (r : Unit → Rod V C L) : troupe r = {r ()} := by
  simp [troupe, finsum_eq_sum_of_fintype]

lemma play_unit (q : Quiver V C L) (r : Unit → Rod V C L) (k x z) :
    play q r k x z = solo q (r ()) (k ()) x (z ()) := by
  simp [play, troupe_unit, solo]

omit [Finite L] in
lemma Slot.unit (h : Slot q v) : Seats q (fun _ : Unit ↦ v) :=
  ⟨by rw [troupe_unit]; exact h.sub, fun _ ↦ h.toThinRod⟩

section
omit [VerticalSystem]

lemma disjoint_rest {T : Type*} [DecidableEq T] {a b t : Multiset T}
    (h : a + b ≤ t) :
    t - (a + b) + b = t - a := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [add_tsub_cancel_left, add_assoc, add_tsub_cancel_left, add_comm]

lemma disjoint_sub {T : Type*} [DecidableEq T] {a b t : Multiset T}
    (h : a + b ≤ t) : b ≤ t - a := by
  rw [← disjoint_rest h]
  exact le_add_self

lemma iSup_split {A : Type*} [CompleteLattice A] (f : I → A) (i) :
    (⨆ j, f j) = (⨆ j : {j // j ≠ i}, f j) ⊔ f i := by
  refine le_antisymm (iSup_le fun j ↦ ?_)
    (sup_le (iSup_le fun _ ↦ le_iSup _ _) (le_iSup _ _))
  by_cases h : j = i
  · exact h ▸ le_sup_right
  · exact le_sup_of_le_left (le_iSup (fun j : {j // j ≠ i} ↦ f j) ⟨j, h⟩)
end

variable [Finite I]

lemma board_troupe (r : I → Rod V C L) (x) :
    (troupe r).board x = ⨆ i, (r i).board x := by
  simp only [troupe, Quiver.board_finsum, Quiver.board_singleton]

lemma Seats.zero (h : Seats q r) (k x) : play q r k x 0 = q.board x := by
  simp only [play, Pi.zero_apply, (h.thin _).rest, ← board_troupe, ← Quiver.board_add,
    tsub_add_cancel_of_le h.sub]

lemma Seats.single (h : Seats q r) (k x i z) :
    play q r k x (Pi.single i z) = solo q (r i) (k i) x z := by
  let J := {j // j ≠ i}
  let r' : J → Rod V C L := fun j ↦ r j
  have e : (⨆ j : J, part (r j) (k j) x ((Pi.single i z : I → ℝ) j)) =
      (troupe r').board x := by
    rw [board_troupe]
    exact iSup_congr fun j ↦ (by rw [Pi.single_eq_of_ne j.2]; exact (h.thin j).rest _ _)
  have bag : troupe r = {r i} + troupe r' := finsum_split _ i
  rw [play, iSup_split _ i, e, ← sup_assoc, Pi.single_eq_same, ← Quiver.board_add, bag,
    disjoint_rest (show {r i} + troupe r' ≤ q by rw [← bag]; exact h.sub)]
  rfl

end Strip
end

/-! Compile plays to a quiver on joint parameters. -/

variable [VerticalSystem] {V : Venue}

namespace Strip
variable {C L I : Type} [Finite L]

abbrev Notes (C I : Type) := (C ⊕ I) → ℝ

def pair (x : C → ℝ) (z : I → ℝ) : Notes C I := Sum.elim x z

/-- The notes space contains the original variables. -/
def silent : (C → ℝ) →ₗ[ℝ] Notes C I where
  toFun x := pair x 0
  map_add' _ _ := by funext i; cases i <;> simp [pair]
  map_smul' _ _ := by funext i; cases i <;> simp [pair]

omit [VerticalSystem] in
lemma pair_add (x y : C → ℝ) (z w : I → ℝ) :
    pair x z + pair y w = pair (x+y) (z+w) := by
  funext i; cases i <;> rfl

/-- Score for one part. -/
def voice (v : Rod V C L) (i : I) (k : Bool) : Quiver V (C ⊕ I) L :=
  let y := Dial.wire Sum.inl v.y
  {Rod.post (y + Dial.tick (.inr i)) v.code} +
    if k then {Rod.post y v.code} else 0

lemma board_voice (v : Rod V C L) (i : I) (k : Bool) (x z) :
    (voice v i k).board (pair x z) = part v k x (z i) := by
  cases k <;> simp [voice, part, pitch] <;> rfl

def score (q : Quiver V C L) (r : I → Rod V C L) (k : I → Bool) :
    Quiver V (C ⊕ I) L :=
  (q - troupe r).send Sum.inl id 0 + ∑ᶠ i, voice (r i) i (k i)

variable [Finite I] {q : Quiver V C L} {r : I → Rod V C L}

lemma board_pair (q : Quiver V C L) (r : I → Rod V C L) (k x z) :
    (score q r k).board (pair x z) = play q r k x z := by
  simp only [score, Quiver.board_add, Quiver.board_send, pad_pull_id,
    LinearMap.zero_apply, Pad.vert_zero, Quiver.board_finsum, board_voice]
  rfl

omit [Finite L] in
lemma Seats.sep (h : Seats q r) (hq : q.Separates) (k) :
    (score q r k).Separates := by
  intro a b inp
  refine hq a b (fun v mem ↦ ?_)
  rw [← tsub_add_cancel_of_le h.sub] at mem
  rcases Multiset.mem_add.mp mem with m|m
  · exact inp _ (Multiset.mem_add.mpr (.inl (Quiver.mem_send _ _ _ _ m)))
  obtain ⟨i, mi⟩ := Quiver.mem_finsum.mp m
  obtain rfl := Multiset.mem_singleton.mp mi
  exact inp _ (Multiset.mem_add.mpr (.inr (Quiver.mem_finsum.mpr
    ⟨i, Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))⟩)))

lemma sheet_pair (q : Quiver V C L) (r : I → Rod V C L) (k θ x z) :
    (score q r k).sheet θ (pair x z) = temp θ (play q r k x z) := by
  rw [Quiver.sheet, board_pair]

lemma Seats.silent_sheet (h : Seats q r) (k θ x) :
    (score q r k).sheet θ (silent x) = q.sheet θ x := by
  change (score q r k).sheet θ (pair x 0) = _
  rw [sheet_pair, h.zero]
  rfl

lemma Seats.flat {Y : Type} [AddCommGroup Y] [Module ℝ Y] {f : Y →ₗ[ℝ] (C → ℝ)}
    {m : Y →ₗ[ℝ] ℝ} {F}
    (h : Seats q r) (a : Flat (q.sheet none ∘ f) m F) (k) :
    Flat ((score q r k).sheet none ∘ silent.comp f) m F := by
  simpa [Function.comp_def, h.silent_sheet] using a

variable [Kit V] [Nonempty L]

lemma Seats.nice (h : Seats q r) (hq : q.Separates) (k x z) :
    (play q r k x z).Nice := by
  rw [← board_pair]
  exact Kit.nice (h.sep hq k) _

lemma Slot.nice {v : Rod V C L} (h : Slot q v) (hq : q.Separates) (k x z) :
    (solo q v k x z).Nice := by
  simpa [play_unit] using h.unit.nice hq (fun _ ↦ k) x (fun _ ↦ z)

lemma Seats.le (h : Seats q r) (hq : q.Separates) (k θ) :
    (score q r off).sheet θ ≤ (score q r k).sheet θ := by
  intro t
  have e : pair (t ∘ Sum.inl) (t ∘ Sum.inr) = t := by funext i; cases i <;> rfl
  rw [← e, sheet_pair, sheet_pair]
  exact temp_mono (h.nice hq ..) (h.nice hq ..) (play_le _ _ _ _ _) θ

end Strip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
