module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Strip.Play

/-! Motion prices by squeezing. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology Thin Desk Strip
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens]

/-! Cost of arbitrary plays with spectators, from solo responses. -/

section
variable [VerticalSystem] {V : Venue}

namespace Strip
variable {C L I : Type} [Finite L]

def rise (q : Quiver V C L) (v : Rod V C L) (k : Bool) (z : ℝ) (x : C → ℝ) :=
  (solo q v k x z).rate - (q.board x).rate

/-- Matching cold costs: move or copy forth, move back. -/
structure Note (q : Quiver V C L) (F : Filter (C → ℝ)) (v : Rod V C L)
    (k : Bool) (z p : ℝ) : Prop where
  go : Tendsto (rise q v k z) F (𝓝 p)
  undo : Tendsto (rise q v false (-z)) F (𝓝 (-p))

lemma note_zero {q : Quiver V C L} {v : Rod V C L} (h : Slot q v) (F k) :
    Note q F v k 0 0 := by
  constructor <;> unfold rise <;> simp [ h.solo_zero, tendsto_const_nhds]

omit [VerticalSystem] in
lemma silent_add_pair (x y : C → ℝ) (z : I → ℝ) :
    silent x + pair y z = pair (x+y) z := by
  rw [show silent x = pair x (0 : I → ℝ) by rfl, pair_add, zero_add]

/-- Step in one note. -/
def impulse (i : I) (z : ℝ) : Notes C I := pair 0 (Pi.single i z)

omit [VerticalSystem] in
lemma neg_impulse (i : I) (z : ℝ) : -impulse i z = impulse (C := C) i (-z) := by
  funext t; cases t <;> simp [impulse, pair, Pi.single_apply]
  split <;> simp

omit [VerticalSystem] in
lemma sum_impulse [Fintype I] (z : I → ℝ) :
    ∑ i, impulse i (z i) = pair (0 : C → ℝ) z := by
  funext t; cases t <;> simp [Finset.sum_apply, impulse, pair, Pi.single_apply]

variable [Finite I] {q : Quiver V C L} {r : I → Rod V C L}

lemma Seats.rise_impulse (h : Seats q r) (k : I → Bool) (i z x) :
    (score q r k).sheet none (silent x + impulse i z) -
      (score q r k).sheet none (silent x) = rise q (r i) (k i) z x := by
  rw [impulse, silent_add_pair, sheet_pair, h.single, h.silent_sheet, add_zero]
  rfl

variable [Kit V] [Nonempty L] {Y : Type} [AddCommGroup Y] [Module ℝ Y]
  {F : Filter Y} [F.NeBot] {f : Y →ₗ[ℝ] (C → ℝ)} {m : Y →ₗ[ℝ] ℝ}

/-- Prior motions w are allowed on noncopying voices. In particular we
can have spectators with their own uncontrolled prior moves: use zero
Note on them. This asymmetry (no control required for spectator
responses) lets one test for new responses discovered only after
shaving all scales. -/
lemma Seats.concert (h : Seats q r) (hq : q.Separates)
    (a : Flat (q.sheet none ∘ f) m F)
    {k : I → Bool} {z p : I → ℝ}
    (note : ∀ i, Note q (F.map f) (r i) (k i) (z i) (p i))
    (θ : Temp) (x : C → ℝ) {w : I → ℝ} (hw : ∀ i, k i = true → w i = 0) :
    Tendsto (fun y ↦
      temp θ (play q r k (f y + x) (w + z)) -
      temp θ (play q r off (f y + x) w)) F (𝓝 (∑ᶠ i, p i)) := by
  cases nonempty_fintype I
  have d := ((h.sep hq k).duo θ).squeeze (h.flat a k)
    ((h.sep hq off).duo θ) (h.flat a off) (h.le hq k θ)
    (pair x w) ?_ (fun i ↦ impulse i (z i)) p ?_ ?_
  · simpa only [LinearMap.comp_apply, sum_impulse, pair_add, add_zero, silent_add_pair,
      sheet_pair, finsum_eq_sum_of_fintype] using d

  · intro y
    rw [LinearMap.comp_apply, silent_add_pair, sheet_pair, sheet_pair, play_same _ _ k _ _ hw]
  · intro i
    simp only [LinearMap.comp_apply, h.rise_impulse]
    exact tendsto_map'_iff.mp (note i).go
  · intro i
    simp only [LinearMap.comp_apply, neg_impulse, h.rise_impulse]
    exact tendsto_map'_iff.mp (note i).undo

lemma Slot.concert {v} (h : Slot q v) (hq : q.Separates)
    (a : Flat (q.sheet none ∘ f) m F)
    {k z p} (note : Note q (F.map f) v k z p) (x) :
    Tendsto (fun y ↦ rise q v k z (f y + x)) F (𝓝 p) := by
  have t := h.unit.concert hq a (k := fun _ ↦ k) (z := fun _ ↦ z) (p := fun _ ↦ p)
    (fun _ ↦ note) none x (w := 0) (fun _ _ ↦ rfl)
  simp only [play_unit, zero_add, Pi.zero_apply, h.solo_zero, finsum_eq_sum_of_fintype,
    Fintype.sum_unique] at t
  exact t

/-- Independence of solo response at two filters inducing the same
supporting plane. -/
lemma Slot.transfer {v} (h : Slot q v) (hq : q.Separates)
    (a : Flat (q.sheet none ∘ f) m F)
    {F'} (b : Flat (q.sheet none ∘ f) m F')
    {k z p} (t : Tendsto (rise q v k z) (F.map f) (𝓝 p)) :
    Tendsto (rise q v k z) (F'.map f) (𝓝 p) := by
  let K := fun _ : Unit ↦ k
  have cold := (h.unit.sep hq K).cold
  have x := (h.unit.flat a K).increment cold (impulse () z)
  have y := (h.unit.flat b K).increment cold (impulse () z)
  simp only [LinearMap.comp_apply, h.unit.rise_impulse] at x y
  rw [← tendsto_nhds_unique x (tendsto_map'_iff.mp t)]
  exact tendsto_map'_iff.mpr y

end Strip
end

/-! Prior motions (spectators) during a play of copies. -/

variable [VerticalSystem] {V : Venue}

namespace Strip
variable {C L I : Type} [Finite L]

/-- A background board, allowing fixed motions of spectator rods. -/
inductive Audience (q : Quiver V C L) (r : I → Rod V C L) : ((C → ℝ) → Pad V L) → Prop where
  | at_play {J : Type} [Finite J] (s : J → Rod V C L) (w : J → ℝ)
      (h : Seats q (Sum.elim r s)) : Audience q r (fun x ↦ play q s off x w)

variable {J : Type} [Finite I] [Finite J]
  {q : Quiver V C L} {r : I → Rod V C L} {s : J → Rod V C L}
  {B : (C → ℝ) → Pad V L}

omit [Finite L] in
lemma troupe_sum (r : I → Rod V C L) (s : J → Rod V C L) :
    troupe (Sum.elim r s) = troupe r + troupe s := by
  cases nonempty_fintype I
  cases nonempty_fintype J
  simp [troupe, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]

omit [Finite L] in
lemma Seats.slot (h : Seats q r) (i) : Slot q (r i) :=
  ⟨h.thin i, Multiset.mem_of_le h.sub
    (Quiver.mem_finsum.mpr ⟨i, Multiset.mem_singleton_self _⟩)⟩

lemma Seats.audience (h : Seats q r) : Audience q r q.board := by
  let s : Empty → Rod V C L := Empty.elim
  have e : troupe s = 0 := by simp [troupe, finsum_eq_sum_of_fintype]
  have k : Seats q (Sum.elim r s) := by
    refine ⟨by rw [troupe_sum, e, add_zero]; exact h.sub, ?_⟩
    rintro (i|_)
    · exact h.thin i
    · contradiction
  simpa [play, e] using Audience.at_play s 0 k

lemma Seats.audience_move (h : Seats q r) {v} (g : Slot q v)
    (sub : troupe r + {v} ≤ q) (z) :
    Audience q r (fun x ↦ q.moved v x z) := by
  let s := fun _ : Unit ↦ v
  have k : Seats q (Sum.elim r s) := by
    refine ⟨by rw [troupe_sum, troupe_unit]; exact sub, ?_⟩
    rintro (i|_)
    · exact h.thin i
    · exact g.toThinRod
  simpa [play_unit, s, off, solo_no] using Audience.at_play s (fun _ ↦ z) k

lemma Audience.home (h : Audience q r B) (x i) : pitch (r i) x 0 ≤ B x := by
  cases h with
  | at_play s w a =>
    have sub := a.sub
    rw [troupe_sum, add_comm] at sub
    have thin : ThinRod (r i) := a.thin (.inl i)
    rw [thin.pitch_eq]
    exact le_sup_of_le_left (Quiver.le_board _
      (Multiset.mem_of_le (disjoint_sub sub)
        (Quiver.mem_finsum.mpr ⟨i, Multiset.mem_singleton_self _⟩)) _)

def choir (r : I → Rod V C L) (x : C → ℝ) (z : I → ℝ) :=
  ⨆ i, pitch (r i) x (z i)

lemma Audience.zero (h : Audience q r B) (x) :
    B x ⊔ choir r x 0 = B x :=
  sup_eq_left.mpr (iSup_le (h.home x))

private def marks : I ⊕ J → Bool := Sum.elim (fun _ ↦ true) off

private lemma play_choir (h : Seats q (Sum.elim r s)) (x z w) :
    play q (Sum.elim r s) marks x (Sum.elim z w) =
      play q s off x w ⊔ choir r x z := by
  have rows :
      (⨆ i, part (r i) true x (z i)) = choir r x z ⊔ (troupe r).board x := by
    simp only [part_yes, iSup_sup_eq, choir, board_troupe]
    congr 1
    exact iSup_congr fun i ↦ (h.thin (.inl i)).pitch_eq x
  have sub := h.sub
  rw [troupe_sum, add_comm] at sub
  rw [play, troupe_sum, add_comm (troupe r), iSup_sum]
  simp only [marks, Sum.elim_inl, Sum.elim_inr, rows]
  rw [play, ← disjoint_rest sub, Quiver.board_add]
  ac_rfl

private lemma play_quiet (h : Seats q (Sum.elim r s)) (x w) :
    play q (Sum.elim r s) off x (Sum.elim 0 w) = play q s off x w := by
  rw [play_same _ _ marks, play_choir h]
  · exact (Audience.at_play s w h).zero x
  · rintro (_|_) <;> simp [marks, off]

variable [Kit V] [Nonempty L] {Y : Type} [AddCommGroup Y] [Module ℝ Y]
  {F : Filter Y} [F.NeBot] {f : Y →ₗ[ℝ] (C → ℝ)} {m : Y →ₗ[ℝ] ℝ}

lemma Audience.copies (h : Audience q r B) (hq : q.Separates)
    (a : Flat (q.sheet none ∘ f) m F)
    {z p : I → ℝ} (note : ∀ i, Note q (F.map f) (r i) true (z i) (p i))
    (θ : Temp) (x : C → ℝ) :
    Tendsto (fun y ↦
      temp θ (B (f y + x) ⊔ choir r (f y + x) z) - temp θ (B (f y + x)))
      F (𝓝 (∑ᶠ i, p i)) := by
  cases h with
  | @at_play J _ s w g =>
    cases nonempty_fintype I
    cases nonempty_fintype J
    have t := g.concert hq a (k := marks) (z := Sum.elim z 0)
      (p := Sum.elim p 0) ?_ θ x (w := Sum.elim 0 w) ?_
    · have e : Sum.elim (0 : I → ℝ) w + Sum.elim z (0 : J → ℝ) = Sum.elim z w := by
        funext j; cases j <;> simp
      simpa [e, play_choir g, play_quiet g, finsum_eq_sum_of_fintype, Fintype.sum_sum_type] using t
    · rintro (i|j)
      · exact note i
      · exact note_zero (g.slot (.inr j)) _ _
    · rintro (_|_) <;> simp [marks, off]

end Strip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
