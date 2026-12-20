module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Initial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

def short : ℕˢ := Current.base^3
def rounds : ℕˢ := Current.base^50

@[trop_trigger hnatCast] theorem short_cast : (short:ℝˢ) = (base:ℝˢ)^3 := by
  unfold short; rw [hnatCast_pow]
@[trop_trigger hnatCast] theorem rounds_cast : (rounds:ℝˢ) = (base:ℝˢ)^50 := by
  unfold rounds; rw [hnatCast_pow]

abbrev Size := HFin (short+1)
abbrev Time := HFin rounds
abbrev Pair := Size ×ᵢ Size
/-- At each round, two lengths to turn into left and right retirement blocks. -/
abbrev Stream := Draw rounds Pair

instance : root.Small Size := Scale.small_hFin (by xrtrop +cash)
instance : root.Small Time := Scale.small_hFin (by trop)
instance : Nonempty Size := by unfold Size; standardize; exact ⟨⟨0,by simp⟩⟩
instance : Nonempty Time := by
  have l : 0 < rounds := by xrtrop +cash
  unfold Time; standardize with l; exact ⟨⟨0,l⟩⟩

@[trop_trigger hnatCast] theorem time_card : (hcard Time:ℝˢ) = rounds := by
  unfold Time; rw [hcard_hFin]
@[trop_trigger hnatCast] theorem pair_card : (hcard Pair:ℝˢ) = ((short:ℝˢ)+1)^2 := by
  unfold Pair Size; standardize; simp [sq]

@[internal] def span (a b : ℕˢ) : Mask :=
  ★(Finset.univ.filter fun i => a ≤ i.val ∧ i.val < b)

@[simp] theorem mem_span {a b} {i} : i ∈ span a b ↔ a ≤ hval i ∧ hval i < b := by
  standardize; simp

theorem span_card {a b} (m : b ≤ cols) :
    HFinset.card (span a b) = b - a := by
  standardize with m
  rw [← Nat.card_Ico]
  exact Finset.card_bij (fun i _ => i.val) (by simp) (fun _ _ _ _ => Fin.ext)
    (fun i h => ⟨⟨i,(Finset.mem_Ico.mp h).2.trans_le m⟩, by simpa using h,rfl⟩)

/-- Short display. -/
def deck := span 0 short
theorem deck_card : HFinset.card deck = short := by
  unfold deck; rw [span_card (by xrtrop +cash)]; standardize; simp

@[internal] def off (t : ℕˢ) : ℕˢ :=
  short + 2 * short * t

@[trop_trigger hnatCast] theorem off_cast (t) :
    (off t:ℝˢ) = (short:ℝˢ) + 2 * short * t := by unfold off; push_cast; rfl

theorem off_short (t) : short ≤ off t := by unfold off; standardize; simp
theorem off_room : off rounds ≤ cols := by xrtrop +cash

theorem off_mono {t u} (l : t ≤ u) : off t ≤ off u := by
  unfold off; standardize with l; gcongr

def past (t) := span short (off t)

theorem past_mono {t u} (l : t ≤ u) : past t ⊆ past u :=
  fun _ m => mem_span.mpr ⟨(mem_span.mp m).1,(mem_span.mp m).2.trans_le (off_mono l)⟩

theorem deck_clear {i} (m : i ∈ deck) (t) : i ∉ past t :=
  fun e => (mem_span.mp m).2.not_ge (mem_span.mp e).1

/-- Permanent bulk. -/
def bulk := oppSet (span 0 (off rounds))

theorem bulk_clear {i} (m : i ∈ bulk) : i ∉ past rounds := by
  rw [bulk,mem_oppSet, mem_span] at m
  exact fun e => m ⟨by standardize; simp,(mem_span.mp e).2⟩

theorem bulk_out : HFinset.card (oppSet bulk) = off rounds := by
  rw [bulk,oppSet_oppSet,span_card off_room]; standardize; simp

theorem not_bulk {i} (m : i ∈ deck) : i ∉ bulk :=
  fun h => mem_oppSet.mp h (mem_span.mpr
    ⟨(mem_span.mp m).1,(mem_span.mp m).2.trans_le (off_short rounds)⟩)

def left (t) (p : Pair) := span (off t) (off t + hval (ifst p))
def rhs (t) (p : Pair) := span (off t + short) (off t + short + hval (isnd p))

@[legal] theorem legal_left : Legal left := by unfold left off; legal
@[legal] theorem legal_rhs : Legal rhs := by unfold rhs off; legal

theorem blocks (t) (p) :
    left t p ⊆ (past (t+1) \ past t) ∧
    rhs t p ⊆ (past (t+1) \ past t) ∧
    (∀ i, i ∈ left t p → i ∉ rhs t p) := by
  unfold past left rhs off
  standardize; simp [mul_add]; refine ⟨?_, ?_, ?_⟩ <;> intro <;> omega

theorem blocks_card {t} (l : t < rounds) (p) :
    HFinset.card (left t p) = hval (ifst p) ∧ HFinset.card (rhs t p) = hval (isnd p) := by
  have a : off t + hval (ifst p) ≤ off (t+1) ∧
      off t + short + hval (isnd p) ≤ off (t+1) := by
    unfold off; standardize; simp [mul_add]; omega
  have b : off (t+1) ≤ cols := (off_mono (by standardize with l; omega)).trans off_room
  rw [left,rhs,span_card (a.1.trans b),span_card (a.2.trans b)]
  standardize; omega
