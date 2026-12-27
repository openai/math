module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Bill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.LowRank

/-!
# Scalar actions

`Send X f Y` means carry via the scalar matrix f on tapes alone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2
variable {e : Env} {A P Q R : Slot}

/-- Tape mixer extended to cells. -/
def air (f : Op Q P) : Op (Q*A) (P*A) := f ⍟ 1


@[simp] theorem air_zero : air (A:=A) (0 : Op Q P) = 0 := zero_kron _
@[simp] theorem air_one : air (A:=A) (1 : Op P P) = 1 := by simp [air]

theorem air_mm (g : Op R Q) (f : Op Q P) :
    air (A:=A) (g ◆ f) = air g ◆ air f := by
  simp [air,kron_mm]

theorem air_add (f g : Op Q P) :
    air (A:=A) (f + g) = air f + air g := add_kron ..

theorem air_neg (f : Op Q P) :
    air (A:=A) (-f) = -air f := by
  rw [eq_neg_iff_add_eq_zero, ← air_add]; simp

theorem air_sub (f g : Op Q P) :
    air (A:=A) (f - g) = air f - air g := by
  simp [sub_eq_add_neg,air_add,air_neg]

theorem air_smul (r : ℕ → ℂ) (f : Op Q P) :
    air (A:=A) (r • f) = r • air f := smul_kron ..

variable [Live A] [Live P] [Live Q] [Live R]
variable {X X' : Cell e A P} {Y Y' : Cell e A Q} {Z : Cell e A R}
  {f : Op Q P}

theorem admits [Span e P] [Span e Q] (h : e.Tame f) : e.Admits (air (A:=A) f) :=
  (Env.admits peers h).kron .one

/-- A cell sends to another via a scalar mixer. -/
def Send (X : Cell e A P) (f : Op Q P) (Y : Cell e A Q) : Prop :=
  X.Carry (air f) Y

@[simp] theorem send_one : Send X 1 X' ↔ X ≤ X' := by simp [Send,carry_one]


namespace Send

theorem carry (h : Send X f Y) : X.Carry (air f) Y := h
theorem ok (h : Send X f Y) : e.Admits (air (A:=A) f) := h.carry.admits

theorem one : Send X 1 X := send_one.mpr le_rfl
theorem of_le (h : X ≤ X') : Send X 1 X' := send_one.mpr h

theorem mono (h : Send X f Y) (hx : X' ≤ X) (hy : Y ≤ Y') :
    Send X' f Y' := h.carry.mono hx hy

theorem weaken (h : Send X f Y) (hy : Y ≤ Y') : Send X f Y' := h.mono le_rfl hy
theorem narrow (h : Send X f Y) (hx : X' ≤ X) : Send X' f Y := h.mono hx le_rfl

theorem add (h : Send X f Y) {g} (h' : Send X g Y) : Send X (f+g) Y := by
  rw [Send,air_add]
  exact h.carry.add h'

theorem neg (h : Send X f Y) : Send X (-f) Y := by
  rw [Send,air_neg]
  exact h.carry.neg

theorem sub (h : Send X f Y) {g} (h' : Send X g Y) : Send X (f-g) Y := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mm (h : Send X f Y) {g} (h' : Send Y g Z) : Send X (g ◆ f) Z := by
  rw [Send,air_mm]
  exact h.carry.mm h'

theorem shifted (h : Send X f Y) (s) : Send (shift s X) f (shift s Y) :=
  h.carry.shift s


theorem congr (h : Send X f Y) {g : Op Q P} (he : ∀ᶠ n in e.u, f n = g n) :
    Send X g Y := by
  refine (carry_eventuallyEq h.ok.peers ?_).mp h.carry
  filter_upwards [he] with n hn
  unfold air
  ext a b : 2
  simp only [kron_apply, hn]

variable [Span e P] [Span e Q]

theorem zero : Send X 0 Y := by
  rw [Send,air_zero]
  exact .zero cell_peers

theorem sum {ι : Type*} {g : ι → Op Q P} (h : ∀ i, Send X (g i) Y)
    (s : Finset ι) : Send X (∑ i ∈ s, g i) Y :=
  Finset.sum_induction _ (fun f => Send X f Y) (fun _ _ a b => Send.add a b) zero (fun i _ => h i)

theorem cut (h : e.Tame f) (X : Cell e A P) (Y : Cell e A Q) :
    Send (X.cut (air f) Y) f Y := Carry.cut (admits h) ..

theorem extend (h : e.Tame f) (X : Cell e A P) (Y : Cell e A Q) :
    Send X f (X.extend (air f) Y) := Carry.extend (admits h) ..

end Send

@[simp] theorem send_sup : Send (X ⊔ X') f Y ↔ Send X f Y ∧ Send X' f Y := carry_sup
@[simp] theorem send_inf : Send X f (Y ⊓ Y') ↔ Send X f Y ∧ Send X f Y' := carry_inf

@[simp] theorem send_shift (s) :
    Send (shift s X) f (shift s Y) ↔ Send X f Y := carry_shift_shift s


theorem send_coin (s) :
    Send X (e.coin s • f) Y ↔ Send (shift s X) f Y := by
  simp [Send,air_smul,carry_coin]

section
variable [Span e P] [Span e Q]

theorem send_cut (h : e.Tame f) {g} :
    Send Z g (X.cut (air f) Y) ↔ Send Z g X ∧ Send Z (f ◆ g) Y := by
  simp only [Send,carry_cut (admits h),air_mm]

theorem send_extend (h : e.Tame f) {g} :
    Send (X.extend (air f) Y) g Z ↔ Send X (g ◆ f) Z ∧ Send Y g Z := by
  simp only [Send,carry_extend (admits h),air_mm]

theorem shrink_send {ι : Type*} [Fintype ι] (X : Cell e A P)
    {B : ι → Slot} [∀ i, Live (B i)] [∀ i, Span e (B i)]
    {g : (i : ι) → Op (B i) P} (hg : ∀ i, e.Tame (g i))
    (Y : (i : ι) → Cell e A (B i)) :
    ∃ X' ≤ X, (∀ i, Send X' (g i) (Y i)) ∧
      cash X - cash X' ≤ ∑ i, bill X (air (g i)) (Y i) :=
  shrink_many X (fun i => admits (hg i)) Y

end


/-- Batch of copies. -/
def batch (P : Slot) [Live P] (x : Cloud e A) : Cell e A P :=
  ten 0 x

variable {x y : Cloud e A}

@[simp] theorem batch_zero : batch P (0 : Cloud e A) = 0 := by simp [batch]

theorem batch_mono (h : x ≤ y) : batch P x ≤ batch P y :=
  ten_mono le_rfl h

theorem batch_shift (s) :
    batch P (shift s x) = shift s (batch P x) := ten_shift _

theorem batch_sup : batch P (x ⊔ y) = batch P x ⊔ batch P y := ten_sup ..
theorem batch_inf : batch P (x ⊓ y) = batch P x ⊓ batch P y := ten_inf ..

@[simp] theorem vol_batch : vol (batch P x) = vol x := by simp [batch]

@[simp] theorem cash_batch [Span e P] : cash (batch P x) = width e P * vol x := by simp [cash]

@[simp] theorem dist_batch : dist (batch P x) (batch P y) = dist x y := dist_ten_left ..

@[simp] theorem gap_batch : gap (batch P x) (batch P y) = gap x y := gap_ten_left ..

theorem isometry_batch : Isometry (batch P : Cloud e A → _) :=
  Isometry.of_dist_eq fun _ _ => dist_batch

@[simp] theorem batch_le : batch P x ≤ batch P y ↔ x ≤ y := by
  rw [← inf_eq_left, ← batch_inf, isometry_batch.injective.eq_iff, inf_eq_left]


variable [Span e P] [Span e Q] [Span e R]

theorem Send.batchCost {s} (hf : e.Cost f s) (x : Cloud e A) :
    Send (batch P x) f (batch Q (shift s x)) := by
  rw [batch_shift, batch, batch, ← shift_ten]
  exact (Carry.cost peers hf).kron .one

theorem Send.batchFree (hf : e.Cost f 0) (x : Cloud e A) :
    Send (batch P x) f (batch Q x) := by simpa using Send.batchCost hf x

omit [Span e P] in
theorem Send.mix (h : Send X f (batch Q x))
    {g : Op R Q} {s} (hg : e.Cost g s) :
    Send X (g ◆ f) (batch R (shift s x)) :=
  h.mm (.batchCost hg x)

omit [Span e P] in
theorem Send.mixFree (h : Send X f (batch Q x))
    {g : Op R Q} (hg : e.Cost g 0) :
    Send X (g ◆ f) (batch R x) :=
  h.mm (.batchFree hg x)

omit [Span e P] in
theorem Send.mixShift {r} (h : Send X f (batch Q (shift r x)))
    {g : Op R Q} {s t} (hg : e.Cost g s) (hle : s+r ≤ t) :
    Send X (g ◆ f) (batch R (shift t x)) :=
  (h.mix hg).weaken (batch_mono (by rw [shift_shift]; exact shift_mono hle le_rfl))

theorem Send.tiny {r s t} (hf : e.Cost f s) (hle : s+r ≤ t)
    (hx : X ≤ shift r 0) (hy : shift t 0 ≤ Y) :
    Send X f Y := by
  have h := Send.batchCost hf (shift r (0 : Cloud e A))
  rw [shift_shift, batch_shift, batch_shift, batch_zero,batch_zero] at h
  exact h.mono hx ((shift_mono hle le_rfl).trans hy)


theorem bill_after (hf : e.Tame f) {g} (h : Send Y g Z) :
    bill X (air (g ◆ f)) Z ≤ bill X (air f) Y := by
  rw [air_mm]
  exact bill_mm_right (admits hf) h

theorem bill_before (hf : e.Tame f) {g} (h : Send Z g X) :
    bill Z (air (f ◆ g)) Y ≤ bill X (air f) Y := by
  rw [air_mm]
  exact bill_mm_left (admits hf) h

theorem bill_same (hf : e.Tame f) {g} (h : Send X (g-f) Y) :
    bill X (air g) Y = bill X (air f) Y := by
  apply bill_congr (admits hf)
  rw [← air_sub]; exact h

theorem bill_alike (hf : e.Tame f) {g : Op Q P} (h : ∀ᶠ n in e.u, g n = f n) :
    bill X (air g) Y = bill X (air f) Y := by
  refine bill_same hf (Send.zero.congr ?_)
  filter_upwards [h] with n hn
  simp [hn]


theorem bill_unit :
    bill (batch P x) (air 1) (batch P y) = width e P * gap x y := by
  rw [air_one,bill,leak_one,gap_batch]

/-- Upper meter by cost of mixer. -/
theorem bill_batch_upper {s} (hf : e.Cost f (-s)) :
    bill (batch P x) (air f) (batch Q y) ≤ width e P * gap x (shift s y) := by
  rw [← bill_unit]
  simpa using bill_after (X:=batch P x) .one (Send.batchCost hf (shift s y))

/-- Lower meter by cost of left inverse. -/
theorem bill_batch_lower (hf : e.Tame f) {g : Op P Q} {t} (hg : e.Cost g t)
    (h : ∀ᶠ n in e.u, (g ◆ f) n = (1 : Op P P) n) :
    width e P * gap x (shift t y) ≤ bill (batch P x) (air f) (batch Q y) := by
  rw [← bill_unit, ← bill_alike .one h]
  exact bill_after hf (Send.batchCost hg _)

theorem bill_and {g} (hf : e.Tame f) (hg : e.Tame g) :
    bill X (air (f+g)) Y ≤ bill X (air f) Y + bill X (air g) Y := by
  rw [air_add]; exact bill_add (admits hf) (admits hg)

theorem bill_by {g} (hf : e.Tame f) (hg : e.Tame g) (Y : Cell e A Q) :
    bill X (air (g ◆ f)) Z ≤ bill X (air f) Y + bill Y (air g) Z := by
  rw [air_mm]; exact bill_mm (admits hf) (admits hg) ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
