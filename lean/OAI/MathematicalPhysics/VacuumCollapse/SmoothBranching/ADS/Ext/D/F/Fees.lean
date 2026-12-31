module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.SolveFees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Era
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Emission control: budget and corner selection

Cf. ADS `demit`, “The controls and their costs” and “The real return
equations and the weighted screen inverse”.

The `Calendar` stipulates that the studio operates at the market of the
**next** year. At this market, `bill` is a valid budget. We will be able to
use such a budget because we charge the studio a marked-up price while
retaining room to pay for polynomial mixing, solving and transport.

The budget:
* is additive,
* is compatible with the reality symmetry,
* always pays enough by the number of occurrences (warmth, hence eventual
  depth cutoff),
* pays enough for transaction stamps (local persistence),
* pays increased sums for most tokens (allowing, e.g., the expenditures for
  harmonic progression).

As a result we can have a long truncation and many harmonic rows,
solving each row with all studio debts still in place. We can single
out the leading terms by budget and occupancy. We call this *corner
selection*. Only clean (no stamp) events will require carefully
distinguishing the bills at the very edge.

* `Calendar.det_corner` for a primary glider return signal (including
  linear response about the detuning background).
* `Calendar.em_corner` for harmonic return signals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fees

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped XPay
open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

structure Calendar (c : Chance) (z : Year) : Prop where
  next : c.m.Next z.menu
  x : z.x = c.f

variable {c : Chance} {z : Year} {σ : Type}

theorem clean_zero : Clean (0 : Index c σ) := fun _ => rfl

theorem uses_zero {p} : Uses p (0 : Index c σ) :=
  ⟨clean_zero, fun _ h => (h rfl).elim⟩

theorem token_le {t : Token c} {d : Index c σ} : token t ≤ d ↔ 0 < d (.inl t) :=
  MI.basis_le_iff

theorem uses_token {p : Token c → Prop} {t} (h : p t) :
    Uses p (σ := σ) (token t) := by
  refine ⟨clean_token _, fun u hu => ?_⟩
  by_cases e : u = t
  · exact e ▸ h
  exact (hu (MI.basis_ne (by simpa using e))).elim

variable [Finite σ] {txn : Set σ} {s : Studio}

/-- Separate induction cases for tokens and stamps. -/
@[elab_as_elim]
theorem induction {P : Index c σ → Prop}
    (zero : P 0)
    (token : ∀ d t, P d → P (d + token t))
    (stamp : ∀ d i, P d → P (d + MI.basis (.inr i)))
    (d : Index c σ) : P d := by
  induction d using MI.induction with
  | zero => exact zero
  | step d j ih =>
    cases j with
    | inl t => exact token d t ih
    | inr i => exact stamp d i ih

theorem bill_stamp (i : σ) :
    bill z txn (c := c) (MI.basis (.inr i)) = stampFee z txn i := by
  rw [bill, MI.weight_basis]
  rfl

theorem letters_stamp (i : σ) : letters (c := c) (MI.basis (.inr i)) = 0 := by
  rw [letters, MI.weight_basis]
  rfl

theorem load_stamp (i : σ) : load (c := c) (MI.basis (.inr i)) = 0 := by
  rw [load, MI.weight_basis]
  rfl

/-! ## Clean degrees -/

omit [Finite σ] in
theorem not_clean_stamp (d : Index c σ) (i : σ) :
    ¬ Clean (d + MI.basis (.inr i)) := fun hd =>
  Nat.succ_ne_zero _ (by simpa only [Pi.add_apply, MI.basis_self] using hd i)

theorem Clean.bill_eq {d : Index c σ} (h : Clean d) :
    bill z txn d = gross d - d.size * c.tokenTax := by
  induction d using induction with
  | zero => rw [bill_zero, gross_zero, MI.size_zero, Nat.cast_zero, zero_mul, sub_zero]
  | stamp d i _ => exact (not_clean_stamp d i h).elim
  | token d t ih =>
    rw [bill_add, ih (h.mono le_self_add), bill_token, gross_add, gross_token, MI.size_add]
    rw [token, MI.size_basis, Nat.cast_add, Nat.cast_one]
    ring

theorem Clean.sharp_eq {d : Index c σ} (h : Clean d) :
    sharp d = gross d - (d.size - (pins d : ℝ)) * c.tokenTax := by
  induction d using induction with
  | zero =>
    simp only [sharp_zero, gross_zero, MI.size_zero, pins, Pi.zero_apply, Nat.cast_zero, sub_zero,
      zero_mul]
  | stamp d i _ => exact (not_clean_stamp d i h).elim
  | token d t ih =>
    rw [sharp_add, ih (h.mono le_self_add), sharp_token, gross_add, gross_token, MI.size_add]
    unfold pins
    rw [Pi.add_apply, token, MI.size_basis]
    by_cases e : t = .pin
    · rw [ite_eq_left e, e, MI.basis_self, Nat.cast_add, Nat.cast_add]
      ring
    · rw [ite_eq_right e, MI.basis_ne (by simpa using Ne.symm e), add_zero, Nat.cast_add, Nat.cast_one]
      ring

theorem Clean.count_zero {d : Index c s.Stamp} (h : Clean d) (A : Set s.Stamp) :
    s.count A d = 0 := by
  induction d using induction with
  | zero => exact s.count_zero A
  | stamp _ _ _ => exact (not_clean_stamp _ _ h).elim
  | token d t ih => rw [Studio.count_add, ih (h.mono le_self_add), zero_add,
      token, Studio.count_basis_inl]

/-! ## Studio flip -/

section Flip

theorem Clean.flip_eq {d : Index c s.Stamp} (h : Clean d) :
    s.flip d = d := by
  funext i
  cases i with
  | inl _ => rfl
  | inr i => exact (h (s.flipStamp i)).trans (h i).symm

theorem traces_flip (d : Index c s.Stamp) : traces (s.flip d) = traces d := rfl

variable (ws : s.Specs)
include ws

theorem payload_flip (d : Index c s.Stamp) : payload (s.flip d) = payload d := by
  rw [payload, ws.size_flip]
  rfl

private theorem weight_flip {A : Type} [AddCommMonoid A]
    (w : s.Tag (Token c) → A) (hw : ∀ i, w (s.flipTag i) = w i)
    (d : Index c s.Stamp) : MI.weight w (s.flip d) = MI.weight w d := by
  induction d using MI.induction with
  | zero => rfl
  | step d i ih =>
    rw [Studio.flip_add, ws.flip_basis, MI.weight_add, MI.weight_add,
      MI.weight_basis, MI.weight_basis, ih, hw]

theorem letters_flip (d : Index c s.Stamp) : letters (s.flip d) = letters d :=
  weight_flip ws _ (by rintro (_|_) <;> rfl) _

theorem load_flip (d : Index c s.Stamp) : load (s.flip d) = load d :=
  weight_flip ws _ (by rintro (_|_) <;> rfl) _

theorem bill_flip (z) (d : Index c s.Stamp) : bill z s.txn (s.flip d) = bill z s.txn d := by
  apply weight_flip ws
  rintro (t | i)
  · rfl
  · change stampFee _ _ (s.flipStamp i) = stampFee _ _ i
    rw [stampFee, stampFee]
    classical
    exact if_congr (ws.flip_txn i) rfl rfl

end Flip

/-! ## Budget -/

omit [Zoom] in
theorem p_zero (z : Year) : z.p 0 = z.f * z.menu.v 234.5 := by
  rw [Year.p, show (0 : Year.Rank).val = 0 by rfl, pow_zero, mul_one]

theorem budget {drive} (m : s.Mint z 0 drive) :
    s.Budget (bill z s.txn (c := c)) where
  add _ _ _ := (bill_add ..).le
  wave {i} hi := by
    rw [bill_stamp, stampFee, m.fee]
    split
    next ht =>
      refine le_trans ?_ (m.txn_cost ht)
      rw [p_zero]
      xpay z.pos []
    next ht =>
      refine le_trans ?_ (m.solo_cost ⟨hi, ht⟩)
      rw [Year.cheap, p_zero]
      xpay z.pos []

def low : Token c → Prop
  | .pin | .stat | .dt _ => True
  | _ => False

theorem token_high {t : Token c} (ht : ¬ low t) :
    9 * c.p0 ≤ t.gross - c.tokenTax := by
  cases t with
  | dart n =>
    rw [Token.gross, le_sub_iff_add_le]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ?_)) <;>
      xpay c.y.pos []
  | income n =>
    rw [Token.gross, le_sub_iff_add_le]
    refine le_trans ?_ (le_mul_of_one_le_left (by xpay c.y.pos []) (Nat.one_le_cast.mpr (Nat.succ_pos _)))
    xpay c.y.pos []
  | idle | trace => rw [Token.gross]; xpay c.y.pos []
  | _ => exact (ht trivial).elim

theorem token_up {t : Token c} (ht : t ≠ .stat) :
    c.f * c.m.v 232.09 ≤ t.gross - c.tokenTax := by
  cases t with
  | stat => contradiction
  | dt j => rw [Token.gross]; split <;> xpay c.y.pos []
  | pin => rw [Token.gross]; xpay c.y.pos []
  | _ => exact le_trans (by xpay c.y.pos []) (token_high (fun h => h))

theorem token_min (t : Token c) :
    c.f * c.m.v 223.9 ≤ t.gross - c.tokenTax := by
  by_cases ht : t = .stat
  · rw [ht, Token.gross]; xpay c.y.pos []
  · exact le_trans (by xpay c.y.pos []) (token_up ht)

namespace Calendar
variable (cal : Calendar c z)
include cal

theorem payload_wall {d : Index c σ} (hd : d.size ≤ z.depth) :
    2 * payload d ≤ c.wall := by
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (c.m.v 241.35) hd)).trans ?_
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  xpay [cal.next]

omit [Finite σ] in
theorem stamp_up (txn : Set σ) (i : σ) :
    c.f * c.m.v 239 ≤ stampFee z txn i := by
  rw [stampFee, Year.cheap, p_zero]
  split <;> xpay c.y.pos [cal.next, cal.x]

theorem bill_size (txn : Set σ) (d : Index c σ) :
    c.f * c.m.v 223.9 * d.size ≤ bill z txn d := by
  induction d using induction with
  | zero => rw [MI.size_zero, Nat.cast_zero, mul_zero, bill_zero]
  | token d t ih =>
    rw [bill_add, bill_token, token, MI.size_add, MI.size_basis, Nat.cast_add,
      Nat.cast_one, mul_add, mul_one]
    exact add_le_add ih (token_min t)
  | stamp d i ih =>
    rw [bill_add, bill_stamp, MI.size_add, MI.size_basis, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one]
    exact add_le_add ih (le_trans (by xpay c.y.pos []) (cal.stamp_up txn i))

variable (txn)

theorem bill_cool (d : Index c σ) : Studio.cool z * d.size ≤ bill z txn d :=
  le_trans (mul_le_mul_of_nonneg_right
    (by xpay c.y.pos [cal.next, cal.x]) (Nat.cast_nonneg _)) (cal.bill_size txn d)

theorem bill_nonneg (d : Index c σ) : 0 ≤ bill z txn d :=
  le_trans (mul_nonneg (by xpay c.y.pos []) (Nat.cast_nonneg _)) (cal.bill_size txn d)

theorem bill_min {d : Index c σ} (hd : d ≠ 0) : c.f * c.m.v 223.9 ≤ bill z txn d :=
  le_trans (le_mul_of_one_le_right (by xpay c.y.pos []) (Nat.one_le_cast.mpr (MI.size_pos.mpr hd)))
    (cal.bill_size txn d)

theorem bill_mono : Monotone (bill z txn (c := c)) := by
  intro d e h
  rw [← tsub_add_cancel_of_le h, bill_add]
  exact le_add_of_nonneg_left (cal.bill_nonneg ..)

theorem bill_uses {p} {d : Index c σ} (hd : ¬ Uses p d)
    {r} (hr : r ≤ c.f * c.m.v 239) (hp : ∀ t, ¬ p t → r ≤ t.gross - c.tokenTax) :
    r ≤ bill z txn d := by
  by_cases hc : Clean d
  · have : ∃ t, 0 < d (.inl t) ∧ ¬ p t := by
      by_contra! bad
      exact hd ⟨hc, fun _ ht => bad _ (Nat.pos_of_ne_zero ht)⟩
    obtain ⟨t, ht, ne⟩ := this
    refine le_trans ?_ (cal.bill_mono txn (token_le.mpr ht))
    rw [bill_token]; exact hp _ ne
  · obtain ⟨i, hi⟩ := not_forall.mp hc
    refine le_trans ?_ (cal.bill_mono txn (MI.basis_le_iff.mpr (Nat.pos_of_ne_zero hi)))
    rw [bill_stamp]; exact le_trans hr (cal.stamp_up txn i)

theorem bill_up {d : Index c σ} (hd : ¬ Uses (· = .stat) d) :
    c.f * c.m.v 232.09 ≤ bill z txn d := by
  exact cal.bill_uses txn hd (by xpay c.y.pos []) (fun _ => token_up)

variable {txn}

/-- Used when a local argument (such as a persistence check) has a
transaction stamp count restriction. -/
theorem bill_txn (d : Index c s.Stamp) :
    s.count s.txn d * (0.993 * z.p 0) ≤ bill z s.txn d := by
  induction d using MI.induction with
  | zero => rw [Studio.count_zero, Nat.cast_zero, zero_mul, bill_zero]
  | step d i ih =>
    rw [Studio.count_add, Nat.cast_add, add_mul, bill_add]
    refine add_le_add ih ?_
    cases i with
    | inl t =>
      rw [Studio.count_basis_inl, Nat.cast_zero, zero_mul]
      exact cal.bill_nonneg ..
    | inr i =>
      rw [Studio.count_basis_inr]
      split
      next hi => rw [Nat.cast_one, one_mul, bill_stamp, stampFee, ite_eq_left hi]
      next =>
        rw [Nat.cast_zero, zero_mul]
        exact cal.bill_nonneg ..

end Calendar

/-! ## First- and second-order events at primary price

In this range there are no emitters at all; only stationary,
detuning and primary waves. Thus only the presence of primaries
allows any nontrivial half-belt load. A piece with nonzero load
(i.e., `load d ≠ 0`) is billed well beyond primary price unless
it is a single primary purpose.
-/

abbrev Cheap : Index c σ → Prop := Uses low

omit [Finite σ] in
theorem Det.cheap {d : Index c σ} (h : Det d) : Cheap d := by
  refine ⟨h.1, fun t ht => ?_⟩
  have := h.2 t ht
  cases t <;> trivial

variable {p : Token c → Prop}

/-- Peel only permitted tokens. -/
@[elab_as_elim]
theorem uses_induction {P : Index c σ → Prop}
    (zero : P 0)
    (step : ∀ d t, Uses p d → p t → P d → P (d + token t))
    (d : Index c σ) (h : Uses p d) : P d := by
  induction d using induction with
  | zero => exact zero
  | stamp _ _ _ => exact (not_clean_stamp _ _ h.1).elim
  | token d t ih =>
    have ht := h.mono le_self_add
    exact step d t ht (h.2 _ (token_le.mp le_add_self).ne') (ih ht)

variable {d : Index c σ}

/-- No expensively billed token. -/
def plain : Token c → Prop
  | .dart _ | .income _ | .trace => False
  | _ => True

abbrev Plain : Index c σ → Prop := Uses plain

theorem Plain.letters (h : Plain d) : letters d = 0 := by
  refine uses_induction letters_zero ?_ d h
  intro d t _ ht ih
  rw [letters_add, letters_token, ih, zero_add]
  cases t <;> first | rfl | contradiction

theorem Plain.load (h : Plain d) : load d = pins d := by
  refine uses_induction load_zero ?_ d h
  intro d t _ ht ih
  rw [load_add, load_token, ih]
  congr 1
  change t.load = MI.basis (Sum.inl (β := σ) t) (.inl .pin)
  cases t
  case pin => rw [MI.basis_self]; rfl
  all_goals first | contradiction | exact (MI.basis_ne (by simp)).symm

omit [Finite σ] in
theorem Cheap.plain (h : Cheap d) : Plain d := by
  refine ⟨h.1, fun t ht => ?_⟩
  have := h.2 t ht
  cases t <;> trivial

theorem Cheap.letters (h : Cheap d) : letters d = 0 := h.plain.letters

theorem Cheap.load (h : Cheap d) : load d = pins d := h.plain.load

omit [Finite σ] in
theorem Cheap.traces (h : Cheap d) : traces d = 0 :=
  not_ne_iff.mp (h.2 .trace)

namespace Calendar
variable (cal : Calendar c z)
include cal

theorem cheap (h : bill z txn d < 9 * c.p0) : Cheap d :=
  by_contra fun bad =>
    h.not_ge (cal.bill_uses txn bad (by xpay c.y.pos []) (fun _ => token_high))

variable (txn)

theorem bill_strict {e : Index c σ} (he : e < d) :
    bill z txn e + c.f * c.m.v 223.9 ≤ bill z txn d := by
  let k := d - e
  have eqn : k + e = d := tsub_add_cancel_of_le he.le
  have nz : k ≠ 0 := fun h => he.ne (by rwa [h, zero_add] at eqn)
  rw [← eqn, bill_add, add_comm (bill z txn k)]
  exact add_le_add_right (cal.bill_min _ nz) _

theorem bill_gap {t} (h : token t ≤ d) (ne : d ≠ token t) :
    t.gross + c.f * c.m.v 223.8 ≤ bill z txn d := by
  refine le_trans ?_ (cal.bill_strict txn (lt_of_le_of_ne h ne.symm))
  rw [bill_token, sub_eq_add_neg, add_assoc]
  exact add_le_add_right (by xpay c.y.pos []) _

theorem bill_trace (h : traces d ≠ 0) (ne : d ≠ token .trace) :
    c.linkCash + c.f * c.m.v 223.8 ≤ bill z txn d :=
  cal.bill_gap txn (token_le.mpr (Nat.pos_of_ne_zero h)) ne

theorem bill_pin (h : load d ≠ 0) (ne : d ≠ token .pin) :
    c.p0 + c.f * c.m.v 223.8 ≤ bill z txn d := by
  rcases lt_or_ge (bill z txn d) (9 * c.p0) with h'|h'
  · rw [(cal.cheap h').load] at h
    exact cal.bill_gap txn (token_le.mpr (Nat.pos_of_ne_zero h)) ne
  · exact le_trans (by xpay c.y.pos []) h'

end Calendar

/-! ## The distinguished indices

Compute size and price: these are our target cash and Twist oscillator
normalizations at the corners.
-/

section IndexFormulas
omit [Finite σ]

theorem clean_dDt : Clean (dDt : Index c σ) := fun _ => rfl

theorem clean_dEm (n : Fin c.banner) (k : ℕ) :
    Clean (dEm n k : Index c σ) := fun _ => rfl

/-- Fill all nonmarked leg positions once. -/
def idle (τ : Fin c.legs → Token c) : Index c σ :=
  ∑ j ∈ Finset.univ.erase c.mark, token (τ j)

theorem dDt_eq :
    (dDt : Index c σ) = token .pin + token (.dt c.mark) + idle Token.dt := by
  classical
  funext i
  simp only [idle, Pi.add_apply, Finset.sum_apply]
  rcases i with t|i
  · cases t with
    | dt j =>
      by_cases e : j = c.mark <;> simp [dDt, token, MI.basis_apply, e]
    | _ => simp [dDt, token, MI.basis_apply]
  · simp [dDt, token, MI.basis_apply]

theorem dEm_eq (n : Fin c.banner) (k : ℕ) :
    (dEm n k : Index c σ) = k • token .pin + token (.dart n) + idle Token.idle := by
  classical
  funext i
  simp only [idle, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  rcases i with t|i
  · cases t <;> simp [dEm, token, MI.basis_apply]
  · simp [dEm, token, MI.basis_apply]

variable {A : Type} [AddCommMonoid A]

theorem idle_fee (f : Index c σ → A) (f0 : f 0 = 0) (fa : ∀ x y, f (x+y) = f x + f y)
    {τ} (b : A) (hb : ∀ j, j ≠ c.mark → f (token (τ j)) = b) :
    f (idle τ) = (c.legs - 1) • b := by
  let φ : Index c σ →+ A := ⟨⟨f, f0⟩, fa⟩
  change φ _ = _
  rw [idle, map_sum]
  calc
    _ = ∑ _j ∈ Finset.univ.erase c.mark, b :=
      Finset.sum_congr rfl (fun j hj => hb j (Finset.mem_erase.mp hj).1)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]

theorem run_fee (f : Index c σ → A) (f0 : f 0 = 0) (fa : ∀ x y, f (x+y) = f x + f y)
    (k : ℕ) (d : Index c σ) : f (k • d) = k • f d :=
  map_nsmul (⟨⟨f, f0⟩, fa⟩ : Index c σ →+ A) k d

theorem legs_pos (c : Chance) : 0 < c.legs := c.mark.pos

end IndexFormulas

theorem size_dDt : (dDt : Index c σ).size = 1 + c.legs := by
  rw [dDt_eq, MI.size_add, MI.size_add,
    idle_fee MI.size MI.size_zero MI.size_add 1 (fun _ _ => MI.size_basis _)]
  rw [token, MI.size_basis, token, MI.size_basis, add_assoc, smul_eq_mul, mul_one,
    Nat.add_sub_of_le (legs_pos c)]

theorem size_dEm (n : Fin c.banner) (k : ℕ) :
    (dEm n k : Index c σ).size = k + c.legs := by
  rw [dEm_eq, MI.size_add, MI.size_add,
    idle_fee MI.size MI.size_zero MI.size_add 1 (fun _ _ => MI.size_basis _),
    run_fee MI.size MI.size_zero MI.size_add]
  rw [token, MI.size_basis, token, MI.size_basis, add_assoc,
    smul_eq_mul, mul_one, smul_eq_mul, mul_one, Nat.add_sub_of_le (legs_pos c)]

abbrev detPrize (c : Chance) : ℝ :=
  c.p0 + c.detCash + ((c.legs : ℝ) - 1) * c.pd

abbrev emPrize (c : Chance) (m k : ℕ) : ℝ :=
  k * c.p0 + (c.linkCash / 10 + m * c.noteCash) + ((c.legs : ℝ) - 1) * (10 * c.p0)

theorem gross_dDt : gross (dDt : Index c σ) = detPrize c := by
  rw [dDt_eq, gross_add, gross_add, idle_fee _ gross_zero gross_add c.pd,
    gross_token, gross_token, nsmul_eq_mul, Nat.cast_sub (legs_pos c), Nat.cast_one]
  · rw [Token.gross, Token.gross, ite_eq_left rfl]
  · intro j hj
    rw [gross_token, Token.gross, ite_eq_right hj]

theorem gross_dEm (n : Fin c.banner) (k : ℕ) :
    gross (dEm n k : Index c σ) = emPrize c (n.val + 1) k := by
  rw [dEm_eq, gross_add, gross_add, idle_fee _ gross_zero gross_add (10 * c.p0),
    run_fee _ gross_zero gross_add, gross_token, gross_token,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (legs_pos c), Nat.cast_one]
  · rfl
  · intro _ _
    rw [gross_token]
    rfl

theorem sharp_dEm (n : Fin c.banner) (k : ℕ) :
    sharp (dEm n k : Index c σ) = emPrize c (n.val + 1) k - c.legs * c.tokenTax := by
  rw [(clean_dEm n k).sharp_eq, gross_dEm, size_dEm,
    show pins (dEm n k : Index c σ) = k from rfl, Nat.cast_add, add_sub_cancel_left]

theorem legs_cast (c : Chance) : (c.legs : ℝ) = 2 * (ADS.c 26 : ℝ) := by
  rw [Chance.legs, Nat.cast_mul, Nat.cast_ofNat]

theorem detPrize_lt (c : Chance) : detPrize c < 1.1 * c.p0 := by
  xpay c.y.pos [legs_cast c]

/-! ## Glider corner

A clean closure witness for a seal corresponds to histories of
short-wave tokens, one leg position apiece; reduction to a pure
glider or pure E seal has no residual short-wave packet. If, say,
there is exactly one short-wave token at the marked position, we
therefore require tokens at all positions.

This and the next section give abstract price refinements, with a
hypothesis (`full`) for precisely the part of these occupancy conditions
used. We write them treating `load`, `letters` as lower constraints.
-/

/-- Surplus we seek for subleading terms. -/
abbrev bonus (c : Chance) : ℝ := c.f * c.m.v 223

namespace Calendar
variable (cal : Calendar c z)
include cal

/-- `d` is billed beyond the detuning prize except for:
* the linear probe family, to be highly canceled due to glider design,
* the detuning transaction itself.

At risk of a low bill: the first primary token pays with no room for
another. If there is a marked-position token as well then it is unique
and implies the full transaction, again with no room left.
-/
theorem det_corner (txn : Set σ) (hl : 0 < load d)
    (full : Cheap d → d (.inl (.dt c.mark)) = 1 → ∀ j, 0 < d (.inl (.dt j))) :
    Probe d ∨ d = dDt ∨ detPrize c + bonus c ≤ bill z txn d := by
  rcases le_or_gt (detPrize c + bonus c) (bill z txn d) with h|h
  · exact .inr (.inr h)
  have hc := cal.cheap (lt_trans h (by xpay c.y.pos [legs_cast c]))
  rw [hc.load] at hl
  obtain ⟨e, he⟩ := exists_add_of_le (token_le.mpr hl)
  have ce := hc.mono (show e ≤ d by rw [he]; exact le_add_self)
  have h0 := h
  rw [he, bill_add, bill_token, Token.gross] at h
  by_cases hz : e (.inl (.dt c.mark)) = 0
  · refine .inl ⟨e, ⟨ce.1, fun t ht => ?_⟩, he⟩
    have := ce.2 t ht
    cases t with
    | stat => trivial
    | dt j => exact fun eq => ht (eq ▸ hz)
    | pin =>
      have le := cal.bill_mono txn (token_le.mpr (Nat.pos_of_ne_zero ht))
      rw [bill_token, Token.gross] at le
      have lt := lt_of_le_of_lt (add_le_add_right le _) h
      exact (lt.not_ge (by xpay c.y.pos [legs_cast c])).elim
    | _ => contradiction
  have once : d (.inl (.dt c.mark)) = 1 := by
    obtain ⟨k, rfl⟩ := exists_add_of_le (token_le.mpr (Nat.pos_of_ne_zero hz))
    rw [he, Pi.add_apply, Pi.add_apply, token, MI.basis_ne (by simp), zero_add, token, MI.basis_self]
    by_cases hk : k (.inl (.dt c.mark)) = 0
    · rw [hk, add_zero]
    have le := cal.bill_mono txn (token_le.mpr (Nat.pos_of_ne_zero hk))
    rw [bill_add] at h
    have lt := lt_of_le_of_lt (add_le_add_right (add_le_add_right le _) _) h
    rw [bill_token, Token.gross, ite_eq_left rfl] at lt
    exact (lt.not_ge (by xpay c.y.pos [legs_cast c])).elim
  have fit : dDt ≤ d := by
    rintro (t|i)
    · cases t with
      | dt j => exact full hc once j
      | pin => exact hl
      | _ => exact Nat.zero_le _
    · exact Nat.zero_le _
  refine .inr (.inl ?_)
  by_contra ne
  have lt := lt_of_le_of_lt (cal.bill_strict txn (lt_of_le_of_ne fit (Ne.symm ne))) h0
  rw [clean_dDt.bill_eq, size_dDt, gross_dDt, Nat.cast_add, Nat.cast_one] at lt
  exact lt.not_ge (by xpay c.y.pos [legs_cast c])

end Calendar

theorem size_det_le (c : Chance) (z : Year) : (dDt : Index c σ).size ≤ z.depth := by
  rw [size_dDt]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add, Nat.cast_one]
  xpay [legs_cast c]

/-! ## Harmonic bills

For any harmonic whose wave price is already high by the per-letter
charge, we will simply leave its control inactive. It suffices to
activate up to some fixed bound (`Payable`). This bound at once
controls the primary costs on the target transactions.
-/

/-- Cutoff for the harmonic rows; large enough that beyond it
the per-letter charge suffices to pay over 100 times the market price. -/
abbrev limit (c : Chance) : ℝ :=
  (c.m.v 240 : ℝ) * c.m.v 234.5 / c.m.v 232.6

def Payable (c : Chance) (m : ℕ) : Prop := (m : ℝ) ≤ limit c

theorem Payable.banner {m} (h : Payable c m) : m < c.banner :=
  (Nat.cast_lt (α := ℝ)).mp (lt_of_le_of_lt h (by xpay []))

theorem singers_cast (c : Chance) :
    (c.singers : ℝ) = (c.m.v 232.5 : ℝ) := rfl

private theorem Payable.pins {m k} (h : Payable c m) (hk : k ≤ m * (2 * c.singers)) :
    0 ≤ (k : ℝ) ∧ (k : ℝ) ≤ limit c * (2 * c.singers) := by
  obtain h' := (Nat.cast_le (α := ℝ)).mpr hk
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h'
  exact ⟨Nat.cast_nonneg _, h'.trans (mul_le_mul_of_nonneg_right h (by positivity))⟩

theorem Calendar.size_em_le (cal : Calendar c z)
    {n : Fin c.banner} (h : Payable c (n.val + 1)) {k} (hk : k ≤ (n.val + 1) * (2 * c.singers)) :
    (dEm n k : Index c σ).size ≤ z.depth := by
  rw [size_dEm]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add]
  xpay [cal.next, legs_cast c, h.pins hk, singers_cast c]

private abbrev margin (t : Token c) : ℝ :=
  t.gross - c.tokenTax - t.letters * c.noteCash - t.load * c.p0

private theorem margin_cases {t : Token c} (ht : ¬plain t) :
    0.09 * c.linkCash ≤ margin t ∧
      (0.2 * c.linkCash ≤ margin t ∨ ∃ n, t = .dart n) := by
  by_cases e : 0.2 * c.linkCash ≤ margin t
  · exact ⟨le_trans (by xpay c.y.pos []) e, .inl e⟩
  cases t with
  | dart n =>
    refine ⟨?_, .inr ⟨n, rfl⟩⟩
    rw [margin, Token.gross, Token.letters, show (Token.dart n).load = 0 from rfl,
      add_sub_right_comm, add_sub_cancel_right, Nat.cast_zero, zero_mul]
    xpay c.y.pos []
  | trace =>
    refine (e ?_).elim
    rw [margin, Token.gross, Token.letters, Token.load,
      Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    xpay c.y.pos [singers_cast c]
  | income n =>
    refine (e ?_).elim
    rw [margin, Token.gross, Token.letters, Token.load,
      Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have g : 0 ≤ c.incomeCash - c.noteCash - 2 * c.singers * c.p0 := by
      xpay c.y.pos [singers_cast c]
    have b : 0.2 * c.linkCash ≤ c.incomeCash - c.tokenTax := by xpay c.y.pos []
    linarith only [b, mul_nonneg (Nat.cast_nonneg n.val) g]
  | _ => exact (ht trivial).elim

private theorem plain_zero {t : Token c} (h : plain t) : t.letters = 0 := by
  cases t <;> first | rfl | contradiction

private theorem plain_light {t : Token c} (h : plain t) (hp : t ≠ .pin) : t.load = 0 := by
  cases t <;> first | rfl | contradiction

theorem token_letters (t : Token c) :
    t.letters * c.noteCash ≤ t.gross - c.tokenTax := by
  by_cases ht : plain t
  · rw [plain_zero ht, Nat.cast_zero, zero_mul]
    exact le_trans (by xpay c.y.pos []) (token_min _)
  · have h := le_trans (show 0 ≤ 0.09 * c.linkCash by xpay c.y.pos []) (margin_cases ht).1
    refine sub_nonneg.mp (le_trans ?_ (sub_nonneg.mp h))
    exact mul_nonneg (Nat.cast_nonneg _) (by xpay c.y.pos [])

private abbrev overhead (c : Chance) : ℝ :=
  c.linkCash / 10 + ((c.legs : ℝ) - 1) * (10 * c.p0) + bonus c

private theorem split_em (c : Chance) (m k : ℕ) :
    emPrize c m k + bonus c = overhead c + k * c.p0 + m * c.noteCash := by
  unfold emPrize overhead
  ac_rfl

namespace Calendar
variable (cal : Calendar c z)
include cal

theorem bill_letters (txn) (d : Index c σ) :
    letters d * c.noteCash ≤ bill z txn d := by
  induction d using induction with
  | zero => rw [letters_zero, Nat.cast_zero, zero_mul, bill_zero]
  | token d t ih =>
    rw [letters_add, letters_token, Nat.cast_add, add_mul, bill_add, bill_token]
    exact add_le_add ih (token_letters _)
  | stamp d i ih =>
    rw [letters_add, letters_stamp, add_zero, bill_add]
    exact ih.trans (le_add_of_nonneg_right (cal.bill_nonneg ..))

theorem bill_unpaid (txn) {m} (h : ¬Payable c m) (hl : m ≤ letters d) :
    100 * z.p 0 ≤ bill z txn d := by
  calc 100 * z.p 0
    _ ≤ limit c * c.noteCash := by rw [p_zero]; xpay c.y.pos [cal.next, cal.x]
    _ ≤ letters d * c.noteCash := mul_le_mul_of_nonneg_right
      ((lt_of_not_ge h).le.trans (Nat.cast_le.mpr hl)) (by xpay c.y.pos [])
    _ ≤ _ := cal.bill_letters ..

theorem bill_dirty (txn) {m k} (h : Payable c m) (hl : m ≤ letters d)
    (hk : k ≤ m * (2 * c.singers)) (hd : ¬Clean d) :
    emPrize c m k + bonus c ≤ bill z txn d := by
  obtain ⟨i, hi⟩ := not_forall.mp hd
  obtain ⟨e, rfl⟩ := exists_add_of_le (MI.basis_le_iff.mpr (Nat.pos_of_ne_zero hi))
  rw [letters_add, letters_stamp, zero_add] at hl
  rw [bill_add, bill_stamp]
  rw [split_em]
  have base : 1e-15 * z.p 0 ≤ stampFee z txn i := by
    rw [stampFee, Year.cheap, p_zero]
    split <;> xpay z.pos []
  refine add_le_add (le_trans ?_ base) (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (by xpay c.y.pos [])) (cal.bill_letters ..))
  rw [p_zero]
  xpay c.y.pos [cal.next, cal.x, h.pins hk, singers_cast c, legs_cast c]

end Calendar

/-! ## Emission corner

We do sharp billing without any per-primary tax, potentially for
very many primaries, when dangerous (marginal amount with little room).
We subtract from this sharp bill two mandatory costs, for the requested
number of letters and for the load (number of primary powers that must
be generated). We have arranged to make these costs available for
every token. We then still have to charge overhead (short-wave
transaction cost); this is where we use occupancy of all the leg
positions.
-/

private abbrev needs (d : Index c σ) : ℝ :=
  load d * c.p0 + letters d * c.noteCash

private abbrev net (d : Index c σ) : ℝ :=
  sharp d - needs d

private theorem net_add (d e : Index c σ) : net (d+e) = net d + net e := by
  unfold net needs
  rw [sharp_add, letters_add, load_add, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
  rw [add_add_add_comm _ (_ * _) _ (_ * _), add_sub_add_comm]

private theorem net_token {t : Token c} (hp : t ≠ .pin) :
    net (token t : Index c σ) = margin t := by
  rw [net, sharp_token, ite_eq_right hp, needs, load_token, letters_token, margin,
    add_comm, ← sub_sub]

private theorem net_special {t : Token c} (ht : ¬plain t) :
    0.09 * c.linkCash ≤ net (token t : Index c σ) := by
  rw [net_token (t := t) (fun e => ht (e ▸ trivial))]
  exact (margin_cases ht).1

private theorem net_nonneg (d : Index c σ) : 0 ≤ net d := by
  induction d using induction with
  | zero =>
    rw [net, sharp_zero, needs, letters_zero, load_zero, Nat.cast_zero, zero_mul, zero_mul,
      add_zero, sub_zero]
  | stamp d i ih =>
    rw [net_add]
    refine add_nonneg ih ?_
    rw [net, sharp, MI.weight_basis, needs, load_stamp, letters_stamp, Nat.cast_zero,
      zero_mul, zero_mul, add_zero, sub_zero]
    exact le_rfl
  | token d t ih =>
    rw [net_add]
    refine add_nonneg ih ?_
    by_cases ht : plain t
    · by_cases hp : t = .pin
      · rw [hp, net, needs, load_token, letters_token, sharp_token, ite_eq_left rfl, sub_zero]
        change 0 ≤ c.p0 - ((↑(1 : ℕ)) * c.p0 + (↑(0 : ℕ)) * c.noteCash)
        simp
      rw [net_token hp, margin, plain_zero ht, plain_light ht hp,
        Nat.cast_zero, zero_mul, zero_mul, sub_zero, sub_zero]
      exact le_trans (by xpay c.y.pos []) (token_min _)
    · exact le_trans (by xpay c.y.pos []) (net_special ht)

theorem sharp_needs (d : Index c σ) :
    load d * c.p0 + letters d * c.noteCash ≤ sharp d :=
  sub_nonneg.mp (net_nonneg d)

private theorem net_mono : Monotone (net (c := c) (σ := σ)) := by
  intro d e h
  rw [← tsub_add_cancel_of_le h, net_add]
  exact le_add_of_nonneg_left (net_nonneg _)

/-- If net (amount left after covering payload) is tight, there can
only be a single dart, plus plain tokens. -/
private theorem solo_dart (hd : Clean d) (hl : 0 < letters d) (tight : net d < overhead c) :
    ∃ n e, Plain e ∧ d = token (.dart n) + e := by
  have : ∃ t, 0 < d (.inl t) ∧ ¬plain t := by
    by_contra! bad
    have pl : Plain d := ⟨hd, fun _ ht => bad _ (Nat.pos_of_ne_zero ht)⟩
    exact hl.ne pl.letters.symm
  obtain ⟨t, ht, sp⟩ := this
  have lt := lt_of_le_of_lt (net_mono (token_le.mpr ht)) tight
  rw [net_token (t := t) (fun eq => sp (eq ▸ trivial))] at lt
  rcases (margin_cases sp).2 with big|⟨n, rfl⟩
  · exact (lt.not_ge (le_trans (by xpay c.y.pos [legs_cast c]) big)).elim
  obtain ⟨e, rfl⟩ := exists_add_of_le (token_le.mpr ht)
  refine ⟨n, e, ⟨hd.mono le_add_self, fun t ht => ?_⟩, rfl⟩
  by_contra sp'
  rw [net_add] at tight
  exact tight.not_ge (le_trans (by xpay c.y.pos [legs_cast c])
    (add_le_add (net_special sp) ((net_special sp').trans (net_mono (token_le.mpr (Nat.pos_of_ne_zero ht))))))

theorem Clean.bill_le_sharp {d : Index c σ} (h : Clean d) (z txn) :
    bill z txn d ≤ sharp d := by
  rw [h.bill_eq, h.sharp_eq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (sub_le_self _ (Nat.cast_nonneg _)) (by xpay c.y.pos [])) _

namespace Calendar

variable (cal : Calendar c z)
include cal

theorem sharp_strict (hd : Clean d) {e} (he : e < d) :
    sharp e + c.f * c.m.v 223.9 ≤ sharp d := by
  obtain ⟨i, rfl⟩ := exists_add_of_le he.le
  rw [sharp_add]
  have nz : i ≠ 0 := fun h => he.ne (by rw [h, add_zero])
  exact add_le_add_right ((cal.bill_min ∅ nz).trans ((hd.mono le_add_self).bill_le_sharp ..)) _

/-- Sharp bill in the potentially marginal case.
One peel: tightness forces exactly enough letters and
a unique dart. Thus the occupancy condition applies. -/
theorem em_sharp {n : Fin c.banner} {k : ℕ} (hd : Clean d)
    (hl : n.val + 1 ≤ letters d) (hu : k ≤ load d)
    (full : ∀ e, Plain e → d = token (.dart n) + e →
      ∀ j, j ≠ c.mark → 0 < d (.inl (.idle j))) :
    d = dEm n k ∨ emPrize c (n.val + 1) k + bonus c ≤ sharp d := by
  rcases le_or_gt (emPrize c (n.val + 1) k + bonus c) (sharp d) with h|h
  · exact .inr h
  have note : 0 ≤ c.noteCash := by xpay c.y.pos []
  have loadLe := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu)
    (show 0 ≤ c.p0 by xpay c.y.pos [])
  have h' := h
  rw [split_em, add_assoc] at h'
  rcases hl.eq_or_lt with lets|many
  case inr =>
    have extra := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt many)) note
    rw [Nat.cast_succ, add_mul, one_mul] at extra
    exact (h'.not_ge (calc
      _ ≤ c.noteCash + _ := add_le_add_left (by xpay c.y.pos [legs_cast c]) _
      _ ≤ _ := by rw [add_comm, add_assoc]; exact (add_le_add loadLe extra).trans (sharp_needs d)
      )).elim
  rw [lets] at h'
  have tight : net d < overhead c :=
    sub_lt_iff_lt_add.mpr (h'.trans_le (add_le_add_right (add_le_add_left loadLe _) _))
  obtain ⟨r, e, pl, eq⟩ := solo_dart hd ((Nat.succ_pos _).trans_le hl) tight
  have rn : n = r := by
    rw [eq, letters_add, letters_token, pl.letters, add_zero] at lets
    exact Fin.ext (Nat.succ.inj lets)
  subst r
  have contained : dEm n k ≤ d := by
    rintro (t|i)
    · cases t with
      | pin =>
        have ulo := hu
        rw [eq, load_add, load_token, pl.load, show (Token.dart n).load = 0 from rfl, zero_add] at ulo
        rw [eq]
        exact ulo.trans (Nat.le_add_left ..)
      | idle j =>
        rw [dEm]
        split
        · exact Nat.zero_le _
        next hj => exact full _ pl eq j hj
      | dart m =>
        rw [dEm]
        split
        next e =>
          rw [e]
          exact token_le.mp (eq.symm ▸ le_self_add)
        · exact Nat.zero_le _
      | _ => exact Nat.zero_le _
    · exact Nat.zero_le _
  refine .inl ?_
  by_contra ne
  refine h.not_ge (le_trans ?_ (cal.sharp_strict hd (lt_of_le_of_ne contained (Ne.symm ne))))
  rw [sharp_dEm, sub_eq_add_neg, add_assoc _ (-_)]
  apply add_le_add_right
  xpay c.y.pos [legs_cast c]

theorem em_corner (txn) {n : Fin c.banner} {k}
    (act : Payable c (n.val + 1)) (hk : k ≤ (n.val + 1) * (2 * c.singers))
    (hl : n.val + 1 ≤ letters d) (hu : k ≤ load d)
    (full : Clean d → ∀ e, Plain e → d = token (.dart n) + e →
      ∀ j, j ≠ c.mark → 0 < d (.inl (.idle j))) :
    d = dEm n k ∨
    emPrize c (n.val + 1) k + bonus c ≤ bill z txn d ∨
    Clean d ∧ emPrize c (n.val + 1) k + bonus c ≤ sharp d := by
  by_cases hd : Clean d
  · exact (cal.em_sharp hd hl hu (full hd)).imp_right (fun h => .inr ⟨hd, h⟩)
  · exact .inr (.inl (cal.bill_dirty txn act hl hk hd))

end Calendar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fees
