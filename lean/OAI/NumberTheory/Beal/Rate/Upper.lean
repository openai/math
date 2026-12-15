module

public import OAI.NumberTheory.Beal.Rate.Ladder

/-! Internal ladder rounding lemmas for the rates tactic: signed upper bounds. -/

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

@[expose] public section

/-- A signed ladder rung, zero or positive infinity. -/
inductive U where
  | pos (i : ℤ)
  | zero
  | neg (i : ℤ)
  | any
  deriving BEq, Repr, Inhabited

namespace U

/-- Upper bound denoted. -/
def B (s : Rate) (x : ℝ) : U → Prop
  | pos i => x ≤ L s i
  | zero => x ≤ 0
  | neg i => x ≤ -L s i
  | any => True

variable {s : Rate} {x y : ℝ}

theorem B.mono {u : U} (hy : u.B s y) (h : x ≤ y) : u.B s x := by
  cases u
  · exact h.trans hy
  · exact h.trans hy
  · exact h.trans hy
  · trivial

def le : U → U → Bool
  | any, any => true
  | any, _ => false
  | pos i, pos j => decide (i ≤ j)
  | pos _, any => true
  | pos _, _ => false
  | zero, neg _ => false
  | zero, _ => true
  | neg i, neg j => decide (j ≤ i)
  | neg _, _ => true

def max (u v : U) := if u.le v then v else u
def min (u v : U) := if u.le v then u else v

theorem B.weaken {u v : U} (h : u.B s x) (hl : u.le v = true) : v.B s x := by
  cases u <;> cases v <;> simp [le, B] at *
  · exact h.trans ((L_strictMono s).monotone hl)
  · exact h.trans (L_pos ..).le
  · exact h
  · exact h.trans ((neg_nonpos.mpr (L_pos ..).le).trans (L_pos ..).le)
  · exact h.trans (neg_nonpos.mpr (L_pos ..).le)
  · exact h.trans (neg_le_neg ((L_strictMono s).monotone hl))

variable {u v : U}

theorem B.min_same (hu : u.B s x) (hv : v.B s x) : (u.min v).B s x := by
  unfold min; split <;> assumption

theorem B.max_left (hu : u.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hu.weaken ‹_›
  · exact hu

theorem B.max_right (hv : v.B s x) : (u.max v).B s x := by
  unfold max
  split
  · exact hv
  next h =>
    apply hv.weaken
    cases u <;> cases v <;> simp [le] at h ⊢ <;> exact h.le

def addMixed (i j : ℤ) : U :=
  if i < j then neg (j - 1) else if j < i then pos i else zero

theorem addMixed_B (s : Rate) (i j : ℤ) : B s (L s i + -L s j) (addMixed i j) := by
  unfold addMixed
  split
  · next h =>
      have h₁ := (L_strictMono s).monotone (show i ≤ j-1 by omega)
      have h₂ := L_gap s (show j-1 < j by omega)
      simp only [B]
      linarith
  split
  · exact add_le_of_nonpos_right (neg_nonpos.mpr (L_pos ..).le)
  · rw [show i = j by omega, add_neg_cancel]
    exact le_refl _

def add : U → U → U
  | any, _ => any
  | zero, y => y
  | pos _, any => any
  | pos i, zero => pos i
  | pos i, pos j => pos (Max.max i j + 1)
  | pos i, neg j => addMixed i j
  | neg _, any => any
  | neg i, zero => neg i
  | neg i, pos j => addMixed j i
  | neg i, neg j => neg (Max.max i j)

theorem B.add (hx : u.B s x) (hy : v.B s y) : (u.add v).B s (x+y) := by
  cases u
  case any => simp [U.add, B]
  case zero =>
    simpa only [U.add] using (hy.mono (show x+y ≤ y from add_le_of_nonpos_left hx))
  case pos i =>
    cases v
    case any => trivial
    case zero => exact (add_le_of_nonpos_right hy).trans hx
    case pos j =>
      simp only [U.add, B] at *
      have h := L_gap s (show Max.max i j < Max.max i j + 1 by omega)
      rw [two_mul] at h
      exact (add_le_add (hx.trans ((L_strictMono s).monotone (le_max_left ..)))
        (hy.trans ((L_strictMono s).monotone (le_max_right ..)))).trans h
    case neg j => exact (addMixed_B s i j).mono (add_le_add hx hy)
  case neg i =>
    cases v
    case any => trivial
    case zero => exact (add_le_of_nonpos_right hy).trans hx
    case pos j =>
      rw [add_comm]
      exact (addMixed_B s j i).mono (add_le_add hy hx)
    case neg j =>
      simp only [U.add, B] at *
      rcases le_total i j with h|h
      · rw [max_eq_right h]
        exact (add_le_of_nonpos_left (hx.trans (neg_nonpos.mpr (L_pos ..).le))).trans hy
      · rw [max_eq_left h]
        exact (add_le_of_nonpos_right (hy.trans (neg_nonpos.mpr (L_pos ..).le))).trans hx

/-- Product upper bound, assuming the left factor nonnegative and right bounded above.
Left lower bound supplied as a bound for its negative. -/
def mulNN (lx ux uy : U) : U :=
  if ux.le zero then zero  -- left zero
  else match uy with
    | any => any
    | pos j => match ux with
      | pos i => pos (plus i j)
      | _ => any
    | zero => zero
    | neg j => match lx with
      | neg i => neg (-plus (-i) (-j))
      | _ => zero

theorem mulNN_B {lx ux uy : U} (hx : 0 ≤ x)
    (l : lx.B s (-x)) (u : ux.B s x) (v : uy.B s y) :
    (mulNN lx ux uy).B s (x*y) := by
  unfold mulNN
  split
  · next h =>
      rw [le_antisymm (u.weaken h) hx, zero_mul]
      exact le_refl _
  cases uy
  case any => trivial
  case pos j =>
    cases ux
    case pos i =>
      exact ((mul_le_mul_of_nonneg_left v hx).trans
        (mul_le_mul_of_nonneg_right u (L_pos ..).le)).trans (L_mul ..)
    all_goals trivial
  case zero => exact mul_nonpos_of_nonneg_of_nonpos hx v
  case neg j =>
    have h : x*y ≤ x * -L s j := mul_le_mul_of_nonneg_left v hx
    have hj := L_pos s j
    cases lx
    case neg i =>
      have hi : L s i ≤ x := neg_le_neg_iff.mp l
      rw [mul_neg] at h
      exact h.trans (neg_le_neg ((L_mul_lower s i j).trans
        (mul_le_mul_of_nonneg_right hi hj.le)))
    all_goals exact h.trans (mul_nonpos_of_nonneg_of_nonpos hx (neg_nonpos.mpr hj.le))

def mul (lx ux ly uy : U) : U :=
  if lx.le zero then mulNN lx ux uy
  else if ux.le zero then mulNN ux lx ly
  else (mulNN lx ux uy).max (mulNN ux lx ly)

theorem mul_B {lx ux ly uy : U}
    (h1 : lx.B s (-x)) (h2 : ux.B s x) (h3 : ly.B s (-y)) (h4 : uy.B s y) :
    (mul lx ux ly uy).B s (x*y) := by
  have hm (hx : x ≤ 0) : (mulNN ux lx ly).B s (x*y) := by
    rw [← neg_mul_neg]
    exact mulNN_B (neg_nonneg.mpr hx) (by rwa [neg_neg]) h1 h3
  unfold mul
  split
  · next h => exact mulNN_B (neg_nonpos.mp (h1.weaken h)) h1 h2 h4
  split
  · next h => exact hm (h2.weaken h)
  rcases le_total 0 x with hx|hx
  · exact (mulNN_B hx h1 h2 h4).max_left
  · exact (hm hx).max_right

/-- Reciprocal upper bound. -/
def inv (l u : U) : U :=
  match l with
  | neg i => pos (-i)
  | pos i =>
    match u with
    | neg _ => neg (-i)
    | zero => zero
    | _ => any
  | _ => if u.le zero then zero else any

theorem inv_B {l u : U} (h : l.B s (-x)) (h' : u.B s x) :
    (inv l u).B s x⁻¹ := by
  cases l
  case neg i =>
    have hi : L s i ≤ x := neg_le_neg_iff.mp h
    simp only [inv, B, L_neg]
    exact inv_anti₀ (L_pos ..) hi
  case pos i =>
    cases u
    case neg j =>
      have hp : 0 < -x := neg_pos.mpr (
        (show x ≤ -L s j from h').trans_lt (neg_neg_of_pos (L_pos ..)))
      simp only [inv, B, L_neg]
      have ht : (L s i)⁻¹ ≤ (-x)⁻¹ := inv_anti₀ hp h
      simpa only [inv_neg, neg_neg] using neg_le_neg ht
    case zero => exact inv_nonpos.mpr h'
    all_goals trivial
  all_goals
    simp only [inv]
    split
    · next h => exact inv_nonpos.mpr (h'.weaken h)
    · trivial

/-- Nonpositive difference test. For bounds `u` on x and `v` on −y.
Must avoid addition rounding loss; add nonpositive iff sum. -/
def nonpos (u v : U) : Bool := (u.add v).le zero

theorem B.nonpos (hx : u.B s x) (hy : v.B s (-y)) (h : nonpos u v) : x ≤ y :=
  sub_nonpos.mp ((hx.add hy).weaken h)

def negative (u : U) : Bool :=
  match u with
  | neg _ => true
  | _ => false

theorem B.negative (hx : u.B s x) (h : u.negative) : x < 0 := by
  cases u <;> simp [U.negative] at h
  exact lt_of_le_of_lt hx (neg_neg_of_pos (L_pos ..))

def sqrtU : U → U
  | any => any
  | pos i => pos (half i)
  | _ => zero

def sqrtL : U → U
  | neg i => neg (-half (-i))
  | _ => zero

theorem B.sqrtU (hx : u.B s x) : u.sqrtU.B s (√x) := by
  cases u
  case any => trivial
  case pos i => exact (sqrt_le_sqrt hx).trans (L_sqrt ..)
  case zero => exact (sqrt_eq_zero_of_nonpos hx).le
  case neg i =>
    simp only [B] at hx
    exact (sqrt_eq_zero_of_nonpos (hx.trans (neg_nonpos.mpr (L_pos ..).le))).le

theorem B.sqrtL (hx : u.B s (-x)) : u.sqrtL.B s (-√x) := by
  cases u
  case neg i =>
    exact neg_le_neg ((L_sqrt_lower ..).trans (sqrt_le_sqrt (neg_le_neg_iff.mp hx)))
  all_goals exact neg_nonpos.mpr (sqrt_nonneg _)

def expU : U → U
  | any => any
  | pos i => pos (if 0 < i then i+cap else 1)
  | zero => pos 0
  | neg i => pos (if 0 < i then -(i+cap) else 0)

/-- A lower bound supplied on x encoded as an upper bound on −x.
Reuse expU(-x) via inversion. -/
def expL (u : U) : U :=
  match u.expU with
  | pos i => neg (-i)
  | _ => zero

theorem B.expU (hx : u.B s x) : u.expU.B s (exp x) := by
  cases u
  case any => trivial
  case pos i =>
    simp only [U.expU, B]
    split
    · next h => rw [← L_exp s h]; exact exp_le_exp.mpr hx
    next h =>
      have hi : L s i ≤ 1 := (L_zero s) ▸ (L_strictMono s).monotone (le_of_not_gt h)
      -- Prefer inequality via log instead of numerical exp(1).
      rw [← le_log_iff_exp_le (L_pos ..)]
      exact le_trans hx (hi.trans (L_log_big s zero_lt_one))
  case zero =>
    simp only [U.expU, B, L_zero]
    exact exp_le_one_iff.mpr hx
  case neg i =>
    simp only [U.expU, B] at *
    split
    · next h =>
        rw [L_neg, ← L_exp s h, ← exp_neg]
        exact exp_le_exp.mpr hx
    rw [L_zero]
    exact exp_le_one_iff.mpr (hx.trans (neg_nonpos.mpr (L_pos ..).le))

theorem B.expL (hx : u.B s (-x)) : u.expL.B s (-exp x) := by
  have h := hx.expU
  unfold U.expL
  generalize u.expU = v at *
  cases v
  case pos i =>
    have he := inv_anti₀ (exp_pos _) (show exp (-x) ≤ L s i from h)
    rw [exp_neg, inv_inv] at he
    simpa only [B, L_neg] using neg_le_neg he
  all_goals exact neg_nonpos.mpr (exp_pos _).le

/-- Upper bound of log(L i). -/
def logPos (i : ℤ) : U :=
  if cap < i then pos (i-cap)
  else if cap < -i then neg (-i-cap)
  else if i < 0 then neg 0
  else if 0 < i then pos 1
  else zero

theorem logPos_B (s : Rate) (i : ℤ) : (logPos i).B s (log (L s i)) := by
  unfold logPos
  split
  · next h => exact (L_log s h).le
  split
  · next h =>
      simp only [B, ← L_log s h, L_log_neg, neg_neg, le_refl]
  split
  · next h =>
      have ht := L_log_big s (neg_pos.mpr h)
      rw [L_log_neg] at ht
      simpa only [B, L_zero, neg_neg] using neg_le_neg ht
  split
  · exact L_log_core s (by omega)
  rw [show i = 0 by omega, L_zero, log_one]
  exact le_refl _

def logU (l u : U) : U :=
  match u with
  | any => any
  | pos i => if l.negative then logPos i else (logPos i).max zero
  | _ => zero

def logL (l u : U) : U :=
  match l with
  | neg i => logPos (-i)
  | _ => if u.le zero then zero else any

theorem logU_B {l u : U} (h0 : 0 ≤ x) (hl : l.B s (-x)) (hu : u.B s x) :
    (logU l u).B s (log x) := by
  cases u
  case any => trivial
  case zero => rw [le_antisymm hu h0, log_zero]; exact le_refl _
  case neg i => exact (not_le.mpr (hu.negative rfl) h0).elim
  case pos i =>
    simp only [logU]
    split
    · next h =>
        have hx : 0 < x := neg_neg_iff_pos.mp (hl.negative h)
        exact (logPos_B s i).mono (log_le_log hx hu)
    rcases h0.eq_or_lt with h0|h0
    · apply B.max_right
      rw [← h0, log_zero]
      exact le_refl _
    exact ((logPos_B s i).mono (log_le_log h0 hu)).max_left

theorem logL_B {l u : U} (h0 : 0 ≤ x) (hl : l.B s (-x)) (hu : u.B s x) :
    (logL l u).B s (-log x) := by
  unfold logL
  cases l
  case neg i =>
    have h := neg_le_neg (log_le_log (L_pos ..) (neg_le_neg_iff.mp hl))
    rw [← L_log_neg] at h
    exact (logPos_B s (-i)).mono h
  all_goals
    dsimp only
    split
    · next h =>
        rw [le_antisymm (hu.weaken h) h0, log_zero, neg_zero]
        exact le_refl _
    trivial

end U
end

end OAI.NumberTheory.Beal.Rate.Ladder
