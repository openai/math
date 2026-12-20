module

public import OAI.NumberTheory.EllipticRank.Geo.Funnels

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

namespace Turn

def mainNext (t : Turn) (digit bit : ℕ) :=
  match t with
  | .take => 2*digit + bit
  | .keep => digit
  | .emit => digit / 2

def extraNext (t : Turn) (a digit : ℕ) :=
  match t with
  | .take => a / 2
  | .keep => a
  | .emit => 2*a + digit%2

def pair (t : Turn) (a digit : ℕ) :=
  (t.mainNext digit (a % 2), t.extraNext a digit)

theorem pair_inj {t : Turn} {a b x y} (e : t.pair a x = t.pair b y) : a = b ∧ x = y := by
  cases t <;> simp [pair,mainNext,extraNext] at e <;> omega

theorem pair_ok {t : Turn} {a depth x m} (ha : a < depth) (hx : x < m) :
    (t.pair a x).1 < t.main m ∧ (t.pair a x).2 < t.extra depth := by
  cases t <;> dsimp [pair,mainNext,extraNext,main,extra] <;> omega

end Turn

def divby (i : ℕ) : ℝ := r.rate * r.width i

def ticket (i s : ℕ) (k : Fin p.K) : ℕ := k.val * r.width i + s

def stamp (i s : ℕ) (k : Fin p.K) : ℕ := ⌊r.ticket i s k / r.divby i⌋₊

def digit (i s : ℕ) (k : Fin p.K) : ℕ := r.ticket i s k % r.buckets (r.width i)

/-- y index given z index and main state. Essentially arithmetic coding
(bucket the flattened integer ticket into intervals). -/
def send (i s : ℕ) (k : Fin p.K) : Fin r.T := ⟨min (r.stamp i s k) (r.T-1), by
  have := NeZero.pos r.T
  omega⟩

def live (i : ℕ) (v : ℕ × ℕ) := v.1 < r.width i ∧ v.2 < r.depth i

/-- Register update; modulus saves enough information. -/
def step (i : ℕ) (v : ℕ × ℕ) (k : Fin p.K) : ℕ × ℕ :=
  (r.mode i).pair v.2 (r.digit i v.1 k)

variable {i s t : ℕ} {k l : Fin p.K}

@[scoped lcash_rule lhs] theorem divby_rule (i) : r.divby i = r.rate * r.width i := rfl

theorem digit_ok (i s k) : r.digit i s k < r.buckets (r.width i) :=
  Nat.mod_lt _ (by grows [(r.buckets_range (r.width i)).1])

theorem step_live {v} (h : r.live i v) (k) : r.live (i+1) (r.step i v k) := by
  rw [live,width_succ,depth_succ]
  exact Turn.pair_ok h.2 (r.digit_ok ..)

theorem send_stamp (hs : s < r.width i) (k) :
    (r.send i s k).val = r.stamp i s k := by
  have e : r.T * r.divby i = p.K * (r.width i : ℝ) := by
    rw [divby, rate]
    field_simp [show (r.T : ℝ) ≠ 0 by grows]
  have b : r.stamp i s k < r.T := by
    rw [stamp, Nat.floor_lt (by grows), div_lt_iff₀ (by grows), e, ticket]
    exact_mod_cast (Nat.add_lt_add_left hs _).trans_le (by
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right _ k.isLt)
  exact min_eq_left (by omega)

theorem send_mono (i s) : Monotone (r.send i s) := by
  intro k l h
  unfold send stamp
  rw [Fin.mk_le_mk]
  have : r.ticket i s k ≤ r.ticket i s l :=
    by
      unfold ticket
      have : k.val ≤ l.val := h
      gcongr
  have : 0 ≤ r.divby i := by grows
  gcongr

theorem send_range (hs : s < r.width i) (k) :
    (r.send i s k).val * r.divby i ≤ r.ticket i s k ∧
    r.ticket i s k < ((r.send i s k).val + 1 : ℝ) * r.divby i := by
  rw [send_stamp _ hs, stamp, ← le_div_iff₀ (by grows), ← div_lt_iff₀ (by grows)]
  exact ⟨Nat.floor_le (by grows),Nat.lt_floor_add_one _⟩

theorem track (hs : s < r.width i) (k) :
    |r.rate * (r.send i s k).val - k.val| ≤ 2 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < r.width i by grows)
  rw [←abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r.width i)), ←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r.width i))]
  cash only [r.send_range hs k, hs,
    mul_le_mul_of_nonneg_right r.rate_rule.2 (Nat.cast_nonneg (r.width i))]
    unfold [ticket,divby]

/-- Step is injective when including the emitted index. -/
theorem step_inj {v w} (hv : r.live i v) (hw : r.live i w)
    (send : r.send i v.1 k = r.send i w.1 l)
    (e : r.step i v k = r.step i w l) : v = w ∧ k = l := by
  obtain ⟨addr,dig⟩ := Turn.pair_inj e
  have eq : r.ticket i v.1 k = r.ticket i w.1 l := by
    apply Nat.ModEq.eq_of_abs_lt (m := r.buckets (r.width i)) dig
    have b : r.divby i ≤ (r.buckets (r.width i) : ℝ) := (r.buckets_range _).1
    have f := r.send_range hv.1 k
    rw [send] at f
    cash only [b,f,r.send_range hw.1 l]
  have a : v.1 = w.1 := by
    have := congrArg (· % r.width i) eq
    simpa [ticket, Nat.mod_eq_of_lt hv.1, Nat.mod_eq_of_lt hw.1] using this
  refine ⟨Prod.ext a addr, Fin.ext ?_⟩
  rw [ticket,ticket,a] at eq
  exact mul_right_cancel₀ (NeZero.ne _) (Nat.add_right_cancel eq)

end Rise
end OAI.NumberTheory.EllipticRank.Geo
