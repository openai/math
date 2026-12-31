module

public import OAI.Geometry.Langlands.EF.Shrink.Loop.Ends
public import OAI.Geometry.Langlands.EF.Shrink.Seed.API
public import OAI.Geometry.Langlands.EF.Shrink.API
public import OAI.Geometry.Langlands.EF.Shrink.Motion.MainDesk
import OAI.Tactic.Langlands.Grows
import OAI.Tactic.Langlands.Evas
import OAI.Geometry.Langlands.EF.PrecisionLemmas

/-!
# EF Shrink: final iteration

We run n rounds at scale n; choose the box allowances **backward**
from the desired final volume. The contraction 2^(-21) over n rounds
gives room for the initial t^20 factor with slack t. The seed uses only
n times the constant number of bits consumed in a round; 2 to the
number of bits as well as all multiplicative complexity growth factors
have room in b after fixing L sufficiently large.

-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Loop

open Page Filter Estimate

set_option autoImplicit false

/-- Budget margins for n rounds. -/
structure Budget (s : Scale) (m : ℕ) (B : Estimate.Script) (a : Ticket) : Prop where
  large : 1 ≤ s.e
  width : s.t ≤ s.f
  slack : 2*B.D*2^(m+1) ≤ s.t
  fits : s.t^21 ≤ s.e
  bits : 2^(a.bits*s.n) ≤ s.b
  complexity : a.K^s.n ≤ s.b
  time : 1 + a.len*s.n ≤ s.t
  loss : s.t * (s.e / s.b^4 + 1) ≤ s.e

theorem budgets (B : Estimate.Script) (a : Ticket) :
    ∃ L, 100 ≤ L ∧ ∀ m, ∀ᶠ n in atTop, Budget ⟨L,n⟩ m B a := by
  let L := max 100 (max a.bits a.K)
  refine ⟨L, le_max_left .., ?_⟩
  suffices ∀ R, 100 ≤ R → a.bits ≤ R → a.K ≤ R →
      ∀ m, ∀ᶠ n in atTop, Budget ⟨R,n⟩ m B a from
    this L (le_max_left ..) (by unfold L; omega) (by unfold L; omega)
  intro R h bits K m
  evas n =>
    have base : (Scale.mk R n).b = (2^R)^n := by
      rw [Scale.b_eq, Scale.t_eq, ← pow_mul, ← pow_mul, mul_comm]
    constructor
    case bits =>
      rw [pow_mul, base]
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) bits) n
    case complexity =>
      rw [base]
      exact Nat.pow_le_pow_left (K.trans (Nat.lt_two_pow_self).le) n
    all_goals evprove => grows [h]

section Boxes

variable (B : Estimate.Script) (s : Scale) (m : ℕ)

def target : ℝ := s.e / 2^(m+1)

def amount : ℝ := target s m * (s.t:ℝ)^21

def count (i : ℕ) : ℝ := B.r^i * (amount s m / s.f)

def unit (i : ℕ) : ℝ := B.u^i * s.f

def stop (i : ℕ) : Stop := ⟨B.D, Box.base, count B s m i, unit B s i⟩

variable {B s m} {a : Ticket}

namespace Budget

theorem t_pos : (0:ℝ) < s.t := by rw [Scale.t_eq]; positivity

variable (bud : Budget s m B a)

include bud

theorem f_pos : (0:ℝ) < s.f := t_pos.trans_le (by exact_mod_cast bud.width)

theorem target_pos : 0 < target s m := by
  have pos : 0 < s.e := bud.large
  unfold target; positivity

theorem amount_pos : 0 < amount s m :=
  mul_pos bud.target_pos (pow_pos t_pos _)

theorem product (i : ℕ) :
    count B s m i * unit B s i = amount s m / (2^21)^i := by
  rw [count, unit, mul_mul_mul_comm, ← mul_pow, B.factor, div_pow, one_pow,
    div_mul_cancel₀ _ bud.f_pos.ne', one_div, inv_mul_eq_div]

theorem final_volume :
    count B s m s.n * unit B s s.n = target s m := by
  rw [bud.product, amount, ← pow_mul, mul_comm 21, pow_mul (2:ℝ), s.t_eq,
    Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity)]

theorem inRange {i : ℕ} (hi : i ≤ s.n) :
    Range s m (count B s m i) (unit B s i) := by
  constructor
  · exact mul_pos (pow_pos B.rpos _) (div_pos bud.amount_pos bud.f_pos)
  · exact le_trans (by exact_mod_cast bud.width)
      (le_mul_of_one_le_left bud.f_pos.le (one_le_pow₀ B.unit))
  · calc
      _ ≤ target s m :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      _ ≤ _ := by
        rw [← bud.final_volume, bud.product, bud.product]
        exact div_le_div_of_nonneg_left bud.amount_pos.le (by positivity)
          (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hi)
  · rw [bud.product]
    apply le_trans (div_le_self bud.amount_pos.le
      (one_le_pow₀ (one_le_pow₀ (by norm_num))))
    rw [amount, sq]
    exact mul_le_mul
      (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
      (by exact_mod_cast bud.fits) (by positivity) (by positivity)


theorem begin_count (n : ℕ) (hn : n * s.f ≤ 2 * s.e * s.t^20) :
    n * (B.D:ℝ) ≤ count B s m 0 := by
  rw [count, pow_zero, one_mul, le_div_iff₀ bud.f_pos, amount, target,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast show n * B.D * s.f * 2^(m+1) ≤ s.e * s.t^21 from
    calc
      _ = n*s.f * B.D * 2^(m+1) := by ring
      _ ≤ 2*s.e*s.t^20 * B.D * 2^(m+1) := by gcongr
      _ = s.e*s.t^20 * (2*B.D*2^(m+1)) := by ring
      _ ≤ s.e*s.t^20 * s.t := Nat.mul_le_mul_left _ bud.slack
      _ = _ := by ring

theorem begin_good {u p} {S : Schema s B.D u} (r : S.Floor p) (x : Node s → S.X)
    (size : Nat.card r.Active * s.f ≤ 2 * s.e * s.t^20)
    (width : ∀ y i, S.width y i = s.f) (j : s.Cost) :
    (stop B s m 0).Good S (start r x j) := by
  change Box.base.Good (count B s m 0) (unit B s 0) (S.widths r (fun c => x c.1))
  apply Box.good_of_le
  · rw [Nat.card_eq_fintype_card] at size
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact bud.begin_count _ size
  · intro i
    rw [unit, pow_zero, one_mul, Schema.widths, width]

theorem price (c : ℕ) :
    ((c*s.e : ℕ) : ℤ) ≤ peak s c - (a.power s.n).len * (charge s + 1) := by
  rw [le_sub_iff_add_le, peak, add_mul, Nat.cast_add]
  apply add_le_add le_rfl
  unfold charge
  exact_mod_cast show (a.len*s.n) * (s.e / s.b^4 + 1) ≤ 2*s.e from
    (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans bud.time)).trans
      (bud.loss.trans (by omega))

theorem iterate {c} (h : Round s c m B a) (i) (hi : i ≤ s.n) :
    Segment s c (stop B s m 0) (stop B s m i) (a.power i) := by
  induction i with
  | zero => exact .refl
  | succ i ih =>
    rw [a.power_succ]
    apply (ih (by omega)).comp
    have e : stop B s m (i+1) =
        ⟨B.D, Box.base, B.r * count B s m i, B.u * unit B s i⟩ := by
      simp [stop, count, unit, pow_succ', mul_assoc]
    rw [e]
    exact h _ _ (bud.inRange (by omega))

end Budget

end Boxes

variable [Motion.Fees] [Motion.Fees.Laws]

theorem run {s : Scale} {B : Estimate.Script} {a : Ticket} {c m}
    (bud : Budget s m B a) (room : EndRoom s B.D)
    (seed : Seed.At s B.D) (plan : Planner.At s m) (round : Round s c m B a) :
    At s c m := by
  intro α _ hw
  obtain ⟨l, pins, make⟩ := seed α hw
  refine ⟨l, fun N low => ?_⟩
  let t := a.power s.n
  obtain ⟨S, r, x, fit, size, width, eq⟩ := make N low t.bits bud.bits
  have growth : t.K * s.b ≤ s.b^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ bud.complexity
  obtain ⟨T, last, op, sim⟩ := bud.iterate round _ le_rfl l.count t.bits 0 s.b
    (zero_add _).symm (Nat.lt_two_pow_self.le.trans bud.bits) le_rfl growth S fit
  obtain ⟨o, good, outputs⟩ := plan.output (terminal T l.count ((c+3)*s.e))
    (.comp (startScript r x room.1 fit) sim.script) (terminal_good room last growth) pins bud.time
  refine ⟨o, good, fun j z => ?_⟩
  rw [outputs, ← eq]
  have range := bud.inRange le_rfl
  exact (sim.pull le_rfl (l.pins z) _
    (fun y => finish y _ c m range.count.le (Budget.t_pos.trans_le range.unit)
      bud.final_volume.le)
    _ (bud.begin_good r x size width j)).mono (bud.price c)

-- The premises describe proof blocks; discharged in the closure.
theorem solve (seed : Seed.Theorem) (plan : Planner.Claim) (motion : Motion.Claim)
    (ample : Motion.Ample) (script : Nonempty Estimate.Script) :
    Theorem := by
  obtain ⟨B⟩ := script
  obtain ⟨a, rounds⟩ := rounds motion B
  obtain ⟨L, hL, budget⟩ := budgets B a
  refine ⟨L, hL, fun c m => ?_⟩
  evas n =>
    let s : Scale := ⟨L,n⟩
    have gen : Seed.At s B.D := by evuse seed L hL B.D (le_trans (by decide) B.degree)
    have planner : Planner.At s m := by evuse plan L hL m
    have bud : Budget s m B a := by evuse budget m
    have round : Planner.At s m → Round s c m B a := by evuse rounds L hL c m
    have mar : Motion.Margins s 1 1 1 1 Unit (Motion.Fees.fee 20) := by
      evuse ample 1 1 1 1 Unit _ L hL
    refine run bud ⟨?_, ?_, mar.2⟩ gen planner (round planner)
    · evprove => grows [hL]
    · evprove => grows [hL]

end Loop

end OAI.Geometry.Langlands.EF.Shrink
