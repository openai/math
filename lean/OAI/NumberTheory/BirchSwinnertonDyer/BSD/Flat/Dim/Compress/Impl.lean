module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Grow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Init.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Compose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.API

/-!
# Compression conclusion

Complete the numerical estimates, instantiate, and combine.
All "sufficiently large" scale selections are on the common
factorial filter; `grow` automates many comparisons, including
the multi-scale sizes of plate and board outputs. Parameters
that have to be fixed in advance (especially a, depending on
the geometric script, and the accuracy rate R) are selected
in the final proof.

-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

open Clock Filter
namespace Scale
variable {k τ s c R M : ℕ} {a : ℚ}

def Pace (τ : ℕ) (a : ℚ) :=
  0 < a ∧ a < 1 / 100000 ∧ (τ:ℚ)^2 * a ≤ 1/10000000

lemma pace (h : 16 ≤ τ) : ∃ a, Pace τ a := by
  have t : 16 ≤ (τ:ℚ) := by exact_mod_cast h
  have u : 0 < (τ:ℚ)^2 := by positivity
  refine ⟨1/10000000/τ^2,by positivity,(div_lt_iff₀ u).mpr ?_, (le_div_iff₀' u).mp le_rfl⟩
  nlinarith

def high (p : Params) := hpow p.n 100

def span (p : Params) := 2^((length p).log2 / 128)

def space (p : Params) (i : ℕ) := high p ^ i * span p ^ (i/128)

local macro "bigger" : tactic => `(tactic|
  grow [high,span,space,length,rounds,growth,seed,peak,base,vault,radius,tick,
    trim,memBits,Params.portCount,Params.statMax,Params.headerBits,
    Params.wordMax,Params.compressCost])

set_option exponentiation.threshold 16511 in
lemma board (ha : 0 < a ∧ a < 1 / 100000) :
    ∀ᶠ n in large,
      let p := Params.mk k a s c n
      ∃ b : Board, b.H = high p ∧ b.W = space p := by
  abegin n =>
    intro p
    exact ⟨Board.ofDiv (high p) 128 (span p)
      (by bigger) le_rfl (by bigger) (by bigger), Board.ofDiv_H .., rfl⟩

lemma slow (ha : Pace τ a) :
    ∀ᶠ n in large,
      let p := Params.mk k a s c n
      growth p τ (τ * rounds p) ≤ peak p ∧
      τ * (τ * rounds p) ≤ p.rHi := by
  obtain ⟨ap,_,tiny⟩ := ha
  have : 0 < -640 * (τ:ℚ) * τ * a + 9/10000 := by linarith
  have : 0 < -20 * (τ:ℚ) * τ * a + 1/25 := by linarith
  change Filter.Eventually _ _
  abegin n =>
    intro p
    constructor
    · unfold growth boost
      refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _)).trans ?_
      rw [←pow_mul,←pow_mul]
      bigger
    · bigger

lemma room (ha : 0 < a ∧ a < 1/100000) :
    ∀ᶠ n in large,
      let p := Params.mk k a s c n
      ∀ b : Board, b.H = high p → b.W = space p → PlateRoom p b := by
  abegin n =>
    intro p b hh ww
    constructor
    · rw [Nat.card_eq_fintype_card,Binary.card,Board.K,ww,space,show 128/128 = 1 by rfl]
      bigger
    · rw [Nat.card_fin,hh]
      bigger
    all_goals
      first
      | rw [hh]
      | apply le_trans _ (b.mono (show 128 ≤ 16511 by decide))
        rw [ww,space,show 128/128 = 1 by rfl]
    all_goals bigger

set_option exponentiation.threshold 16511 in
lemma wall (kpos : 1 ≤ k) (cpos : 1 ≤ c) (ha : Pace τ a) (big : 16 ≤ τ)
    (r : Expansion.rate (τ^4) (rate τ (ratio c k s)) τ ≤ R) :
    ∀ᶠ n in large,
      ∃ b, Wall (Params.mk k a s c n) b τ (ratio c k s) R M := by
  have ar : 0 < a ∧ a < 1/100000 := ⟨ha.1,ha.2.1⟩
  change Filter.Eventually _ _
  abegin n 48 =>
    let p := Params.mk k a s c n
    obtain ⟨b,hh,ww⟩ : ∃ b : Board, b.H = high p ∧ b.W = space p := by
      abig; exact board ar
    have rooms : ∀ b : Board, b.H = high p → b.W = space p → PlateRoom p b := by
      abig; exact room ar
    obtain ⟨stop,time⟩ :
        growth p τ (τ * rounds p) ≤ peak p ∧ τ * (τ * rounds p) ≤ p.rHi := by
      abig; exact slow ha
    refine ⟨b,?_⟩
    change Wall p _ _ _ _ _
    constructor
    case big => exact big
    case rate_ok => exact r
    case stop => exact stop
    case high => exact time
    case tick_lo =>
      unfold base tick Params.E
      exact (Nat.div_le_self ..).trans
        ((Nat.le_mul_of_pos_left _ kpos).trans (Nat.le_mul_of_pos_left _ cpos))
    case tick_hi =>
      change c * (k * (p.T * p.P)) ≤ _
      rw [ratio,mul_assoc,mul_assoc,base,Nat.mul_div_cancel' (by bigger)]
    case finalCost =>
      unfold base
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_left (by decide : 10 ≤ 30) _))).trans (Nat.mul_div_le ..)
    case room => exact rooms b hh ww
    case planner =>
      rw [toll,Board.tier,hh,Board.L,ww,space,show 16511/128 = 128 by rfl]
      bigger
    case board_rows =>
      rw [Board.M,ww,space,show 16384/128 = 128 by rfl]
      bigger
    all_goals
      try rw [hh]
      bigger

end Scale


/-- Implementation of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.exists_noncat`. -/
public theorem conclude {k : ℕ} (step : Step k) :
    ∃ a : ℚ, 0 < a ∧ a < 1/100000 ∧
    ∀ s c : ℕ, 1 ≤ c → ∀ᶠ n in large, (Params.mk k a s c n).Noncat := by
  obtain ⟨d,eight,u,goal,⟨m⟩⟩ :=
    round_exists Shuffle.shrink (Shuffle.ports step) hasRepacks
  obtain ⟨τ,hτ,big,small,short⟩ :=
    (m.eventually_ready.and ((eventually_ge_atTop 16).and
      ((eventually_ge_atTop d).and (eventually_ge_atTop m.length)))).exists
  obtain ⟨a,ha⟩ := Scale.pace big
  refine ⟨a,ha.1,ha.2.1,fun s c pos => ?_⟩
  obtain ⟨R,hR,le⟩ := (hτ.and (eventually_ge_atTop
    (Expansion.rate (τ^4) (rate τ (ratio c k s)) τ))).exists
  obtain ⟨M,ready⟩ := hR.exists
  filter_upwards [Scale.wall (M:=M) step.pos pos ha big le] with n wn
  obtain ⟨b,w⟩ := wn
  exact Init.noncat w eight small m short ready goal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
