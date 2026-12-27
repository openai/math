module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Delta

/-! Pins, nets and periods for the coefficient modification. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 P3 SharedCat
open scoped SharedCat.Cut

variable {R : Realization} {p : Nat.Primes}
variable {I J : Type}

open Patch LegTwist

namespace STw

/-- Lift a plain cut. -/
def plainCut : Cut (SBase p I) →+o Cut (STw p I) := (TMap.ofHom plain).cut

/-- Duration pin. -/
def dur (i : I) : Cut (Duration p) →+o Cut (STw p I) :=
  plainCut.comp (durationPin i)

/-- Exponent pin. -/
def exp (p : Nat.Primes) (i : I) : NNReal →+o Cut (STw p I) :=
  plainCut.comp (expPin p i)

theorem coe_plainCut (a : Cut (SBase p I)) :
    (plainCut a).val = plain a := rfl

theorem coe_dur (i : I) (d : Cut (Duration p)) :
    (dur i d).val = unary i (RefinedPole.ofDuration d) := rfl

theorem coe_exp (p : Nat.Primes) (i : I) (x) :
    (exp p i x).val = unary i (RefinedPole.exponent p x) := rfl

@[simp] theorem plainCut_le {a b : Cut (SBase p I)} :
    plainCut a ≤ plainCut b ↔ a ≤ b :=
  ⟨fun h => h.1, fun h => plainCut.monotone' h⟩

@[simp] theorem dur_le (i : I) {a b : Cut (Duration p)} :
    dur i a ≤ dur i b ↔ a ≤ b :=
  plainCut_le.trans (durationPin_le i)

@[simp] theorem exp_le (p : Nat.Primes) (i : I) {x y} :
    exp p i x ≤ exp p i y ↔ x ≤ y :=
  plainCut_le.trans (expPin_le i)

theorem dur_le_exp (i : I) {d x} :
    dur i d ≤ exp p i x ↔ d.val ≤ Duration.exponent p x :=
  plainCut_le.trans (durationPin_le_expPin i)

theorem exp_le_dur (i : I) {d x} :
    exp p i x ≤ dur i d ↔ Duration.exponent p x ≤ d.val :=
  plainCut_le.trans (expPin_le_durationPin i)

theorem exists_dur_le_exp_nat (i : I) (d : Cut (Duration p)) :
    ∃ n : ℕ, dur i d ≤ exp p i n := by
  simp only [dur_le_exp, NNReal.coe_natCast]
  exact Duration.exists_le_exponent_nat _

theorem ofTT_uniform (p : Nat.Primes) (i : I) (r : ℝ) :
    ofTT p (unary i (r • Pole.atBase (.finite p))) =
      unary i (RefinedPole.ofDuration (Duration.const p r)) := by
  rw [ofTT_unary, RefinedPole.ordinary_uniform]

theorem exp_le_ofTT (p : Nat.Primes) (i : I) (x : NNReal) :
    (exp p i x).val ≤
      ofTT p (unary i ((x * Phase.period p) • Pole.atBase (.finite p))) := by
  rw [coe_exp, ofTT_uniform]
  exact ⟨(Twist.unary_le_unary ..).mpr (RefinedPole.ofDuration.monotone'
    (Duration.exponent_le_const x.coe_nonneg)), le_rfl⟩

theorem exists_ofTT_le_exp_nat (p : Nat.Primes) (i : I) (r : ℝ) :
    ∃ n : ℕ, ofTT p (unary i (r • Pole.atBase (.finite p))) ≤ (exp p i n).val := by
  obtain ⟨n, hn⟩ := Duration.exists_le_exponent_nat (Duration.const p r)
  refine ⟨n, ?_⟩
  rw [coe_exp, ofTT_uniform, NNReal.coe_natCast]
  exact ⟨(Twist.unary_le_unary ..).mpr (RefinedPole.ofDuration.monotone' hn), le_rfl⟩

end STw

namespace Sense

variable (S : Sense R p I)

abbrev per : Period := phasePeriod p S.n

/-- Net on plain (fixed-leg) sheaves. -/
abbrev unet : Net I (SBase p I) := ⟨S.per, fun i => expPin p i 1⟩

/-- Net on legged sheaves. -/
abbrev net : Net I (STw p I) := ⟨S.per, fun i => STw.exp p i 1⟩

theorem unet_c (i) : S.unet.c i = expPin p i 1 := rfl

theorem net_c (i) : S.net.c i = STw.exp p i 1 := rfl

theorem plainCut_unet_c (i) : STw.plainCut (S.unet.c i) = S.net.c i := rfl

theorem slice_unet_c (l : I → Leg) (i) : (slice l).cut (S.unet.c i) = S.net.c i := rfl

theorem nsmul_unet_c (n : ℕ) (i) : n • S.unet.c i = expPin p i n := by
  rw [unet_c, ← map_nsmul, nsmul_one]

theorem nsmul_net_c (n : ℕ) (i) : n • S.net.c i = STw.exp p i n := by
  rw [net_c, ← map_nsmul, nsmul_one]

theorem durationPin_bounded (i) (d) :
    ∃ n : ℕ, durationPin i d ≤ n • S.unet.c i := by
  obtain ⟨n, h⟩ := exists_durationPin_le_expPin_nat (S := Seam) i d
  exact ⟨n, by rw [S.nsmul_unet_c]; exact h⟩

theorem dur_bounded (i) (d) : ∃ n : ℕ, STw.dur i d ≤ n • S.net.c i := by
  obtain ⟨n, h⟩ := STw.exists_dur_le_exp_nat i d
  exact ⟨n, by rw [S.nsmul_net_c]; exact h⟩

variable [Finite I]

theorem plainCut_cost (k) : STw.plainCut (S.unet.cost k) = S.net.cost k := by
  let := Fintype.ofFinite I
  rw [Net.cost_eq, Net.cost_eq, Net.subcost, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_nsmul, plainCut_unet_c]

theorem slice_cost (l : I → Leg) (k) : (slice l).cut (S.unet.cost k) = S.net.cost k :=
  S.plainCut_cost k

theorem plain_cost (k) : plain (S.unet.cost k).val = (S.net.cost k).val :=
  congrArg Subtype.val (S.plainCut_cost k)

theorem cost_sum [Fintype I] (k) :
    S.net.cost k = ∑ i, STw.exp p i (k i) := by
  rw [Net.cost_eq]
  exact Finset.sum_congr rfl fun i _ => S.nsmul_net_c _ i

theorem unet_cost_rectangle (k) :
    (S.unet.cost k).val = Twist.rectangle (fun i => RefinedPole.exponent p (k i)) := by
  classical
  let := Fintype.ofFinite I
  let f : Cut (SBase p I) →+ SBase p I := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
  change f _ = _
  rw [Net.cost_eq, Net.subcost, map_sum]
  have hh i : f (k i • S.unet.c i) = Twist.unary i (RefinedPole.exponent p (k i)) := by
    rw [S.nsmul_unet_c]
    change (_ : Cut _).val = _
    rw [coe_expPin, NNReal.coe_natCast]
  simp only [hh]
  apply Twist.ext
  · funext i; simp [Twist.pole_unary_apply]
  · simp

theorem cost_rectangle (k) :
    (S.net.cost k).val = rectangle (fun i => RefinedPole.exponent p (k i)) := by
  rw [← S.plain_cost, unet_cost_rectangle]
  rfl

theorem cost_le_ofTT (k) :
    (S.net.cost k).val ≤ STw.ofTT p
      (rectangle (fun i => ((k i : ℝ) * Phase.period p) • Pole.atBase (.finite p))) := by
  rw [S.cost_rectangle, STw.ofTT_rectangle]
  refine ⟨Twist.rectangle_mono ?_, le_rfl⟩
  intro i
  dsimp only
  rw [RefinedPole.ordinary_uniform]
  exact RefinedPole.ofDuration.monotone' (Duration.exponent_le_const (by positivity))

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
