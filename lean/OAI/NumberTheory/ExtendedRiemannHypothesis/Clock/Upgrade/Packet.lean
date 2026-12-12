module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Statement
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobSuccess
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Sizing
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.TagTest
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Bank

import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Residue
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra

/-!
# Applying job results to seed packets

After bit decomposition and pad preparation, we have the inputs to all the jobs.
We explain, for one packet and one lane, how to use job results (one job per bit).
Scaling and summing over bits gives a packet correction with a tag-test guarantee
that **subtracting it zeroes out** the scaled packet in a neighborhood of horizontal
momentum 1. This uses not only job correctness, but also the bank property (a packet
vanishes outside its output sector and within the sector agrees with a product).

Job results will be obtained at some *later* state, so we allow for that already in
this file.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- Packet correction contract. Here `w` is the original packet signal (in one lane)
and `z` the correction. -/
structure Correct (Q : DigitPrime K) {s : Scale Q.q sa} (d : Digit s) (B : ℕ)
    {E : Type} (V : View Plane E) {ι : Type} [Finite ι]
    (lows : ι → Low Q E) (w z : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (z e) (d.j * Q.c - B)
  peel : (V.withLows lows).Knows Q.q (Q.red s.N ∘ z) (fun P => max (P 0) 0)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (P : Momentum) (h : P.ClockHoriz) :
    A.Pass s.m (t.eval (Q.β d.j • w - z)) P

/-- Inputs for a batch of jobs. -/
structure Batch (Q : DigitPrime K) (s : Scale Q.q sa) (C n : ℕ) where
  sz : Size Q s C
  base : State
  bank : SeedBank K n base.E
  o : Sig n base.E (𝓞 K)
  valid : bank.Valid Q.q s.m C base.view o
  bits : Bits Q (sz.params valid.M_lower valid.M_upper) C s.b base.view n bank.x bank.Ux

lemma coord_axis (P : Momentum) : P.coord axis = P.s := by
  rw [Momentum.s, show axis = EuclideanSpace.single 0 1 by ext i; fin_cases i <;> simp]

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C n : ℕ}

private lemma beta_tag_ne {k E : Type} [Field k] {A : SpectralAlgebra k s.m} (t : TagTest Q s A E)
    (r : ℕ) : t.red (Q.β r) ≠ 0 := by
  apply ne_zero_of_dvd_ne_zero (pow_ne_zero r t.q_ne)
  rw [← Nat.cast_pow, ← map_natCast t.red]
  exact map_dvd _ (Q.red_eq_zero.mp (by rw [map_natCast, ZMod.natCast_self]))

namespace Batch

variable (b : Batch Q s C n)

/-- Clock parameters. -/
abbrev p : Params := b.sz.params b.valid.M_lower b.valid.M_upper

/-- Starting state for all the jobs. -/
abbrev start : State where
  E := b.base.E × b.bits.Fresh
  view := b.base.view.prod b.bits.fresh

/-- Log width allowance for the scale of low letters. -/
abbrev η : ℝ := b.p.r * Q.c

/-- One job. -/
def job (a : b.bank.W) (j : Fin n) (k : b.bits.Bit) :
    Job b.p (Q.β b.p.r) b.start.E where
  Ix := b.bank.Ix (b.bank.key a)
  Iy := b.bank.Iy a
  Iw := b.bank.Iw a
  triple := b.valid.sectors a
  Ux := b.bank.Ux (b.bank.key a)
  Uy := b.bank.Uy a
  wx := b.valid.x_wall _
  wy := b.valid.y_wall _
  y := b.bank.y a j ∘ Prod.fst
  bit := b.bits.bit (b.bank.key a) j k
  pad := b.bits.pad (b.bank.key a) j k
  bit_idem e := by
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> simp [h]

section
variable (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)

private lemma job_low (i : Fin b.p.B) :
    (b.job a j k).low i = (b.bits.low (b.bank.key a, j, k, i)).x :=
  funext fun _ => (b.bits.low_x ..).symm

lemma held : (b.job a j k).Held b.start.view := by
  refine ⟨(b.valid.holds_y a j).pull_center (f := Prod.fst) (fun _ _ _ h => h.1.1), ?_⟩
  have hb := b.bits.bit_held (b.bank.key a) j k
  have hp := b.bits.pad_held (b.bank.key a) j k
  intro l
  cases l with
  | bit => exact hb
  | pad i => exact hp i
  | low i => exact hb.map₂ (hp i) (fun x y => _ * x + y)

lemma small : (b.job a j k).Small b.η := by
  have le : (b.p.B : ℝ) ^ 2 ≤ (b.p.B : ℝ) ^ 3 := by
    apply pow_le_pow_right₀ _ (by decide)
    exact_mod_cast (le_trans (by decide) b.p.q_lower).trans b.p.B_lower
  refine ⟨fun e => (b.valid.width_y a j _).mono b.sz.width_le, fun l e => ?_⟩
  cases l with
  | bit =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    change WidthLE (b.bits.bit (b.bank.key a) j k e) _
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> rw [h]
    · exact .zero
    · exact WidthLE.one.mono (by positivity)
  | pad i =>
    simp only [Job.letter, Letter.cost, Nat.cast_zero, zero_mul, add_zero]
    exact (b.bits.pad_width (b.bank.key a) j k i e).mono le
  | low i =>
    simp only [Job.letter, Letter.cost, Nat.cast_one, one_mul]
    rw [job_low]
    exact (b.bits.low_width _ _).mono (add_le_add le le_rfl)

end

variable {T : State}

/-- Low signals pulled to a later stage. -/
abbrev lows (f : Hom b.start T) (k : Bits.Idx b.bank.X n b.bits.Bit b.p) : Low Q T.E :=
  (b.bits.low k).comap f

/-- Passing back to initial labels. -/
def back (f : Hom b.start T) : T.E → b.base.E :=
  Prod.fst ∘ f

lemma base_le (f : Hom b.start T) : b.base.view.comap (b.back f) ≤ T.center :=
  fun _ _ _ h => (f.map h).1.1

/-- Chunk supplying the tag-one condition on a low letter. -/
private lemma chunk (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
    (f : Hom b.start T)
    {k' : Type} [Field k'] {A : SpectralAlgebra k' s.m}
    (t : TagTest Q s A T.E) (ht : t.Good T.view (b.lows f)) :
    ∃ i : Fin b.p.B, ∀ P : Momentum,
      ↑(b.p.a / 4 : ℝ) ≤ P.s → P.s ≤ ↑(4 * b.p.b : ℝ) →
      A.Pass 1 (t.eval (((b.job a j k).comap f).low i)) P := by
  have hl := s.regL.subset (s.regL.core_subset t.mem)
  obtain ⟨i, hi⟩ := b.bits.cover t.l hl.1 hl.2
  refine ⟨i, fun P h₁ h₂ => ?_⟩
  have eq : (P.s.toReal : EReal) = P.s := EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) h₂)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h₁)
  have h₄ : 4 * b.p.b ≤ 8 * b.p.b :=
    mul_le_mul_of_nonneg_right (by norm_num) (by unfold Params.b; positivity)
  rw [← eq, EReal.coe_le_coe_iff] at h₁ h₂
  obtain ⟨mem, gap⟩ := hi _ h₁ (h₂.trans h₄)
  change A.Pass 1 (t.eval ((b.job a j k).low i ∘ f)) P
  rw [job_low]
  apply ht.low (b.bank.key a, j, k, i) eq.symm (interior_subset (mem _ _ _))
  rw [Low.dest, lows, Low.v_comap, b.bits.low_v,
    Momentum.coord_smul, coord_axis, ← eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  exact lt_trans (by norm_num) gap

/-- Peel input: pads are available after reading lows. -/
private lemma pads (a : b.bank.W) (j : Fin n) (k : b.bits.Bit)
    (f : Hom b.start T) (i : Fin b.p.B) :
    (T.view.withLows (b.lows f)).center.Holds
      !₂[b.p.V, 0] (((b.job a j k).comap f).pad i) := by
  have at_pad := b.bits.pad_at (b.bank.key a) j k i
  rw [← b.bits.withLows_eq] at at_pad
  rw [show !₂[b.p.V, 0] = b.p.V • axis by ext i; fin_cases i <;> simp]
  exact at_pad.holds.pull (f := f) (by
    simp only [View.center_withLows, View.comap_withLows]
    exact View.withLows_mono _ f.map)

/-- Multiplier that clears the γ denominator (and applies the digit-index scaling). -/
abbrev u (d : Digit s) : 𝓞 K := Q.quotPow d.j b.p.r b.p.d

/-- Take the job results `r`, linearly combine and scale by `u`. -/
def combine (d : Digit s) (r : b.bits.Bit → 𝓞 K) : 𝓞 K :=
  b.u d * ∑ k, b.bits.c k * r k

/-- Endpoint cancellation: write scaled packet minus correction as a linear combination
of errors, one for agreement in the seed bank and one per job. -/
private lemma endpoint_identity
    (d : Digit s) (hd : ¬ d.low) (a : b.bank.W) (j : Fin n)
    (f : Hom b.start T) (r : T.E → b.bits.Bit → 𝓞 K) :
    Q.β d.j • (b.bank.w a j ∘ b.back f) - (b.combine d ∘ r) =
      Q.β d.j •
        ((b.bank.w a j - b.bank.x (b.bank.key a) j * b.bank.y a j) ∘ b.back f) +
      b.u d • ∑ k, b.bits.c k •
        (fun e => Q.β b.p.r ^ b.p.d *
          ((b.job a j k).bit (f e) * b.bank.y a j (b.back f e)) - r e k) := by
  have hu : b.u d * Q.β b.p.r ^ b.p.d = Q.β d.j :=
    Q.quotPow_mul (b.sz.depth_le _ _ d hd)
  funext e
  have rep : (∑ k, b.bits.c k * (b.job a j k).bit (f e)) =
      b.bank.x (b.bank.key a) j (b.back f e) :=
    b.bits.rep _ _ _
  simp only [combine, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    Pi.add_apply, Pi.mul_apply, Finset.sum_apply]
  have rearr (c g x y z : 𝓞 K) : c * (g * (x * y) - z) = g * ((c * x) * y) - c * z := by
    ring
  simp_rw [rearr]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, rep, ← hu]
  ring

/-- Packet correctness in a later state. -/
lemma correct
    (d : Digit s) (hd : ¬ d.low) (a : b.bank.W) (j : Fin n)
    (f : Hom b.start T) (r : T.E → b.bits.Bit → 𝓞 K)
    (hr : ∀ k, ((b.job a j k).comap f).Success T.view b.η (fun e => r e k)) :
    Correct Q d b.sz.B T.view (b.lows f) (b.bank.w a j ∘ b.back f) (b.combine d ∘ r) where
  width e := by
    refine WidthLE.mono ?_ (b.sz.width_packet b.valid.M_lower b.valid.M_upper d.j)
    refine (Q.width_quotPow _ _ _).mul (WidthLE.sum_of_card ?_ ?_)
    · exact fun k _ => (b.bits.c_width k).mul ((hr k).width e)
    · rw [Finset.card_univ]
      refine le_trans ?_ b.sz.bits_le_exp
      exact_mod_cast b.bits.card_le
  peel := by
    have each (k : b.bits.Bit) :
        (T.view.withLows (b.lows f)).Knows Q.q (fun e => Q.red s.N (r e k))
          (fun P => max (P 0) 0) := by
      let : Fact (Nat.Prime b.p.q) := ⟨Q.prime_q⟩
      exact (hr k).peel s.N (Q.red s.N) _
        (View.center_mono (View.le_withLows ..)) (b.pads a j k f)
    have := View.Knows.sum_apply (s := Finset.univ) (fun k _ =>
      (each k).const_mul (Q.red s.N (b.bits.c k)))
    exact (this.const_mul (Q.red s.N (b.u d))).congr fun e => by simp [combine]
  tag {k'} _ {A} t ht P h := by
    have avail := ht.available.project (b.base_le f)
    choose i hi using (fun k => b.chunk a j k f t ht)
    have jobPass := fun k => (hr k).tag k' A t.toCoreTest ht.available
      (beta_tag_ne t _) (i k) (hi k)
    by_cases hp : (b.bank.Iw a).Endpoint P
    · -- Inside: scaled packet and correction agree.
      rw [b.endpoint_identity d hd]
      simp only [map_add, CoreTest.eval_smul, map_sum]
      exact ((b.valid.agree _ avail a j P hp).smul _).add
        ((A.pass_sum fun k _ => ((jobPass k).1 P hp).smul _).smul _)
    · -- Outside: scaled packet and correction both zero.
      rw [show b.combine d ∘ r = b.u d • ∑ k, b.bits.c k • (fun e => r e k)
          from funext fun e => by simp [combine]]
      simp only [map_sub, CoreTest.eval_smul, map_sum]
      exact ((b.valid.localize _ avail a j P h hp).smul _).sub
        ((A.pass_sum fun k _ => ((jobPass k).2 P h hp).smul _).smul _)

end Batch

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
