module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.CertifiedProbes
public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportNetwork
import OAI.NumberTheory.EffectiveVojta.Obstruction.CostContradiction
import OAI.NumberTheory.ABC.Polar
import all OAI.NumberTheory.ABC.Decoder.Robust
import OAI.NumberTheory.ABC.Decoder.OrbitProof
import OAI.NumberTheory.ABC.Decoder.PacketRealize
import all OAI.NumberTheory.ABC.Assembly.Decode
import OAI.NumberTheory.ABC.Transport.Good
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# One-target obstruction from transport networks

Polarization and packet realization convert certificates for the distinguished
target into decoding data. A transport network then produces a stage of
polynomial size with residue data at arbitrarily large certificate primes.
For sufficiently large degree this contradicts `ProbeCost.eventually_undecodable`.

Only decoding at the target is required. The price argument needs a nonzero
determinant there and simulation congruences at the helper labels.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open OAI.NumberTheory.ABC Assembly Decoder Transport Filter Real PrimeTransport ProbeCost
open Fintype (card)

attribute [local instance] s_ne_zero

variable {P : ProbeParameters} (w : Inputs P) (A : Fin P.σ.n → w.Axis → ℤ) {T q : ℕ}

private def y (i : Fin P.σ.N) (j : Fin P.σ.n) : ℤ := ∑ x, A j x * w.z i x

/-- Packets simultaneously suited to transport and decoding. -/
private theorem packets (m : Polar.Moments A) (f : Fits P.σ T q) (hq : P.s ^ 3 ≤ q)
    (d : Probes P T) :
    ∃ W : PacketSys (G P.s ℤ), W.Strong P.σ.a q ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], w.Certified d p →
        CanDecode P.σ.beta (fun i b => red p (d.probe i b)) P.star
          (W p).π (fun i j mask => (W p).F (mask * central P.s (y w A i j))) := by
  let o (p : ℕ) [Fact p.Prime] := (orbitStatement p P.s).some
  have hs : 2 ≤ P.s := le_trans (by norm_num : 2 ≤ 10 ^ 6) P.s_lo
  choose fr strong using fun (p : ℕ) [Fact p.Prime] =>
    frame_realize p P.s (o p) q P.σ.a hs hq P.σ.a_pos P.σ.a_le
  refine ⟨fun p _ => (fr p).packet, strong, ?_⟩
  filter_upwards [Polar.polar (s := P.s) m (NeZero.pos _) f.two_le_q] with p hp
  intro inst cert
  change CanDecode P.σ.beta (fun i b => (d.probe i b).map Int.cast) P.star
    (testProj p P.s q P.σ.a) (fun i j mask => (fr p).frame (mask * central P.s (y w A i j)))
  intro mask
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  have hr := mul_le_mul_of_nonneg_right (Assembly.radius P.s_hi f)
    (by positivity : 0 ≤ (p : ℝ) ^ (P.s - 1))
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol (by positivity) (by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (Assembly.degree f) (by positivity))
    P.star cert (o p) mask
  have ha := P.σ.a_le.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  refine ⟨inflate Subtype.val (Aperture.embed ha) F, ?_⟩
  intro i Q J hJ hQ
  constructor
  · refine (readJets (fr p) P.σ.a_pos.le ha hr (centers P.s A w.z mask i) F _ 0 Q J hJ hQ
      (hdiff i true)).trans ?_
    exact Matrix.kronecker_zero _
  · rintro rfl
    exact readJets (fr p) P.σ.a_pos.le ha hr _ F _ _ Q J hJ hQ hid

/-- Height of a signed encoding. -/
private theorem y_bound (signs : ∀ j x, |A j x| = 1) (i j) {h : ℝ}
    (hh : ∀ x, |(w.z i x : ℝ)| ≤ exp h) :
    |(y w A i j : ℝ)| ≤ exp (P.σ.n + h) := by
  have hn : card w.Axis ≤ P.σ.n :=
    w.card_le_Q.trans (Nat.le_of_dvd P.σ.n_pos ((dvd_pow_self _ (by decide)).trans w.n_mult))
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(A j x : ℝ) * w.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : w.Axis, exp h := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs, signs, Int.cast_one, one_mul]
      exact hh x
    _ = (card w.Axis : ℝ) * exp h := by simp
    _ ≤ _ := by
      rw [exp_add]
      refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hn).trans ?_) (exp_pos _).le
      exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

private theorem exp_target : P.σ.n + 2 * P.H / P.K ≤ 3 * P.H / P.K := by
  scl only [P.σ.hS, P.K_lo, P.n_lo, P.H_lo]

private theorem exp_helper :
    P.σ.n + exp (-390 * P.X) * P.H ≤ exp (-388 * P.X) * P.H := by
  scl unfold [ProbeParameters.X, Scale.B] only [P.σ.hS, P.K_lo, P.n_lo, P.H_lo]

section

variable {W : PacketSys (G P.s ℤ)} {z : Fin P.σ.N → Fin P.σ.n → ℤ} (net : Network P T W z)

private def R (i : Fin P.σ.N) (j : Fin P.σ.n) : Matrix net.D net.D ℤ := net.leg i j * net.via

private theorem R_small (i j y x) :
    |(R net i j y x : ℝ)| ≤ exp (P.σ.zeta * height P T i / 4 / P.σ.n) :=
  (((net.leg_good i j).row.mul (net.via_good i).row).mono (by apply le_of_eq; ring)).entry_le y x

open Classical in
/-- Compose the legs. -/
private def stage (d : Probes P T) : Stage P T where
  toProbes := d
  D := net.D
  Minus := Box P.s net.start
  Plus := Box P.s net.hub
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.size_minus
  size_plus := net.size_plus
  R := R net
  det_ne j := by
    rw [R, Matrix.det_mul]
    exact mul_ne_zero (net.leg_good P.star j).det_ne (net.via_good P.star).det_ne
  small_R j y x := by simpa only [height, ite_eq_left] using R_small net P.star j y x
  tiny_R i hi j y x := by
    refine (R_small net i j y x).trans (exp_le_exp.mpr ?_)
    rw [height, ite_eq_right hi]
    scl unfold [Scale.zeta, ProbeParameters.X, Scale.B] only [P.σ.hS, P.n_lo, P.H_lo]
  sim_R i hi j := by simp only [R, red_mul, net.leg_cong i hi]

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

/-- Split transport errors. -/
private theorem split :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Cost.HasSplit P.σ.lam P.σ.kappa P.σ.B
        (fun i j => discrepancy
          ((W p).F ∘ (fun x => (net.minus x).val))
          ((W p).F ∘ (fun x => (net.plus x).val * central P.s (z i j)))
          (red p (R net i j))) := by
  filter_upwards [(net.via_good P.star).eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (net.leg_good i j).eventually_leaks] with p hv hl
  intro inst j
  let mid := (W p).F ∘ (fun x => (net.plus x).val)
  let δ := discrepancy ((W p).F ∘ (fun x => (net.minus x).val)) mid (red p net.via)
  let δ' (i : Fin P.σ.N) := discrepancy mid
    ((W p).F ∘ (fun x => (net.plus x).val * central P.s (z i j)))
    (red p (net.leg i j))
  let L (i : Fin P.σ.N) := red p (net.leg i j) ⊗ₖ (1 : Matrix (W p).V (W p).V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (red p net.via ⊗ₖ (1 : Matrix (W p).B (W p).B (ZMod p)))),
    ?_, ?_, ?_⟩
  · intro i
    simp only [R, red_mul]
    exact discrepancy_mul _ mid _ _ _
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (Cost.vcat L * δ)
    exact LowRank.mul_left (@hv inst) _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (hl i j) _

end

/-- The network theorem implies the one-target obstruction. -/
public theorem probe_obstruction_of_networks (networks : PrimeTransport.NetworksExist) :
    ProbeObstruction := by
  intro P w probes
  obtain ⟨A, signs, moments⟩ :=
    Polar.signs w.Q w.two_le_Q w.power_two w.Axis P.σ.n w.card_le_Q w.n_mult

  -- Choose compatible sizes.
  obtain ⟨v, nets⟩ := networks P
  have joint := eventually_fit P.σ ((eventually_ge_atTop (P.s ^ 3)).and nets)
  obtain ⟨u, probes⟩ := probes
  obtain ⟨T, ⟨d, hr, hc, certs⟩, ⟨q, f, hq, make⟩, bad⟩ :=
    (probes.and_eventually (joint.and (eventually_undecodable P u (2*v)))).exists

  -- Packets and network.
  obtain ⟨W, strong, decode⟩ := packets w A moments f hq d
  have cong (i) (hi : i ≠ P.star) j : (P.prime i : ℤ)^P.s ∣ y w A P.star j - y w A i j := by
    rw [dvd_sub_comm, y, y, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun x _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (w.sim i hi x) _)
  obtain ⟨net, sz⟩ := make T W (y w A) f.lo f.hi strong
    (fun j => (y_bound w A signs _ j w.small).trans (exp_le_exp.mpr exp_target))
    (fun i hi j => (y_bound w A signs i j (w.tiny i hi)).trans (exp_le_exp.mpr exp_helper))
    cong
  refine bad (stage net d) hr hc ?_ ?_
  · rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left f.q_le v)

  -- Residue evidence at certificate primes.
  obtain ⟨e, size⟩ := packet_size strong
  refine ⟨e, (certs.and_eventually (size.and (decode.and (split net)))).mono ?_⟩
  rintro p ⟨⟨inst, cert⟩, small, dec, spl⟩
  let witness : (stage net d).Residue p := {
    V := (W p).V
    B := (W p).B
    aspect := packet_aspect P.s_hi (strong p)
    «π» := (W p).π
    Fminus := fun m => (W p).F (Box.val m)
    Fplus := fun i j m => (W p).F (Box.val m * central P.s (y w A i j))
    proj_minus := fun _ => (W p).left_inv _
    proj_plus := fun _ _ _ => (W p).left_inv _
    split := spl
    decode := fun mask => dec cert (Box.val ∘ mask)
  }
  exact ⟨inst, witness, small⟩

end OAI.NumberTheory.EffectiveVojta.Obstruction
