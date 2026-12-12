module

public import OAI.NumberTheory.ABC.Effective.Criterion
public import OAI.NumberTheory.ABC.Effective.Fold.Network
public import OAI.NumberTheory.ABC.Effective.Price.Obstruction
import OAI.NumberTheory.ABC.Effective.Bounds
import OAI.NumberTheory.ABC.Assembly.Decode
import OAI.NumberTheory.ABC.Assembly.Split
import OAI.NumberTheory.ABC.Polar
import OAI.NumberTheory.ABC.Decoder.Main
import OAI.NumberTheory.ABC.Transport.Good
import OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Assembly

open ABC Decoder Transport ABC.Assembly
open Real

/-! ## Multiplicity parameters -/

private theorem fits (p : Params) : Fits p.σ p.T p.q := by
  have ht : p.σ.gamma * p.σ.n * p.q = (p.T : ℝ) := by
    simp only [Params.σ, Scale.gamma, Nat.cast_pow]
    exact p.T_eq.symm
  refine ⟨by scl only [p.bounds], ?_, ht.le, ?_⟩
  · exact (Nat.cast_le.mp p.T_lo).trans (Nat.le_self_pow (by decide) _)
  · rw [mul_assoc 2, mul_assoc 2, ht]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)

/-! ## Channels -/

variable {p : Params} {K : Type} [Field K] [NumberField K]
variable (e : Example p K)
variable (A : Fin p.σ.n → e.Axis → ℤ)

private theorem signs :
    ∃ A : Fin p.σ.n → e.Axis → ℤ, (∀ j x, |A j x| = 1) ∧ Polar.Moments A := by
  refine Polar.signs p.Q p.two_le_Q ?_ _ _ e.axis_bound ?_
  · obtain ⟨l, hl⟩ := p.k_pow
    exact ⟨l * 3, by rw [Params.Q, hl, pow_mul]⟩
  · exact dvd_of_eq (pow_mul _ _ _).symm

/-- Signed input encoding. -/
private def y (i : p.Label) (j : Fin p.σ.n) := ∑ x, A j x * e.z i x

private theorem y_le (sgn : ∀ j x, |A j x| = 1)
    (i : p.Label) {a : ℝ} (hz : ∀ x, |(e.z i x : ℝ)| ≤ exp a) (j : Fin p.σ.n) :
    |(y e A i j : ℝ)| ≤ p.Q * exp a := by
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(A j x : ℝ) * e.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : e.Axis, exp a := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs, sgn, Int.cast_one, one_mul]
      exact hz _
    _ = Fintype.card e.Axis * exp a := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.axis_bound) (exp_pos _).le

variable {P : PacketSys (G p.s ℤ)}

private theorem network (fold : Fold.SimultaneousTransport) (sgn : ∀ j x, |A j x| = 1)
    (strong : P.Strong p.σ.a p.q) :
    Nonempty (Fold.Network p P (y e A)) := by
  apply fold _ _ _ strong
  · intro j
    apply (y_le e A sgn _ e.z_none j).trans
    scl only [p.bounds]
  · intro ℓ j
    apply (y_le e A sgn _ (e.z_some ℓ) j).trans
    scl only [p.bounds]
  · intro ℓ j
    rw [y, y, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro x _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (e.z_congr ℓ x) _

/-! ## Price data -/

variable {e A}
variable (net : Fold.Network p P (y e A))

open Classical in
private def data : Cost.Data K p.σ p.Label where
  toLooseProbeData := e.toLooseProbeData
  D := net.D
  Minus := Box p.s net.start
  Plus := Box p.s net.hub
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := net.size_minus
  size_plus := net.size_plus
  R i j := net.leg i j * net.via
  det_ne i j := ((net.via_good i).trans (net.leg_good i j)).det_ne
  small i j row col := by
    rw [e.controlled.height]
    refine (((net.via_good i).trans (net.leg_good i j)).row.mono ?_).entry_le row col
    exact le_of_eq (by ring)

private theorem decodable (mom : Polar.Moments A)
    (strong : P.Strong p.σ.a p.q)
    (robust : ∀ (l : ℕ) [Fact l.Prime], (P l).Robust p.σ.a p.q)
    (f : Fin p.σ.N → p.Label) :
    ((data net).restrict f).Decodable := by
  have hs : (p.s : ℝ) ≤ p.σ.S := le_rfl
  obtain ⟨b, size⟩ := packet_size strong
  have decode := masked_decode Polar.polar hs (fits p) mom P robust (Box.val (L := net.hub))
  have decomp := split_of_composition (net.via_good none) (fun i => net.leg_good (f i))
  refine ⟨b, (e.cert.and_eventually (size.and (decode.and decomp))).mono ?_⟩
  rintro l ⟨⟨inst, red, cert⟩, sz, dec, split⟩
  let witness : ((data net).restrict f).Residue l := {
    red
    V := (P l).V
    B := (P l).B
    aspect := packet_aspect hs (strong l)
    «π» := (P l).π
    Fminus := fun m => (P l).F (Box.val m)
    Fplus := fun i j m => (P l).F (Box.val m * central p.s (y e A (f i) j))
    proj_minus := fun _ => (P l).left_inv _
    proj_plus := fun _ _ _ => (P l).left_inv _
    split := split
    decode := dec (fun i => e.z (f i)) fun target => by
      -- Certificates pull back along f.
      obtain ⟨g, deg, jet, targetJet⟩ := cert (f target)
      exact ⟨g, deg, fun i => jet (f i), targetJet⟩ }
  exact ⟨inst, witness, sz⟩

/-- Deduce the one-target criterion from folding and the price obstruction. -/
public theorem criterion_of_transport (fold : Fold.SimultaneousTransport)
    (price : Price.Obstruction) : Criterion := by
  intro p K _ _ e
  obtain ⟨A, sgn, mom⟩ := signs e
  obtain ⟨P, strong, robust⟩ := Decoder.decoder p.s (by scl only [p.s_lo]) p.σ.a
    p.σ.a_pos p.σ.a_le p.q (by scl only [p.bounds])
  obtain ⟨net⟩ := network e A fold sgn strong
  refine price p (data net) e.controlled net.size ?_ (decodable net mom strong robust)
  intro ℓ j
  change red ℓ (net.leg (some ℓ) j * net.via) = red ℓ (net.leg none j * net.via)
  rw [red_mul, red_mul, net.leg_cong]

end OAI.NumberTheory.ABC.Effective.Assembly
