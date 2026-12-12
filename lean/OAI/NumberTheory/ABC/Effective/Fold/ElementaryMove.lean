module

public import OAI.NumberTheory.ABC.Effective.Fold.Encoding
public import OAI.NumberTheory.ABC.Decoder.PacketStrong
import OAI.NumberTheory.ABC.Effective.Fold.SmallMasks
import OAI.NumberTheory.ABC.Effective.Bounds
import OAI.NumberTheory.ABC.Transport.HermiteMain
import OAI.NumberTheory.ABC.Decoder.Group
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# The folded elementary move

Our padding approach to §9 is described at `Fold.Encoding`. Here we
show that the foldable-ride requirement with that encoding permits elementary
moves (`Pad.canMove`).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

/-- Height allowance for one elementary move in the original scenario. -/
def cost (m ν : ℕ) (t : ℤ) : ℝ := 10 * m * ν * log (2 + m + |(t : ℝ)|)

/-- Use the original shift and its least residues. -/
def shift (t : ℤ) : p.Label → ℤ
  | none => t
  | some ℓ => t % (ℓ.val ^ p.s : ℕ)

/-- Cost and node bound for folded moves. In the product of the node
and multiplicity bounds one power of `σ` cancels. -/
structure Affordable (p : Params) (m ν : ℕ) : Prop where
  small : (m : ℝ) ≤ exp (p.X ^ 2)
  budget (t : ℤ) (ℓ : p.primes) : cost m ν (shift t (some ℓ)) ≤ p.q * p.X ^ 570

lemma affordable (hσ : 1 / p.X ^ 510 ≤ σ) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / σ ^ 2)
    (hν : (ν : ℝ) ≤ σ * p.q) : Affordable p m ν := by
  have sx := p.s_le_k.trans p.k_le_X
  have small : (m : ℝ) ≤ exp (p.X ^ 2) := by scl only [sx, p.s_lo, hσ, hm]
  refine ⟨small, fun t ℓ => ?_⟩
  have sh : |(shift t (some ℓ) : ℝ)| ≤ exp (p.X ^ 2) := p.small_mod ..
  scl unfold [cost] only [sx, p.s_lo, hσ, hm, hν, sh]

lemma shift_zero (i : p.Label) : shift 0 i = 0 := by cases i <;> simp [shift]

lemma shift_red (t : ℤ) (ℓ : p.primes) :
    (shift t (some ℓ) : ZMod ℓ) = t := by
  -- reducing mod ℓ^s preserves mod ℓ
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
  exact dvd_trans (b := ((ℓ.val ^ p.s : ℕ) : ℤ))
    (by exact_mod_cast dvd_pow_self ℓ.val (NeZero.ne p.s))
    (by unfold shift; exact Int.dvd_self_sub_emod ..)

/-- Representatives of masks at one node. -/
def node (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) (j : Slot m ν) (i : p.Label) :
    G p.s ℤ :=
  rep g i * simple k (shift t i + j.1.val)

lemma fits_node (A : Affordable p m ν) (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) (j : Slot m ν) :
    FitsLabel (node g k t j) := by
  intro ℓ
  refine ⟨?_, ?_⟩
  · unfold node
    have hj : (j.1.val : ℝ) ≤ exp (p.X ^ 2) :=
      (Nat.cast_le.mpr j.1.isLt.le).trans A.small
    have ht : |(shift t (some ℓ) : ℝ)| ≤ exp (p.X ^ 2) := p.small_mod ..
    have sx := p.s_le_k.trans p.k_le_X
    have bound : |((shift t (some ℓ) + (j.1.val : ℤ) : ℤ) : ℝ)| ≤ exp (p.X ^ 3) := by
      push_cast
      refine (abs_add_le ..).trans ?_
      scl only [hj, ht, sx, p.s_lo]
    refine ((p.tiny_reduce ℓ g).mul (Tiny.simple k (pow_nonneg p.X_pos.le _) bound)).mono ?_
    scl only [sx, p.s_lo]
  · simp only [node, shift, rep, map_mul, reduceHom_reduce, reduceHom_simple, Int.cast_add,
      ZMod.intCast_mod]

variable (b : Pad p P L) (str : P.Strong p.σ.a p.q)
  (fit : Fits p.s p.σ.a σ p.q m ν) (A : Affordable p m ν)
include str fit A

local notation "baseLeak" => 10 * (p.s : ℝ) ^ 3 * σ / p.σ.a
local notation "totalLeak" => baseLeak + 1 / p.X ^ 40
local notation "moveCost(" t ")" => labelCost (cost m ν t) (p.q * p.X ^ 600)

/-- Hermite matrix in each scenario, congruent to the original because determined mod
`ℓ` by the shift mod `ℓ`. This already gives the required transport between the
lists defined with the `node` representatives. -/
lemma raw (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) :
    FamilyTrip P Subtype.val
      (fun i (j : Slot m ν) => node g k 0 j i)
      (fun i j => node g k t j i)
      (labelCost (cost m ν t) (p.q * p.X ^ 570)) baseLeak := by
  refine ⟨fun i => matrix (shift t i), fun i => ?_, fun ℓ => ?_⟩
  · simp only [node, shift_zero, zero_add]
    refine (fit.good P str k (rep g i) _).mono ?_ le_rfl
    cases i with
    | none => exact le_rfl
    | some ℓ => exact A.budget t ℓ
  · simp only [red, matrix_map]
    simp only [Int.coe_castRingHom, shift_red]
    rfl

/-- Insert pad, repair to the canonical representatives at both ends. -/
lemma padded (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) :
    FamilyTrip P Subtype.val
      (fun i (jb : Slot m ν × b.I) => b.enc i (node g k 0 jb.1 none) jb.2)
      (fun i jb => b.enc i (node g k t jb.1 none) jb.2)
      moveCost(t) totalLeak := by
  let dst (t : ℤ) (i : p.Label) (jb : Slot m ν × b.I) := b.mask jb.2 * node g k t jb.1 i
  have along : FamilyTrip P Subtype.val (dst 0) (dst t)
      (labelCost (cost m ν t) (p.q * p.X ^ 570)) baseLeak :=
    .batch_right fun v =>
      (raw str fit A g k t).leftTranslate (fun _ => b.mask v)
  refine FamilyTrip.mono
    (.trans (.batch fun j => b.of_enc (fits_node A g k 0 j))
      (along.trans (.batch fun j => b.to_enc (fits_node A g k t j))))
    ?_ ?_
  · rintro (_ | ℓ)
    · simp
    · simp only [Pi.add_apply, labelCost_some]
      scl only [p.s_lo, p.s_le_k.trans p.k_le_X]
  · -- Include the leakage from both repairs.
    rw [add_left_comm]
    gcongr
    scl only [p.s_lo, p.s_le_k.trans p.k_le_X]

lemma move (k : Fin p.s) (g : G p.s ℤ) (t : ℤ) :
    b.routing.ride
      (fun j : Slot m ν => g * simple k (j.1.val : ℤ))
      (fun j => g * simple k (t + j.1.val))
      moveCost(t) totalLeak := by
  have hx := p.X_pos
  refine ⟨Ride.mono ⟨⟨_, fit.good P str k g t⟩, ⟨matrix (-t), ?_⟩⟩
    le_rfl (le_add_of_nonneg_right (by positivity)), ?_, ?_⟩
  · simpa only [mul_assoc, ← simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg]
      using fit.good P str k (g * simple k t) (-t)
  · intro u
    unfold encode
    simpa only [node, rep, shift, zero_add, mul_assoc]
      using padded b str fit A (u * g) k t
  · intro u
    unfold encode
    simpa only [node, rep, shift, zero_add, cost, mul_assoc, ← simple_add,
      add_neg_cancel_left, Int.cast_neg, abs_neg]
      using padded b str fit A (u * g * simple k t) k (-t)

omit fit A

/-- Padded routing permits the elementary moves. -/
public theorem canMove : CanMove p b.routing := by
  intro σ hσ hσ'
  have hs : 2 ≤ p.s := by exact_mod_cast (le_trans (by norm_num) p.s_lo : (2 : ℝ) ≤ p.s)
  have ha : 0 < p.σ.a ∧ p.σ.a ≤ 1 / 4 := by
    change 0 < 1 / (p.s : ℝ) ^ 7 ∧ 1 / (p.s : ℝ) ^ 7 ≤ 1 / 4
    constructor <;> scl only [p.s_lo]
  have hq : (p.s : ℝ) ^ 3 ≤ σ * p.q := by
    scl only [p.q_lo, p.H_eq, p.s_lo, p.s_le_k.trans p.k_le_X, hσ]
  have hσ₀ := lt_of_lt_of_le (one_div_pos.mpr (pow_pos p.X_pos _)) hσ
  obtain ⟨m, ν, mp, νp, hm, fit⟩ := choose_parameters hs ha.1 ha.2 hσ₀ hσ' hq
  exact ⟨m, ν, mp, νp, hm, fit.many, b.move str fit (affordable hσ hm fit.many)⟩

end OAI.NumberTheory.ABC.Effective.Fold.Pad
