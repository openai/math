module

public import OAI.ArithmeticGeometry.Langlands.Adic.Drift
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.PadicLocalField
import OAI.NumberTheory.Langlands.ResidueGalSurjective
import OAI.NumberTheory.Langlands.PadicIndices
import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius-degree criterion for sharp proximity

If a tilt motion is a Frobenius power on finite fields, a Galois
element close to it (on sharp lifts) has corresponding degree.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

local notation "C♭" => Tilt p (Cp p)

lemma periodic_lift {x : Cp p} {n : ℕ} (hn : 0 < n) (hx : x ^ p ^ n = x) :
    ∃ a : C♭, a ^ p ^ n = a ∧ a.sharp = x := by
  let z (i : ℕ) := x ^ ((p ^ (n - 1)) ^ i)
  have hr (i : ℕ) : z (i + 1) ^ p = z i := by
    unfold z
    rw [← pow_mul, pow_succ', mul_right_comm, ← pow_succ,
      Nat.sub_add_cancel hn, pow_mul, hx]
  let a : C♭ := ⟨z, hr⟩
  refine ⟨a, Tilt.ext fun i => ?_, ?_⟩
  · rw [Tilt.val_pow]
    change z i ^ _ = z i
    unfold z
    rw [pow_right_comm, hx]
  · change z 0 = _
    simp [z]

/-- Frobenius requirement only on the constant subfield. -/
def FiniteFrob (y : C♭ →+* C♭) (j : ℕ) : Prop :=
  ∀ (a : C♭) (n : ℕ), 0 < n → a ^ p ^ n = a → y a = a ^ p ^ j

lemma SharpClose.frob {y : C♭ →+* C♭} {g D} (hc : SharpClose y g D)
    {j} (hy : FiniteFrob y j)
    {x : Cp p} {n : ℕ} (hn : 0 < n) (hx : x ^ p ^ n = x) :
    Deep p (g • x - x ^ p ^ j) D := by
  obtain ⟨a, ha, rfl⟩ := periodic_lift hn hx
  have := hc.residue a n hn hx
  rw [hy a n hn ha, map_pow] at this
  exact this.symm

open IntermediateField

private lemma finite_periodic (K : Type) [Field K] [Finite K]
    {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x : L) :
    ∃ n : ℕ, 0 < n ∧ x ^ Nat.card K ^ n = x := by
  let M := K⟮x⟯
  have : FiniteDimensional K M := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite M := Module.finite_of_finite K
  let := Fintype.ofFinite M
  refine ⟨Module.finrank K M, Module.finrank_pos, ?_⟩
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card]
  exact congrArg Subtype.val (FiniteField.pow_card (⟨x, mem_adjoin_simple_self K x⟩ : M))

lemma SharpClose.degree {y : C♭ →+* C♭} {g D} (hc : SharpClose y g D)
    {j} (hy : FiniteFrob y j) (hD : 0 < D) :
    AbsGal.degree ℚ_[p] g = Multiplicative.ofAdd (j : ZHat) := by
  apply ZHat.frob_injective (resField ℚ_[p]) (resField (QpBar p))
  rw [ZHat.frob_natCast, ← residueGal_eq_frob]
  apply AlgEquiv.ext
  intro x
  have hcard : Nat.card (resField ℚ_[p]) = p := resCard_padic _
  rw [finiteFrob_pow_apply, hcard]
  obtain ⟨n, hn, hx⟩ := finite_periodic (resField ℚ_[p]) x
  rw [hcard] at hx
  let a := teich (QpBar p) x
  have ha : a ^ p ^ n = a := by unfold a; rw [← map_pow, hx]
  have hb : algebraMap _ (Cp p) a.val ^ p ^ n = algebraMap _ (Cp p) a.val := by
    rw [← map_pow]
    exact congrArg (fun b => algebraMap _ (Cp p) b.val) ha
  have h := (hc.frob hy hn hb).norm_le
  rw [Cp.smul_algebraMap, ← map_pow, ← map_sub, norm_algebraMap'] at h
  rw [← show IsLocalRing.residue _ a = x from residue_teich x, residueGal_residue, ← map_pow,
    integers.residue_eq, dist_eq_norm, integers.coe_gal]
  exact h.trans_lt ((pRad_lt_pRad.mpr hD).trans_eq (pRad_zero _))

lemma cp_residue {g : Gp p} {j : ℕ}
    (h : AbsGal.degree ℚ_[p] g = Multiplicative.ofAdd (j : ZHat))
    {a : Cp p} (ha : ‖a‖ ≤ 1) : ‖g • a - a ^ p ^ j‖ < 1 := by
  have hc : Continuous (fun a : Cp p => g • a - a ^ p ^ j) :=
    (continuous_const.smul continuous_id').sub (continuous_id'.pow _)
  revert ha
  refine (Cp.denseRange p).induction_on a ?_ ?_
  · simpa only [Set.preimage, Metric.closedBall, Metric.ball, dist_zero_right,
      imp_iff_not_or] using!
      (IsUltrametricDist.isOpen_closedBall (0 : Cp p) one_ne_zero).isClosed_compl.union
        ((IsUltrametricDist.isClosed_ball 0 1).preimage hc)
  intro x hx
  rw [norm_algebraMap'] at hx
  have t := residueGal_residue ℚ_[p] (QpBar p) g ⟨x, hx⟩
  have hcard : Nat.card (resField ℚ_[p]) = p := resCard_padic _
  rw [residueGal_eq_frob, h, ZHat.frob_natCast, finiteFrob_pow_apply, hcard, ← map_pow,
    eq_comm, integers.residue_eq, dist_eq_norm, integers.coe_gal] at t
  rw [Cp.smul_algebraMap, ← map_pow, ← map_sub, norm_algebraMap']
  exact t

namespace Drift

lemma finiteFrob (d : Drift p) (x : d.T.X) (j : ℕ) :
    FiniteFrob (d.twist x j) j := by
  intro a n hn ha
  rw [twist_apply, d.fixed x a n hn ha]

variable {d : Drift p}

lemma Match.degree {x j g D} (h : d.Match x j g D) (hD : 0 < D) :
    AbsGal.degree ℚ_[p] g = Multiplicative.ofAdd (j : ZHat) :=
  h.close.degree (d.finiteFrob _ _) hD

lemma Match.residue {x j g D} (h : d.Match x j g D) (hD : 0 < D)
    {a : Cp p} (ha : ‖a‖ ≤ 1) : ‖g • a - a ^ p ^ j‖ < 1 :=
  cp_residue (h.degree hD) ha

lemma Trial.degree_c (t : d.Trial) :
    AbsGal.degree ℚ_[p] t.gc = Multiplicative.ofAdd (t.dc : ZHat) :=
  t.match_c.degree t.contact_pos

lemma Trial.degree_t (t : d.Trial) (x : t.U) :
    AbsGal.degree ℚ_[p] (t.gt x) = Multiplicative.ofAdd (t.dt : ZHat) :=
  (t.match_t x).degree t.contact_pos

end Drift

end OAI.ArithmeticGeometry.Langlands.Adic
