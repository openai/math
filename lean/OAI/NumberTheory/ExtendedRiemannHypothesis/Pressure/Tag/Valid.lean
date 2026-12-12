module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Good
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Phase
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.PhaseIntegral
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL

/-!
# Semantic invariant of a certificate

We will show a certificate implies validity: whenever paired with a test
signal at a suitable tapped profile, its phase can be inserted into any
good weight, obtaining a balanced weight. This implies even that the new
weight is good, by quantifying over tests also in larger systems.

Here we prove the easy rules (all but maximum, tap, read and two-sided
product).
-/

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K L X Y : Type} [CommRing R] [Field K] {p : ℕ}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y}
  {D : LocalData R K p} {x y z η : Signal R L X} {f g : PL} {n : ℕ}

/-! ## Test signals -/

/-- Suitable for testing a tag n with profile f. -/
def Test (D : LocalData R K p) (T : Bose R L X) (n : ℕ) (f : PL)
    (η : Signal R L X) : Prop :=
  η.Vanishes ∧ ∃ g, T.Tapped η g ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ P, n * D.beta + δ ≤ f P + g (-P)

namespace Test

lemma mono (h : D.Test T n f η) (hle : f ≤ g) : D.Test T n g η := by
  obtain ⟨h0, _, ht, _, hδ, h⟩ := h
  exact ⟨h0, _, ht, _, hδ, fun P => (h P).trans (add_le_add_left (hle P) _)⟩

lemma rename (h : D.Test T n f η) (he : T.Embeds U e) :
    D.Test U n f (Signal.rename e η) := by
  obtain ⟨h0, _, ht, h⟩ := h
  exact ⟨h0.rename _, _, he.tapped ht, h⟩

lemma smul (h : D.Test T n f η) (r : R) : D.Test T n f (r • η) := by
  obtain ⟨h0, _, ht, h⟩ := h
  exact ⟨h0.smul _, _, ht.smul _, h⟩

/-- In testing an affine pair, there's a tap at the same site. -/
lemma of_pair {a : Pair} (h : D.Test T n a.pl η) :
    ∃ b, n * D.beta < a.b + b ∧ T.Taps η ⟨a.site, b⟩ := by
  obtain ⟨_, _, ht, δ, hδ, h⟩ := h
  refine ⟨n * D.beta + δ - a.b, by linarith, ht.2 _ fun P => ?_⟩
  specialize h (-P)
  rw [Pair.pl_apply, Pair.apply_def, inner_neg_right, neg_neg] at h
  rw [Pair.pl_apply, Pair.mk_apply]
  linarith

lemma of_const {c : ℝ} (h : D.Test T n (.const c) η) :
    ∃ d, n * D.beta < c + d ∧ T.Taps η ⟨0, d⟩ := by
  have h' : D.Test T n (Pair.mk 0 c).pl η := h.mono fun _ => by simp
  exact h'.of_pair

lemma mk_const {c d : ℝ} (h0 : η.Vanishes) (ht : T.Taps η ⟨0, d⟩)
    (h : n * D.beta < c + d) : D.Test T n (.const c) η :=
  ⟨h0, _, ht.tapped, _, sub_pos.mpr h, by simp⟩

lemma frob [hp : Fact p.Prime] (h : D.Test T 1 f η)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : D.Test T p g (η ^ p) := by
  obtain ⟨h0, _, ht, δ, hδ, h⟩ := h
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  refine ⟨h0.pow hp.out.ne_zero, _, ht.pow hp.out.pos, _, mul_pos hp' hδ, fun P => ?_⟩
  specialize hfg ((p : ℝ)⁻¹ • P)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hp'.ne'] at hfg
  specialize h ((p : ℝ)⁻¹ • P)
  rw [Nat.cast_one, one_mul] at h
  rw [PL.rescale_apply, smul_neg, div_inv_eq_mul]
  linarith only [hfg, mul_le_mul_of_nonneg_left h hp'.le]

end Test

/-! ## Validity -/

variable [CharZero K] [Finite L]

/-- A signal x with tag n and profile f satisfies the phase conclusion in
all extensions. -/
def Valid (D : LocalData R K p) (T : Bose R L X) (n : ℕ)
    (x : Signal R L X) (f : PL) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : Bose R L Y⦄ ⦃e : X → Y⦄, T.Embeds U e →
    ∀ ⦃η⦄, D.Test U n f η →
      ∀ ⦃w⦄, D.Good U w →
        D.Balanced U (w * D.phase n (Signal.rename e x * η))

namespace Valid

lemma rename (hx : D.Valid T n x f) (he : T.Embeds U e) :
    D.Valid U n (Signal.rename e x) f := by
  intro _ _ _ _ he' _ h _ hw
  rw [Signal.rename_rename]
  exact hx (he.trans he') h hw

/-- Passing from "balanced" to "good" makes validity composable. -/
lemma good [Finite X] (hx : D.Valid T n x f) (hη : D.Test T n f η)
    {w : BoseWeight K L X} (hw : D.Good T w) :
    D.Good T (w * D.phase n (x * η)) := by
  intro _ _ _ _ he _ hi
  rw [map_mul, D.rename_phase n (hη.1.mul_left x), map_mul, mul_right_comm]
  exact hx he (hη.rename he) ((hw.rename he).mul hi)

/-! ## Linear operations -/

lemma mono (hx : D.Valid T n x f) (hle : g ≤ f) : D.Valid T n x g := by
  intro _ _ _ _ he _ hη _ hw
  exact hx he (hη.mono hle) hw

lemma smul (hx : D.Valid T n x f) (r : R) : D.Valid T n (r • x) f := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_smul, smul_mul_assoc, ← mul_smul_comm]
  exact hx he (hη.smul r) hw

lemma add (hx : D.Valid T n x f) (hy : D.Valid T n y g) :
    D.Valid T n (x + y) (f ⊓ g) := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_add, add_mul, D.phase_add n (hη.1.mul_left _) (hη.1.mul_left _), ← mul_assoc]
  exact hy he (hη.mono inf_le_right) ((hx.rename he).good (hη.mono inf_le_left) hw)

/-- One-sided product: test x against y times the given test signal. -/
lemma mul {c : ℝ} (hx : D.Valid T n x (.const c)) (hy : T.Taps y 0) :
    D.Valid T n (x * y) (.const c) := by
  intro _ _ _ _ he _ hη _ hw
  obtain ⟨d, hd, ht⟩ := hη.of_const
  rw [map_mul, mul_assoc]
  refine hx he (.mk_const (hη.1.mul_left _) ?_ hd) hw
  simpa using Bose.Taps.mul (a := 0) (he.taps hy) ht

/-! ## Arithmetic rules -/

variable [Fact p.Prime]

lemma bottom : D.Valid T 0 x f := by
  intro _ _ _ _ _ _ hη _ hw
  exact (hw.mul (D.integral_phase_unscaled (hη.1.mul_left _))).balanced

lemma dvd (hx : (p : Signal R L X) ∣ x) (hn : n ≤ p) : D.Valid T n x f := by
  intro _ _ _ e _ η hη _ hw
  refine (hw.mul (D.integral_phase_divisible hn (hη.1.mul_left _) ?_)).balanced
  apply dvd_mul_of_dvd_left _ η
  simpa using map_dvd (Signal.rename e) hx

/-- Frobenius reduction.

By divisibility we get validity at tag p on the actual p-th power, not
just on the read signal z. Test with η^p. The ratio between the desired
phase and the resulting phase is integral by Dwork. -/
lemma frob (hz : D.Valid T p z g) (hd : (p : Signal R L X) ∣ x ^ p - z)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : D.Valid T 1 x f := by
  have hx : D.Valid T p (x ^ p) g := by
    rw [← sub_add_cancel (x ^ p) z]
    exact ((dvd hd le_rfl).add hz).mono (le_inf le_rfl le_rfl)
  intro _ _ _ e he _ hη w hw
  have h0 := hη.1.mul_left (Signal.rename e x)
  have h := hx he (hη.frob hfg) (hw.mul (D.integral_phase_frob h0))
  rw [map_pow, ← mul_pow, ← mul_assoc w, mul_right_comm, mul_assoc,
    D.phase_mul_neg p (h0.pow (Fact.out : p.Prime).ne_zero), mul_one] at h
  exact h

end Valid
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
