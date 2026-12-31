module

public import OAI.AlgebraicGeometry.Langlands.Betti.Blade.Polarize
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
A positive definite form admits normalized coordinates. We pick frames
depending smoothly on the form, by Gram-Schmidt.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade
open scoped ComplexConjugate ComplexOrder ContDiff

variable {n : ℕ}

private def factor (z : ℂ) : ℂ := ↑((√z.re)⁻¹)

private lemma cdFactor {z : ℂ} (h : 0 < z) : ContDiffAt ℝ ∞ factor z := by
  have hr : 0 < z.re := (Complex.lt_def.mp h).1
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    ((Complex.reCLM.contDiff.contDiffAt.sqrt hr.ne').inv (Real.sqrt_pos.2 hr).ne')

private lemma factor_spec {z : ℂ} (h : 0 < z) :
    conj (factor z) * (factor z * z) = 1 := by
  obtain ⟨hr,hi⟩ := Complex.lt_def.mp h
  have r : 0 < z.re := hr
  have e : (z.re : ℂ) = z := Complex.ext rfl hi
  rw [factor, Complex.conj_ofReal, ← mul_assoc, ← sq, ← Complex.ofReal_pow,
    inv_pow, Real.sq_sqrt r.le, Complex.ofReal_inv, e, inv_mul_cancel₀ h.ne']

private structure GS (s : Finset (Fin n)) (a : Blade n) (b : Fin n → V n) : Prop where
  coord (i j) : j ∉ s → b i j = if i = j then 1 else 0
  gram (i) : i ∈ s → ∀ j, pair (b i) (b j) a = if i = j then 1 else 0

private def nextVec (a : Blade n) (u : V n) := factor (pair u u a) • u

private def step (k : Fin n) (a : Blade n) (b : Fin n → V n) (i : Fin n) : V n :=
  let e := nextVec a (b k)
  if i = k then e else b i - pair e (b i) a • e

section
variable {s : Finset (Fin n)} {k : Fin n} (hk : k ∉ s)
    {a : Blade n} (ha : Positive a)
    {b : Fin n → V n}
include hk ha

private lemma gs_pos (hb : GS s a b) : 0 < pair (b k) (b k) a := by
  rw [pair_self]
  apply ha.pos
  intro h
  simpa [h] using hb.coord k k hk

private lemma gs_step (hb : GS s a b) : GS (insert k s) a (step k a b) := by
  let e := nextVec a (b k)
  have one : pair e e a = 1 := by
    unfold e
    rw [nextVec, pair_smul_left, pair_smul]
    exact factor_spec (gs_pos hk ha hb)
  have eqn (i) : step k a b i = if i = k then e else b i - pair e (b i) a • e := rfl
  constructor
  · intro i j hj
    obtain ⟨hne,hj⟩ : j ≠ k ∧ j ∉ s := by simpa using hj
    have he : e j = 0 := by simp [e, nextVec, hb.coord k j hj, Ne.symm hne]
    rw [eqn]
    split
    · subst i; rw [he, ite_eq_right (Ne.symm hne)]
    · simp [he, hb.coord i j hj]
  · intro i hi j
    rw [eqn, eqn]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [ite_eq_left rfl]
      split
      · subst j; rwa [ite_eq_left rfl]
      · rename_i hne
        rw [pair_sub, pair_smul, one, mul_one, sub_self, ite_eq_right (Ne.symm hne)]
    · have hne : i ≠ k := ne_of_mem_of_not_mem hi hk
      have he : pair (b i) e a = 0 := by
        simp [e, nextVec, pair_smul, hb.gram i hi k, hne]
      have he' : pair e (b i) a = 0 := by rw [← ha.pair_conj, he, map_zero]
      rw [ite_eq_right hne, he', zero_smul, sub_zero]
      split
      · subst j; rwa [ite_eq_right hne]
      · rw [pair_sub, pair_smul, he, mul_zero, sub_zero, hb.gram i hi j]
end

private lemma gs_exists (s : Finset (Fin n)) :
    ∃ b : Blade n → Fin n → V n, ∀ a, Positive a →
      GS s a (b a) ∧ ∀ i, ContDiffAt ℝ ∞ (fun y => b y i) a := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => unitVec, fun a _ => ⟨⟨?_, by simp⟩, fun _ => contDiffAt_const⟩⟩
    simp [unitVec, Pi.single_apply, eq_comm]
  | @insert k s hk ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨fun a => step k a (b a), fun a ha => ?_⟩
    obtain ⟨hb,cd⟩ := h a ha
    refine ⟨gs_step hk ha hb, fun i => ?_⟩
    have he : ContDiffAt ℝ ∞ (fun y => nextVec y (b y k)) a :=
      ((cdFactor (gs_pos hk ha hb)).comp (f := fun y => pair (b y k) (b y k) y) a
        (cdPair (cd k) (cd k) contDiffAt_id)).smul (cd k)
    by_cases hi : i = k
    · simpa only [step, ite_eq_left hi]
    · simp only [step, ite_eq_right hi]
      exact (cd i).sub ((cdPair he (cd i) contDiffAt_id).smul he)

private lemma frame_exists (n : ℕ) :
    ∃ f : Blade n → V n →L[ℂ] V n, ∀ a, Positive a →
      cPull (f a) a = euclid n ∧ ContDiffAt ℝ ∞ f a := by
  obtain ⟨b,h⟩ := gs_exists (n := n) Finset.univ
  let r (i : Fin n) :=
    ContinuousLinearMap.smulRightL ℂ (V n) (V n) (.proj i)
  let f (a : Blade n) := ∑ i, r i (b a i)
  refine ⟨f, fun a ha => ?_⟩
  obtain ⟨hb,cd⟩ := h a ha
  constructor
  · have hu (j) : f a (unitVec j) = b a j := by
      rw [show f a = ∑ i, r i (b a i) from rfl, sum_apply]
      change ∑ i, unitVec j i • b a i = _
      simp [unitVec, Pi.single_apply]
    calc
      _ = _ := (recover (cPull (f a) a) (pull_mem_band ha.mixed (f a))).symm
      _ = euclid n := by
        conv_rhs => rw [← recover _ (euclid_positive n).mixed]
        simp only [pair_pull, hu, pair_euclid_unitVec,
          hb.gram _ (Finset.mem_univ _)]
  · exact ContDiffAt.sum fun i _ => cdLinC (r i).toLinearMap (cd i)

lemma diag_zero (a : Blade n) : diag 0 a = 0 := by rw [← pair_self, pair_zero]

lemma injective_of_positive_pull {m} {L : V m →L[ℂ] V n} {a : Blade n}
    (h : Positive (cPull L a)) : Function.Injective L := by
  apply (injective_iff_map_eq_zero L).mpr
  intro v hv
  by_contra hne
  have hp := h.pos v hne
  rw [diag_pull, hv, diag_zero] at hp
  exact hp.false

lemma iso_of_normal {L : V n →L[ℂ] V n} {a : Blade n}
    (h : cPull L a = euclid n) : L.IsInvertible := by
  have hi : Function.Injective L.toLinearMap :=
    injective_of_positive_pull (h.symm ▸ euclid_positive n)
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩)
    |>.toContinuousLinearEquiv, rfl⟩

@[no_expose]
def frame : Blade n → V n →L[ℂ] V n := (frame_exists n).choose

abbrev unframe (a : Blade n) := (frame a).inverse

namespace Positive
variable {a : Blade n} (ha : Positive a)
include ha

lemma frame_norm : cPull (frame a) a = euclid n :=
  ((frame_exists n).choose_spec a ha).1

lemma frame_iso : (frame a).IsInvertible := iso_of_normal ha.frame_norm

lemma unframe_pull (b) : cPull (unframe a) (cPull (frame a) b) = b :=
  cPull_cancel _ _ ha.frame_iso.self_apply_inverse b

lemma frame_pull (b) : cPull (frame a) (cPull (unframe a) b) = b :=
  cPull_cancel _ _ ha.frame_iso.inverse_apply_self b

lemma unframe_norm : cPull (unframe a) (euclid n) = a := by
  rw [← ha.frame_norm, ha.unframe_pull]

lemma cd_frame : ContDiffAt ℝ ∞ frame a :=
  ((frame_exists n).choose_spec a ha).2

lemma cd_unframe : ContDiffAt ℝ ∞ unframe a :=
  (ha.frame_iso.contDiffAt_map_inverse.restrict_scalars ℝ).comp a ha.cd_frame

end Positive
end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
