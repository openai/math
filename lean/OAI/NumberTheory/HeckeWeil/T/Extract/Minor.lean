module
public import OAI.NumberTheory.HeckeWeil.T.Core.Continuous
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Extract
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor

/-!
# Minorizing a soft price

Adapted from OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Minorant, abstracting the extraction step.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft logBot scaleBot)
open Filter
open scoped Classical

variable {E K : Type} [Field K]

/-- Soft triangle inequality, all sites. -/
def Soft (w : ℝ) (p : Book E K) : Prop :=
  ∀ {X I : Type} [Finite X] [Fintype I] (L : Layout E X) (T : I → X → K),
    p.val L (∑ i, T i) ≤ soft w (fun i => p.val L (T i))

/-- Constraints to start spectralization. -/
structure Shape (p : Book E K) (w : ℝ) : Prop where
  pos : 0 < w
  soft : Soft w p
  unit : p.val (Layout.subsingle E Unit) 1 = 0
  pull {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
      (f : Y ≃ X) (hf : M.Local L f) (T) :
    p.val M (T ∘ f) ≤ p.val L T
  submul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    p.val (L.prod M) (tmul T U) ≤ p.val L T + p.val M U

/-- Spectralized minorant that respects contextual inequalities. -/
structure Minor (p : Book E K) (w : ℝ) (q : Book E K) : Prop where
  soft : Soft w q
  unit : q.val (Layout.subsingle E Unit) 1 = 0
  le {X : Type} [Finite X] (L : Layout E X) (T) : q.val L T ≤ p.val L T
  mul {X Y : Type} [Finite X] [Finite Y] (L : Layout E X) (M : Layout E Y) (T U) :
    q.val (L.prod M) (tmul T U) = q.val L T + q.val M U
  lift {X Y : Type} [Finite X] [Finite Y] {L : Layout E X} {M : Layout E Y}
      {T U} {a b : WithBot ℝ}
      (h : ∀ {Z : Type} [Finite Z] (N : Layout E Z) (V),
        p.val (L.prod N) (tmul T V) + a ≤ p.val (M.prod N) (tmul U V) + b) :
    q.val L T + a ≤ q.val M U + b

variable {X : Type} [Finite X] {w : ℝ} {p : Book E K}

lemma Soft.zero (hs : Soft w p) (L : Layout E X) : p.val L 0 = ⊥ := by
  simpa using hs L (fun _ : Empty => 0)

open Schanuel.TensorPrice (Obj Raw)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

lemma normOut_zero (w) : normOut w 0 = 1 := by simp [normOut]

lemma normOut_bot (w) : normOut w ⊥ = 0 := by simp [normOut]

lemma normOut_nsmul (w) (n : ℕ) (x) : normOut w (n • x) = normOut w x ^ n := by
  induction n with
  | zero => rw [zero_smul, normOut_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, normOut_add, ih, pow_succ]

theorem Shape.exists_minor (hp : Shape p w) (L : Layout E X) (T : X → K) :
    ∃ q, Minor p w q ∧ ∀ b, q.val L T < b → ∀ᶠ n : ℕ in atTop,
      p.val (L.pow n) (tpow T n) < n • b := by
  have he := normOut_strictMono hp.pos
  have hw := hp.pos
  have rel {r s : Raw K E} (h : r.Rel s) : p.val r.lay r.val ≤ p.val s.lay s.val := by
    rcases h with ⟨e, hf, h⟩ | ⟨hr, -⟩
    · rw [funext h]
      exact hp.pull e hf _
    · rw [hr, Soft.zero hp.soft]; exact bot_le
  let F : Obj K E → ℝ := Quotient.lift (fun r => normOut w (p.val r.lay r.val)) fun _ _ h =>
    congrArg _ (le_antisymm (rel h) (rel (Raw.Rel.symm h)))
  have hn (x) : 0 ≤ F x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    exact normOut_nonneg ..
  have hu : F 1 = 1 := by
    change normOut w (p.val (Layout.subsingle E Unit) 1) = _
    rw [hp.unit, normOut_zero]
  have hb (x y) : F (x * y) ≤ F x * F y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact (he.monotone (hp.submul r.lay s.lay r.val s.val)).trans (normOut_add ..).le
  obtain ⟨G, hc, hg⟩ := OrbitCone.extract hn hu (fun x => ⟨_, hb x⟩) (Raw.of L T).obj
  let q : Book E K := ⟨fun M U => scaleBot w (logBot (G (Raw.of M U).obj))⟩
  have e {Y : Type} [Finite Y] (M : Layout E Y) (U) :
      normOut w (q.val M U) = G (Raw.of M U).obj := by
    simp only [q, normOut, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, inv_mul_cancel₀ hw.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one,
      OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_logBot (hc.nonneg hn _)]
  refine ⟨q, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro Y I _ _ M U
    rw [← he.le_iff_le, normOut_soft hw]
    simp only [e]
    apply hc.le_sum
    intro z
    obtain ⟨r, rfl⟩ := z.exists_rep
    change normOut w (p.val (M.prod r.lay) (tmul (∑ i, U i) r.val)) ≤
      ∑ i, normOut w (p.val (M.prod r.lay) (tmul (U i) r.val))
    rw [← normOut_soft hw, he.le_iff_le, show tmul (∑ i, U i) r.val = ∑ i, tmul (U i) r.val
      by ext; simp [Finset.sum_mul]]
    exact hp.soft _ _
  · apply he.injective
    rw [normOut_zero, e]
    exact map_one G
  · intro Y _ M U
    rw [← he.le_iff_le, e]
    exact hc.bound (map_one G) (hb _)
  · intros
    apply he.injective
    rw [normOut_add, e, e, e, ← map_mul]
    rfl
  · intro X Y _ _ M N U V a b h
    rw [← he.le_iff_le, normOut_add, normOut_add, e, e,
      mul_comm _ (normOut w a), mul_comm _ (normOut w b)]
    apply hc.coeff_le
    intro z
    obtain ⟨r, rfl⟩ := z.exists_rep
    have g := he.monotone (h r.lay r.val)
    rw [normOut_add, normOut_add, mul_comm _ (normOut w a), mul_comm _ (normOut w b)] at g
    exact g
  · intro b h
    rw [← he.lt_iff_lt, e] at h
    filter_upwards [hg _ h] with n hn
    rw [← he.lt_iff_lt, normOut_nsmul]
    rw [← (Raw.of L T).power_obj] at hn
    exact hn

end OAI.NumberTheory.HeckeWeil.T
