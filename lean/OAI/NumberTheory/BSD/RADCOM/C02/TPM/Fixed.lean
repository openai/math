module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Cloud

/-! # Concentration on fixed tensors -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

variable {K : Type} [Field K]

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {X : Type} [Finite X]

open NumberField in
lemma clearing [NumberField K] (T : X → K) :
    ∃ a : K, a ≠ 0 ∧ ∀ x, IsIntegral ℤ ((a • T) x) := by
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K)) T
  refine ⟨algebraMap (𝓞 K) K a,
    ((IsFractionRing.injective (𝓞 K) K).ne_iff' (map_zero _)).mpr
      (nonZeroDivisors.ne_zero a.property), fun x => ?_⟩
  obtain ⟨b,hb⟩ := ha x
  rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, ← hb]
  exact b.property

lemma real_smul {S : Type} {av : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S av na k) (L : Layout S X) {a : K} (ha : a ≠ 0)
    {T : X → K} (hT : T ≠ 0) :
    p.real L (a • T) = k * Real.log (av a) + p.real L T := by
  rw [← WithBot.coe_eq_coe, ← p.val_eq_real L (smul_ne_zero ha hT), p.val_smul,
    OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_of_ne_zero (av.pos ha).ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, p.val_eq_real _ hT,
    WithBot.coe_add]

omit [Finite X] in
lemma lift_smul {F : Type} [Field F] (e : K →+* F) (a : K) (T : X → K) :
    e ∘ (a • T) = e a • (e ∘ T) := by ext; simp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Deck E}

lemma Primer.cost_smul (P : Primer D K) (L : Layout D.S.Site X)
    {a : K} (ha : a ≠ 0) {T} (hT : T ≠ 0) :
    P.cost L (a • T) = P.cost L T := by
  rw [cost, lift_smul, real_smul _ _ ((map_ne_zero P.σ₀).mpr ha) (lift_ne _ hT),
    zero_mul, zero_add]
  rfl

lemma Panel.cost_smul {P : Primer D K} {v : Flavor K} {t : ℕ+}
    (p : Panel P v t) (L : Layout D.S.Site X)
    {a : K} (ha : a ≠ 0) {T} (hT : T ≠ 0) :
    p.cost L (a • T) =
      v.k / (t : ℝ) * Real.log (v.av (v.emb P.σ₀ a)) + p.cost L T := by
  rw [cost, lift_smul, real_smul _ _ ((map_ne_zero (v.emb P.σ₀)).mpr ha) (lift_ne _ hT)]
  rfl

variable [NumberField K] {B : Board D K} {u : Ultrafilter ℕ+} {v : Flavor K}

namespace Sample
variable (s : Sample B u v)

lemma rate (r : ℕ+ → ℝ) (hr : ∀ t, 0 ≤ r t)
    (hu : Tendsto (fun t => r t / t) u (𝓝 (0:ℝ)))
    (L : Layout D.S.Site X) (T : X → K) :
    Tendsto (fun i : B.Packet v => r i.1 * (i.2.cost L T - B.cost L T)) s.f (𝓝 0) := by
  by_cases hT : T = 0
  · simp [hT, Panel.cost, Primer.cost, QPrice.real_zero]
  obtain ⟨a,ha,hi⟩ := clearing T
  have z := (s.typical.rate r hr hu L _ hi).sub
    (((hu.comp s.tendsto_u).mul_const v.k).mul_const (Real.log (v.av (v.emb B.σ₀ a))))
  rw [zero_mul, zero_mul, sub_zero] at z
  exact z.congr fun i => by
    rw [Panel.cost_smul _ _ ha hT, Primer.cost_smul _ _ ha hT, Function.comp_apply]
    ring

lemma tendsto_cost (L : Layout D.S.Site X) (T : X → K) :
    Tendsto (fun i : B.Packet v => i.2.cost L T) s.f (𝓝 (B.cost L T)) := by
  have hu : Tendsto (fun t : ℕ+ => (t : ℝ)) u atTop := by
    rw [← s.fst]
    exact tendsto_map'_iff.mpr s.tendsto_real
  have h := s.rate (fun _ => 1) (fun _ => zero_le_one) (tendsto_const_nhds.div_atTop hu) L T
  simpa using h.add_const (B.cost L T)
end Sample
end OAI.NumberTheory.BSD.RADCOM.TPM
