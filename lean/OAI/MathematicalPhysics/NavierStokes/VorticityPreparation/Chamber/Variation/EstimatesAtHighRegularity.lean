module

public import OAI.Analysis.Calculus.JetBounds.Slopes
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.RealTheory
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
import OAI.Tactic.Cost.PolynomialLoss

/-!
# Variation estimates at high regularity

Work with secants and their differences, exploiting stability estimates for
the linearized chamber equation (or for transport). A second secant solves
a linearized equation with an error controlled by first-secant bounds.

The estimates here are polynomial in high norms and exponential only in
low norms. They are used for crude bounds in the single-layer regularity
proof (`VorticityPreparation.VortexLayer.Physical.RegularProof`) and on the Euler side of the full
ascent (`VorticityPreparation.LayerGeneration.Phys.Race`).

Main result: `slopes`, propagation of two-secant estimates
(jets in space, slopes in an external parameter). The problem can be
`vortex` (active vorticity), `scalar` or `covector` (passive).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff

namespace VorticityPreparation.Chamber.Variation

open scoped FastVector FastVorticity

local notation "VF" => R3 → R3

/-- Time slab and budgets: `G` low, `K` high. -/
structure Slab where
  start : ℝ
  stop : ℝ
  L : ℝ
  ν : ℝ
  K : ℝ
  G : ℝ
  order : start ≤ stop
  length : stop - start ≤ 4
  positive : 0 < L
  viscosity : 0 ≤ ν
  budget : 2 ≤ K
  one : 1 ≤ G
  size : L ≤ K
  inverse : L⁻¹ ≤ K
  growth : Real.exp G ≤ K

abbrev Slab.I (s : Slab) := Icc s.start s.stop

/-- Configuration of an active or passive problem. -/
structure Problem (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Transport / Lie operator. -/
  B : (VF) → (R3 → E) → R3 → E
  /-- Velocity residual (drift minus feedback), depending on period. -/
  res : ℝ → (VF) → (R3 → E) → VF
  /-- Low-budget side condition (e.g. solenoidal and bounded vorticity). -/
  side : ℝ → (R3 → E) → Prop
  transport : IsTransport B

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k j : ℕ}

abbrev Bound (k : ℕ) (u : R3 → E) := JetBoundOn k 1 1 u univ

lemma Bound.bc {u : R3 → E} {A : ℝ} (h : Bound k u A) : bcNorm k u ≤ A :=
  h.sup_le univ_nonempty

/-- Low gradient and high jet control on a velocity. -/
structure Drift (s : Slab) (k : ℕ) (v : ℝ → VF) : Prop where
  reg : CxRPer k s.L v s.I
  high : ∀ t ∈ s.I, Bound k (v t) s.K
  low : ∀ t ∈ s.I, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ s.G

lemma Drift.order {s : Slab} {v : ℝ → VF} (h : Drift s k v) (hj : j ≤ k) :
    Drift s j v :=
  ⟨h.reg.of_le (by exact_mod_cast hj), fun t ht => (h.high t ht).order hj, h.low⟩

variable (p : Problem E)

/-- Corresponding control on the transported field. -/
structure Background (s : Slab) (k : ℕ) (w : ℝ → R3 → E) : Prop where
  reg : CxPer k s.L w s.I
  high : ∀ t ∈ s.I, Bound k (w t) s.K
  side : ∀ t ∈ s.I, p.side s.G (w t)

lemma Background.order {p : Problem E} {s : Slab} {w : ℝ → R3 → E}
    (h : Background p s k w) (hj : j ≤ k) :
    Background p s j w :=
  ⟨h.reg.of_le (by exact_mod_cast hj), fun t ht => (h.high t ht).order hj, h.side⟩

/-- A linearized solution. -/
structure Jacobi (s : Slab) (k : ℕ) (v : ℝ → VF) (w : ℝ → R3 → E)
    (u : ℝ → VF) (F z : ℝ → R3 → E) : Prop where
  drift : Drift s k v
  base : Background p s k w
  velocity : CxRPer k s.L u s.I
  source : CxRPer k s.L F s.I
  reg : CxPer k s.L z s.I
  eqn : TransportEquation p.B (fun _ => s.ν) v (fun t => F t - p.B (u t) (w t)) z s.I

/-- Linearity of the residual and a linearized estimate hypothesis.
The estimate may use exponential cost in the low budget, so is still
polynomial in the high budget. -/
structure Stable : Prop where
  sub {L : ℝ} {z z' : R3 → E} (u u' : VF) :
    0 < L → Continuous z → Continuous z' →
    p.res L (u - u') (z - z') = p.res L u z - p.res L u' z'
  smul (L c : ℝ) (u : VF) (z : R3 → E) :
    p.res L (c • u) (c • z) = c • p.res L u z
  estimate (k : ℕ) :
    ∃ C : ℕ, ∀ {s v w u F z A},
      Jacobi p s (k + 12) v w u F z →
      Bound (k + 12) (z s.start) A →
      (∀ t ∈ s.I, Bound (k + 12) (F t) A) →
      (∀ t ∈ s.I, Bound (k + 12) (p.res s.L (u t) (z t)) A) →
      ∀ t ∈ s.I, Bound k (u t) (s.K ^ C * A) ∧ Bound k (z t) (s.K ^ C * A)

/-- A fixed bracket cost depending only on the problem and order. -/
private def price (j : ℕ) := (1 + ‖p.transport.choose‖) * ((3 : ℕ) : ℝ) * pdCost j 1 1

private lemma price_nonneg (j : ℕ) : 0 ≤ price p j := by
  unfold price pdCost; positivity

private lemma bracket_reg {s : Slab} {u : ℝ → VF} {w : ℝ → R3 → E}
    (hu : CxRPer k s.L u s.I) (hw : CxPer k s.L w s.I) (hj : j + 1 ≤ k) :
    CxRPer j s.L (fun t => p.B (u t) (w t)) s.I :=
  hu.bil (hw.cxRPer s.positive isCompact_Icc) s.positive p.transport.bucBil
    (by exact_mod_cast hj) (by exact_mod_cast hj)

private lemma bracket {u : VF} {w : R3 → E} {A B : ℝ}
    (hu : Bound (j + 1) u A) (hw : Bound (j + 1) w B) :
    Bound j (p.B u w) (price p j * A * B) :=
  hu.trAdv p.transport.choose_spec hw zero_lt_one

/-- Family of solutions; assumes parameter control on all data. -/
structure Family (s : Slab) (k : ℕ) (v : ℝ → ℝ → VF)
    (F w : ℝ → ℝ → R3 → E) : Prop where
  drift : ∀ a, |a| ≤ 1 → Drift s k (v a)
  source : ∀ a, |a| ≤ 1 → CxRPer k s.L (F a) s.I
  field : ∀ a, |a| ≤ 1 → Background p s k (w a)
  eqn : ∀ a, |a| ≤ 1 → TransportEquation p.B (fun _ => s.ν) (v a) (F a) (w a) s.I
  initial : Slopes k (fun a => w a s.start) univ s.K
  force : ∀ t ∈ s.I, Slopes k (fun a => F a t) univ s.K
  residual : ∀ t ∈ s.I, Slopes k (fun a => p.res s.L (v a t) (w a t)) univ s.K

variable {p} {s : Slab}
variable {v : ℝ → ℝ → VF} {F w : ℝ → ℝ → R3 → E} {a b : ℝ}

private lemma zero_ok : |(0 : ℝ)| ≤ 1 := by simp

private lemma sec_reg {H : ℝ → ℝ → R3 → E}
    (h : ∀ a, |a| ≤ 1 → CxRPer k s.L (H a) s.I)
    (ha : |a| ≤ 1) : CxRPer k s.L (sec0 H a) s.I :=
  ((h a ha).sub (h 0 zero_ok) s.positive).smul_time (.const a⁻¹) s.positive

private lemma Drift.smooth {v : ℝ → VF} (h : Drift s k v) (hk : 2 ≤ k)
    (t) (ht : t ∈ s.I) : ContDiff ℝ 1 (v t) :=
  (h.reg.slice t ht).smooth.of_le (by norm_cast; omega)

/-- First secant. -/
private lemma Family.sec (h : Family p s k v F w) (hk : 2 ≤ k) (ha : |a| ≤ 1) :
    Jacobi p s k (v a) (w 0) (sec0 v a) (sec0 F a) (sec0 w a) where
  drift := h.drift a ha
  base := h.field 0 zero_ok
  velocity := sec_reg (fun a ha => (h.drift a ha).reg) ha
  source := sec_reg h.source ha
  reg := ((h.field a ha).reg.sub (h.field _ zero_ok).reg).smul_time
    (continuousOn_const (c := a⁻¹))
  eqn := by
    have hw r (hr : |r| ≤ 1) t (ht : t ∈ s.I) : ContDiff ℝ 2 (w r t) :=
      ((h.field r hr).reg.slice _ ht).smooth.of_le (by exact_mod_cast hk)
    have e := (h.eqn a ha).difference (h.eqn _ zero_ok) p.transport
      ((h.drift a ha).smooth hk) ((h.drift _ zero_ok).smooth hk) (hw _ ha) (hw _ zero_ok)
    refine (e.const_smul p.transport a⁻¹).congr_F ?_
    obtain ⟨_, hB⟩ := p.transport
    intro t ht
    funext x
    simp only [sec0, Pi.sub_apply, Pi.smul_apply, hB.const_smul_left_pi, ← smul_sub]

private lemma Family.residual_sec (h : Family p s k v F w) (hp : Stable p)
    (ha : |a| ≤ 1) (t) (ht : t ∈ s.I) :
    p.res s.L (sec0 v a t) (sec0 w a t) =
      sec0 (fun a => p.res s.L (v a t) (w a t)) a := by
  have c r (hr : |r| ≤ 1) := ((h.field r hr).reg.slice t ht).smooth.continuous
  simp only [sec0, Pi.smul_apply, Pi.sub_apply, hp.smul,
    hp.sub _ _ s.positive (c a ha) (c _ zero_ok)]

/-- Compare two linearized solutions with common background field
(possibly different drift). In the application to a second secant, the
source has the same price as a first difference. -/
private lemma Jacobi.difference {v v' u u' : ℝ → VF} {w F F' z z' : ℝ → R3 → E}
    (h : Jacobi p s k v w u F z) (h' : Jacobi p s k v' w u' F' z')
    (hk : 2 ≤ k) (hj : j + 1 ≤ k) :
    Jacobi p s j v w (u - u') (fun t => F t - F' t - p.B (v t - v' t) (z' t)) (z - z') := by
  have ho : (j : ℕ∞ω) ≤ k := by norm_cast; omega
  refine ⟨h.drift.order (by omega), h.base.order (by omega),
    (h.velocity.sub h'.velocity s.positive).of_le ho, ?_, (h.reg.sub h'.reg).of_le ho, ?_⟩
  · exact ((h.source.sub h'.source s.positive).of_le ho).sub
      (bracket_reg p (h.drift.reg.sub h'.drift.reg s.positive) h'.reg hj) s.positive
  · have hk' : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
    refine (h.eqn.difference h'.eqn p.transport (h.drift.smooth hk) (h'.drift.smooth hk)
      (fun t ht => ((h.reg.of_le hk').slice t ht).smooth)
      (fun t ht => ((h'.reg.of_le hk').slice t ht).smooth)).congr_F ?_
    obtain ⟨_, hB⟩ := p.transport
    intro t ht
    funext x
    have hu := ((h.velocity.of_le hk').slice t ht).smooth.differentiable (by decide) x
    have hu' := ((h'.velocity.of_le hk').slice t ht).smooth.differentiable (by decide) x
    simp only [Pi.sub_apply, hB.sub_left_pi hu hu']
    abel

private lemma sec_gap {u : ℝ → ℝ → R3 → E} {t A : ℝ}
    (ha : Bound k (sec0 u a t) A) (hb : Bound k (sec0 u b t) A)
    (hab : |a| ≤ |b|) :
    Bound k (u a t - u b t) (2 * (A * |b|)) := by
  rw [two_mul, mul_comm A, ← sub_sub_sub_cancel_right _ _ (u 0 t)]
  simp only [sec0_apply] at ha hb
  rw [← smul_sec0 (fun a => u a t) a, ← smul_sec0 (fun a => u a t) b]
  exact ((ha.const_smul a).weaken (mul_le_mul_of_nonneg_right hab
    (ha.nonneg univ_nonempty))).sub (hb.const_smul b)

/-- Secant and Taylor estimates for velocity and transported field. -/
lemma slopes (hp : Stable p) (k : ℕ) :
    ∃ C : ℕ, ∀ {s v F w}, Family p s (k + 25) v F w →
      ∀ t ∈ s.I, Slopes k (fun a => v a t) univ (s.K ^ C) ∧
        Slopes k (fun a => w a t) univ (s.K ^ C) := by
  obtain ⟨i, hi⟩ := hp.estimate (k + 13)
  obtain ⟨j, hj⟩ := hp.estimate k
  costs C =>
    intro s v F w h t ht
    have hK := s.budget
    have sec a (ha0 : a ≠ 0) (ha : |a| ≤ 1) := hi (h.sec (by omega) ha)
      (h.initial.sec ha0 ha) (fun t ht => (h.force t ht).sec ha0 ha)
      (fun t ht => by rw [h.residual_sec hp ha t ht]; exact (h.residual t ht).sec ha0 ha)
    have pair (a b) (ha0 : a ≠ 0) (hab : |a| ≤ |b|) (hb : |b| ≤ 1) :
        Bound k ((sec0 v a - sec0 v b) t) (s.K ^ C * |b|) ∧
        Bound k ((sec0 w a - sec0 w b) t) (s.K ^ C * |b|) := by
      have ha := hab.trans hb
      have hb0 := abs_pos.mp ((abs_pos.mpr ha0).trans_le hab)
      have ja := h.sec (by omega) ha
      have jb := h.sec (by omega) hb
      let D := s.K ^ i * s.K
      let A := s.K * |b| + price p (k + 12) * (2 * (D * |b|)) * D
      have ha' : s.K * |b| ≤ A := by
        have := price_nonneg p (k + 12)
        exact le_add_of_nonneg_right (by positivity)
      have hb' : s.K ^ j * A ≤ s.K ^ C * |b| := by unfold A D; cost
      refine (hj (ja.difference jb (by omega) (by omega))
        (((h.initial.pair ha0 hab hb).order (by omega)).weaken ha') ?_ ?_ t ht).imp
          (fun h => h.weaken hb') (fun h => h.weaken hb')
      · intro t ht
        have sa := sec a ha0 ha t ht
        have sb := sec b hb0 hb t ht
        exact (((h.force t ht).pair ha0 hab hb).order (by omega)).sub
          (bracket p (sec_gap sa.1 sb.1 hab) sb.2)
      · intro t ht
        rw [Pi.sub_apply, Pi.sub_apply, hp.sub _ _ s.positive
            (ja.reg.slice t ht).smooth.continuous (jb.reg.slice t ht).smooth.continuous,
          h.residual_sec hp ha t ht, h.residual_sec hp hb t ht]
        exact (((h.residual t ht).pair ha0 hab hb).order (by omega)).weaken ha'
    have hk₁ : k ≤ k + 25 := by omega
    have hk₂ : k ≤ k + 13 := by omega
    exact ⟨⟨fun ha => (((h.drift _ ha).high t ht).order hk₁).weaken (by cost),
        fun ha0 ha => ((sec _ ha0 ha t ht).1.order hk₂).weaken (by cost),
        fun ha hab hb => (pair _ _ ha hab hb).1⟩,
      ⟨fun ha => (((h.field _ ha).high t ht).order hk₁).weaken (by cost),
        fun ha0 ha => ((sec _ ha0 ha t ht).2.order hk₂).weaken (by cost),
        fun ha hab hb => (pair _ _ ha hab hb).2⟩⟩

/-! ## Chamber stability -/

/-- Active vorticity with Biot–Savart feedback. -/
def vortex : Problem R3 where
  B := lieTwo
  transport := .lieTwo
  res L v w := v - biotSavart L w
  side G w := coordDivergence w = 0 ∧ ∀ x, ‖w x‖ ≤ G

lemma vortex_stable [Chamber.RealTheory] [KernelTheory] : Stable vortex where
  sub u u' hL hz hz' := by
    simp only [vortex, biotSavart_sub hz hz' (.inl hL)]
    abel
  smul L c u z := by simp only [vortex, biotSavart_smul, smul_sub]
  estimate k := by
    obtain ⟨i, hi⟩ := Chamber.VarPairTheory.linear k
    costs C =>
      intro s v w u F z A h ho hF hr t ht
      have hK := s.budget
      have hA := ho.nonneg univ_nonempty
      have hL := s.positive
      have hz := hi hL s.order s.length (Chamber.visc_const s.viscosity) hK s.one s.size s.inverse hA
        h.drift.reg (h.base.reg.cxRPer s.positive isCompact_Icc)
        h.velocity h.source h.reg h.eqn (fun t ht => (h.base.side t ht).1)
        (fun t ht => (h.drift.high t ht).bc) (fun t ht => (h.base.high t ht).bc)
        h.drift.low (fun t ht => (h.base.side t ht).2)
        ho.bc (fun t ht => (hF t ht).bc) (fun t ht => (hr t ht).bc) t ht
      have hj : k ≤ k + 12 := by omega
      have hp : SpatiallyPeriodic k s.L (z t) := (h.reg.slice t ht).of_le (by exact_mod_cast hj)
      have high := (hp.jetOn hL).weaken hz
      refine ⟨?_, high.weaken (by cost [s.growth])⟩
      rw [← sub_add_cancel (u t) (biotSavart s.L (z t))]
      exact (((hr t ht).order hj).add (JetBoundOn.biotSavart high hL)).weaken
        (by cost [s.size, s.growth])

/-! ## Transported scalar / one-form -/

/-- Transport with independent drift. -/
def passiveProblem {B : (VF) → (R3 → E) → R3 → E}
    (hB : IsTransport B) : Problem E where
  B := B
  transport := hB
  res _ v _ := v
  side _ _ := True

abbrev scalar : Problem ℝ := passiveProblem .advect
abbrev covector : Problem R3 := passiveProblem .lieOne

/-- Linear high-jet estimate in slab units. -/
def High (p : Problem E) : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ {s v F z A},
    Drift s (k + 5) v →
    CxRPer (k + 5 : ℕ) s.L F s.I → CxPer (k + 5 : ℕ) s.L z s.I →
    TransportEquation p.B (fun _ => s.ν) v F z s.I →
    Bound (k + 5) (z s.start) A →
    (∀ t ∈ s.I, Bound (k + 5) (F t) A) →
    ∀ t ∈ s.I, Bound k (z t) (s.K ^ C * A)

private lemma of_real (h : Chamber.HighReal (TransportEquation p.B)) : High p := by
  intro k
  obtain ⟨i, hi⟩ := h k
  costs C =>
    intro s v F z A hv hF hz he ho hb t ht
    have hK := s.budget
    have hA := ho.nonneg univ_nonempty
    have ht' := hi s.positive s.order s.length s.viscosity hK s.one s.size s.inverse hA
      hv.reg hF hz he ho.bc (fun t ht => (hv.high t ht).bc) (fun t ht => (hb t ht).bc)
      hv.low t ht
    exact (((hz.slice t ht).of_le (by norm_cast; omega)).jetOn s.positive).weaken
      (ht'.trans (by cost [s.growth]))

lemma scalar_high [Chamber.RealTheory] : High scalar := of_real Chamber.passive_high_real
lemma covector_high [Chamber.RealTheory] : High covector := of_real Chamber.impulse_high_real

lemma stable_passive {B : (VF) → (R3 → E) → R3 → E} {hB : IsTransport B}
    (hhigh : High (passiveProblem hB)) : Stable (passiveProblem hB) where
  sub _ _ _ _ _ := rfl
  smul _ _ _ _ := rfl
  estimate k := by
    let p := passiveProblem hB
    obtain ⟨i, hi⟩ := hhigh k
    costs C =>
      intro s v w u F z A h ho hF hr t ht
      have hK := s.budget
      have hA := ho.nonneg univ_nonempty
      refine ⟨((hr t ht).order (by omega)).weaken (by cost), ?_⟩
      have hk : ((k + 5 : ℕ) : ℕ∞ω) ≤ (k + 12 : ℕ) := by norm_cast; omega
      let D := A + price p (k + 5) * A * s.K
      have hd : A ≤ D := by
        have := price_nonneg p (k + 5)
        exact le_add_of_nonneg_right (by positivity)
      refine (hi (h.drift.order (by omega)) ((h.source.of_le hk).sub
        (bracket_reg p h.velocity h.base.reg (by omega)) s.positive)
        (h.reg.of_le hk) h.eqn ((ho.order (by omega)).weaken hd) ?_ t ht).weaken (by unfold D; cost)
      intro t ht
      exact ((hF t ht).order (by omega)).sub
        (bracket p ((hr t ht).order (by omega)) ((h.base.high t ht).order (by omega)))

lemma scalar_stable [Chamber.RealTheory] : Stable scalar := stable_passive scalar_high
lemma covector_stable [Chamber.RealTheory] : Stable covector := stable_passive covector_high

/-! ## Auxiliary lemmas for initializing a line -/

lemma affine {A : ℝ} {u : ℝ → R3 → R3} (x y : R3 → R3)
    (hb : ∀ a, |a| ≤ 1 → Bound k (u a) A)
    (he : ∀ a, |a| ≤ 1 → u a = x + a • y) :
    Slopes k u univ (A + A) := by
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have hA := (hb _ zero_ok).nonneg univ_nonempty
  have hs a (ha : a ≠ 0) (h : |a| ≤ 1) : sec0 u a = y := by
    rw [sec0, he a h, he 0 zero_ok, zero_smul, add_zero, add_sub_cancel_left,
      inv_smul_smul₀ ha]
  refine ⟨fun ha => (hb _ ha).weaken (le_add_of_nonneg_right hA), ?_, ?_⟩
  · intro a ha ha'
    rw [hs a ha ha', ← hs 1 one_ne_zero h1, sec0, inv_one, one_smul]
    exact (hb _ h1).sub (hb _ zero_ok)
  · intro a b ha hab hb
    rw [hs a ha (hab.trans hb), hs b (abs_pos.mp ((abs_pos.mpr ha).trans_le hab)) hb]
    simp only [sub_self]
    exact fun _ _ => JetBoundAt.zero.weaken (by positivity)

lemma curling {A : ℝ} {u : ℝ → R3 → R3}
    (h : Slopes (k + 1) u univ A) :
    Slopes k (fun a => curl (u a)) univ (3 * ((k + 1) * A)) := by
  have bound : ‖diffCLM (curlCoeff (𝕜 := ℝ))‖ ≤ 3 := by
    simpa using (curl_op (𝕜 := ℝ)).norm_diffCLM
  have ha := h.nonneg univ_nonempty
  refine (((h.spatial isOpen_univ).map (diffCLM curlCoeff)).weaken
    (mul_le_mul_of_nonneg_right bound (by positivity))).congr ?_
  exact fun _ _ _ _ => Eventually.of_forall (fun _ => curl_op.clm_eq _ _)

end VorticityPreparation.Chamber.Variation

end

end OAI.MathematicalPhysics.NavierStokes
