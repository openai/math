module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import OAI.Analysis.Calculus.RightDerivative.Definition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Weight
public import Mathlib.Analysis.Normed.Module.HahnBanach
import OAI.Analysis.Calculus.RightDerivative.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Gauge calculus for horizontal spectral propagation

A gauge is given just by its unit ball and dilates, avoiding the need to set up new
Banach spaces of various kinds of regular functions. It has the structure needed
to estimate algebraic operations pointwise in these balls.

We include here the construction of new gauges from old ones by taking suprema
and taking scaled differences. This lets us prove the elementary algebra bounds
just once, rather than duplicating arguments at each step. Our motivating
example, also below, is a gauge built from single horizontal modes with
exponential costs, plus tiny residuals.
-/

open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer.Spec

open Filter _root_.MeasureTheory
open scoped Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A gauge on functions on `D`, polymorphic in the target normed space.
```
g.Bounds f A
```
means strength bounded by `A` (only possible for `0 ≤ A`).
Closed under limits in pointwise topology. Product inequality has constant `g.loss`. -/
structure Gauge (D : Type) where
  loss : ℝ
  one_le_loss : 1 ≤ loss
  Bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] : (D → E) → ℝ → Prop
  b_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : D → E} {A} : Bounds f A → 0 ≤ A
  b_norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : D → E} {A} : Bounds f A → ∀ x, ‖f x‖ ≤ A
  const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (u : E) : Bounds (fun _ => u) ‖u‖
  b_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : D → E} {A} :
      Bounds f A → ∀ L : E →L[ℝ] F, Bounds (fun x => L (f x)) (‖L‖ * A)
  b_bilin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : D → E} {g : D → F} {A B} :
      Bounds f A → Bounds g B → ∀ L : E →L[ℝ] F →L[ℝ] G,
      Bounds (fun x => L (f x) (g x)) (loss * ‖L‖ * A * B)
  /-- Closure: a bound holds if it passes every valid finite-point linear test. -/
  closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : D → E} {A} :
    (∀ {I : Type} [Fintype I] (x : I → D) (L : I → E →L[ℝ] ℝ)
      (c : ℝ), 0 ≤ c →
      (∀ {B g}, Bounds g B → ∑ i, L i (g (x i)) ≤ c * B) →
      ∑ i, L i (f (x i)) ≤ c * A) → Bounds f A

namespace Gauge

variable {D : Type} {s : Gauge D} {f g : D → E} {A B : ℝ}

theorem loss_pos (s : Gauge D) : 0 < s.loss := lt_of_lt_of_le one_pos s.one_le_loss

theorem zero (s : Gauge D) : s.Bounds (fun _ => (0 : E)) 0 := norm_zero (E := E) ▸ s.const _

theorem Bounds.nonneg (hf : s.Bounds f A) : 0 ≤ A := s.b_nonneg hf

theorem Bounds.norm_le (hf : s.Bounds f A) (x : D) : ‖f x‖ ≤ A := s.b_norm_le hf x

theorem Bounds.mono (hf : s.Bounds f A) (h : A ≤ B) : s.Bounds f B :=
  s.closed fun _ _ _ hc test => (test hf).trans (mul_le_mul_of_nonneg_left h hc)

theorem Bounds.congr (hf : s.Bounds f A) (h : ∀ x, f x = g x) : s.Bounds g A :=
  funext h ▸ hf

theorem Bounds.add (hf : s.Bounds f A) (hg : s.Bounds g B) :
    s.Bounds (fun x => f x + g x) (A + B) :=
  s.closed fun _ _ _ _ test => by
    simp only [map_add, Finset.sum_add_distrib, mul_add]
    exact add_le_add (test hf) (test hg)

theorem Bounds.map (hf : s.Bounds f A) (L : E →L[ℝ] F) :
    s.Bounds (fun x => L (f x)) (‖L‖ * A) := s.b_map hf L

theorem Bounds.bilin {g : D → F} (hf : s.Bounds f A) (hg : s.Bounds g B)
    (L : E →L[ℝ] F →L[ℝ] G) :
    s.Bounds (fun x => L (f x) (g x)) (s.loss * ‖L‖ * A * B) :=
  s.b_bilin hf hg L

theorem Bounds.map_le (hf : s.Bounds f A) (L : E →L[ℝ] F) {c : ℝ} (hc : ‖L‖ ≤ c) :
    s.Bounds (fun x => L (f x)) (c * A) :=
  (hf.map L).mono (mul_le_mul_of_nonneg_right hc hf.nonneg)

theorem Bounds.map_one (hf : s.Bounds f A) (L : E →L[ℝ] F) (hc : ‖L‖ ≤ 1) :
    s.Bounds (fun x => L (f x)) A := (hf.map_le L hc).mono (one_mul A).le

theorem Bounds.bilin_one {g : D → F} (hf : s.Bounds f A) (hg : s.Bounds g B)
    (L : E →L[ℝ] F →L[ℝ] G) (hc : ‖L‖ ≤ 1) :
    s.Bounds (fun x => L (f x) (g x)) (s.loss * A * B) :=
  (hf.bilin hg L).mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right s.loss_pos.le hc) hf.nonneg) hg.nonneg)

theorem Bounds.csmul (hf : s.Bounds f A) (c : ℝ) :
    s.Bounds (fun x => c • f x) (|c| * A) :=
  hf.map_le (c • ContinuousLinearMap.id ℝ E) <|
    ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun _ => (norm_smul _ _).le

theorem Bounds.neg (hf : s.Bounds f A) :
    s.Bounds (fun x => -f x) A := by simpa using hf.csmul (-1)

theorem Bounds.sub (hf : s.Bounds f A) (hg : s.Bounds g B) :
    s.Bounds (fun x => f x - g x) (A + B) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg


theorem Bounds.smul {f : D → ℝ} (hf : s.Bounds f A) (hg : s.Bounds g B) :
    s.Bounds (fun x => f x • g x) (s.loss * A * B) :=
  hf.bilin_one hg (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le

theorem Bounds.mul {f g : D → ℝ} (hf : s.Bounds f A) (hg : s.Bounds g B) :
    s.Bounds (fun x => f x * g x) (s.loss * A * B) := hf.smul hg

theorem Bounds.clm_apply {f : D → E →L[ℝ] F} (hf : s.Bounds f A) (hg : s.Bounds g B) :
    s.Bounds (fun x => f x (g x)) (s.loss * A * B) :=
  hf.bilin_one hg (ContinuousLinearMap.id ℝ _) ContinuousLinearMap.norm_id_le

theorem Bounds.prod {g : D → F} (hf : s.Bounds f A) (hg : s.Bounds g B) :
    s.Bounds (fun x => (f x, g x)) (A + B) := by
  have h₁ := hf.map_one _ (ContinuousLinearMap.norm_inl_le_one ℝ E F)
  have h₂ := hg.map_one _ (ContinuousLinearMap.norm_inr_le_one ℝ E F)
  exact (h₁.add h₂).congr fun x => by simp

theorem Bounds.mix {r : ℝ} (hf : s.Bounds f A) (hg : s.Bounds g A) (hr : r ∈ Set.Icc 0 1) :
    s.Bounds (fun x => (1 - r) • f x + r • g x) A :=
  ((hf.csmul _).add (hg.csmul _)).mono (by
    rw [abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.mpr hr.2), ← add_mul,
      sub_add_cancel, one_mul])

theorem sum {I : Type*} (s : Gauge D) {t : Finset I} {f : I → D → E} {a : I → ℝ}
    (h : ∀ i ∈ t, s.Bounds (f i) (a i)) :
    s.Bounds (fun x => ∑ i ∈ t, f i x) (∑ i ∈ t, a i) := by
  refine s.closed fun _ _ _ _ test => ?_
  simp_rw [map_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => test (h i hi)

/-! ### Limits, integrals, calculus -/

theorem limit (s : Gauge D) {I : Type} {l : Filter I} [l.NeBot]
    {f : I → D → E} {a : I → ℝ} {g : D → E} {b : ℝ}
    (h : ∀ᶠ i in l, s.Bounds (f i) (a i)) (hl : ∀ x, Tendsto (f · x) l (𝓝 (g x)))
    (ha : Tendsto a l (𝓝 b)) : s.Bounds g b :=
  s.closed fun x L _ _ test =>
    le_of_tendsto_of_tendsto
      (tendsto_finsetSum _ fun j _ => ((L j).continuous.tendsto _).comp (hl (x j)))
      (tendsto_const_nhds.mul ha)
      (h.mono fun _ hi => test hi)

theorem limit_const {I : Type} (s : Gauge D) {l : Filter I} [l.NeBot] {f : I → D → E}
    (h : ∀ᶠ i in l, s.Bounds (f i) A) (hl : ∀ x, Tendsto (f · x) l (𝓝 (g x))) :
    s.Bounds g A := s.limit h hl tendsto_const_nhds

theorem integral (s : Gauge D) [CompleteSpace E]
    {I : Type} [MeasurableSpace I] {μ : Measure I} {f : I → D → E} {a : I → ℝ}
    (h : ∀ᵐ i ∂μ, s.Bounds (f i) (a i)) (hi : ∀ x, Integrable (f · x) μ) (ha : Integrable a μ) :
    s.Bounds (fun x => ∫ i, f i x ∂μ) (∫ i, a i ∂μ) := by
  refine s.closed fun x L c _ test => ?_
  have hj (j) : Integrable (fun i => L j (f i (x j))) μ :=
    (L j).integrable_comp (hi _)
  calc
    _ = ∫ i, ∑ j, L j (f i (x j)) ∂μ := by
      rw [integral_finsetSum _ (fun j _ => hj j)]
      exact Finset.sum_congr rfl fun j _ => ((L j).integral_comp_comm (hi _)).symm
    _ ≤ ∫ i, c * a i ∂μ :=
      integral_mono_ae (integrable_finsetSum _ fun j _ => hj j) (ha.const_mul c)
        (h.mono fun _ hi => test hi)
    _ = _ := integral_const_mul ..

open Set

private lemma compare {x x' y y' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : HasDerivR x x' (Icc a b)) (hy : HasDerivR y y' (Icc a b))
    (h : ∀ t ∈ Icc a b, x' t ≤ y' t) :
    x b - x a ≤ y b - y a := by
  refine image_le_of_deriv_right_le_deriv_boundary (f := fun t => x t - x a)
    (B := fun t => y t - y a) (f' := x') (B' := y')
    (hx.cont.sub continuousOn_const) (fun _ ht => (hx.right ht).sub_const _) (by simp)
    (hy.cont.sub continuousOn_const) (fun _ ht => (hy.right ht).sub_const _)
    (fun _ ht => h _ (Ico_subset_Icc_self ht)) ⟨hab, le_rfl⟩

theorem increment (s : Gauge D) {a b : ℝ} (hab : a ≤ b)
    {f f' : ℝ → D → E} {v v' : ℝ → ℝ}
    (hf : ∀ y, HasDerivR (f · y) (f' · y) (Icc a b))
    (hv : HasDerivR v v' (Icc a b))
    (h : ∀ t ∈ Icc a b, s.Bounds (f' t) (v' t)) :
    s.Bounds (fun y => f b y - f a y) (v b - v a) := by
  refine s.closed fun y L c _ test => ?_
  have hu (i) := (hf (y i)).map (L i)
  have hu' : HasDerivR (fun t => ∑ i, L i (f t (y i))) (fun t => ∑ i, L i (f' t (y i)))
      (Icc a b) := ⟨continuousOn_finsetSum _ (fun i _ => (hu i).cont),
      fun t ht => HasDerivWithinAt.fun_sum (fun i _ => (hu i).deriv t ht)⟩
  simp_rw [map_sub, Finset.sum_sub_distrib, mul_sub]
  exact compare hab hu' (hv.map (ContinuousLinearMap.lsmul ℝ ℝ c)) fun t ht =>
    test (h t ht)

/-- Integrate a gauge bound on pointwise derivatives. -/
theorem ftc (s : Gauge D) {g g' : ℝ → D → E}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, HasDerivAt (g · x) (g' t x) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, s.Bounds (g' t) A) :
    s.Bounds (fun x => g 1 x - g 0 x) A := by
  have hg x : HasDerivR (g · x) (g' · x) (Icc 0 1) :=
    ⟨fun t ht => (hd t ht x).continuousAt.continuousWithinAt,
      fun t ht => (hd t ht x).hasDerivWithinAt⟩
  have hA : HasDerivR (fun t => t * A) (fun _ => A) (Icc 0 1) :=
    ⟨by fun_prop, fun t _ => by
      simpa using ((hasDerivAt_id' t).mul_const A).hasDerivWithinAt⟩
  simpa using s.increment zero_le_one hg hA hb

/-! ### Lifting gauges through faces and differences -/

/-- A rule comparing two faces, measuring a multiple of their difference. -/
structure DiffTest (I : Type) where
  lo : I
  hi : I
  factor : ℝ

variable {I J D' : Type}

def diff (face : I → D → D') (t : DiffTest I) (f : D' → E) : D → E :=
  fun x => t.factor • (f (face t.hi x) - f (face t.lo x))

theorem diff_bilin (face : I → D → D') (t : DiffTest I) (f : D' → E) (g : D' → F)
    (L : E →L[ℝ] F →L[ℝ] G) (x : D) :
    L (diff face t f x) (g (face t.hi x)) + L (f (face t.lo x)) (diff face t g x) =
      diff face t (fun x => L (f x) (g x)) x := by
  simp only [diff, map_smul, map_sub, smul_apply,
    sub_apply, ← smul_add, sub_add_sub_cancel]

/-- Gauge obtained by taking the supremum of a given gauge on each "face"
(pullback by a map of domains), as well as on selected differences between faces. -/
def lift (s : Gauge D) (face : I → D → D') (test : J → DiffTest I)
    (h : Nonempty I) (cover : ∀ y, ∃ i x, face i x = y) : Gauge D' where
  loss := 2 * s.loss
  one_le_loss := one_le_mul_of_one_le_of_one_le (by norm_num) s.one_le_loss
  Bounds f A :=
    (∀ i, s.Bounds (fun x => f (face i x)) A) ∧ (∀ j, s.Bounds (diff face (test j) f) A)
  b_nonneg hf := (hf.1 (Classical.choice h)).nonneg
  b_norm_le hf y := by obtain ⟨i, x, rfl⟩ := cover y; exact (hf.1 i).norm_le x
  const u := ⟨fun _ => s.const u, fun _ => by
    unfold diff; simp only [sub_self, smul_zero]; exact s.zero.mono (norm_nonneg u)⟩
  b_map hf L := ⟨fun i => (hf.1 i).map L, fun j =>
    ((hf.2 j).map L).congr fun x => by simp only [diff, map_smul, map_sub]⟩
  b_bilin hf hg L := ⟨fun i =>
    ((hf.1 i).bilin (hg.1 i) L).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left s.loss_pos.le (by norm_num)) (norm_nonneg L))
        (hf.1 i).nonneg) (hg.1 i).nonneg),
    fun j => by
      have a := (hf.2 j).bilin (hg.1 (test j).hi) L
      have b := (hf.1 (test j).lo).bilin (hg.2 j) L
      exact ((a.add b).congr (diff_bilin _ _ _ _ _)).mono
        (by rw [← two_mul]; simp only [mul_assoc, le_refl])⟩
  closed := by
    intro E _ _ f A hf
    constructor
    · intro i
      exact s.closed fun x _ _ hc payTest =>
        hf (face i ∘ x) _ _ hc fun hg => payTest (hg.1 i)
    · intro j
      -- A finite-point test on a difference is still a finite-point test.
      apply s.closed
      intro K _ x L c hc payTest
      let t := test j
      let y := Sum.elim (face t.hi ∘ x) (face t.lo ∘ x)
      let M := Sum.elim (fun k => t.factor • L k) (fun k => -(t.factor • L k))
      have split (g : D' → E) :
          ∑ k, M k (g (y k)) = ∑ k, L k (diff face t g (x k)) := by
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        simp [M, y, diff, sub_eq_add_neg]
      rw [← split]
      exact hf y M c hc fun hg => (split _).trans_le (payTest (hg.2 j))

/-- Paired differences (also iterable to handle mixed differences). -/
def pair (s : Gauge D) (r : ℝ) : Gauge (Bool × D) :=
  s.lift Prod.mk (fun (_ : Unit) => ⟨false, true, r⟩) ⟨false⟩
    (fun y => ⟨y.1, y.2, rfl⟩)

theorem pair_loss (s : Gauge D) (r : ℝ) : (s.pair r).loss = 2 * s.loss := rfl

variable {r : ℝ} {F : Bool × D → E}

theorem pair_iff : (s.pair r).Bounds F A ↔
    (∀ b, s.Bounds (fun x => F (b, x)) A) ∧
    s.Bounds (fun x => r • (F (true, x) - F (false, x))) A :=
  ⟨fun h => ⟨h.1, h.2 ()⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

theorem Bounds.face (hf : (s.pair r).Bounds F A) (b : Bool) :
    s.Bounds (fun x => F (b, x)) A := hf.1 b

theorem Bounds.delta (hf : (s.pair r).Bounds F A) :
    s.Bounds (fun x => r • (F (true, x) - F (false, x))) A := hf.2 ()

theorem Bounds.pair (hf : s.Bounds f A) (r : ℝ) :
    (s.pair r).Bounds (fun x => f x.2) A :=
  pair_iff.mpr ⟨fun _ => hf, by
    simp only [sub_self, smul_zero]; exact s.zero.mono hf.nonneg⟩

end Gauge

/-!
### Horizontal Fourier gauge

The basic (order-zero, horizontal) gauge is inspired by the finite weighted
band expansion in Paper I, Proposition 'Horizontal bands in a transported
longitude'. We want strength A to mean that our function is contained in A
times the convex hull of:
* single plane waves, with exponential frequency cost;
* arbitrary errors bounded by exp(-cap).

By using a symmetric subadditive cost, we can multiply functions without
explicitly tracking the expansion. By testing against functionals involving
only finitely many points, we have closure under limits and integrals without
additional compactness arguments. And these tests are sufficient to project
onto the low-cost bands, by finite sampling (in a later file).
-/

open scoped RealInnerProductSpace

variable {D : ℕ}

def wave (k : V D) (φ : ℝ) (x : V D) : ℝ := Real.cos (⟪k, x⟫ + φ)

theorem abs_wave_le (k : V D) (φ : ℝ) (x : V D) : |wave k φ x| ≤ 1 :=
  Real.abs_cos_le_one _

theorem wave_shift (k : V D) (φ : ℝ) (x h : V D) :
    wave k φ (x + h) = wave k (⟪k, h⟫ + φ) x := by
  rw [wave, wave, inner_add_right, add_assoc]

theorem wave_mul (k l : V D) (φ ψ : ℝ) (x : V D) :
    wave k φ x * wave l ψ x =
    (wave (k + l) (φ + ψ) x + wave (k - l) (φ - ψ) x) / 2 := by
  unfold wave
  rw [inner_add_left, inner_sub_left,
    add_add_add_comm ⟪k, x⟫, sub_add_sub_comm ⟪k, x⟫, Real.cos_add (⟪k, x⟫ + _),
    Real.cos_sub]
  ring

/-- A single atom of budget `A` is a residual, or a plane wave. -/
inductive Atom (w : Weight) (A : ℝ) : (R2 → E) → Prop
  | tiny {f} (h : ∀ x, ‖f x‖ ≤ A * Real.exp (-w.cap)) : Atom w A f
  | plane (k : R2) (φ : ℝ) (u : E) (h : ‖u‖ ≤ A * Real.exp (-w.cost k)) :
      Atom w A (fun x => wave k φ x • u)

variable {w : Weight} {A B : ℝ} {f : R2 → E}

theorem Atom.nonneg (hf : Atom w A f) : 0 ≤ A := by
  cases hf with
  | tiny h => exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (Real.exp_pos _)
  | plane _ _ _ h => exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (Real.exp_pos _)

theorem Atom.norm_le (hf : Atom w A f) (x : R2) : ‖f x‖ ≤ A := by
  have hn := hf.nonneg
  cases hf with
  | tiny h =>
    exact (h x).trans (mul_le_of_le_one_right hn
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr w.cap_nonneg)))
  | plane k φ u h =>
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_wave_le k φ x)).trans <|
      h.trans (mul_le_of_le_one_right hn
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (w.cost_nonneg _))))

theorem Atom.map (hf : Atom w A f) (L : E →L[ℝ] F) :
    Atom w (‖L‖ * A) (fun x => L (f x)) := by
  have le {u} {R : ℝ} (h : ‖u‖ ≤ A * R) : ‖L u‖ ≤ ‖L‖ * A * R :=
    (L.le_opNorm u).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq
      (mul_assoc ..).symm)
  cases hf with
  | tiny h => exact .tiny fun x => le (h x)
  | plane _ _ _ h => simp only [map_smul]; exact .plane _ _ _ (le h)

theorem Atom.shift (hf : Atom w A f) (y : R2) :
    Atom w A (fun x => f (x + y)) := by
  cases hf with
  | tiny h => exact .tiny fun _ => h _
  | plane _ _ _ h => simp only [wave_shift]; exact .plane _ _ _ h

/-- Pointwise bipolar of weighted plane waves and residuals.
We can take a pullback (`p`) before closing, useful e.g. for a
gauge which only observes a local window. -/
structure SheetBound (w : Weight) {X : Type} (p : X → R2) (f : X → E) (A : ℝ) : Prop where
  test {I : Type} [Fintype I] (x : I → X) (L : I → E →L[ℝ] ℝ)
      (c : ℝ) (hc : 0 ≤ c) (h : ∀ {B g}, Atom w B g → ∑ i, L i (g (p (x i))) ≤ c * B) :
      ∑ i, L i (f (x i)) ≤ c * A

variable {X Y : Type} {p : X → R2} {q : Y → R2} {u : Weight}

theorem Atom.sheet (hf : Atom w A f) : SheetBound w p (fun x => f (p x)) A :=
  ⟨fun _ _ _ _ h => h hf⟩

namespace SheetBound

variable {f : X → E}

theorem nonneg (hf : SheetBound w p f A) : 0 ≤ A := by
  simpa using hf.test (@Empty.elim X) Empty.elim 1 zero_le_one
    (fun hg => by simpa using hg.nonneg)

theorem norm_test (hf : SheetBound w p f A) {I : Type} [Fintype I] (x : I → X)
    (a : I → ℝ) {c} (hc : 0 ≤ c)
    (h : ∀ {B} {g : R2 → E}, Atom w B g → ‖∑ i, a i • g (p (x i))‖ ≤ B * c) :
    ‖∑ i, a i • f (x i)‖ ≤ A * c := by
  obtain ⟨L, hL, he⟩ := exists_dual_vector'' ℝ (∑ i, a i • f (x i))
  change L _ = ‖_‖ at he
  rw [← he, map_sum, mul_comm]
  simp only [map_smul]
  refine hf.test x (fun i => a i • L) _ hc (fun {B g} hg => ?_)
  simp_rw [smul_apply, ← map_smul, ← map_sum, mul_comm c]
  exact (le_abs_self _).trans <| (L.le_opNorm _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) hL).trans (h hg)

/-- To control any linear pointwise operation (possibly also pulling back
the input by a map `φ`) it suffices to check on atoms. -/
theorem transfer (hf : SheetBound w p f A) (φ : Y → X) (K : Y → E →L[ℝ] F)
    (r : ℝ) (hr : 0 ≤ r)
    (hk : ∀ {B g}, Atom w B g → SheetBound u q (fun x => K x (g (p (φ x)))) (r * B)) :
    SheetBound u q (fun x => K x (f (φ x))) (r * A) :=
  ⟨fun x L c hc h =>
    (hf.test (φ ∘ x) (fun i => (L i).comp (K (x i))) (c * r) (mul_nonneg hc hr)
      (fun hg => ((hk hg).test x L c hc h).trans_eq (mul_assoc ..).symm)).trans_eq
        (mul_assoc ..)⟩

private theorem bilin_wave (k l : R2) (φ ψ : ℝ) (u : E) (v : F)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ‖u‖ ≤ A * Real.exp (-w.cost k)) (hv : ‖v‖ ≤ B * Real.exp (-w.cost l))
    (L : E →L[ℝ] F →L[ℝ] G) :
    SheetBound w p (fun x => L (wave k φ (p x) • u) (wave l ψ (p x) • v)) (‖L‖ * A * B) := by
  let z := (1 / 2 : ℝ) • L u v
  have split x : L (wave k φ x • u) (wave l ψ x • v) =
      wave (k + l) (φ + ψ) x • z + wave (k - l) (φ - ψ) x • z := by
    simp only [map_smul, smul_apply, z]
    rw [smul_comm, smul_smul, wave_mul, ← add_smul, smul_smul, ← div_eq_mul_one_div]
  have hn (a) (ha : w.cost a ≤ w.cost k + w.cost l) :
      ‖z‖ ≤ (‖L‖ * A * B / 2) * Real.exp (-w.cost a) := by
    have he := Real.exp_le_exp.mpr (neg_le_neg ha)
    rw [neg_add, Real.exp_add] at he
    unfold z
    pay [hA, hB, hu, hv, he]
  have hsub : w.cost (k - l) ≤ w.cost k + w.cost l := by
    simpa only [sub_eq_add_neg, w.cost_neg] using w.cost_add k (-l)
  refine ⟨fun _ _ _ _ test => ?_⟩
  simp_rw [split, map_add, Finset.sum_add_distrib]
  exact (add_le_add (test (.plane _ _ _ (hn _ (w.cost_add k l))))
    (test (.plane _ _ _ (hn _ hsub)))).trans_eq (by rw [← mul_add, add_halves])

theorem bilin {g : X → F} (hf : SheetBound w p f A) (hg : SheetBound w p g B)
    (L : E →L[ℝ] F →L[ℝ] G) :
    SheetBound w p (fun x => L (f x) (g x)) (‖L‖ * A * B) := by
  refine hg.transfer id (fun x => L (f x)) _ (mul_nonneg (norm_nonneg L) hf.nonneg) ?_
  intro C u hu
  have hC := hu.nonneg
  rw [mul_right_comm]
  refine hf.transfer id (fun x => L.flip (u (p x))) _ (by positivity) ?_
  intro D v hv
  have hD := hv.nonneg
  rw [mul_right_comm]
  change SheetBound w p (fun x => L (v (p x)) (u (p x))) _
  have h := hv.norm_le
  cases hv with
  | tiny hv =>
    refine Atom.sheet (f := fun x => L (v x) (u x)) (.tiny fun x => ?_)
    pay [hv x, hu.norm_le x, hD]
  | plane k φ a hv =>
    cases hu with
    | tiny hu =>
      refine Atom.sheet (f := fun x => L (wave k φ x • a) (u x)) (.tiny fun x => ?_)
      pay [h x, hu x, hC]
    | plane l ψ b hu => exact bilin_wave k l φ ψ a b hD hC hv hu L

end SheetBound

def sheetGauge (w : Weight) (p : X → R2) : Gauge X where
  loss := 1
  one_le_loss := le_rfl
  Bounds := SheetBound w p
  b_nonneg h := h.nonneg
  b_norm_le hf x := by
    simpa using hf.norm_test (fun _ : Unit => x) (fun _ => 1) zero_le_one
      (fun hg => by simpa using hg.norm_le (p x))
  const u := by
    have h := Atom.sheet (p := p) (.plane (w := w) (A := ‖u‖) 0 0 u (by simp [w.cost_zero]))
    simpa [wave] using h
  b_map hf L := hf.transfer id (fun _ => L) _ (norm_nonneg _) (fun hg => (hg.map L).sheet)
  b_bilin hf hg L := by rw [one_mul]; exact hf.bilin hg L
  closed h := ⟨fun x L c hc test =>
    h x L c hc (fun hg => hg.test x L c hc test)⟩

/-- The horizontal spectral gauge on the full plane. -/
def Hor (w : Weight) : Gauge R2 := sheetGauge w id

theorem hor_loss : (Hor w).loss = 1 := rfl

theorem Atom.bounds (hf : Atom w A f) : (Hor w).Bounds f A := hf.sheet (p := id)

theorem hor_trivial : (Hor Weight.trivial).Bounds f A ↔ ∀ x, ‖f x‖ ≤ A :=
  ⟨fun hf => hf.norm_le, fun h =>
    (Atom.tiny (fun x => (h x).trans (by simp [Weight.trivial]))).bounds⟩

/-! Complex plane charges -/

theorem hor_exp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (w : Weight) (k : R2) (v : E) :
    (Hor w).Bounds (fun x => Complex.exp (Complex.I * (⟪k, x⟫ : ℝ)) • v)
      (2 * (‖v‖ * Real.exp (w.cost k))) := by
  have hc : ‖v‖ ≤ ‖v‖ * Real.exp (w.cost k) * Real.exp (-w.cost k) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have hi : ‖Complex.I • v‖ = ‖v‖ := by simp [norm_smul]
  rw [two_mul]
  refine ((Atom.plane k 0 _ hc).bounds.add
    (Atom.plane k (-(Real.pi / 2)) _ (hi.trans_le hc)).bounds).congr ?_
  intro x
  rw [wave, wave, add_zero, ← sub_eq_add_neg, Real.cos_sub_pi_div_two,
    ← IsScalarTower.algebraMap_smul ℂ, ← IsScalarTower.algebraMap_smul ℂ (Real.sin _),
    smul_smul, ← add_smul, mul_comm Complex.I]
  simp [Complex.exp_mul_I]

theorem hor_line (w : Weight) (a : ℝ) (i : Fin 2) :
    (Hor w).Bounds (fun x => Complex.exp (Complex.I * (a * x i : ℝ)))
      (2 * Real.exp (w.cost (a • unitVec i))) := by
  have hb := hor_exp w (a • unitVec i) (1 : ℂ)
  rw [norm_one, one_mul] at hb
  refine hb.congr fun x => ?_
  rw [real_inner_smul_left, unitVec, EuclideanSpace.inner_single_left]
  simp

/-! ### Restrictions, shifts and cost adjustments -/

theorem SheetBound.shift {f : X → E} (hf : SheetBound w p f A)
    (φ : Y → X) (h : R2) (he : ∀ y, p (φ y) = q y + h) :
    SheetBound w q (f ∘ φ) A :=
  ⟨fun y _ _ hc test =>
    hf.test (φ ∘ y) _ _ hc (fun hg => by
      simp only [Function.comp_apply, he]
      exact test (hg.shift h))⟩

theorem SheetBound.restrict {f : X → E} (hf : SheetBound w p f A)
    (φ : Y → X) (he : ∀ y, p (φ y) = q y) : SheetBound w q (f ∘ φ) A :=
  hf.shift φ 0 (fun y => by rw [he, add_zero])

theorem Gauge.Bounds.hor_shift (hf : (Hor w).Bounds f A) (y : R2) :
    (Hor w).Bounds (fun x => f (x + y)) A :=
  SheetBound.shift hf (· + y) y (fun _ => rfl)

theorem Weight.cost_eq {k : R2} (hk : k ∉ w.low) : w.cost k = w.cap :=
  (w.cost_le k).antisymm (not_lt.mp (hk ∘ w.mem_low.mpr))

@[elab_as_elim]
theorem Atom.low_cases {motive : (R2 → E) → Prop} (hf : Atom w A f)
    (tiny : ∀ g, (∀ x, ‖g x‖ ≤ A * Real.exp (-w.cap)) → motive g)
    (low : ∀ l ∈ w.low, ∀ ψ u, ‖u‖ ≤ A * Real.exp (-w.cost l) →
      motive (fun y => wave l ψ y • u)) : motive f := by
  cases hf with
  | tiny h => exact tiny _ h
  | plane l ψ u h =>
    by_cases hl : l ∈ w.low
    · exact low l hl ψ u h
    rw [Weight.cost_eq hl] at h
    exact tiny _ fun _ => (norm_smul ..).le.trans
      ((mul_le_of_le_one_left (norm_nonneg _) (abs_wave_le ..)).trans h)

/-- A linear frequency transfer. -/
structure Tweak (u w : Weight) (L : R2 → R2) (d : ℝ) : Prop where
  cap : u.cap ≤ w.cap + d
  cost (k) : k ∈ w.low → u.cost (L k) ≤ w.cost k + d

theorem slide_fee (ha : 0 ≤ A) {b c d : ℝ} (h : b ≤ c + d) :
    A * Real.exp (-c) ≤ Real.exp d * A * Real.exp (-b) := by
  rw [mul_comm _ A, mul_assoc, ← Real.exp_add]
  gcongr
  linarith only [h]

theorem SheetBound.pull {f : X → E} (hf : SheetBound w p f A)
    {P L : R2 → R2} (hp : ∀ k x, ⟪k, P x⟫ = ⟪L k, x⟫)
    (φ : Y → X) (he : ∀ y, p (φ y) = P (q y))
    {d} (h : Tweak u w L d) : SheetBound u q (f ∘ φ) (Real.exp d * A) := by
  refine hf.transfer φ (fun _ => ContinuousLinearMap.id ℝ E) _ (Real.exp_pos _).le ?_
  intro B g hg
  simp only [he, ContinuousLinearMap.id_apply]
  apply Atom.sheet (f := fun x => g (P x))
  have hb := hg.nonneg
  refine hg.low_cases ?_ ?_
  · intro _ ht
    exact .tiny fun _ => (ht _).trans (slide_fee hb h.cap)
  · intro k hk ψ v hv
    simp only [wave, hp]
    exact .plane (L k) ψ v (hv.trans (slide_fee hb (h.cost k hk)))

theorem Tweak.zero (hc : u.cap ≤ w.cap) (hk : ∀ k ∈ w.low, u.cost k ≤ w.cost k) :
    Tweak u w id 0 :=
  ⟨by simpa, fun k h => by simpa using hk k h⟩

theorem SheetBound.weaken {f : X → E} (hf : SheetBound w p f A)
    (hc : u.cap ≤ w.cap) (hk : ∀ k, u.cost k ≤ w.cost k) :
    SheetBound u p f A := by
  simpa using hf.pull (P := id) (fun _ _ => rfl) id (q := p) (fun _ => rfl)
    (Tweak.zero hc fun k _ => hk k)

end VorticityPreparation.VortexLayer.Spec

end

end OAI.MathematicalPhysics.NavierStokes
