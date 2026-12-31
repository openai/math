module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Interp
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Polynomial algebra, differentials, sampling

We develop algebraic calculus for polynomial maps (directions
and target arbitrary real vector spaces), and universal finite
interpolation on a prescribed set in finite dimension, e.g., a sphere.

The differential `delta` is useful for linearizing arbitrary polynomial
models (for instance the variation field used to cancel a bad frequency
interaction), even without a topology. `Gap` gives a short route to chain rule,
using interpolation to analyze a simultaneous change of line and basepoint.
Finally `Sampler` supports continuous selection.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly

set_option autoImplicit false

open scoped FastAdditive

variable {E F G H : Type*}
  [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  [AddCommGroup H] [Module ℝ H]
  {n m : ℕ} {ι : Type*}

namespace Map

variable {f : E → F}

private theorem shift {p : ℝ → E} (hp : Uni (m+1) p) :
    ∃ x : E, ∃ q : ℝ → E, Uni m q ∧ ∀ t, p t = x + t • q t := by
  obtain ⟨c, hc⟩ := hp
  refine ⟨c 0, _, ⟨fun i => c i.succ, fun _ => rfl⟩, ?_⟩
  intro t
  rw [hc, Fin.sum_univ_succ]
  simp [pow_succ', Finset.smul_sum, smul_smul]

/-- Linewise polynomiality implies polynomiality (`Map`). To pass
from curves of degree m to m+1, peel off the constant term and
interpolate lines in the direction of the remaining factor. -/
theorem of_line (hf : ∀ x y, Uni n (fun t => f (x + t • y))) : Map n f := by
  intro m p hp
  induction m generalizing p with
  | zero =>
    obtain ⟨c, hc⟩ := hp
    rw [show p = fun _ => c 0 from funext fun t => by simpa using hc t]
    exact Uni.const _
  | succ m ih =>
    obtain ⟨x, q, hq, h⟩ := shift hp
    have e (t : ℝ) := (hf x (q t)).interp (node_injective n) t
    rw [funext h, funext e, show (m+1)*n = n + m*n by ring]
    exact Uni.sum _ fun i _ => (weight_poly _ i).smul
      (ih ((Uni.const _).add (hq.const_smul _)))

variable {d : ℕ}

theorem comp_one {g : H → E} (hf : Map d f) (hg : Map 1 g) :
    Map d (fun x => f (g x)) := by simpa only [one_mul] using hf.comp hg

theorem of_linear (L : E →ₗ[ℝ] F) : Map 1 (fun x => L x) :=
  id.linear _

theorem of_interp (h : ∀ (x y : E) (t : ℝ),
    f (x + t • y) = ∑ j, weight (node d) t j • f (x + node d j • y)) :
    Map d f := by
  refine of_line fun x y => ?_
  rw [funext (h x y)]
  exact Uni.sum _ fun j _ => (weight_poly _ j).smul_const _

theorem interp (hf : Map d f) (x y : E) (t : ℝ) :
    f (x + t • y) = ∑ j, weight (node d) t j • f (x + node d j • y) :=
  (hf.line x y).interp (node_injective d) t

theorem of_post (L : ι → F →ₗ[ℝ] G)
    (he : ∀ x y, (∀ i, L i x = L i y) → x = y)
    (hf : ∀ i, Map d (fun x => L i (f x))) :
    Map d f := by
  refine of_interp (fun x y t => he _ _ (fun i => ?_))
  simp only [map_sum, map_smul]
  exact (hf i).interp x y t

theorem of_injective (L : F →ₗ[ℝ] G) (hL : Function.Injective L)
    (hf : Map d (fun x => L (f x))) :
    Map d f :=
  of_post (fun _ : Unit => L) (fun _ _ h => hL (h ())) (fun _ => hf)

theorem subtype (hf : Map d f) (S : Submodule ℝ F) (h : ∀ x, f x ∈ S) :
    Map d (fun x => (⟨f x, h x⟩ : S)) :=
  of_injective S.subtype Subtype.val_injective hf

theorem linearOn (hf : Map d f) (S : Submodule ℝ F) (h : ∀ x, f x ∈ S)
    (L : S →ₗ[ℝ] G) :
    Map d (fun x => L ⟨f x, h x⟩) :=
  (hf.subtype S h).linear L

theorem mem {u : ℝ → F} (hu : Map d u) (S : Submodule ℝ F)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t ∈ S) (t : ℝ) :
    u t ∈ S := by
  rw [hu.uni.interp (node_injective d) t]
  exact S.sum_mem fun _ _ => S.smul_mem _ (h _ (node_mem _ _))

open MeasureTheory

theorem interval {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure ℝ} {f : E → ℝ → V} {a b : ℝ}
    (hf : ∀ t ∈ Set.uIcc a b, Map d (fun x => f x t))
    (hi : ∀ x, IntervalIntegrable (f x) μ a b) :
    Map d (fun x => ∫ t in a..b, f x t ∂μ) := by
  apply of_interp
  intro x y t
  simp_rw [← intervalIntegral.integral_smul]
  rw [← intervalIntegral.integral_finsetSum]
  · exact intervalIntegral.integral_congr fun _ h => (hf _ h).interp x y t
  · exact fun _ _ => (hi _).smul _

end Map

/-! ### Differentials -/

/-- Interpolation weights for a difference quotient, extended polynomially at zero. -/
def slopeWeight (z : Fin (n+1) → ℝ) (t : ℝ) (j : Fin (n+1)) : ℝ :=
  ∑ i : Fin n, t ^ i.val * dual z i.succ j

theorem slopeWeight_uni (z : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    Uni n (fun t => slopeWeight z t j) :=
  Uni.sum _ fun i _ => Uni.mono_pow (Nat.le_of_lt i.isLt) _

theorem slopeWeight_mul (z : Fin (n+1) → ℝ) (t : ℝ) (j : Fin (n+1)) :
    t * slopeWeight z t j = weight z t j - weight z 0 j := by
  unfold weight slopeWeight
  rw [Fin.sum_univ_succ (n := n), Fin.sum_univ_succ (n := n)]
  simp [pow_succ', Finset.mul_sum, mul_assoc]

theorem slope_interp {z : Fin (n+1) → ℝ} (hz : Function.Injective z)
    {f : ℝ → F} (hf : Uni n f) (t : ℝ) :
    f t - f 0 = t • ∑ i, slopeWeight z t i • f (z i) := by
  rw [hf.interp hz t, hf.interp hz 0]
  simp only [Finset.smul_sum, smul_smul, slopeWeight_mul, sub_smul, Finset.sum_sub_distrib]

theorem Map.slope {f : ℝ → F} (hf : Map n f) {t : ℝ} (ht : t ≠ 0) :
    t⁻¹ • (f t - f 0) = ∑ i, slopeWeight (node n) t i • f (node n i) := by
  rw [slope_interp (node_injective n) hf.uni, inv_smul_smul₀ ht]

/-- The difference of two curves is exactly t times a polynomial
with given constant term. -/
def Gap (f g : ℝ → F) (d : F) : Prop :=
  ∃ n : ℕ, ∃ r : ℝ → F, Uni n r ∧ r 0 = d ∧ ∀ t, f t - g t = t • r t

namespace Gap

variable {f g h : ℝ → F} {d e : F}

theorem unique (hf : Gap f g d) (hg : Gap f g e) : d = e := by
  obtain ⟨n, r, hr, rfl, h⟩ := hf
  obtain ⟨m, s, hs, rfl, h'⟩ := hg
  let z (i : Fin (max n m + 1)) : ℝ := i.val + (1 : ℝ)
  have hz : Function.Injective z :=
    (add_left_injective _).comp (Nat.cast_injective.comp Fin.val_injective)
  refine congrFun ((hr.mono (le_max_left ..)).ext (hs.mono (le_max_right ..)) hz ?_) _
  intro i
  have he : z i ≠ 0 := by unfold z; positivity
  exact smul_right_injective _ he ((h _).symm.trans (h' _))

theorem trans (hf : Gap f g d) (hg : Gap g h e) : Gap f h (d+e) := by
  obtain ⟨n, r, hr, rfl, h1⟩ := hf
  obtain ⟨m, s, hs, rfl, h2⟩ := hg
  refine ⟨_, _, (hr.mono (le_max_left ..)).add (hs.mono (le_max_right ..)), rfl, fun t => ?_⟩
  rw [smul_add, ← h1, ← h2, sub_add_sub_cancel]

theorem of_sub (h : ∀ t, f t - g t = t • d) : Gap f g d :=
  ⟨0, _, Uni.const _, rfl, h⟩

theorem line (x v : F) : Gap (fun t => x + t • v) (fun _ => x) v :=
  of_sub fun _ => add_sub_cancel_left ..

theorem scale (hf : Gap f g d) (c : ℝ) :
    Gap (fun t => f (t*c)) (fun t => g (t*c)) (c • d) := by
  obtain ⟨n, r, hr, rfl, h⟩ := hf
  refine ⟨_, _, (hr.comp (Uni.id.smul_const c)).const_smul c, by simp, fun t => ?_⟩
  rw [h, mul_smul]
  rfl

/-- Chain rule with degree-explicit derivative formula. -/
theorem chain {z : Fin (n+1) → ℝ} (hz : Function.Injective z)
    {u : F → G} (hu : Map n u) (hf : Gap f g d) (hg : Uni m g) :
    Gap (fun t => u (f t)) (fun t => u (g t))
      (∑ i, slopeWeight z 0 i • u (g 0 + z i • d)) := by
  obtain ⟨k, r, hr, rfl, h⟩ := hf
  refine ⟨_, _, Uni.sum _ (fun i _ =>
    (slopeWeight_uni z i).smul (hu ((hg.mono (le_max_left ..)).add
      ((hr.mono (le_max_right ..)).const_smul (z i))))), rfl, fun t => ?_⟩
  dsimp only
  rw [show f t = g t + t • r t by rw [← h, add_sub_cancel]]
  simpa using slope_interp hz (hu.line (g t) (r t)) t

end Gap

open Classical in
/-- Algebraic differential of a polynomial (also defined off that domain). -/
def delta (u : E → F) (x : E) : E →ₗ[ℝ] F :=
  if h : ∃ L : E →ₗ[ℝ] F, ∀ v, Gap (fun t => u (x+t • v)) (fun _ => u x) (L v)
    then h.choose else 0

namespace Map

variable {u : E → F}

theorem gap (hu : Map n u) (x v : E) :
    Gap (fun t => u (x+t • v)) (fun _ => u x) (delta u x v) := by
  unfold delta
  split
  · rename_i h
    exact h.choose_spec _
  · rename_i h
    exfalso
    apply h
    let z := node n
    let d (v : E) := ∑ i, slopeWeight z 0 i • u (x + z i • v)
    have h1 (v : E) : Gap (fun t => u (x+t • v)) (fun _ => u x) (d v) :=
      Gap.chain (node_injective n) hu (Gap.line x v) (Uni.const (d := 0) _)
    refine ⟨⟨⟨d, ?_⟩, ?_⟩, h1⟩
    · intro v w
      apply (h1 (v+w)).unique
      refine Gap.trans ?_ (h1 w)
      have hv : Gap (fun t => x+t • (v+w)) (fun t => x+t • w) v :=
        Gap.of_sub fun t => by rw [smul_add, add_sub_add_left_eq_sub, add_sub_cancel_right]
      simpa using Gap.chain (node_injective n) hu hv ((Uni.const _).add (Uni.id.smul_const _))
    · intro c v
      change d (c • v) = c • d v
      apply (h1 _).unique
      simpa [smul_smul] using (h1 v).scale c

theorem delta_eq (hu : Map n u) {z : Fin (n+1) → ℝ} (hz : Function.Injective z) (x v : E) :
    delta u x v = ∑ i, slopeWeight z 0 i • u (x + z i • v) :=
  (hu.gap x v).unique (Gap.chain hz hu (Gap.line x v) (Uni.const (d := 0) _))

theorem delta_comp {g : F → G} (hg : Map m g) (hu : Map n u) (x v : E) :
    delta (fun x => g (u x)) x v = delta g (u x) (delta u x v) := by
  rw [hg.delta_eq (node_injective m)]
  exact ((hg.comp hu).gap x v).unique
    (Gap.chain (node_injective m) hg (hu.gap x v) (Uni.const (d := 0) _))

theorem delta_dir (hu : Map n u) (v : E) : Map n (fun x => delta u x v) := by
  simp_rw [hu.delta_eq (node_injective n)]
  exact sum _ (fun _ _ => (hu.comp_one (id.add (const _))).const_smul _)

theorem delta_deg (hu : Map n u) : Map n (delta u) :=
  of_post (LinearMap.flip (LinearMap.id : (E →ₗ[ℝ] F) →ₗ[ℝ] _))
    (fun _ _ h => LinearMap.ext h) hu.delta_dir

theorem delta_add {w : E → F} (hu : Map n u) (hw : Map n w) (x v : E) :
    delta (fun x => u x + w x) x v = delta u x v + delta w x v := by
  have h := node_injective n
  simp [(hu.add hw).delta_eq h, hu.delta_eq h, hw.delta_eq h, smul_add, Finset.sum_add_distrib]

theorem delta_const (z : F) (x v : E) :
    delta (fun _ => z) x v = 0 :=
  ((const (d := 0) z).gap x v).unique (Gap.of_sub fun _ => by simp)

theorem delta_of_linear (L : E →ₗ[ℝ] F) (x v : E) :
    delta L x v = L v :=
  ((of_linear L).gap x v).unique (Gap.of_sub fun _ => by simp)

theorem delta_linear (hu : Map n u) (L : F →ₗ[ℝ] G) (x v : E) :
    delta (fun x => L (u x)) x v = L (delta u x v) := by
  rw [(of_linear L).delta_comp hu, delta_of_linear]

theorem delta_prod {w : E → G} (hu : Map n u) (hw : Map m w) (x v : E) :
    delta (fun x => (u x, w x)) x v = (delta u x v, delta w x v) :=
  let h := (hu.mono (le_max_left ..)).prod (hw.mono (le_max_right ..))
  Prod.ext (h.delta_linear (.fst ..) x v).symm (h.delta_linear (.snd ..) x v).symm

theorem delta_bilinear {w : E → G} (hu : Map n u) (hw : Map m w)
    (B : F →ₗ[ℝ] G →ₗ[ℝ] H) (x v : E) :
    delta (fun x => B (u x) (w x)) x v =
      B (delta u x v) (w x) + B (u x) (delta w x v) := by
  have h := (hu.mono (le_max_left ..)).prod (hw.mono (le_max_right ..))
  have hb : Map (1+1) (fun p : F × G => B p.1 p.2) :=
    id.fst.bilinear id.snd B
  refine (hb.delta_comp h x v).trans ?_
  rw [hu.delta_prod hw]
  generalize u x = a, w x = b, delta u x v = c, delta w x v = d
  rw [show (c, d) = ((c, 0) + (0, d) : F × G) by simp, map_add]
  exact congrArg₂ (· + ·)
    ((hb.gap _ _).unique (Gap.of_sub fun _ => by simp))
    ((hb.gap _ _).unique (Gap.of_sub fun _ => by simp))

theorem delta_mul {R : Type*} [Ring R] [Algebra ℝ R] {u w : E → R}
    (hu : Map n u) (hw : Map m w) (x v : E) :
    delta (fun x => u x * w x) x v = delta u x v * w x + u x * delta w x v :=
  hu.delta_bilinear hw (LinearMap.mul ℝ R) x v

/-- Compatibility with normed space line derivative. -/
theorem hasLineDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : E → V} (hu : Map n u) (x v : E) :
    HasLineDerivAt ℝ u (delta u x v) x v := by
  obtain ⟨k, r, ⟨c, hc⟩, he, h⟩ := hu.gap x v
  have hr : DifferentiableAt ℝ r 0 := by rw [funext hc]; fun_prop
  unfold HasLineDerivAt
  simp_rw [sub_eq_iff_eq_add.mp (h _)]
  simpa [he] using ((hasDerivAt_id' 0).smul hr.hasDerivAt).add_const (u x)

end Map

/-! ### Continuity and sampling on a prescribed set in fixed finite dimension -/

theorem weight_continuous (z : Fin n → ℝ) (i : Fin n) :
    Continuous (fun t => weight z t i) := by unfold weight; fun_prop

theorem slopeWeight_continuous (z : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    Continuous (fun t => slopeWeight z t i) := by unfold slopeWeight; fun_prop

variable [Fintype ι]

theorem gridWeight_continuous (z : Fin n → ℝ) (j : ι → Fin n) :
    Continuous (fun x => gridWeight z x j) :=
  continuous_finsetProd _ fun i _ => (weight_continuous _ _).comp (continuous_apply i)

theorem Map.continuous [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {f : (ι → ℝ) → F} (hf : Map n f) : Continuous f := by
  classical
  rw [funext (hf.sep.interp (node_injective _))]
  exact continuous_finsetSum _ fun _ _ => (gridWeight_continuous _ _).smul continuous_const

/-- Finite sampling on S. See `Sampler.recover`. -/
structure Sampler (n : ℕ) (S : Set (ι → ℝ)) where
  k : ℕ
  pt : Fin k → (ι → ℝ)
  mem (i) : pt i ∈ S
  coeff : (ι → ℝ) → Fin k → ℝ
  continuous : Continuous coeff
  grid (x) (_ : x ∈ S) :
    ∑ i, coeff x i • gridWeight (node n) (pt i) = gridWeight (node n) x

variable {S : Set (ι → ℝ)}

-- Pick a basis among grid-weight vectors; extend its coordinate functionals everywhere.

instance (n : ℕ) (S : Set (ι → ℝ)) : Nonempty (Sampler n S) := by
  classical
  let v := gridWeight (node n) (ι := ι)
  have hv : Continuous v := continuous_pi fun j => gridWeight_continuous _ j
  let w := fun x : S => v x.val
  obtain ⟨J, e, _, hs, h⟩ := exists_linearIndependent' ℝ w
  have := h.finite
  let p := (Finite.equivFin J).symm
  let L := Fintype.linearCombination ℝ ((w ∘ e) ∘ p)
  obtain ⟨G, hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (linearIndependent_iff_injective_fintypeLinearCombination.mp (h.comp p p.injective)))
  refine ⟨⟨_, fun i => (e (p i)).val, fun i => (e (p i)).property, G ∘ v,
    G.continuous_of_finiteDimensional.comp hv, ?_⟩⟩
  intro x hx
  change L (G (v x)) = v x
  have : v x ∈ L.range := by
    rw [Fintype.range_linearCombination, p.surjective.range_comp, hs]
    exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨y, hy⟩ := this
  rw [← hy, ← LinearMap.comp_apply G L y, hG]
  rfl

/-- Reconstruction from samples on any set in fixed finite dimension. -/
theorem Sampler.recover (p : Sampler n S) {f : (ι → ℝ) → F} (hf : Map n f)
    {x : ι → ℝ} (hx : x ∈ S) :
    f x = ∑ i, p.coeff x i • f (p.pt i) := by
  classical
  let L := Fintype.linearCombination ℝ (fun j : ι → Fin (n+1) => f (node n ∘ j))
  have e (y) : f y = L (gridWeight (node n) y) := hf.sep.interp (node_injective _) _
  simp_rw [e]
  rw [← p.grid x hx, map_sum]
  simp only [map_smul]

theorem Sampler.sum_coeff (p : Sampler n S) {x : ι → ℝ} (hx : x ∈ S) :
    ∑ i, p.coeff x i = 1 := by
  simpa using (p.recover (Map.const (1 : ℝ)) hx).symm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly
