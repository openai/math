module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.News
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Schwartz news as a vector space

`SNews` bundles a `News` with the Schwartz condition, and equips the vector space
with the topology of the seminorms specifying `News.Control`. This is built
as the topology induced by explicit linear maps to normed spaces.
See `SNews.tendsto_iff` for the direct characterization.

`PlotOn` defines smooth families of Schwartz news on finite-dimensional parameters.

## Interpretation notes

* We use SB's extrinsic coordinates. News is an advanced-time tensor field
  recorded at (t,n) for t = -v and n an ambient Cartesian unit vector.
  Fields are extended to n nonzero by radial homogeneity, zeroed at n = 0.
  Schwartz means exactly smooth trace-free symmetric angular tensors with
  uniform polynomial weights (of any power) on all derivatives. The count
  of time derivatives in the exponent in Control doesn't change this
  topology since we take all powers. We take ambient partials at sphere
  points as in SB; mathematically one can equivalently use a finite cover
  by closed subcharts and intrinsic derivatives. This follows by the chain
  rule in both directions (for ambient partials compose with radial projection;
  angular coordinate change coefficients and derivatives bounded on the closed
  subcharts; the tensors are tangent).
* Smoothness of chart maps is formalized by preservation of smooth
  finite-dimensional plots. This implies convenient smoothness (preservation of
  smooth curves), using `plotOn_iff_derivatives`. To also see why one gets the
  ordinary Bastiani interpretation, here is an informal argument. Consider a
  plot-preserving map F on open subsets of finite products of Schwartz news
  and Euclidean spaces. Lines show its directional derivative exists.
  The map (point, direction) ↦ directional derivative again preserves plots:
  for plots x and v apply F to the plot (s,t) ↦ x(s) + t v(s) near t = 0,
  and differentiate the output plot in t (testing each continuous normed-space
  probe). Any plot-preserving map is continuous: a sequential counterexample
  could, after passing to a subsequence, be smoothly interpolated by a curve.
  Thus all directional derivatives at every order are jointly continuous.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

noncomputable section

open SmoothBranching
open SmoothBranching.News Set Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise

/-- Schwartz news. -/
public structure SNews where
  val : News
  schwartz : val.Schwartz

namespace SNews

@[expose] public section

@[ext] lemma ext {f g : SNews} (h : f.val = g.val) : f = g := by
  cases f
  cases g
  congr

lemma val_injective : Function.Injective val := fun _ _ => ext

instance : Zero SNews := ⟨⟨0, .zero'⟩⟩
instance : Add SNews := ⟨fun f g => ⟨_, f.schwartz.add g.schwartz⟩⟩
instance : Neg SNews := ⟨fun f => ⟨_, f.schwartz.neg⟩⟩
instance : Sub SNews := ⟨fun f g => ⟨_, f.schwartz.sub g.schwartz⟩⟩
instance : SMul ℝ SNews := ⟨fun c f => ⟨_, f.schwartz.smul c⟩⟩

@[simp] lemma val_zero : (0 : SNews).val = 0 := rfl
@[simp] lemma val_add (f g : SNews) : (f + g).val = f.val + g.val := rfl
@[simp] lemma val_sub (f g : SNews) : (f - g).val = f.val - g.val := rfl
@[simp] lemma val_neg (f : SNews) : (-f).val = -f.val := rfl
@[simp] lemma val_smul (c : ℝ) (f : SNews) : (c • f).val = c • f.val := rfl

instance : AddCommGroup SNews :=
  letI : SMul ℕ SNews := ⟨fun (n : ℕ) f => (n : ℝ) • f⟩
  letI : SMul ℤ SNews := ⟨fun (n : ℤ) f => (n : ℝ) • f⟩
  Function.Injective.addCommGroup val val_injective val_zero val_add val_neg val_sub
    (fun _ _ => Nat.cast_smul_eq_nsmul ℝ _ _) (fun _ _ => Int.cast_smul_eq_zsmul ℝ _ _)

instance : Module ℝ SNews :=
  Function.Injective.module ℝ ⟨⟨val, val_zero⟩, val_add⟩ val_injective val_smul

end

open scoped BoundedContinuousFunction

/-! ### Topology by controls -/

structure Index (n : ℕ) where
  l : List (Fin 4)
  len : l.length ≤ n
  p : V 4
  hp : p ∈ NP.cyl

variable {n : ℕ}

instance : TopologicalSpace (Index n) := ⊥
instance : DiscreteTopology (Index n) := ⟨rfl⟩

def datum (f : SNews) (i : Index n) : Mat 3 3 :=
  (1 + |i.p 0|) ^ ((n : ℝ) + i.l.count 0) • pds i.l f.val i.p

lemma bound (f : SNews) (c : ℝ) :
    (∀ i : Index n, ‖datum f i‖ ≤ c) ↔ Control n n f.val c := by
  have eq (i : Index n) :
      ‖datum f i‖ = ‖pds i.l f.val i.p‖ * (1 + |i.p 0|) ^ ((n : ℝ) + i.l.count 0) := by
    rw [datum, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  simp only [eq]
  exact ⟨fun h l hl p hp => h ⟨l, hl, p, hp⟩, fun h i => h _ i.len _ i.hp⟩

def record (n : ℕ) : SNews →ₗ[ℝ] (Index n →ᵇ Mat 3 3) where
  toFun f := .ofNormedAddCommGroupDiscrete (datum f) _
    ((bound f _).mpr (f.schwartz.rapid n n).choose_spec)
  map_add' f g := by
    ext i : 1
    change datum (f + g) i = datum f i + datum g i
    have cd (h : SNews) : ContDiffAt ℝ i.l.length h.val i.p :=
      (h.schwartz.angular _ i.hp).cd.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [datum, val_add, pds_add (cd f) (cd g), smul_add]
    rfl
  map_smul' c f := by
    ext i : 1
    change datum (c • f) i = c • datum f i
    rw [datum, val_smul, pds_const_smul, smul_comm]
    rfl

lemma norm_record_le (f : SNews) {c : ℝ} (hc : 0 ≤ c) :
    ‖record n f‖ ≤ c ↔ Control n n f.val c :=
  (BoundedContinuousFunction.norm_le hc).trans (bound f c)

/-- The Schwartz topology: convergence means convergence on all controls. -/
@[instance_reducible] public def topology : TopologicalSpace SNews :=
  .induced (LinearMap.pi record) inferInstance

public instance : TopologicalSpace SNews := topology

lemma inducing : IsInducing (LinearMap.pi record) := ⟨rfl⟩

public instance : IsTopologicalAddGroup SNews := inducing.isTopologicalAddGroup _

public instance : ContinuousSMul ℝ SNews :=
  inducing.continuousSMul (continuous_id' (X := ℝ)) (fun {_ _} => map_smul ..)

public instance : FirstCountableTopology SNews := inducing.firstCountableTopology

public lemma tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → SNews} {g : SNews} :
    Tendsto f l (𝓝 g) ↔ Tendsto (fun i => (f i).val - g.val) l newsSmall := by
  rw [inducing.tendsto_nhds_iff, tendsto_pi_nhds]
  change (∀ n, Tendsto (fun i => record n (f i)) l (𝓝 (record n g))) ↔ _
  constructor
  · intro h
    apply newsSmall_basis.tendsto_right_iff.mpr
    intro n _
    filter_upwards [Metric.tendsto_nhds.mp (h n) (1 / (n + 1 : ℝ)) (by positivity)] with i hi
    rw [dist_eq_norm, ← map_sub] at hi
    exact ⟨(f i - g).schwartz, (norm_record_le (f i - g) (by positivity)).mp hi.le⟩
  · intro h n
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h.eventually (eventually_newsSmall_control n n (half_pos hε))] with i hi
    rw [dist_eq_norm, ← map_sub]
    exact lt_of_le_of_lt ((norm_record_le (f i - g) (half_pos hε).le).mpr hi) (half_lt_self hε)

@[fun_prop] public lemma continuous_val : Continuous val := by
  refine continuous_iff_continuousAt.mpr fun f => ?_
  have h := (tendsto_iff.mp (tendsto_id (x := 𝓝 f))).mono_right newsSmall_le_nhds
  simpa [ContinuousAt] using h.add_const f.val

public instance : T2Space SNews :=
  T2Space.of_injective_continuous val_injective continuous_val

@[expose] public def valL : SNews →L[ℝ] News :=
  ⟨⟨⟨val, val_add⟩, val_smul⟩, continuous_val⟩

@[simp] public lemma valL_apply (f : SNews) : valL f = f.val := rfl

public lemma tendsto_via_normed {ι : Type*} {l : Filter ι} {f : ι → SNews} {g : SNews}
    (h : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : SNews →L[ℝ] Y),
      Tendsto (L ∘ f) l (𝓝 (L g))) : Tendsto f l (𝓝 g) := by
  refine inducing.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun n => ?_)
  exact h ⟨record n, (continuous_apply n).comp inducing.continuous⟩

private lemma separating : Function.Injective (record 0) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h := (norm_record_le f (n := 0) le_rfl).mp (show ‖record 0 f‖ ≤ 0 by simp [hf])
  apply val_injective
  funext p
  rw [f.schwartz.degree, val_zero, Pi.zero_apply]
  by_cases hp : sp p = 0
  · simp [hp, f.schwartz.zero]
  simpa using h [] le_rfl (tx (p 0) (dir (sp p))) (by simpa [NP.cyl] using rad_dir hp)

public lemma exists_separating : ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (L : SNews →L[ℝ] Y), Function.Injective L :=
  ⟨_, _, _, ⟨record 0, (continuous_apply 0).comp inducing.continuous⟩, separating⟩

/-! ### Smooth finite-dimensional plots -/

public section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness in the Schwartz topology, tested against every normed-space
continuous linear observable. Intended on open sets with finite-dimensional
parameter. For example one can test by viewing the space with a weaker
norm measuring finitely many Schwartz seminorms (even if incomplete).
For curve plots in particular, this definition is equivalent to ordinary smoothness
of curves (all derivatives exist and are continuous); see
`SNews.plotOn_iff_derivatives`. This lets us formulate
smoothness of the news charts in the convenient sense (preservation of
smooth curves) by requiring preservation of plots.
-/
@[expose] def PlotOn (f : E → SNews) (U : Set E) : Prop :=
  ∀ ⦃Y : Type⦄ [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : SNews →L[ℝ] Y),
    ContDiffOn ℝ ∞ (L ∘ f) U

variable {U U' : Set E} {D : Set F} {f g : E → SNews}

lemma PlotOn.continuousOn (hf : PlotOn f U) : ContinuousOn f U :=
  fun _ hx => tendsto_via_normed fun L => (hf L).continuousOn _ hx

lemma PlotOn.mono (hf : PlotOn f U) (h : U' ⊆ U) : PlotOn f U' := fun _ _ _ L => (hf L).mono h

lemma PlotOn.congr (hf : PlotOn f U) (h : EqOn g f U) : PlotOn g U :=
  fun _ _ _ L => (hf L).congr (fun _ hx => congrArg L (h hx))

lemma PlotOn.comp {φ : F → E} (hf : PlotOn f U) (hφ : ContDiffOn ℝ ∞ φ D)
    (h : MapsTo φ D U) : PlotOn (f ∘ φ) D :=
  fun _ _ _ L => (hf L).comp hφ h

lemma PlotOn.const (a : SNews) : PlotOn (fun _ => a) U := fun _ _ _ _ => contDiffOn_const

lemma PlotOn.add (hf : PlotOn f U) (hg : PlotOn g U) : PlotOn (fun x => f x + g x) U :=
  fun _ _ _ L => ((hf L).add (hg L)).congr fun _ _ => map_add ..

lemma PlotOn.neg (hf : PlotOn f U) : PlotOn (fun x => -f x) U :=
  fun _ _ _ L => ((hf L).neg).congr fun _ _ => map_neg ..

lemma PlotOn.sub (hf : PlotOn f U) (hg : PlotOn g U) : PlotOn (fun x => f x - g x) U :=
  fun _ _ _ L => ((hf L).sub (hg L)).congr fun _ _ => map_sub ..

lemma PlotOn.smul (hf : PlotOn f U) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a U) :
    PlotOn (fun x => a x • f x) U :=
  fun _ _ _ L => (ha.smul (hf L)).congr fun _ _ => map_smul ..

lemma PlotOn.clm (A : E →L[ℝ] SNews) : PlotOn A U :=
  fun _ _ _ L => (L.comp A).contDiff.contDiffOn

lemma PlotOn.linear [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] SNews) : PlotOn A U :=
  PlotOn.clm ⟨A, A.continuous_of_finiteDimensional⟩

end

end SNews

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
