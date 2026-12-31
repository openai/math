module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Plot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Meter regularity via plots: tangents and secants

Station readings (including the detuning and program measurements)
are functions of a chamber metric and parameters. We use an ad hoc
calculus by testing on smooth plots, the underlying metric only needing
regularity on a specified footprint, and allowing external variation.
See e.g. Ha, Hb, Xm.

* `Stable`: regular observable on metric + knobs.
* `tangent`: plain derivative on a straight line.
* Consequences include linearity, secant convergence, and differentiation
  along more general paths.

`Form` is the linear regularity condition on metrics or tangent
vectors. `P` is a time period; use 0 if none required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Set _root_.Filter Bichar
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

structure Form (n : ℕ) (U : Set (V 4)) (P : ℝ) (g : Met) : Prop where
  cd : ∀ x ∈ U, ContDiffAt ℝ n g x
  symm : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, (g y).IsSymm
  periodic : Function.Periodic g (tx P 0)

variable {ι E K Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Moving (n : ℕ) (U : Set (V 4)) (P : ℝ)
    (l : Filter ι) (gi : ι → Met) (g : Met) : Prop where
  base : Form n U P g
  tends : ∀ x ∈ U, TendsCAt n l gi g x
  symm : ∀ x ∈ U, ∀ᶠ y in l ×ˢ 𝓝 x, (gi y.1 y.2).IsSymm
  periodic : ∀ᶠ i in l, Function.Periodic (gi i) (tx P 0)

/-- Convergence on active knobs. -/
def AtKeys (A : Set K) (l : Filter ι) (ki : ι → K → ℝ) (k : K → ℝ) : Prop :=
  ∀ a ∈ A, Tendsto (fun i => ki i a) l (𝓝 (k a))

/-- Anchored regular observable with external variation. -/
structure Stable (n : ℕ) (U : Set (V 4)) (P : ℝ) (A : Set K)
    (F : Met → (K → ℝ) → Y) (g : Met) (k : K → ℝ)
    (l : Filter ι) (f : ι → Met → (K → ℝ) → Y) : Prop where
  two : 2 ≤ n
  base : Form n U P g
  sliced : ∀ x ∈ U, Sliced (g x)
  plot {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      {G : X → Met} {z : X → K → ℝ} {Gi : ι → X → Met} {zi : ι → X → K → ℝ}
      {x : X} (bg : G x = g) (bz : z x = k)
      (hg : ∀ y ∈ U, PlotAt n l Gi G (x, y))
      (p : ∀ᶠ y in 𝓝 x, Function.Periodic (G y) (tx P 0))
      (pi : ∀ᶠ y in l ×ˢ 𝓝 x, Function.Periodic (Gi y.1 y.2) (tx P 0))
      (hz : ∀ a ∈ A, TendsCAt 1 l (fun i y => zi i y a) (fun y => z y a) x) :
      TendsCAt 1 l (fun i y => f i (Gi i y) (zi i y)) (fun y => F (G y) (z y)) x

def tangent (F : Met → (K → ℝ) → Y) (g : Met) (k : K → ℝ)
    (v : Met) (d : K → ℝ) :=
  deriv (fun t : ℝ => F (g + t • v) (k + t • d)) 0

variable {n : ℕ} {U : Set (V 4)} {P : ℝ} {A : Set K}
  {F : Met → (K → ℝ) → Y} {l : Filter ι} {f : ι → Met → (K → ℝ) → Y}
  {g v w : Met} {k d e : K → ℝ}
  {gi vi wi : ι → Met} {ki di ei : ι → K → ℝ}

theorem Form.moving (h : Form n U P g) : Moving n U P l (fun _ => g) g where
  base := h
  tends x hx := (h.cd x hx).tendsCAt
  symm x hx := tendsto_snd.eventually (h.symm x hx)
  periodic := .of_forall fun _ => h.periodic

theorem atKeys_const : AtKeys A l (fun _ => k) k := fun _ _ => tendsto_const_nhds

namespace Stable

theorem plane (h : Stable n U P A F g k l f)
    (hg : Moving n U P l gi g) (hk : AtKeys A l ki k)
    (hv : Moving n U P l vi v) (hd : AtKeys A l di d)
    (hw : Moving n U P l wi w) (he : AtKeys A l ei e) :
    TendsCAt 1 l
      (fun i x => f i (gi i + x.1 • vi i + x.2 • wi i)
        (ki i + x.1 • di i + x.2 • ei i))
      (fun x => F (g + x.1 • v + x.2 • w) (k + x.1 • d + x.2 • e)) (0 : ℝ × ℝ) := by
  refine h.plot (by simp) (by simp) ?_ ?_ ?_ ?_
  · intro x hx
    refine plotAt_of_symm ?_ (by exact_mod_cast h.two) (by simpa using h.sliced x hx) ?_ ?_
    · exact ((tendsCAt_snd.andThen (hg.tends x hx)).add
        (tendsCAt_fst.fst.smul (tendsCAt_snd.andThen (hv.tends x hx)))).add
        (tendsCAt_fst.snd.smul (tendsCAt_snd.andThen (hw.tends x hx)))
    · filter_upwards [continuousAt_snd.eventually
        (((hg.base.symm x hx).and (hv.base.symm x hx)).and (hw.base.symm x hx))]
        with y hy
      exact (hy.1.1.add (hy.1.2.smul y.1.1)).add (hy.2.smul y.1.2)
    · filter_upwards [(tendsto_fst.prodMk (continuousAt_snd.tendsto.comp tendsto_snd)).eventually
        (((hg.symm x hx).and (hv.symm x hx)).and (hw.symm x hx))] with y hy
      exact (hy.1.1.add (hy.1.2.smul y.2.1.1)).add (hy.2.smul y.2.1.2)
  · exact .of_forall fun y =>
      (hg.base.periodic.add (hv.base.periodic.smul y.1)).add (hw.base.periodic.smul y.2)
  · filter_upwards [tendsto_fst.eventually
      ((hg.periodic.and hv.periodic).and hw.periodic)] with y hy
    exact (hy.1.1.add (hy.1.2.smul y.2.1)).add (hy.2.smul y.2.2)
  · exact fun a ha =>
      ((tendsCAt_const (hk a ha)).add (tendsCAt_fst.smul (tendsCAt_const (hd a ha)))).add
        (tendsCAt_snd.smul (tendsCAt_const (he a ha)))

theorem line (h : Stable n U P A F g k l f)
    (hg : Moving n U P l gi g) (hk : AtKeys A l ki k)
    (hv : Moving n U P l vi v) (hd : AtKeys A l di d) :
    TendsCAt 1 l
      (fun i t => f i (gi i + t • vi i) (ki i + t • di i))
      (fun t => F (g + t • v) (k + t • d)) (0 : ℝ) := by
  have e : ContDiffAt ℝ 1 (fun t => (t, (0 : ℝ))) (0 : ℝ) :=
    contDiffAt_id.prodMk contDiffAt_const
  simpa only [zero_smul, add_zero] using
    e.tendsCAt.andThen (h.plane hg hk hv hd hv hd)

theorem tendsto (h : Stable n U P A F g k l f)
    (hg : Moving n U P l gi g) (hk : AtKeys A l ki k) :
    Tendsto (fun i => f i (gi i) (ki i)) l (𝓝 (F g k)) := by
  simpa only [zero_smul, add_zero] using
    (h.line hg hk hg hk).tendsto_apply tendsto_const_nhds

theorem hasDerivAt (h : Stable n U P A F g k l f)
    (hv : Form n U P v) (d) :
    HasDerivAt (fun t : ℝ => F (g + t • v) (k + t • d)) (tangent F g k v d) 0 :=
  ((h.line h.base.moving atKeys_const hv.moving
    (atKeys_const (k := d))).contDiffAt.differentiableAt one_ne_zero).hasDerivAt

theorem tendsto_tangent (h : Stable n U P A F g k l f)
    (hg : Moving n U P l gi g) (hk : AtKeys A l ki k)
    (hv : Moving n U P l vi v) (hd : AtKeys A l di d) :
    Tendsto (fun i => tangent (f i) (gi i) (ki i) (vi i) (di i)) l
      (𝓝 (tangent F g k v d)) :=
  ((h.line hg hk hv hd).deriv_right (m := 0) (by simp)).tendsto_apply tendsto_const_nhds

theorem linear (h : Stable n U P A F g k l f)
    (hv : Form n U P v) (hw : Form n U P w) (d e) (a b : ℝ) :
    tangent F g k (a • v + b • w) (a • d + b • e) =
      a • tangent F g k v d + b • tangent F g k w e := by
  let R := fun x : ℝ × ℝ => F (g + x.1 • v + x.2 • w) (k + x.1 • d + x.2 • e)
  have dr : DifferentiableAt ℝ R 0 :=
    (h.plane h.base.moving atKeys_const hv.moving (atKeys_const (k := d))
      hw.moving (atKeys_const (k := e))).contDiffAt.differentiableAt one_ne_zero
  have aux (a b : ℝ) :
      tangent F g k (a • v + b • w) (a • d + b • e) = fderiv ℝ R 0 (a, b) := by
    have c : HasDerivAt (fun t : ℝ => t • (a, b)) (a, b) 0 := by
      exact (ContinuousLinearMap.toSpanSingleton ℝ (a, b)).hasFDerivAt
    have p : HasFDerivAt R (fderiv ℝ R 0) ((0 : ℝ) • (a, b)) := by
      rw [zero_smul]
      exact dr.hasFDerivAt
    simpa only [tangent, Function.comp_def, R, Prod.smul_fst, Prod.smul_snd, smul_add,
      smul_eq_mul, mul_smul, add_assoc] using
        (p.comp_hasDerivAt (f := fun t : ℝ => t • (a, b)) 0 c).deriv
  have hv' := aux 1 0
  have hw' := aux 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at hv' hw'
  rw [aux, hv', hw', ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- Secant stability without requiring any relation between distance to
reference and the secant step. -/
theorem secant (h : Stable n U P A F g k l f)
    (hg : Moving n U P l gi g) (hk : AtKeys A l ki k)
    {t : ι → ℝ} (ht : Tendsto t l (𝓝[≠] 0))
    {gi' : ι → Met} {ki' : ι → K → ℝ}
    (hv : Moving n U P l (fun i => (t i)⁻¹ • (gi' i - gi i)) v)
    (hd : AtKeys A l (fun i => (t i)⁻¹ • (ki' i - ki i)) d) :
    Tendsto (fun i => (t i)⁻¹ • (f i (gi' i) (ki' i) - f i (gi i) (ki i))) l
      (𝓝 (tangent F g k v d)) := by
  refine ((h.line hg hk hv hd).tendsto_slope tendsto_const_nhds
    (tendsto_const_nhds (x := 1)) ht).congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
  simp only [smul_eq_mul, mul_one, zero_add, zero_smul, add_zero, smul_inv_smul₀ hi,
    add_sub_cancel]

end Stable

/-- Secant lemma for a jointly regular path. -/
theorem tendsC_path [CompleteSpace Y] {G : ℝ → E → Y} {x : E} {t₀ : ℝ} {v : E → Y}
    (hg : ContDiffAt ℝ (n+1 : ℕ) (fun y => G y.1 y.2) (t₀, x))
    (hv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => G t y) (v y) t₀) :
    TendsCAt n (𝓝[≠] t₀) (fun t y => (t-t₀)⁻¹ • (G t y - G t₀ y)) v x := by
  have a := (tendsCAt_const (tendsto_const_nhds (x := t₀))).prodMk
    (tendsCAt_id (n := n) (l := 𝓝[≠] t₀) (x := x))
  have b := (tendsCAt_const (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).prodMk
    (tendsCAt_id (n := n) (l := 𝓝[≠] t₀) (x := x))
  refine (a.smul_sub_post (c := fun t => (t-t₀)⁻¹) (d := fun _ => (1, 0)) b ?_
    hg.tendsCAt (by simp) (by simp)).congr (.of_forall fun _ => rfl) ?_
  · refine (tendsCAt_const (tendsto_const_nhds (x := ((1:ℝ), (0:E))))).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with y hy
    ext <;> simp [inv_mul_cancel₀ (sub_ne_zero.mpr hy)]
  · filter_upwards [hv, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (hg.eventually (by simp))] with y hv hg'
    exact ((hg'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (t, y)) t₀ ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))).unique hv

/-- Differentiate along a metric path using only pointwise derivatives
on a neighborhood of the footprint. -/
theorem Stable.along {G : ℝ → Met} {z : ℝ → K → ℝ} {a : ℝ}
    (h : Stable n U P A F (G a) (z a) (𝓝[≠] a) (fun _ => F))
    (hv : Form n U P v)
    (hg : ∀ x ∈ U, ContDiffAt ℝ (n+1 : ℕ) (fun y => G y.1 y.2) (a, x))
    (hs : ∀ x ∈ U, ∀ᶠ y in 𝓝 (a, x), (G y.1 y.2).IsSymm)
    (hp : ∀ᶠ t in 𝓝 a, Function.Periodic (G t) (tx P 0))
    (hdg : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => G t y) (v y) a)
    (hdz : ∀ b ∈ A, HasDerivAt (fun t => z t b) (d b) a) :
    HasDerivAt (fun t => F (G t) (z t)) (tangent F (G a) (z a) v d) a := by
  have q : Tendsto id (𝓝[≠] a) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun t => t - a) (𝓝[≠] a) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using q.sub_const a
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_ne_zero.mpr ht
  refine hasDerivAt_iff_tendsto_slope.mpr (h.secant (gi' := G) (ki' := z)
    h.base.moving atKeys_const ht ?_ ?_)
  · refine ⟨hv, fun x hx => tendsC_path (hg x hx) (hdg x hx), fun x hx => ?_, ?_⟩
    · filter_upwards [((q.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually (hs x hx),
        tendsto_snd.eventually (h.base.symm x hx)] with y hy hz
      exact (hy.sub hz).smul (y.1-a)⁻¹
    · filter_upwards [q.eventually hp] with t ht
      exact (ht.sub h.base.periodic).smul (t-a)⁻¹
  · exact fun b hb => (hdz b hb).tendsto_slope

private theorem inv_or_tendsto (L : Ultrafilter ι) (c : ι → ℝ) :
    Tendsto (fun i => (c i)⁻¹) L (𝓝[≠] 0) ∨ ∃ a, Tendsto c L (𝓝 a) := by
  refine or_iff_not_imp_right.mpr fun h => tendsto_inv₀_cobounded'.comp (f := c) ?_
  rw [Metric.cobounded_eq_cocompact]
  intro s hs
  obtain ⟨K, hc, hs⟩ := mem_cocompact.mp hs
  apply mem_of_superset _ hs
  apply Ultrafilter.compl_mem_iff_notMem (f := L.map c) |>.mpr
  intro hk
  obtain ⟨a, -, ha⟩ := hc.ultrafilter_le_nhds' (L.map c) hk
  exact h ⟨a, ha⟩

theorem Moving.sub {g' : Met} {gi' : ι → Met}
    (h : Moving n U P l gi g) (h' : Moving n U P l gi' g') :
    Moving n U P l (fun i => gi i - gi' i) (g - g') where
  base :=
    ⟨fun x hx => (h.base.cd x hx).sub (h'.base.cd x hx),
     fun x hx => ((h.base.symm x hx).and (h'.base.symm x hx)).mono fun _ h => h.1.sub h.2,
     h.base.periodic.sub h'.base.periodic⟩
  tends x hx := (h.tends x hx).sub (h'.tends x hx)
  symm x hx := ((h.symm x hx).and (h'.symm x hx)).mono fun _ h => h.1.sub h.2
  periodic := (h.periodic.and h'.periodic).mono fun _ h => h.1.sub h.2

/-- Two-sided secant version allowing arbitrary rescaling. -/
theorem Stable.smul_secant (h : Stable n U P A F g k l f)
    {gi' : ι → Met} {ki' : ι → K → ℝ} {c : ι → ℝ}
    (hg : Moving n U P l gi g) (hk : AtKeys A l ki k)
    (hg' : Moving n U P l gi' g) (hk' : AtKeys A l ki' k)
    (hv : Moving n U P l (fun i => c i • (gi' i - gi i)) v)
    (hd : AtKeys A l (fun i => c i • (ki' i - ki i)) d) :
    Tendsto (fun i => c i • (f i (gi' i) (ki' i) - f i (gi i) (ki i))) l
      (𝓝 (tangent F g k v d)) := by
  rw [tendsto_iff_ultrafilter]
  intro L hL
  have hi : Tendsto (fun i => i) L l := tendsto_id'.mpr hL
  rcases inv_or_tendsto L c with hc | ⟨a, ha⟩
  · refine (((h.line hg hk hv hd).reindex hi).tendsto_slope tendsto_const_nhds
      (tendsto_const_nhds (x := 1)) hc).congr' ?_
    filter_upwards [hc.eventually self_mem_nhdsWithin] with i hi
    simp only [smul_eq_mul, mul_one, zero_add, zero_smul, add_zero, inv_inv,
      inv_smul_smul₀ (show c i ≠ 0 by simpa using hi), add_sub_cancel]
  have e : tangent F g k v d = 0 := by
    have hb := (h.line hg hk (hg'.sub hg)
      (show AtKeys A l (fun i => ki' i - ki i) (k - k) from
        fun _ hx => (hk' _ hx).sub (hk _ hx))).reindex hi
    rw [← zero_mul a] at hb
    have ht := (((tendsCAt_id.mul (tendsCAt_const ha)).andThen hb).deriv_right
      (m := 0) (by simp)).tendsto_apply tendsto_const_nhds
    refine tendsto_nhds_unique ((h.tendsto_tangent hg hk hv hd).mono_left hL) ?_
    simpa only [tangent, mul_smul, sub_self, smul_zero, add_zero, deriv_const] using ht
  rw [e]
  simpa only [sub_self, smul_zero] using
    ha.smul (((h.tendsto hg' hk').sub (h.tendsto hg hk)).mono_left hL)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR
