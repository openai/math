module

public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.Convergence
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.Extension
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import OAI.MathematicalPhysics.NewtonianGravity.HolBound.Holomorphic
import OAI.MathematicalPhysics.NewtonianGravity.Near
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Compactness lemmas for estimates

Under uniform bounds, pointwise convergence upgrades to:

* $C^k$ convergence, losing one derivative (`cConv_of_pointwise`);
* pointwise convergence of holomorphic extensions on the complex ball
  (`ABound.of_pointwise`; the limit also obeys the same bound).

Both compactness arguments here have the same structure: pass to a refining
ultrafilter, take pointwise limits of a bounded family in a finite-dimensional
space, then exploit local equicontinuity to identify the limits. In the first
case the family is that of derivatives, and in the second, of extensions. We
also record simple conversions between `CEst` and `CConv`.
-/

public section
open Set Filter Metric
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity

universe u v zeta

variable {E : Type u} {F : Type v} {ι : Type zeta}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {l : Filter ι} {x : E}
  {f : ι → E → F} {p : E → F} {w : ι → ℝ}

/-! ### Estimates and convergence -/

theorem CConv.cEst {n : ℕ∞ω} (h : CConv n l x f p) (hk : k ≤ n) :
    CEst k l (fun _ => x) (fun _ => 1) f (fun _ => 1) := by
  refine ⟨.of_forall fun _ => one_pos, ?_⟩
  simpa only [abs_one, mul_one, near_const, cScaled_one] using h.eventually_bound k hk

theorem CEst.cConv_sub (h : CEst k l (fun _ => x) (fun _ => 1) (fun i y => f i y - p y) w)
    (hp : ContDiffAt ℝ k p x) (hw : Tendsto w l (𝓝 0)) :
    CConv k l x f p := by
  obtain ⟨C, _, hb⟩ := h.bound
  simp only [near_const, cScaled_one] at hb
  obtain ⟨s, hs, hb⟩ := eventually_prod_uniform_right.mp hb
  refine cConv_nat.mpr ⟨hp, s, hs, fun ε hε => ?_⟩
  filter_upwards [hb, (hw.abs.const_mul C).eventually
    (ge_mem_nhds (a := ε) (by simpa only [abs_zero, mul_zero]))] with i hi he
  exact fun y hy => (hi y hy).mono he

theorem CEst.cConv_zero (h : CEst k l (fun _ => x) (fun _ => 1) f w)
    (hw : Tendsto w l (𝓝 0)) :
    CConv k l x f (fun _ => 0) :=
  CEst.cConv_sub (by simp only [sub_zero]; exact h) contDiffAt_const hw

/-! ### Two elementary compactness tools -/

/-- Local equicontinuity upgrades pointwise convergence. -/
private theorem uniform_of_lip [l.NeBot] {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : ι → X → Y} {p : X → Y} {x : X} {M : ℝ}
    (hp : ∀ᶠ y in 𝓝 x, Tendsto (fun i => f i y) l (𝓝 (p y)))
    (hd : ∀ᶠ z in l ×ˢ 𝓝 x, dist (f z.1 x) (f z.1 z.2) ≤ M * dist x z.2) :
    ContinuousAt p x ∧
    Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (p x)) ∧
    TendstoUniformlyOnFilter f p l (𝓝 x) := by
  have td : Tendsto (fun y => M * dist x y) (𝓝 x) (𝓝 0) := by
    simpa only [id_eq, dist_self, mul_zero] using
      ((tendsto_const_nhds (x := x)).dist (tendsto_id (x := 𝓝 x))).const_mul M
  have hx := hp.self_of_nhds
  have hc : ContinuousAt p x := by
    refine tendsto_const_nhds.congr_dist
      (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ td)
    obtain ⟨s, hs, hd⟩ := eventually_prod_uniform_right.mp hd
    filter_upwards [hs, hp] with y hy ht
    exact le_of_tendsto (hx.dist ht) (hd.mono fun _ h => h y hy)
  have ht := (hx.comp tendsto_fst).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) hd (td.comp tendsto_snd))
  exact ⟨hc, ht, ((hc.tendsto.comp tendsto_snd).prodMk_nhds ht).mono_right (nhds_le_uniformity _)⟩

/-- Along an ultrafilter, bounded values have a limit. -/
private theorem ultra_limit {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    {g : ι → X} {u : Ultrafilter ι} {M : ℝ}
    (h : ∀ᶠ i in u, ‖g i‖ ≤ M) :
    Tendsto g u (𝓝 (limUnder (u : Filter ι) g)) := by
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall 0 M).ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (h.mono fun _ hi => mem_closedBall_zero_iff.mpr hi))
  change Tendsto g u (𝓝 x) at hx
  rwa [hx.limUnder_eq]

/-! ### Finite differentiability -/

namespace Compactness

variable {s : Set E} {M : ℝ}

/-- One derivative bound gives local equicontinuity. -/
private theorem lip (hc : Convex ℝ s) (hx : s ∈ 𝓝 x)
    (hb : ∀ᶠ i in l, ∀ y ∈ s, CBound (k+1) (f i) y M) :
    ∀ᶠ z in l ×ˢ 𝓝 x, dist (f z.1 x) (f z.1 z.2) ≤ M * dist x z.2 := by
  filter_upwards [tendsto_fst.eventually hb, tendsto_snd.eventually hx] with z h hz
  rw [dist_eq_norm, dist_eq_norm]
  exact hc.norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (h y hy).contDiffAt.differentiableAt (by simp))
    (fun y hy => (h y hy).norm_fderiv_le (Nat.succ_pos _)) hz (mem_of_mem_nhds hx)

private def Goal (l : Filter ι) (s : Set E) (x : E) (M : ℝ) (k : ℕ) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Prop :=
  ∀ (f : ι → E → F) (p : E → F),
    (∀ᶠ i in l, ∀ y ∈ s, CBound (k+1) (f i) y M) →
    (∀ y ∈ s, Tendsto (fun i => f i y) l (𝓝 (p y))) →
    CConv k l x f p

variable [FiniteDimensional ℝ E] [l.NeBot]

private theorem base (hc : Convex ℝ s) (hs : IsOpen s) (hx : x ∈ s) :
    Goal l s x M 0 F := by
  intro f p hb hp
  have h y (hy : y ∈ s) :=
    uniform_of_lip ((hs.eventually_mem hy).mono hp) (lip hc (hs.mem_nhds hy) hb)
  have nx := hs.eventually_mem hx
  rw [Nat.cast_zero]
  refine CConv.of_pt (nx.mono fun y hy => contDiffAt_zero.mpr
    ⟨s, hs.mem_nhds hy, fun z hz => (h z hz).1.continuousWithinAt⟩) ?_ ?_
  · filter_upwards [tendsto_fst.eventually hb, tendsto_snd.eventually nx] with z h hz
    exact (h _ hz).contDiffAt.of_le (by simp)
  filter_upwards [nx] with y hy
  intro j hj
  have : j = 0 := by simpa using hj
  subst j
  simp only [iteratedFDeriv_zero_eq_comp]
  exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _).comp (h y hy).2.1

variable [FiniteDimensional ℝ F]

/-- The induction step by applying the result with one fewer derivative to the family
of derivatives. For the pointwise convergence hypothesis: each limiting ultrafilter
gives a limit, which is necessarily the derivative of `p` by local uniformity. -/
private theorem step (hc : Convex ℝ s) (hs : IsOpen s) (hx : x ∈ s)
    (ih : Goal l s x M k (E →L[ℝ] F)) :
    Goal l s x M (k+1) F := by
  intro f p hb hp
  let A i := fderiv ℝ (f i)
  have hA : ∀ᶠ i in l, ∀ y ∈ s, CBound (k+1) (A i) y M :=
    hb.mono fun _ h y hy => (h y hy).fderiv
  have hd y (hy : y ∈ s) : ∀ᶠ z in l ×ˢ 𝓝 y, DifferentiableAt ℝ (f z.1) z.2 := by
    filter_upwards [tendsto_fst.eventually hb,
      tendsto_snd.eventually (hs.eventually_mem hy)] with z h hz
    exact (h _ hz).contDiffAt.differentiableAt (by simp)
  have lim y (hy : y ∈ s) (u : Ultrafilter ι) (hu : ↑u ≤ l) :
      DifferentiableAt ℝ p y ∧ Tendsto (fun i => A i y) u (𝓝 (fderiv ℝ p y)) := by
    let B z := limUnder u (fun i => A i z)
    have hB z (hz : z ∈ s) : Tendsto (fun i => A i z) u (𝓝 (B z)) :=
      ultra_limit ((hA.filter_mono hu).mono fun _ h => (h z hz).norm_le)
    have ny := hs.eventually_mem hy
    have unif := uniform_of_lip (ny.mono hB) (lip hc (hs.mem_nhds hy) (hA.filter_mono hu))
    have D : HasFDerivAt p (B y) y :=
      hasFDerivAt_of_tendstoUniformlyOnFilter unif.2.2
        (((hd y hy).filter_mono (prod_mono hu le_rfl)).mono fun _ h => h.hasFDerivAt)
        (ny.mono fun z hz => (hp z hz).mono_left hu)
    exact ⟨D.differentiableAt, D.fderiv.symm ▸ hB y hy⟩
  rw [Nat.cast_succ]
  exact CConv.of_fderiv (by simp)
    ((hs.eventually_mem hx).mono fun y hy => (lim y hy _ (Ultrafilter.of_le l)).1)
    (hd x hx) (hp x hx)
    (ih _ _ hA fun y hy => (tendsto_iff_ultrafilter ..).mpr fun u hu => (lim y hy u hu).2)

private theorem prove (hc : Convex ℝ s) (hs : IsOpen s) (hx : x ∈ s) :
    Goal l s x M k F := by
  -- First run the induction at a universe high enough for derivative spaces.
  have high (n : ℕ) (G : Type (max u v)) [NormedAddCommGroup G] [NormedSpace ℝ G]
      [FiniteDimensional ℝ G] : Goal l s x M n G := by
    induction n generalizing G with
    | zero => exact base hc hs hx
    | succ n ih => exact step hc hs hx (ih _)
  cases k with
  | zero => exact base hc hs hx
  | succ k => exact step hc hs hx (high k _)

end Compactness

variable [l.NeBot]

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Pointwise convergence plus local uniform derivative bounds costs one derivative. -/
theorem cConv_of_pointwise {s : Set E} {M : ℝ} (hs : s ∈ 𝓝 x)
    (hb : ∀ᶠ i in l, ∀ y ∈ s, CBound (k+1) (f i) y M)
    (hp : ∀ᶠ y in 𝓝 x, Tendsto (fun i => f i y) l (𝓝 (p y))) :
    CConv k l x f p := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hp)
  exact Compactness.prove (convex_ball x r) isOpen_ball (mem_ball_self hr) _ _
    (hb.mono fun _ hb y hy => hb y (h hy).1) (fun y hy => (h hy).2)

/-- Pointwise convergence plus derivative estimates. -/
theorem CEst.of_pointwise
    (h : CEst (k+1) l (fun _ => x) (fun _ => 1) f (fun _ => 1))
    (hp : ∀ᶠ y in 𝓝 x, Tendsto (fun i => f i y) l (𝓝 (p y))) :
    CConv k l x f p := by
  obtain ⟨C, _, hb⟩ := h.bound
  simp only [near_const, cScaled_one, abs_one, mul_one] at hb
  obtain ⟨s, hs, hb⟩ := eventually_prod_uniform_right.mp hb
  exact cConv_of_pointwise hs hb hp

end

/-! ### Analyticity -/

variable {r M : ℝ}

/-- Holomorphic bounds persist under pointwise limits. -/
theorem HolBound.of_pointwise {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {x : X} {f : ι → X → Y} {p : X → Y}
    (h : ∀ᶠ i in l, HolBound r (f i) x M)
    (hp : ∀ y ∈ ball x r, Tendsto (fun i => f i y) l (𝓝 (p y))) :
    HolBound r p x M := by
  have unif : TendstoLocallyUniformlyOn f p l (ball x r) := by
    refine tendstoLocallyUniformlyOn_iff_filter.mpr fun y hy => ?_
    rw [isOpen_ball.nhdsWithin_eq hy]
    obtain ⟨s, hy', hs⟩ := exists_between (mem_ball.mp hy)
    refine (uniform_of_lip (M := M / (r - s))
      ((isOpen_ball.eventually_mem hy).mono hp) ?_).2.2
    have cs : closedBall x s ∈ 𝓝 y := closedBall_mem_nhds_of_mem hy'
    filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually cs] with z hz hz'
    exact hz.lip hs hy'.le hz'
  exact ⟨TendstoLocallyUniformlyOn.analyticOnNhd unif (h.mono fun _ hi =>
    hi.analytic.differentiableOn) isOpen_ball,
    fun y hy => le_of_tendsto (hp y hy).norm (h.mono fun _ hi => hi.bound y hy)⟩

open Cplx

/-- Pointwise convergence on the real ball implies convergence of the extensions
on the complex ball. -/
theorem ABound.of_pointwise [FiniteDimensional ℝ F]
    (h : ∀ᶠ i in l, ABound r (f i) x M)
    (hp : ∀ y ∈ ball x r, Tendsto (fun i => f i y) l (𝓝 (p y))) :
    ABound r p x M ∧
    ∀ y ∈ ball (ofReal x) r, Tendsto (fun i => extend (f i) y) l (𝓝 (extend p y)) := by
  suffices ht : ∀ y ∈ ball (ofReal x) r, Tendsto (fun i => extend (f i) y) l (𝓝 (extend p y)) from
    ⟨HolBound.of_pointwise h ht, ht⟩
  intro y hy
  refine (tendsto_iff_ultrafilter ..).mpr fun u hu => ?_
  let g z := limUnder u (fun i => extend (f i) z)
  have h' := h.filter_mono hu
  have hg z (hz : z ∈ ball (ofReal x) r) : Tendsto (fun i => extend (f i) z) u (𝓝 (g z)) :=
    ultra_limit (h'.mono fun _ hi => hi.bound z hz)
  -- This limit itself analytically extends p, so it is the canonical extension.
  have hr z (hz : z ∈ ball x r) : g (ofReal z) = ofReal (p z) := by
    refine tendsto_nhds_unique (hg _ (ofReal_mem_ball.mpr hz)) ?_
    simp only [extend_ofReal]
    exact (ofRealLI.continuous.tendsto _).comp ((hp z hz).mono_left hu)
  rw [extend_eqOn_ball (HolBound.of_pointwise h' hg).analytic hr hy]
  exact hg y hy

end OAI.MathematicalPhysics.NewtonianGravity
