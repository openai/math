module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.WallJet.Profile
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Completing the formal series

ADS launch theorem (SB ADg2). From compact input g, already
solving through order 4, and a choice of wall stress adjustment,
generate a formal series correcting g to solve the vacuum equation
to all orders at the wall.

Use the indicial recursion from `Indicial`, extending each
coefficient radially. Here we also prove stability of each
fixed-order coefficient, directly in smooth norms and with rates.
This is what will allow a tame Borel extension even with parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.WallJet

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter Canvas Ext
open scoped _root_.ContDiff Real Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

attribute [local instance] columns

/-! ### The collar and the extension operation -/

def collar (T : ℝ) : Set (V 4) :=
  {p | |p 0| < T ∧ 1 / 2 < χ p ∧ χ p < 2}

def wall (T : ℝ) : Set (V 4) :=
  {p | |p 0| < T ∧ χ p = π / 2}

def retract (p : V 4) : V 4 := tap (p, 0)

section RealRecursion

variable {T : ℝ} {p : V 4}

lemma collar_nhds (hp : p ∈ collar T) : collar T ∈ 𝓝 p := by
  filter_upwards [near_zone hp.1,
    continuous_radius.continuousAt.eventually (Ioo_mem_nhds hp.2.1 hp.2.2)]
    with q h₁ h₂ using ⟨h₁, h₂⟩

lemma two_lt_pi : (2 : ℝ) < π := by linarith [Real.pi_gt_three]

lemma collar_pi (hp : p ∈ collar T) : χ p < π :=
  hp.2.2.trans two_lt_pi

lemma collar_sp (hp : p ∈ collar T) : sp p ≠ 0 :=
  rad_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hp.2.1)

lemma wall_collar (hp : p ∈ wall T) : p ∈ collar T := by
  refine ⟨hp.1, ?_, ?_⟩ <;> rw [hp.2] <;> linarith [two_lt_pi, Real.pi_lt_four]

lemma wall_zone (hp : p ∈ wall T) : p ∈ zone T :=
  ⟨hp.1, hp.2.le⟩

lemma retract_eq (hp : p ∈ wall T) : retract p = p := by
  simpa only [retract, z_wall hp.2] using tap_z (past_wall hp.2.le).le

lemma retract_mem (hp : p ∈ collar T) : retract p ∈ wall T :=
  ⟨by simpa only [retract, tap_time] using hp.1, tap_wall (collar_sp hp)⟩

lemma smooth_retract (hp : sp p ≠ 0) : Smooth retract p :=
  (around_sp hp).mono fun q h =>
    (cd_tap h (by norm_num : |(0 : ℝ)| < 1)).comp (f := fun x => (x, 0)) q
      (contDiffAt_id.prodMk contDiffAt_const)

/-- Repair operator as a field of linear maps. -/
def repairOp (j : ℕ) (p : V 4) : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := repair j (emptyMetric p) (dz p)
    map_add' r s := by
      simp only [repair, Matrix.add_mulVec, dotProduct_add]
      module
    map_smul' c r := by
      simp only [repair, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
      module
  }

/-- From a defect, get a coefficient (on the whole collar). -/
def lift (j : ℕ) (d : Tensor) : Tensor :=
  (fun p => repairOp j p (peel j d p)) ∘ retract

lemma lift_wall (hp : p ∈ wall T) (j : ℕ) (g : Tensor) :
    lift j (Q g) p = fill j g p := by
  rw [lift, Function.comp_apply, retract_eq hp]
  rfl

section Lift
variable [Canvas.API] [Canvas.EmptyAPI]

lemma smooth_repairOp (j : ℕ) : Smooth (repairOp j) p := by
  apply smooth_of
  rw [contDiff_clm_apply_iff]
  intro r
  have hz : ContDiff ℝ ∞ dz := contDiff_iff_contDiffAt.mpr fun _ => dz_smooth.cd
  have hm : ContDiff ℝ ∞ (dyad dz dz) :=
    contDiff_iff_contDiffAt.mpr fun _ => (smooth_dyad dz_smooth dz_smooth).cd
  let t (q : V 4) := (dz q ⬝ᵥ (r *ᵥ dz q)) / j
  have ht : ContDiff ℝ ∞ t :=
    (hz.dotProduct (contDiff_const.matrix_mulVec hz)).div_const _
  exact (ht.smul EmptyAPI.smooth).add
    ((contDiff_const (c := (α j)⁻¹)).smul
      ((((contDiff_const (c := β j)).mul ht).smul hm).sub (contDiff_const (c := r))))

lemma smooth_lift {j : ℕ} {d : Tensor} (hp : p ∈ collar T)
    (hd : Thick j d (retract p)) : Smooth (lift j d) p :=
  ((smooth_repairOp j).clm_apply hd.smooth_peel).comp (smooth_retract (collar_sp hp))

end Lift

lemma thick_zero (j : ℕ) : Thick j (0 : Tensor) p :=
  ⟨smooth_zero, Eventually.of_forall fun _ _ => JOrder.zero⟩

lemma lift_zero [Canvas.API] (j : ℕ) : lift j 0 = 0 := by
  funext p
  have e : peel j (0 : Tensor) (retract p) = (0 : Tensor) (retract p) :=
    (thick_zero j).peel_eq smooth_zero.continuousAt (by simp)
  rw [lift, Function.comp_apply, e, Pi.zero_apply, map_zero, Pi.zero_apply]

section ColumnOp

variable [KV.CanvasAPI]

/-- Profile evaluated at a varying point, as a linear map from
the coefficient space. -/
def columnOp (p : V 4) : Coeff →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj p).comp profile)

lemma smooth_columnOp [Canvas.API] [Canvas.EmptyAPI] (hp : χ p < π) : Smooth columnOp p := by
  have h : ContDiffOn ℝ ∞ columnOp {q | χ q < π} :=
    contDiffOn_clm_apply.mpr fun b _ hq =>
      (tensor_profile hq b).smooth.cd.contDiffWithinAt
  exact (around hp).mono fun _ hq => h.contDiffAt (around hq)

end ColumnOp

/-! ### Formal recursion

One extra degree of freedom is useful in proving estimates: allow
a target right-hand side r. We will compare

* the construction with r = 0;
* either the same construction with a different choice of wall
  profile;
* or the trivial construction, where r is exactly Q(g) and we
  choose no profile.

This means that estimating the correction itself (when Q(g) is
cheap compared to g) becomes an instance of difference estimates.
No general claim of solvability for nonzero RHS is needed.
-/

/-- Coefficients for the formal expansion; index n at weight n+3. -/
abbrev Series := ℕ → Tensor

/-- Input to the formal recursion. -/
structure Trial where
  g : Tensor
  b : Coeff
  r : Tensor

/-- Construction targeting vacuum. -/
def vacuum (g : Tensor) (b : Coeff) : Trial := ⟨g, b, 0⟩

/-- Construction targeting Q(g). -/
def idle (g : Tensor) : Trial := ⟨g, 0, Q g⟩

/-- Initial wall hypotheses. -/
def Start (T : ℝ) (g : Tensor) : Prop :=
  ∀ p ∈ wall T, Layer 5 g p

lemma Start.mono {S : ℝ} {g : Tensor} (h : Start T g) (hst : S ≤ T) : Start S g :=
  fun p hp => h p ⟨hp.1.trans_le hst, hp.2⟩

namespace Trial

variable [KV.CanvasAPI]

/-- Trial metric after adding terms through weight n+3. -/
def partialSum (x : Trial) : ℕ → Tensor
  | 0 => x.g + weight 3 (profile x.b)
  | n + 1 =>
    let G := partialSum x n
    let h := lift (n + 4) (Q G - x.r)
    G + weight (n + 4) h

/-- At step n, the defect should vanish through order n+3. -/
def defect (x : Trial) (n : ℕ) : Tensor := Q (x.partialSum n) - x.r

/-- The sequence of formal coefficients. -/
def series (x : Trial) : Series
  | 0 => profile x.b
  | n + 1 => lift (n + 4) (x.defect n)

lemma base (x : Trial) : x.partialSum 0 = x.g + weight 3 (x.series 0) := by
  rw [partialSum, series]

lemma step (x : Trial) (n : ℕ) :
    x.partialSum (n + 1) = x.partialSum n + weight (n + 4) (x.series (n + 1)) := by
  rw [partialSum, series, defect]

/-- Successful formal recursion, as needed in estimates. -/
structure Success (x : Trial) (T : ℝ) : Prop where
  tensor (n : ℕ) {p : V 4} (hp : p ∈ collar T) : IsTensor (x.series n) p
  metric (n : ℕ) {p : V 4} (hp : p ∈ wall T) : MetricHere (x.partialSum n) p
  value (n : ℕ) {p : V 4} (hp : p ∈ wall T) : x.partialSum n p = emptyMetric p
  thick (n : ℕ) {p : V 4} (hp : p ∈ wall T) : Thick (n + 4) (x.defect n) p

lemma defect_vacuum (g : Tensor) (b : Coeff) (n : ℕ) :
    (vacuum g b).defect n = Q ((vacuum g b).partialSum n) :=
  sub_zero _

end Trial

lemma weight_zero (j : ℕ) : weight j 0 = 0 :=
  funext fun _ => smul_zero _

section Success

variable [KV.CanvasAPI] [Canvas.API]

lemma partial_idle (g : Tensor) (n : ℕ) : (idle g).partialSum n = g := by
  have hb : (idle g).b = 0 := rfl
  have hr : (idle g).r = Q g := rfl
  induction n with
  | zero =>
    rw [Trial.base, Trial.series, hb, map_zero, weight_zero, add_zero]
    rfl
  | succ n ih =>
    rw [Trial.step, Trial.series, Trial.defect, ih, hr, sub_self, lift_zero,
      weight_zero, add_zero]

lemma defect_idle (g : Tensor) (n : ℕ) : (idle g).defect n = 0 := by
  rw [Trial.defect, partial_idle]
  exact sub_self _

lemma series_idle (g : Tensor) : (idle g).series = 0 := by
  funext n
  cases n with
  | zero => exact profile.map_zero
  | succ n =>
    rw [Trial.series, defect_idle, lift_zero, Pi.zero_apply]

variable {g : Tensor}

lemma Start.idle_success (h : Start T g) : (idle g).Success T where
  tensor n _ _ := by rw [series_idle]; exact tensor_zero
  metric n p hp := by rw [partial_idle]; exact (h p hp).metric
  value n p hp := by rw [partial_idle]; exact (h p hp).value
  thick n _ _ := by rw [defect_idle]; exact thick_zero _

variable [Canvas.EmptyAPI] [CoreAPI] [CurvatureAPI]

private lemma Start.invariant (h : Start T g) (b : Coeff) (n : ℕ) :
    (∀ p ∈ collar T, IsTensor ((vacuum g b).series n) p) ∧
    (∀ p ∈ wall T, Layer (n + 4) ((vacuum g b).partialSum n) p) := by
  induction n with
  | zero =>
    rw [Trial.base, Trial.series]
    exact ⟨fun _ hp => tensor_profile (collar_pi hp) b, fun p hp => (h p hp).first b⟩
  | succ n ih =>
    rw [Trial.step, Trial.series, Trial.defect_vacuum]
    let G := (vacuum g b).partialSum n
    have ht (p : V 4) (hp : p ∈ collar T) : IsTensor (lift (n + 4) (Q G)) p := by
      refine ⟨smooth_lift hp (ih.2 _ (retract_mem hp)).residual, ?_⟩
      filter_upwards [collar_nhds hp] with q hq
      exact (ih.2 _ (retract_mem hq)).fill_symm
    refine ⟨ht, fun p hp => Layer.advance (j := n + 4) (by omega) hp.2
      (ht _ (wall_collar hp)) ?_⟩
    filter_upwards [near_zone hp.1] with q hT hw
    have hq : q ∈ wall T := ⟨hT, hw⟩
    exact ⟨ih.2 _ hq, lift_wall hq _ _⟩

theorem Start.success (h : Start T g) (b : Coeff) : (vacuum g b).Success T where
  tensor n p hp := (h.invariant b n).1 p hp
  metric n p hp := ((h.invariant b n).2 p hp).metric
  value n p hp := ((h.invariant b n).2 p hp).value
  thick n p hp := by
    rw [Trial.defect_vacuum]
    exact ((h.invariant b n).2 p hp).residual

end Success

/-! ### Continuity

In the construction the input metric is only assumed to be good
on the physical side up to the wall (ambient smoothness at every
point). Thickness holds uniformly for the defects as we range
over wall points; we do not require it uniformly in an open
neighborhood.
-/

section Continuity

variable {ι : Type} {l : Filter ι} [Canvas.API]

lemma tends_peel {v : ι → Tensor} {d : Tensor} {j : ℕ} (hp : p ∈ wall T)
    (hd : Thick j d p) (hv : ∀ᶠ i in l, ∀ q ∈ wall T, Thick j (v i) q)
    (ht : TendsCAt ∞ l v d p) :
    TendsCAt ∞ l (fun i => peel j (v i)) (peel j d) p := by
  induction j generalizing v d with
  | zero => exact ht
  | succ j ih =>
    refine ih hd.quot (v := fun i => Division.quot z (v i))
      (hv.mono fun _ h q hq => (h q hq).quot) ?_
    refine TendsCAt.quot (smooth_z.cd.of_le (by simp)).tendsCAt
      (by simpa using ht) le_rfl z_regular ?_ hd.vals
    filter_upwards [prod_mem_prod hv (collar_nhds (wall_collar hp))]
    rintro ⟨i, q⟩ ⟨hi, hq⟩ hz
    have hw := (z_zero_iff (collar_pi hq).le).mp hz
    exact (hi q ⟨hq.1, hw⟩).val hz

lemma tends_weight (j : ℕ) {v : ι → Tensor} {d : Tensor} (ht : TendsCAt ∞ l v d p) :
    TendsCAt ∞ l (fun i => weight j (v i)) (weight j d) p :=
  (smooth_z.pow j).cd.tendsCAt.smul ht

variable [Canvas.EmptyAPI]

lemma tends_lift {v : ι → Tensor} {d : Tensor} {j : ℕ} (hp : p ∈ collar T)
    (hd : Thick j d (retract p)) (hv : ∀ᶠ i in l, ∀ q ∈ wall T, Thick j (v i) q)
    (ht : TendsCAt ∞ l v d (retract p)) :
    TendsCAt ∞ l (fun i => lift j (v i)) (lift j d) p :=
  (smooth_retract (collar_sp hp)).cd.tendsCAt.andThen
    ((smooth_repairOp j).cd.tendsCAt.clm_apply (tends_peel (retract_mem hp) hd hv ht))

variable [KV.CanvasAPI]

lemma tends_profile {v : ι → Coeff} {b : Coeff} (hp : χ p < π) (ht : Tendsto v l (𝓝 b)) :
    TendsCAt ∞ l (fun i => profile (v i)) (profile b) p :=
  (smooth_columnOp hp).cd.tendsCAt.clm_apply (tendsCAt_const ht)

variable [CoreAPI]

theorem Trial.continuity {v : ι → Trial} {x : Trial} (hx : x.Success T)
    (hv : ∀ᶠ i in l, (v i).Success T)
    (hb : Tendsto (fun i => (v i).b) l (𝓝 x.b))
    (hg : ∀ p ∈ wall T, TendsCAt ∞ l (fun i => (v i).g) x.g p)
    (hr : ∀ p ∈ wall T, TendsCAt ∞ l (fun i => (v i).r) x.r p)
    (n : ℕ) :
    (∀ p ∈ collar T, TendsCAt ∞ l (fun i => (v i).series n) (x.series n) p) ∧
    (∀ p ∈ wall T, TendsCAt ∞ l (fun i => (v i).partialSum n) (x.partialSum n) p) := by
  induction n with
  | zero =>
    simp_rw [Trial.base, Trial.series]
    exact ⟨fun _ hp => tends_profile (collar_pi hp) hb,
      fun p hp => (hg p hp).add (tends_weight 3 (tends_profile (past_wall hp.2.le) hb))⟩
  | succ n ih =>
    have hs (p : V 4) (hp : p ∈ collar T) :
        TendsCAt ∞ l (fun i => (v i).series (n + 1)) (x.series (n + 1)) p := by
      have hw := retract_mem hp
      simp_rw [Trial.series]
      refine tends_lift hp (hx.thick n hw) (hv.mono fun _ h _ hq => h.thick n hq) ?_
      exact (tends_Q (ih.2 _ hw) (hx.metric n hw).det).sub (hr _ hw)
    refine ⟨hs, fun p hp => ?_⟩
    simp_rw [Trial.step]
    exact (ih.2 p hp).add (tends_weight (n + 4) (hs p (wall_collar hp)))

end Continuity

end RealRecursion

/-! ### Fixed-order stability

Work at hyperpoints, so constants can be left implicit (and the
resulting estimates made uniform as needed). The two trials have
bounded jets individually; we propagate a given price A for the
difference. Input estimates on the wall give output (coefficient)
estimates on the whole collar.

* Coefficient 0 is easy by linearity.
* Wall estimates for each trial metric give wall estimates for Q
  (metric values are the same as empty).
* Hence estimates for the next coefficient by the division lemma,
  and for the updated trial metric.
-/

section Stability

open Ultra

/-- Bounds on both tensors and price for their difference. -/
structure PairAJ (A : Hy ℝ) (f g : Hy Tensor) (p : Hy (V 4)) : Prop where
  left : AllJetAt .base 1 f p
  right : AllJetAt .base 1 g p
  diff : AllJetAt .base A (f - g) p

variable {A : Hy ℝ} {f g : Hy Tensor}

variable {p : Hy (V 4)} {p₀ : V 4}

lemma PairAJ.add {f' g' : Hy Tensor} (h : PairAJ A f g p) (h' : PairAJ A f' g' p) :
    PairAJ A (f + f') (g + g') p := by
  refine ⟨h.left.add h'.left, h.right.add h'.right, ?_⟩
  apply (h.diff.add h'.diff).congr
  filter_upwards with i
  exact Eventually.of_forall fun _ => add_sub_add_comm ..

lemma PairAJ.sub {f' g' : Hy Tensor} (h : PairAJ A f g p) (h' : PairAJ A f' g' p) :
    PairAJ A (f - f') (g - g') p := by
  refine ⟨h.left.sub h'.left, h.right.sub h'.right, ?_⟩
  apply (h.diff.sub h'.diff).congr
  filter_upwards with i
  exact Eventually.of_forall fun _ => sub_sub_sub_comm ..

lemma compact_ring (t a b : ℝ) :
    IsCompact {q : V 4 | |q 0| ≤ t ∧ a ≤ χ q ∧ χ q ≤ b} := by
  let s := {x : V 3 | a ≤ rad x ∧ rad x ≤ b}
  have hs : IsCompact s :=
    (isCompact_rad_le _).inter_left (isClosed_le continuous_const continuous_rad)
  have hc := ((isCompact_Icc (a := -t) (b := t)).prod hs).image
    (continuous_fst.tx continuous_snd)
  convert hc using 1
  ext q
  constructor
  · rintro ⟨ht, hr⟩
    exact ⟨(q 0, sp q), ⟨abs_le.mp ht, hr⟩, tx_sp q⟩
  · rintro ⟨⟨u, x⟩, ⟨ht, hr⟩, rfl⟩
    change |tx u x 0| ≤ t ∧ _
    rw [tx_zero]
    refine ⟨abs_le.mpr ht, ?_⟩
    change a ≤ rad (sp (tx u x)) ∧ _
    simp only [χ, sp_tx]
    exact hr

lemma collar_near {T : Hy ℝ} (ht : Ev (T ≤ 30)) (hp : Ev (p ∈ collar T)) :
    ∃ q, Near (𝓝 q) p ∧ sp q ≠ 0 ∧ χ q < π := by
  obtain ⟨q, hq, hn⟩ := (compact_ring 30 (1 / 2) 2).exists_near (x := p) (by
    filter_upwards [ht, hp] with i ht hp
    exact ⟨hp.1.le.trans ht, hp.2.1.le, hp.2.2.le⟩)
  exact ⟨q, hn, rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hq.2.1),
    lt_of_le_of_lt hq.2.2 two_lt_pi⟩

variable [Canvas.API]

lemma all_weight (hp : Near (𝓝 p₀) p) (j : ℕ) (hf : AllJetAt .base A f p) :
    AllJetAt .base A (weight j f) p := by
  simpa only [one_mul] using! (AllJetAt.of_near (smooth_z.pow j).cd hp).smul hf

lemma PairAJ.weighted (hp : Near (𝓝 p₀) p) (j : ℕ) (h : PairAJ A f g p) :
    PairAJ A (weight j f) (weight j g) p := by
  refine ⟨all_weight hp j h.left, all_weight hp j h.right, (all_weight hp j h.diff).congr ?_⟩
  filter_upwards with i
  exact Eventually.of_forall fun _ => (smul_sub _ _ _).symm

lemma lift_sub {T : ℝ} {q : V 4} {d e : Tensor} {j : ℕ} (hq : q ∈ collar T)
    (hd : Thick j d (retract q)) (he : Thick j e (retract q)) :
    lift j d - lift j e =ᶠ[𝓝 q] lift j (d - e) := by
  filter_upwards [(smooth_retract (collar_sp hq)).continuousAt.eventually (hd.peel_sub he)]
    with x hx
  simp only [Pi.sub_apply, lift, Function.comp_apply, hx, map_sub]

variable [Canvas.EmptyAPI] {T : Hy ℝ}

lemma all_lift (hp : Near (𝓝 p₀) p) (hp₀ : sp p₀ ≠ 0) (hc : Ev (p ∈ collar T))
    {j : ℕ} (ht : Ev (Thick j f (retract p))) (hf : AllJetAt .base A f (retract p)) :
    AllJetAt .base A (lift j f) p := by
  have hr := smooth_retract hp₀
  have hq := hp.map_nhds hr.continuousAt
  have hw : Ev (χ (retract p) = π / 2) := by
    filter_upwards [hc] with i h using (retract_mem h).2
  have hs := (AllJetAt.of_near (smooth_repairOp j).cd hq).clm_apply
    (all_peel_wall hq hw ht hf)
  simpa only [one_mul] using! (AllJetAt.of_near hr.cd hp).comp_left hs

lemma PairAJ.lifted (hp : Near (𝓝 p₀) p) (hp₀ : sp p₀ ≠ 0) (hc : Ev (p ∈ collar T))
    {j : ℕ} (ht : Ev (Thick j f (retract p))) (hu : Ev (Thick j g (retract p)))
    (h : PairAJ A f g (retract p)) :
    PairAJ A (lift j f) (lift j g) p := by
  have hd : Ev (Thick j (f - g) (retract p)) := by
    filter_upwards [ht, hu] with i a b using a.sub b
  refine ⟨all_lift hp hp₀ hc ht h.left, all_lift hp hp₀ hc hu h.right,
    (all_lift hp hp₀ hc hd h.diff).congr ?_⟩
  filter_upwards [hc, ht, hu] with i a b c using lift_sub a b c

lemma PairAJ.residual [CoreAPI] (hp : Near (𝓝 p₀) p) (hw : Ev (χ p = π / 2))
    (sf : Ev (Smooth f p)) (sg : Ev (Smooth g p))
    (vf : Ev (f p = emptyMetric p)) (vg : Ev (g p = emptyMetric p))
    (h : PairAJ A f g p) : PairAJ A (Q f) (Q g) p := by
  have hg := empty_metric ((hp.map_nhds continuous_radius.continuousAt).eq_of_const hw).le
  have hz : Ev (z p = 0) := by filter_upwards [hw] with i hi using z_wall hi
  have nf := near_pack_wall hg.smooth hp hz vf
  have ng := near_pack_wall hg.smooth hp hz vg
  exact ⟨all_Q hp h.left nf hg.det, all_Q hp h.right ng hg.det,
    all_Q_sub hp sf sg h.left h.right h.diff nf ng hg.det⟩

variable [KV.CanvasAPI]

lemma all_profile (hp : Near (𝓝 p₀) p) (hp₀ : χ p₀ < π)
    {b : Hy Coeff} (hb : ‖b‖ ≲[.base] A) :
    AllJetAt .base A (profile b) p := by
  simpa only [one_mul] using!
    (AllJetAt.of_near (smooth_columnOp hp₀).cd hp).clm_apply (AllJetAt.const hb)

/-- Starting estimates (plus the qualitative success hypotheses). -/
structure PairTrial (T A : Hy ℝ) (x y : Hy Trial) : Prop where
  time : Ev (T ≤ 30)
  left : Ev (x.Success T)
  right : Ev (y.Success T)
  coeff_left : ‖x.b‖ ≲[.base] 1
  coeff_right : ‖y.b‖ ≲[.base] 1
  coeff : ‖x.b - y.b‖ ≲[.base] A
  metric {q : Hy (V 4)} : Ev (q ∈ wall T) → PairAJ A x.g y.g q
  source {q : Hy (V 4)} : Ev (q ∈ wall T) → PairAJ A x.r y.r q

namespace PairTrial

variable {x y : Hy Trial} (h : PairTrial T A x y)

include h

lemma profiles (hp : Ev (p ∈ collar T)) : PairAJ A (profile x.b) (profile y.b) p := by
  obtain ⟨_, hn, -, hi⟩ := collar_near h.time hp
  refine ⟨all_profile hn hi h.coeff_left, all_profile hn hi h.coeff_right, ?_⟩
  simpa only [map_sub] using all_profile hn hi h.coeff

lemma next {n : ℕ}
    (hd : ∀ q : Hy (V 4), Ev (q ∈ wall T) → PairAJ A (x.defect n) (y.defect n) q)
    (hp : Ev (p ∈ collar T)) :
    PairAJ A (x.series (n + 1)) (y.series (n + 1)) p := by
  obtain ⟨_, hn, hi, -⟩ := collar_near h.time hp
  have hw : Ev (retract p ∈ wall T) := by
    filter_upwards [hp] with i hp using retract_mem hp
  simp_rw [Trial.series]
  refine PairAJ.lifted hn hi hp ?_ ?_ (hd _ hw)
  · filter_upwards [hw, h.left] with i hw hl using hl.thick _ hw
  · filter_upwards [hw, h.right] with i hw hr using hr.thick _ hw

variable [CoreAPI]

lemma defect_of_partial {n : ℕ} (hp : Ev (p ∈ wall T))
    (hs : PairAJ A (x.partialSum n) (y.partialSum n) p) :
    PairAJ A (x.defect n) (y.defect n) p := by
  have hc : Ev (p ∈ collar T) := by
    filter_upwards [hp] with i hp using wall_collar hp
  obtain ⟨_, hn, -⟩ := collar_near h.time hc
  refine (hs.residual hn ?_ ?_ ?_ ?_ ?_).sub (h.source hp)
  · filter_upwards [hp] with i hp using hp.2
  · filter_upwards [hp, h.left] with i hp hl using (hl.metric _ hp).smooth
  · filter_upwards [hp, h.right] with i hp hr using (hr.metric _ hp).smooth
  · filter_upwards [hp, h.left] with i hp hl using hl.value _ hp
  · filter_upwards [hp, h.right] with i hp hr using hr.value _ hp

lemma partialSum (n : ℕ) :
    ∀ p : Hy (V 4), Ev (p ∈ wall T) → PairAJ A (x.partialSum n) (y.partialSum n) p := by
  induction n with
  | zero =>
    intro p hp
    have hc : Ev (p ∈ collar T) := by
      filter_upwards [hp] with i hp using wall_collar hp
    obtain ⟨_, hn, -⟩ := collar_near h.time hc
    simp_rw [Trial.base, Trial.series]
    exact (h.metric hp).add ((h.profiles hc).weighted hn _)
  | succ n ih =>
    intro p hp
    have hc : Ev (p ∈ collar T) := by
      filter_upwards [hp] with i hp using wall_collar hp
    obtain ⟨_, hn, -⟩ := collar_near h.time hc
    have hk := h.next (fun q hq => h.defect_of_partial hq (ih q hq)) hc
    simp_rw [Trial.step]
    exact (ih p hp).add (hk.weighted hn _)

/-- Stability for each standard coefficient of the formal series. -/
theorem series (n : ℕ) (hp : Ev (p ∈ collar T)) :
    PairAJ A (x.series n) (y.series n) p := by
  cases n with
  | zero => exact h.profiles hp
  | succ n => exact h.next (fun q hq => h.defect_of_partial hq (h.partialSum n q hq)) hp

end PairTrial
end Stability

/-! ### Pricing a family

The Borel procedure is to be applied uniformly over a *family*
of input metrics and the wall columns. We prepare the family of
formal series and price the corrections themselves, but also
price their differences with varying columns.

For a possible family of inputs (`BatchPlan`), we obtain a catalog
of series with prices. We need both

* ordinary bounds for a given catalog, through any finite order
  (constants of any size); equivalently, estimates for hyperpoints
  **within the one fixed catalog**;
* uniform estimates for hyperpoints even with the catalog varying,
  but then only at standard finite orders.
-/

open Ultra

/-- A catalog of formal series with prices. -/
structure Catalog where
  T : ℝ
  lists : Series → ℝ → Prop

namespace Catalog

/-- Regularity of individual items. -/
structure Regular (c : Catalog) : Prop where
  time : c.T ≤ 30
  price {s : Series} {a : ℝ} : c.lists s a → 0 ≤ a ∧ a ≤ 3
  tensor {s : Series} {a : ℝ} : c.lists s a → ∀ n, ∀ p ∈ collar c.T, IsTensor (s n) p

/-- Estimates uniform across all items and also as the catalog varies. -/
structure Priced (c : Hy Catalog) : Prop where
  regular : Ev c.Regular
  all {s : Hy Series} {a : Hy ℝ} : Ev (c.lists s a) →
    ∀ n, ∀ {p : Hy (V 4)}, Ev (p ∈ collar c.T) → AllJetAt .base a (s n) p

/-- The special case of a fixed catalog. -/
def Bounded (c : Catalog) : Prop := Priced c

lemma Bounded.regular {c : Catalog} (h : c.Bounded) : c.Regular :=
  eventually_const.mp (Priced.regular h)

end Catalog

/-- A collection of inputs to the wall construction, priced by the
allowed initial defect size. -/
structure BatchPlan where
  T : ℝ
  admits : Tensor → ℝ → Prop

namespace BatchPlan

structure Ready (w : BatchPlan) : Prop where
  time : w.T ≤ 30
  size {g : Tensor} {d : ℝ} : w.admits g d → 0 ≤ d ∧ d ≤ 2
  start {g : Tensor} {d : ℝ} : w.admits g d → Start w.T g

/-- The three kinds of input hypotheses: qualitative (including
finite order of vanishing), bounded jets of g on the wall,
priced jets of residual Q also on the wall. -/
structure Priced (w : Hy BatchPlan) : Prop where
  ready : Ev w.Ready
  full {g : Hy Tensor} {d : Hy ℝ} : Ev (w.admits g d) →
    ∀ {p : Hy (V 4)}, Ev (p ∈ wall w.T) → AllJetAt .base 1 g p
  defect {g : Hy Tensor} {d : Hy ℝ} : Ev (w.admits g d) →
    ∀ {p : Hy (V 4)}, Ev (p ∈ wall w.T) → AllJetAt .base d (Q g) p

variable [KV.CanvasAPI]

def catalog (w : BatchPlan) : Catalog where
  T := w.T
  lists s a := ∃ g d b, w.admits g d ∧ ‖b‖ ≤ 1 ∧
    ((s = (vacuum g b).series ∧ a = d + ‖b‖) ∨
      ∃ b', ‖b'‖ ≤ 1 ∧ s = (vacuum g b).series - (vacuum g b').series ∧ a = ‖b - b'‖)

section Regular

variable {w : BatchPlan} {g : Tensor} {d : ℝ} {b b' : Coeff}

lemma lists (hg : w.admits g d) (hb : ‖b‖ ≤ 1) :
    w.catalog.lists (vacuum g b).series (d + ‖b‖) :=
  ⟨g, d, b, hg, hb, .inl ⟨rfl, rfl⟩⟩

lemma lists_sub (hg : w.admits g d) (hb : ‖b‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) :
    w.catalog.lists ((vacuum g b).series - (vacuum g b').series) ‖b - b'‖ :=
  ⟨g, d, b, hg, hb, .inr ⟨b', hb', rfl, rfl⟩⟩

lemma Ready.catalog [Canvas.API] [Canvas.EmptyAPI] [CoreAPI] [CurvatureAPI]
    (h : w.Ready) : w.catalog.Regular where
  time := h.time
  price := by
    rintro s a ⟨g, d, b, hg, hb, ⟨_, rfl⟩ | ⟨b', hb', _, rfl⟩⟩
    · exact ⟨add_nonneg (h.size hg).1 (norm_nonneg b), by linarith [(h.size hg).2]⟩
    · exact ⟨norm_nonneg _, by linarith [norm_sub_le b b']⟩
  tensor := by
    rintro s a ⟨g, d, b, hg, -, ⟨rfl, _⟩ | ⟨b', _, rfl, _⟩⟩ n p hp
    · exact ((h.start hg).success b).tensor n hp
    · exact (((h.start hg).success b).tensor n hp).sub (((h.start hg).success b').tensor n hp)

end Regular

variable {w : Hy BatchPlan} {g : Hy Tensor} {a d : Hy ℝ} {b b' : Hy Coeff}

omit [KV.CanvasAPI] in
private lemma pair_self {p : Hy (V 4)} (h : AllJetAt .base 1 g p) : PairAJ a g g p :=
  ⟨h, h, by simp only [sub_self]; exact AllJetAt.zero⟩

omit [KV.CanvasAPI] in
private lemma coeff_bound (hb : Ev (‖b‖ ≤ 1)) : ‖b‖ ≲[.base] 1 :=
  Budget.Bound.of_le (by filter_upwards with i using norm_nonneg _) hb

variable [Canvas.API] [Canvas.EmptyAPI] [CoreAPI] [CurvatureAPI]

lemma Priced.pair (h : Priced w) (hg : Ev (w.admits g d))
    (hb : Ev (‖b‖ ≤ 1)) (hb' : Ev (‖b'‖ ≤ 1)) (ha : Ev (‖b - b'‖ ≤ a)) :
    PairTrial w.T a (vacuum g b) (vacuum g b') where
  time := by filter_upwards [h.ready] with i h using h.time
  left := by filter_upwards [h.ready, hg] with i h hg using (h.start hg).success _
  right := by filter_upwards [h.ready, hg] with i h hg using (h.start hg).success _
  coeff_left := coeff_bound hb
  coeff_right := coeff_bound hb'
  coeff := Budget.Bound.of_le (by filter_upwards with i using norm_nonneg _) ha
  metric hp := pair_self (h.full hg hp)
  source _ := pair_self AllJetAt.zero

lemma Priced.pair_idle (h : Priced w) (hg : Ev (w.admits g d))
    (hb : Ev (‖b‖ ≤ 1)) (ha : Ev (d + ‖b‖ ≤ a)) :
    PairTrial w.T a (vacuum g b) (idle g) := by
  have hd : Ev (0 ≤ d ∧ d ≤ 2) := by
    filter_upwards [h.ready, hg] with i h hg using h.size hg
  refine
    { time := by filter_upwards [h.ready] with i h using h.time
      left := by filter_upwards [h.ready, hg] with i h hg using (h.start hg).success _
      right := by filter_upwards [h.ready, hg] with i h hg using (h.start hg).idle_success
      coeff_left := coeff_bound hb
      coeff_right := ?_
      coeff := ?_
      metric := fun hp => pair_self (h.full hg hp)
      source := ?_ }
  · exact Budget.Bound.const ‖(0 : Coeff)‖
  · apply Budget.Bound.of_le (by filter_upwards with i using norm_nonneg _)
    filter_upwards [hd, ha] with i hd ha
    change ‖b - 0‖ ≤ a
    rw [sub_zero]
    exact le_trans (le_add_of_nonneg_left hd.1) ha
  · intro p hp
    have hq := h.defect hg hp
    have hd₁ : d ≲[.base] 1 :=
      (Budget.Bound.of_le (ev_and.mp hd).1 (ev_and.mp hd).2).trans (.const _)
    have hda : d ≲[.base] a := .of_le (ev_and.mp hd).1 (by
      filter_upwards [ha] with i ha using le_trans (le_add_of_nonneg_right (norm_nonneg b)) ha)
    change PairAJ a 0 (Q g) p
    refine ⟨AllJetAt.zero, hq.mono hd₁, ?_⟩
    simp only [zero_sub]
    exact (hq.mono hda).neg

theorem Priced.catalog (h : Priced w) : Catalog.Priced w.catalog where
  regular := by filter_upwards [h.ready] with i h using h.catalog
  all := by
    intro s a hs n p hp
    simp only [BatchPlan.catalog, ev_exists, ev_or, ev_and] at hs
    obtain ⟨g, d, b, hg, hb, ⟨he, ha⟩ | ⟨b', hb', he, ha⟩⟩ := hs
    · have ht := h.pair_idle hg hb (a := a) (by filter_upwards [ha] with i ha using ha.ge)
      apply (ht.series n hp).diff.congr
      filter_upwards [he] with i he
      rw [he, series_idle, Pi.zero_apply, sub_zero]
    · have ht := h.pair hg hb hb' (a := a) (by filter_upwards [ha] with i ha using ha.ge)
      apply (ht.series n hp).diff.congr
      filter_upwards [he] with i he
      rw [he, Pi.sub_apply]

end BatchPlan

/-! ### Rate constants for the Borel construction -/

namespace Catalog

/-- Integers large enough to bound the indicated jet norm relative
to the price, across a catalog. -/
def costs (c : Catalog) (n k : ℕ) : Set ℕ :=
  {m | ∀ s a, c.lists s a → ∀ p ∈ collar c.T, jnorm k (s n) p ≤ m * a}

/-- Use the least such cost (arbitrary if none). -/
def rate (c : Catalog) (n k : ℕ) : ℕ := sInf (c.costs n k)

lemma Priced.uniform {c : Hy Catalog} (h : Priced c) (n k : ℕ) :
    ∃ m : ℕ, Ev (m ∈ c.costs n k) := by
  obtain ⟨C, -, hb⟩ := uniformizeBound
    (fun t : Series × ℝ × V 4 => c.lists t.1 t.2.1 ∧ t.2.2 ∈ collar c.T)
    (fun t => jnorm k (t.1 n) t.2.2) (fun t => t.2.1) (by
      intro t ht
      obtain ⟨hs, hp⟩ := ev_and.mp ht
      exact Budget.bound_base.mp (h.all hs n hp k).bound)
  obtain ⟨m, hm⟩ := exists_nat_gt C
  refine ⟨m, ?_⟩
  filter_upwards [hb, h.regular] with i hb hr
  intro s a hs p hp
  have hb' : |jnorm k (s n) p| ≤ C * |a| := hb (s, a, p) ⟨hs, hp⟩
  have ha := (hr.price hs).1
  rw [abs_of_nonneg ha] at hb'
  exact (le_abs_self _).trans (hb'.trans (mul_le_mul_of_nonneg_right hm.le ha))

lemma Bounded.rate_spec {c : Catalog} (h : c.Bounded)
    {s : Series} {a : ℝ} (hs : c.lists s a) {p : V 4} (hp : p ∈ collar c.T)
    (n k : ℕ) : jnorm k (s n) p ≤ c.rate n k * a := by
  obtain ⟨m, hm⟩ := Priced.uniform h n k
  have he : (c.costs n k).Nonempty := ⟨m, ev_const.mp hm⟩
  exact Nat.sInf_mem he s a hs p hp

lemma Priced.rate_stable {c : Hy Catalog} (h : Priced c) (n k : ℕ) :
    ∃ m : ℕ, Ev (c.rate n k = m) := by
  obtain ⟨M, hM⟩ := h.uniform n k
  obtain ⟨m, -, hm⟩ := (Set.finite_Iic M).isCompact.exists_near (x := c.rate n k) (by
    filter_upwards [hM] with i hi using csInf_le (OrderBot.bddBelow _) hi)
  exact ⟨m, hm.ev (p := (· = m)) (by simp)⟩

end Catalog

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.WallJet
