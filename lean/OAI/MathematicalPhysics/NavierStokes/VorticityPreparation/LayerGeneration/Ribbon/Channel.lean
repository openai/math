module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Ribbon
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Windows
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.EvalLift

/-!
# Windowed test channels for repricing horizontal data

We read off the coefficients and normalized pointwise remainder of
the finite projection of the windowed field; these are the
**channels**. When charging a more expensive weight, we gain
the corresponding stronger exponential (`discount`).
We record a few formal properties from the fact that the
channels are finite linear combinations of samples (`formula`).

We then give the three applications `recover`, `recoup` and `diff`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Ribbon

open Purify.Counting
open VortexLayer VortexLayer.Cell16 Spec Filter Metric Set
open scoped Topology Real FastVector

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {p : TierBudgets} {w v : Weight} {q i : ℕ} {A d : ℝ}
variable {X : R2} {x : R3}

/-- Uniform repricing. In particular the frequency list and its finite
projection test (defined from the list) are unchanged. -/
def scale (w : Weight) (c : ℝ) (hc : 0 < c) : Weight where
  cap := c * w.cap
  cost k := c * w.cost k
  tariff := w.tariff.scale hc.le
  cost_le _ := mul_le_mul_of_nonneg_left (w.cost_le _) hc.le
  low := w.low
  mem_low := by intro k; rw [mul_lt_mul_iff_right₀ hc, ← w.mem_low]

/-- Local horizontal bound out to the window radius. -/
def Near (X : R2) (w : Weight) (u : R2 → E) (A : ℝ) :=
  ∀ Y, dist X Y ≤ 6 → Purify.BoundOn w (closedBall Y 1) u A

lemma near_row {z : ℝ} {f : R3 → E}
    (h : ∀ Y, dist X Y ≤ 6 → Ribbon w q d f (put Y z) A)
    (hi : i ≤ q) : Near X w (verticalRow d f i z) A :=
  fun Y hy => by simpa only [disc, hor_put, put_2] using (h Y hy).band i hi

/-- Horizontal window centered at X. -/
def stencilField (X : R2) (u : R2 → E) (Y : R2) :=
  panel (Y - X) • u (wrap (Y - X) + X)

lemma window_eq (u : R2 → E) {Y} (hy : dist Y X ≤ 3) :
    stencilField X u Y = u Y := by
  rw [dist_eq_norm] at hy
  obtain ⟨h₁, h₂⟩ := panel_inner (hy.trans (by norm_num))
  rw [stencilField, h₁, h₂, one_smul, sub_add_cancel]

def point (X Y : R2) :=
  if panel (Y-X) = 0 then X else wrap (Y-X) + X

lemma reach (X Y : R2) : dist X (point X Y) ≤ 6 := by
  unfold point
  split_ifs with h
  · simp
  rw [dist_comm, dist_eq_norm, add_sub_cancel_right]
  exact (panel_reach h).trans (by norm_num)

lemma stencil_eq (X Y : R2) (u : R2 → E) :
    stencilField X u Y = panel (Y-X) • u (point X Y) := by
  unfold stencilField point
  split_ifs with h
  · rw [h, zero_smul, zero_smul]
  · rfl

/-- Window each horizontal slice independently. -/
def extend (X : R2) (f : R3 → E) (x : R3) :=
  stencilField X (slice f (x 2)) (hor x)

lemma extend_slice (X : R2) (f : R3 → E) (z) :
    slice (extend X f) z = stencilField X (slice f z) := by
  ext; rw [slice, extend, hor_put]; rfl

lemma extend_put (X : R2) (f : R3 → E) (Y z) :
    extend X f (put Y z) = panel (Y-X) • f (put (point X Y) z) := by
  rw [extend, hor_put, stencil_eq]
  rfl

lemma extend_row (X : R2) (f : R3 → E) (d q z) :
    verticalRow d (extend X f) q z = stencilField X (verticalRow d f q z) := by
  ext
  simp only [verticalRow, extend_put, iteratedDeriv_fun_const_smul_field, stencil_eq]
  exact smul_comm _ _ _

lemma extend_cd {z : ℝ} {f : R3 → E}
    (hf : ∀ y, dist X y ≤ 6 → ContDiffAt ℝ q (fun t => f (put y t)) z) (y) :
    ContDiffAt ℝ q (fun t => extend X f (put y t)) z := by
  simp only [extend_put]
  exact contDiffAt_const.smul (hf _ (reach X _))

lemma stencil_bound (h : Beam p 1)
    (hw : Regular p w) {u : R2 → E} (hu : Near X w u A) :
    (Hor w).Bounds (stencilField X u) (p.tierBudget 157000 * A) := by
  refine (h.paid hw.nice (f := fun y => u (y + X)) ?_).hor_shift (-X)
  intro a ha
  refine shift (hu (a + X) ?_) X ?_
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_right]
    exact mem_disk.mp ha
  · intro z hz
    rwa [mem_closedBall, dist_add_right]

lemma tube (hd : 0 < d) {Y z} (hy : dist (hor x) Y ≤ 6)
    (hz : dist z (x 2) ≤ d * 4) : put Y z ∈ box x d 12 := by
  rw [mem_box, vertScale_apply, map_sub, hor_put, PiLp.sub_apply, put_2]
  apply (norm_put_le ..).trans
  rw [dist_comm, dist_eq_norm] at hy
  rw [abs_mul, abs_of_pos (inv_pos.mpr hd)]
  rw [Real.dist_eq, ← inv_mul_le_iff₀ hd] at hz
  exact (add_le_add hy hz).trans (by norm_num)

/-! ## Channels -/

abbrev Channel (v : Weight) := Spec.Channel v

namespace Channel

def read (c : Channel v) (X : R2) (u : R2 → E) :=
  c.probe (stencilField X u)

lemma discount
    (c : Channel v) (h : Beam p 1) (hw : Regular p w)
    (hd : Discount w v d) (hd₀ : 0 < d)
    {u : R2 → E} (hu : Near X w u A) :
    ‖c.read X u‖ ≤ p.tierBudget 157000 * A * Real.exp (-(d⁻¹ * c.cost)) := by
  -- `s` charges the higher price but shares `v`'s projection and remainder.
  let s := scale v d⁻¹ (inv_pos.mpr hd₀)
  have hs : (Hor s).Bounds (stencilField X u) (p.tierBudget 157000 * A) :=
    (stencil_bound h hw hu).hor_weaken ((inv_mul_le_iff₀ hd₀).mpr hd.cap)
      (fun _ => (inv_mul_le_iff₀ hd₀).mpr (hd.cost _))
  cases c with
  | coeff k hk φ => exact (Spec.Channel.coeff k hk φ : Channel s).charge hs
  | rest y => exact (Spec.Channel.rest y : Channel s).charge hs

/-- Channel bounds imply a local spectral budget. -/
lemma assemble (hv : Regular p v) (hA : 0 ≤ A)
    {u : R2 → E} (hu : ∀ c : Channel v, ‖c.read X u‖ ≤ A * Real.exp (-c.cost)) :
    Purify.BoundOn v (closedBall X 1) u (p.tierBudget 171100 * A) := by
  let g := stencilField X u
  have tiny : Atom v (v.size * A) (fun y => g y - project v g y) := .tiny fun y => by
    rw [mul_assoc]
    exact Spec.Channel.residual (hu (.rest y))
  refine ((Purify.boundOn_of_hor (tiny.bounds.add
    (project_of_coeff hA (fun hk φ => hu (.coeff _ hk φ))))).mono
      (by payfund [hA, hv.size, v.size_pos])).congr
    fun y => (sub_add_cancel _ (project v g y)).trans
      (window_eq u ((mem_closedBall.mp y.prop).trans (by norm_num)))

/-! ### Finite sampling -/

lemma distance (c : Channel v)
    {u g : R2 → E} (ha : ∀ y, dist X y ≤ 6 → ‖u y - g y‖ ≤ A) :
    ‖c.read X u - c.read X g‖ ≤ A := by
  refine Spec.Channel.distance c (fun y => ?_)
  rw [stencil_eq, stencil_eq, ← smul_sub, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (panel_bound _)).trans (ha _ (reach X y))

lemma jet (c : Channel v) {z : E} {σ : ℝ}
    {f : E → R2 → F} (hf : ∀ y, dist X y ≤ 6 → JetBoundAt q σ d (fun t => f t y) z A) :
    JetBoundAt q σ d (fun t => c.read X (f t)) z A := by
  obtain ⟨I, _, y, a, hs, he⟩ := c.formula
  simp only [read, he, stencil_eq]
  have hj (i) := hf _ (reach X (y i))
  refine (JetBoundAt.sum (fun i _ => (((hj i).const_smul (panel (y i-X))).weaken
    (mul_le_of_le_one_left (hj i).nonneg (panel_bound _))).const_smul (a i))).weaken ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (hf X (by simp)).nonneg hs

lemma derivative (c : Channel v) {z : E}
    {f : E → R2 → F} {f' : R2 → E →L[ℝ] F}
    (hf : ∀ y, dist X y ≤ 6 → HasFDerivAt (fun t => f t y) (f' y) z) :
    HasFDerivAt (fun t => c.read X (f t)) (c.read X f') z := by
  obtain ⟨I, _, y, a, -, he⟩ := c.formula
  simp only [read, he, stencil_eq]
  exact HasFDerivAt.fun_sum (fun i _ =>
    ((hf _ (reach X (y i))).const_smul _).const_smul (a i))

lemma row_read (c : Channel v) {z : ℝ} {f : R3 → E}
    (hf : ∀ y, dist X y ≤ 6 → ContDiffAt ℝ q (fun t => f (put y t)) z) (d : ℝ) :
    c.read X (verticalRow d f q z) =
      d^q • iteratedDeriv q (fun t => c.read X (slice f t)) z := by
  simpa only [read, extend_slice, extend_row] using c.probe_row (extend_cd hf) d

end Channel

/-! ## Transfers to a cheaper weight -/

/-- A single (eventual) funding criterion for the ribbon calculus
at the indicated fixed order. No dependence on step parameters. -/
structure Budget (p : TierBudgets) (q : ℕ) : Prop where
  window : Beam p 1
  forty : interpCost 1 ^ (40*(q+1)) ≤ p.tierBudget 0
  fact : (q.factorial : ℝ) ≤ p.tierBudget 0
  num : q + (1 : ℝ) ≤ p.tierBudget 0
  cutoff : 2 ^ q * (36 * (q.factorial : ℝ)^2 * 8192^q) ≤ p.tierBudget 0
  evaluator : ∃ C : ℕ, EvalCriterion 2 q C ∧ p.tierBudget 152000 ^ C ≤ p.tierBudget 153000
  degree : (p.tierBudget 171100)^q ≤ p.tierBudget 171500
  tail (k) : k ≤ q → dInterpCost k ≤ p.tierBudget 0

lemma budget (q : ℕ) : ∀ᶠ p in funded, Budget p q := by
  obtain ⟨C, -, h⟩ := EvalAux.criterion 2 q
  filter_upwards [beam one_pos le_rfl,
    pennies (interpCost 1 ^ (40*(q+1))), pennies q.factorial, pennies (q + (1 : ℝ)),
    pennies (2 ^ q * (36 * (q.factorial : ℝ)^2 * 8192^q)),
    steep C, steep q, pennies (dInterpCost q)] with p w j f n m hC hq tail
  refine ⟨w, j, f, n, m, ⟨C, h, ?_⟩, ?_, fun k hk => le_trans ?_ tail⟩
  · rw [← Real.rpow_natCast]
    exact hC _ _ (by decide)
  · rw [← Real.rpow_natCast]
    exact hq _ _ (by decide)
  · unfold dInterpCost
    have := one_le_interpCost 1
    gcongr; norm_num

private lemma column_jet {z : ℝ} {f : R3 → E}
    (hd : 0 < d) (hf : Column q d f (put X z) A) :
    JetBoundAt q 1 d (fun t => f (put X t)) z A := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ d⁻¹
  have hz : -(L z) + L z = 0 := by simp
  have hn : ‖L‖ * d ≤ 1 := by simp [L, abs_of_pos hd, hd.ne']
  unfold Column at hf
  rw [← hz] at hf
  have he (t) : put X z + (d * (-(L z) + L t)) • ez = put X t := by
    change put X z + (d * (-(z*d⁻¹) + t*d⁻¹)) • ez = _
    rw [← put_add_right, show z + d * _ = t by field_simp; ring]
  simpa only [he] using hf.pull L hn

/-- Recover ribbon bounds from jets of channel trajectories. -/
private lemma viaJets (hv : Regular p v)
    (hc : (q.factorial : ℝ) ≤ p.tierBudget 0) (hd : 0 < d)
    {f : R3 → E}
    (hs : ∀ Y, dist (hor x) Y ≤ 6 → ContDiffAt ℝ q (fun t => f (put Y t)) (x 2))
    (hA : 0 ≤ A)
    (jets : ∀ c : Channel v,
      JetBoundAt q 1 d (fun t => c.read (hor x) (slice f t)) (x 2) (A * Real.exp (-c.cost))) :
    Ribbon v q d f x (p.tierBudget 171800 * A) := by
  refine ⟨fun _ hy => hs _ ((dist_comm ..).le.trans
    ((mem_closedBall.mp hy).trans (by norm_num))), fun i hi => ?_⟩
  refine (Channel.assemble hv (show 0 ≤ (q.factorial : ℝ) * A by positivity)
    (fun c => ?_)).mono (by payfund [hA, hc])
  rw [c.row_read (fun _ hy => (hs _ hy).of_le (by exact_mod_cast hi)), mul_assoc]
  exact row_term hd (jets c) hi

/-- Recover vertical derivatives cheaply by interpolation of each channel. -/
lemma Budget.recover (hc : Budget p q)
    (hw : Regular p w) (hv : Regular p v) (ha : Discount w v 0.2)
    (hd : 0 < d) {f : R3 → E}
    (hf : ∀ y ∈ box x d 12, DiskSpectrum w y f A)
    (hj : ∀ y ∈ box x d 12, Column (2*q) d f y A) :
    Ribbon v q d f x (p.tierBudget 172000 * A) := by
  have hA := (hf _ (center_mem_box.mpr (by norm_num))).nonneg
  have loc {Y z} (hz : z ∈ closedBall (x 2) d) (hy : dist (hor x) Y ≤ 6) :=
    tube hd hy ((mem_closedBall.mp hz).trans (by linarith))
  have col {Y} (hy : dist (hor x) Y ≤ 6) :
      ContDiffAt ℝ q (fun t => f (put Y t)) (x 2) :=
    (column_jet hd (hj _ (loc (mem_closedBall_self hd.le) hy))).smooth.of_le
      (by exact_mod_cast (by omega : q ≤ 2*q))
  refine (viaJets hv hc.fact hd (fun _ => col) (mul_nonneg (p.pos 171500).le hA)
    (fun c => ?_)).mono (by payfund [hA])
  have lo z (hz : z ∈ closedBall (x 2) d) :=
    c.discount hc.window hw ha (by norm_num) (u := slice f z) (X := hor x)
      (fun Y hy => by unfold slice; simpa [DiskSpectrum, disc] using hf _ (loc hz hy))
  have jet : JetBoundOn (2*q) 1 d (fun z => c.read (hor x) (slice f z))
      (closedBall (x 2) d) A := by
    intro z hz
    refine c.jet fun Y hy => ?_
    simpa [slice] using column_jet hd (hj _ (loc hz hy))
  refine (jet.interp_half hd lo).weaken ?_
  have hinterp := (pow_le_pow_right₀ (one_le_interpCost 1)
    (show 2*q ≤ 40*(q+1) by omega)).trans hc.forty
  payfund [hinterp, pow_pos (interpCost_pos 1) (2*q),
    hA, lin% c.nonneg]

/-! ### Return to low budgets -/

/-- Return from large losses via good comparison. -/
lemma Budget.recoup (hc : Budget p q)
    (hw : Regular p w) (hv : Regular p v) (ha : Discount w v 1e-35)
    (hd : 0 < d) {f g : R3 → E}
    (hf : RibbonOn w q d f (box x d 12) (p.E ^ (1e6 : ℝ)))
    (hg : RibbonOn v q d g (box x d 12) (p.tierBudget 172000))
    (hj : ∀ y ∈ box x d 12, Column q d (f - g) y (p.D ^ (0.1 : ℝ))) :
    Ribbon v q d f x (p.tierBudget 173000) := by
  refine ⟨(hf _ (center_mem_box.mpr (by norm_num))).smooth, fun i hi => ?_⟩
  refine (Channel.assemble hv (p.pos 172500).le (fun c => ?_)).mono (by payfund [])
  have loc {Y} (hy : dist (hor x) Y ≤ 6) := put_box x (hy.trans (by norm_num : (6 : ℝ) ≤ 12)) d
  have hi₁ := c.discount hc.window hw ha (by norm_num)
    (near_row (fun _ hy => hf _ (loc hy)) hi)
  have refl : Discount v v 1 := ⟨fun _ => by simp, by simp⟩
  have hi₂ := c.discount hc.window hv refl zero_lt_one
    (near_row (fun _ hy => hg _ (loc hy)) hi)
  have gap Y (hy : dist (hor x) Y ≤ 6) :
      ‖verticalRow d f i (x 2) Y - verticalRow d g i (x 2) Y‖ ≤ q.factorial * p.D ^ (0.1 : ℝ) := by
    have hw' := ((hf _ (loc hy)).order hi).smooth Y (by simp [disc])
    have hv' := ((hg _ (loc hy)).order hi).smooth Y (by simp [disc])
    rw [put_2] at hw' hv'
    simpa only [verticalRow, Pi.sub_apply, iteratedDeriv_fun_sub hw' hv', smul_sub] using
      row_term hd (column_jet hd (hj _ (loc hy))) hi
  -- Either the comparison error is acceptable, or the direct estimate
  -- gains enough exponential to pay even the high budget.
  rcases le_total (Real.exp c.cost) (p.D ^ (-0.09 : ℝ)) with ht|ht
  · exact (norm_le_norm_sub_add _
      (c.read (hor x) (verticalRow d g i (x 2)))).trans
      (by payfund [hi₂, ht, hc.fact, c.distance gap])
  exact hi₁.trans (by payfund [ht])

/-! ### Reading derivatives -/

/-- Read derivatives at a modest discount. -/
lemma Budget.diff (hc : Budget p q)
    {f : ℝ × R3 → E} {u L : ℝ}
    (hw : Regular p w) (hv : Regular p v) (ha : Discount w v 0.97)
    (hL : p.V ≤ L) (hd : d ∈ Ioc (0 : ℝ) 0.05)
    (hf : ∀ t, |t-u| ≤ 0.05 → ∀ y ∈ box x 1 16,
      Purify.BoundOn w (disc y) (fun Y => f (t, put Y (y 2))) L)
    (hj : ∀ t, |t-u| ≤ 0.05 → ∀ y, JetBoundAt (40*(q+1)) 1 1 f (t, y) L) :
    Ribbon v q d (fun y => fderiv ℝ f (u, y)) x (L ^ 10) := by
  have hs (y) : ContDiffAt ℝ (↑(q+1) : WithTop ℕ∞) f (u, y) :=
    (hj u (by norm_num) y).smooth.of_le
      (by exact_mod_cast (by omega : q+1 ≤ 40*(q+1)))
  refine (viaJets hv hc.fact hd.1 ?_ (show 0 ≤ L^4 by positivity)
    (fun c => ?_)).mono (by payfund [hL])
  · exact fun Y _ => ((hs _).fderiv_right (by simp)).comp _
      (f := fun t => (u, put Y t))
      (contDiff_const.prodMk (contDiff_put.comp (contDiff_const.prodMk contDiff_id))).contDiffAt
  -- F: joint trajectory of the channel under translations.
  -- Unit-scale high regularity since the stencil is finite,
  -- with a good zeroth-order bound priced at w.
  let T := ContinuousLinearMap.toSpanSingleton ℝ ((0 : ℝ), ez)
  let b := T (x 2)
  let a (Y : R2) := (u, put Y 0)
  let F z := c.read (hor x) fun Y => f (a Y + z)
  have hu {z} (hz : z ∈ closedBall b 0.05) : |u + z.1 - u| ≤ 0.05 := by
    have := (norm_fst_le _).trans (((dist_eq_norm z b).symm.le).trans hz)
    simpa [b, T] using this
  have jet : JetBoundOn (40*(q+1)) 1 0.05 F (closedBall b 0.05) L :=
    fun _ hz => c.jet (fun Y _ => ((hj _ (hu hz) _).shrink (by norm_num)).shift)
  have lo z (hz : z ∈ closedBall b 0.05) :
      ‖F z‖ ≤ p.tierBudget 157000 * L * Real.exp (-((0.97 : ℝ)⁻¹ * c.cost)) := by
    refine c.discount hc.window hw ha (by norm_num) fun Y hy => ?_
    have hx : put Y 0 + z.2 ∈ box x 1 16 := by
      have hz' := (norm_snd_le _).trans (((dist_eq_norm z b).symm.le).trans hz)
      have he : put Y (x 2) = put Y 0 + b.2 := by
        change _ = put Y 0 + x 2 • ez
        rw [← put_add_right, zero_add]
      have hb := box_add zero_lt_one le_rfl (put_box x hy 1) hz'
      rw [vertScale_one, one_apply_eq_self, he, Prod.snd_sub,
        add_assoc, add_sub_cancel] at hb
      exact box_mono (by norm_num) hb
    refine (shift (hf _ (hu hz) _ hx) (hor z.2) ?_).congr fun Z => ?_
    · intro Z hz'
      simpa [disc] using hz'
    · exact congrArg f (Prod.ext rfl (by apply coord_ext <;> simp [a]))
  -- Joint interpolation to q+1. This budgets the first joint
  -- derivative through q vertical derivatives (restrict to T).
  have bound := (jet.interp (by norm_num) lo (θ := 0.025) (i := q+1)
    (by norm_num) (by norm_num) (by push_cast; exact le_of_eq (by ring))).fderiv (by norm_num)
  have eq : (fun t => c.read (hor x) (fun Y => fderiv ℝ f (u, put Y t))) =
      fun t => fderiv ℝ F (T t) := by
    funext t
    refine (c.derivative (fun Y _ => ?_)).fderiv.symm
    rw [hasFDerivAt_comp_add_left, show a Y + T t = (u, put Y t) by simp [T, a, ← put_add_right]]
    exact ((hs _).differentiableAt (by simp)).hasFDerivAt
  unfold slice
  rw [eq]
  refine (bound.precomp T (by simpa [T, Prod.norm_def] using hd.2)).weaken ?_
  rw [max_self, Real.rpow_one]
  payfund [pow_pos (interpCost_pos 1) (40*(q+1)), hc.forty, hL, hc.num, lin% c.nonneg]

end VorticityPreparation.LayerGeneration.Ribbon

end

end OAI.MathematicalPhysics.NavierStokes
