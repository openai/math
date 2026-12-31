module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Metric
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Base
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KBound
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JBound.JBoundSegment
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormComp
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Cylinder geometry estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon

set_option autoImplicit false
noncomputable section
public section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-! ## Compactness in the cylinder modulo stationary time translations -/

@[expose] section

/-- Anchor for stationary quantities. -/
def anchor (z : V 4) := tx 0 (sp z)

lemma anchor_sp (z) : sp (anchor z) = sp z := sp_tx ..

lemma x_anchor (z) : x (anchor z) = x z := Model.x_eq (anchor_sp z)

/-- Closed working radial range covering all of the cylinder. -/
def slab := Icc (0 : ℝ) 0.51

lemma slab_band : slab ⊆ Model.band :=
  Icc_subset_Ioo (by norm_num) (by norm_num)

def base := {z : V 4 | z 0 = 0 ∧ x z ∈ slab}

lemma anchor_base {z} (hz : x z ∈ slab) : anchor z ∈ base :=
  ⟨rfl, (x_anchor z).symm ▸ hz⟩

lemma compact_base : IsCompact base := by
  have hc : IsClosed base :=
    (isClosed_eq (continuous_apply _) continuous_const).inter (isClosed_Icc.preimage continuous_x)
  refine (isCompact_closedBall 0 2).of_isClosed_subset hc ?_
  rintro z ⟨ht, hx⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp z, norm_tx, ht]
  exact max_le (by norm_num)
    ((norm_le_rad _).trans (by rw [← two_sub_x]; exact sub_le_self _ hx.1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Stationary (f : V 4 → E) := ∀ ⦃z w⦄, sp z = sp w → f z = f w

namespace Stationary

variable {f : V 4 → E}

omit [NormedSpace ℝ E] in
lemma tendsto {ι : Type*} {l : Filter ι} {z : ι → V 4} {w : V 4}
    (h : Stationary f) (hc : ContinuousAt f w)
    (hz : Tendsto (fun i => anchor (z i)) l (𝓝 w)) :
    Tendsto (fun i => f (z i)) l (𝓝 (f w)) :=
  (hc.tendsto.comp hz).congr (fun i => h (anchor_sp (z i)))

lemma der (h : Stationary f) : Stationary (fderiv ℝ f) :=
  fun _ _ e => Model.fderiv_eq_of_sp_eq (fun e => h e) e

lemma iterated (h : Stationary f) (n : ℕ) : Stationary (iteratedFDeriv ℝ n f) := by
  induction n with
  | zero =>
    intro z w e
    ext m
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply, h e]
  | succ n ih =>
    intro z w e
    ext m
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, ih.der e]

end Stationary

lemma stationary_x : Stationary x := fun _ _ e => Model.x_eq e
lemma stationary_ang : Stationary ang := fun _ _ e => Model.ang_eq e
lemma stationary_g (p) : Stationary (Model.g p) := fun _ _ e => Model.g_eq_of_sp_eq p e

end

/-!
## Uniform geometry on the auxiliary cylinder

* Bounds and parameter Lipschitz estimates for Kerr on the full cylinder.
* Sliced property and Kretschmann bound for the exterior.
-/

section

namespace Exterior
open SmoothBranching.Extensions

variable {z p q : V 4}

@[expose] def params := Metric.closedBall (0 : V 4) (1/200)

lemma params_mem : p ∈ params ↔ ‖p‖ ≤ 1/200 := by simp [params]

lemma small (hp : p ∈ params) : ‖p‖ < 1/100 :=
  (params_mem.mp hp).trans_lt (by norm_num)

lemma model_cd (hp : p ∈ params) (hz : x z ∈ slab) (k : ℕ) :
    ContDiffAt ℝ k (Model.g p) z :=
  (Model.contDiffAt_g (small hp) (slab_band hz)).of_le (WithTop.coe_le_coe.mpr le_top)

private lemma unanchor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {k : ℕ} {A} (hs : Stationary f) (hc : ContDiffAt ℝ k f z)
    (h : JBound k f (anchor z) A) : JBound k f z A :=
  ⟨hc, jnorm_le_iff.mpr fun i hi => by
    rw [← hs.iterated i (anchor_sp z)]
    exact jnorm_le_iff.mp h.bound i hi⟩

private lemma compact : IsCompact (params ×ˢ base) :=
  (isCompact_closedBall ..).prod compact_base

private lemma joint {y} (hy : y ∈ params ×ˢ base) (k : ℕ) :
    ContDiffAt ℝ k (Function.uncurry Model.g) y :=
  (Model.contDiffAt_g_joint (small hy.1) (slab_band hy.2.2)).of_le (WithTop.coe_le_coe.mpr le_top)

private lemma input (p z : V 4) (k : ℕ) :
    JBound k (fun y => (p,y) - (p,z)) z 1 :=
  ((JBound.const (p-p)).mono (by simp)).prodMk JBound.subtract

lemma model_bound (k : ℕ) :
    ∃ A > 0, ∀ ⦃p z⦄, p ∈ params → x z ∈ slab → JBound k (Model.g p) z A := by
  obtain ⟨A, ha, h⟩ := JBound.exists_bound compact (fun _ hy => joint hy k)
  refine ⟨_, mul_pos (jetFactor_pos k 1) ha, fun p z hp hz => ?_⟩
  exact unanchor (stationary_g p) (model_cd hp hz k)
    ((h _ ⟨hp, anchor_base hz⟩).comp_center (f := fun y => (p,y)) _ (input p _ k))

lemma model_lip (k : ℕ) :
    ∃ A > 0, ∀ ⦃p q z⦄, p ∈ params → q ∈ params → x z ∈ slab →
      JBound k (Model.g p - Model.g q) z (A * ‖p-q‖) := by
  obtain ⟨A, ha, h⟩ := JBound.exists_bound compact (fun _ hy => joint hy (k+1))
  refine ⟨2^k * (jetFactor k 1 * A),
    mul_pos (by positivity) (mul_pos (jetFactor_pos ..) ha), fun p q z hp hq hz => ?_⟩
  apply unanchor _ ((model_cd hp hz k).sub (model_cd hq hz k))
  · refine JBound.seg_difference (f := fun y => (q,y)) (g := fun y => (p,y))
      (H := Function.uncurry Model.g) (input q _ k) (input p _ k) ?_ ?_
    · intro y hy
      have cv : Convex ℝ (params ×ˢ ({anchor z} : Set (V 4))) :=
        (convex_closedBall ..).prod (convex_singleton _)
      obtain ⟨a, b⟩ := cv.segment_subset (x := (q, anchor z)) (y := (p, anchor z))
        ⟨hq, rfl⟩ ⟨hp, rfl⟩ hy
      exact h y ⟨a, (mem_singleton_iff.mp b).symm ▸ anchor_base hz⟩
    · exact (JBound.const (p-q)).prodMk
        (((JBound.const (0 : V 4)).mono (by simp)).congr (.of_forall fun _ => sub_self _))
  · intro x y e
    exact congrArg₂ (· - ·) (stationary_g p e) (stationary_g q e)

lemma perturb :
    ∃ η > 0, ∃ B, ∀ ⦃p z⦄, p ∈ params → x z ∈ slab → ∀ ⦃g : Mat 4 4⦄,
      ‖g - Model.g p z‖ ≤ η → g.IsSymm → Sliced g ∧ ‖g⁻¹‖ ≤ B := by
  let f := Function.uncurry Model.g
  have hs y (hy : y ∈ params ×ˢ base) : Sliced (f y) :=
    Model.sliced_g (small hy.1) (slab_band hy.2.2)
  have hc y (hy : y ∈ params ×ˢ base) : ContinuousAt f y :=
    (joint hy 0).continuousAt
  obtain ⟨B, hb⟩ := compact.exists_bound_of_continuousOn
    (fun y hy => ((hc y hy).matrix_inv (hs y hy).det_ne).continuousWithinAt)
  let good (g : Mat 4 4) := g.IsSymm → Sliced g ∧ ‖g⁻¹‖ ≤ B+1
  have ev : ∀ᶠ e in 𝓝 (0 : Mat 4 4), ∀ y ∈ params ×ˢ base, good (f y + e) :=
    compact.eventually_forall_of_forall_eventually fun y hy => by
      have t : Tendsto (fun q => f q.2 + q.1) (𝓝 (0,y)) (𝓝 (f y)) := by
        simpa only [Function.comp_def, add_zero] using
          ((hc y hy).tendsto.comp (continuousAt_snd (p := ((0 : Mat 4 4), y))).tendsto).add
            (continuousAt_fst (p := ((0 : Mat 4 4), y))).tendsto
      have lt : ‖(f y)⁻¹‖ < B+1 := (hb y hy).trans_lt (lt_add_one _)
      filter_upwards [t.eventually (hs y hy).eventually_symm,
        (t.matrix_inv (hs y hy).det_ne).norm.eventually (gt_mem_nhds lt)]
        with q h₁ h₂ using fun h => ⟨h₁ h, le_of_lt h₂⟩
  obtain ⟨η, hη, he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp ev
  refine ⟨η, hη, B+1, fun p z hp hz g hg => ?_⟩
  have hg' : g - Model.g p z ∈ Metric.closedBall 0 η := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have h := he hg' (p,anchor z) ⟨hp, anchor_base hz⟩
  change good (Model.g p (anchor z) + _) at h
  rw [stationary_g p (anchor_sp z), add_sub_cancel] at h
  exact h

lemma cyl_slab (hz : z ∈ Cylinder) : x z ∈ slab :=
  ⟨hz.2.1.le, hz.2.2.le.trans (by norm_num)⟩

lemma cyl_one (hz : z ∈ Cylinder) : x z ≤ 1 :=
  (cyl_slab hz).2.trans (by norm_num)

lemma cyl_open : IsOpen Cylinder :=
  (isOpen_Ioi.preimage (continuous_apply _)).inter (isOpen_Ioo.preimage continuous_x)

lemma slab_lt {r} (hr : r ∈ slab) : r < 2 :=
  hr.2.trans_lt (by norm_num)

variable {d : Backdrop} {δ : ℝ} {j k : ℕ}

lemma smooth (hd : d.Valid k δ) (hz : z ∈ Cylinder) (hj : j ≤ k) :
    ContDiffAt ℝ j d.g z :=
  (hd.settles.vacuum.smooth _ hz).of_le
    ((Nat.cast_le.mpr (hj.trans hd.order)).trans le_self_add)

lemma close (hd : d.Valid k δ) (hz : z ∈ Cylinder) (hj : j ≤ k) :
    bnorm j (d.g - Model.g d.p) z ≤ δ :=
  (bnorm_mono (hj.trans hd.order)).trans
    (bnorm_le_bnorm2.trans ((hd.settles.close _ hz).trans hd.le))

lemma sliced :
    ∃ δ > 0, ∃ B, ∀ ⦃d : Backdrop⦄, d.Valid 2 δ → ∀ ⦃z⦄, z ∈ Cylinder →
      Sliced (d.g z) ∧ ‖(d.g z)⁻¹‖ ≤ B := by
  obtain ⟨η, hη, B, h⟩ := perturb
  refine ⟨min (1/200) η, lt_min (by norm_num) hη, B, fun d hd z hz => ?_⟩
  apply h (params_mem.mpr (hd.small.trans (min_le_left ..))) (cyl_slab hz) _
    (hd.settles.vacuum.symm _ hz)
  exact (norm_le_bnorm _ _ _).trans ((close hd hz le_rfl).trans (min_le_right ..))

private lemma metric (hd : d.Valid 2 δ) (hz : z ∈ Cylinder) (hs : Sliced (d.g z)) :
    Coord.IsMetricAt 2 d.g z :=
  ⟨by simpa using smooth hd hz le_rfl,
    (cyl_open.eventually_mem hz).mono hd.settles.vacuum.symm, hs.det_ne⟩

private lemma factor_bound :
    ∃ A > 0, ∀ ⦃z⦄, z ∈ Cylinder → JBound 2 x z A := by
  obtain ⟨A, ha, h⟩ := JBound.exists_bound (k := 2) compact_base
    (fun _ hz => contDiffAt_x (slab_lt hz.2))
  exact ⟨A, ha, fun _ hz =>
    unanchor stationary_x (contDiffAt_x (slab_lt (cyl_slab hz)))
      (h _ (anchor_base (cyl_slab hz)))⟩

private lemma weighted (k : ℕ) :
    ∃ M, ∀ ⦃d : Backdrop⦄, d.Valid k (1/200) → ∀ ⦃z⦄, z ∈ Cylinder →
      x z ^ k * jnorm k d.g z ≤ M := by
  obtain ⟨A, ha, hA⟩ := model_bound k
  obtain ⟨C, hc, hC⟩ := exists_pow_mul_jnorm_le_bnorm (E := Mat 4 4) k
    (by norm_num : (1:ℝ) < 2)
  refine ⟨C * (1/200) + A, fun d hd z hz => ?_⟩
  have hm := hA (params_mem.mpr hd.small) (cyl_slab hz)
  have he : ContDiffAt ℝ k (d.g - Model.g d.p) z := (smooth hd hz le_rfl).sub hm.cd
  have hj := jnorm_add he hm.cd
  rw [sub_add_cancel] at hj
  apply (mul_le_mul_of_nonneg_left hj (pow_nonneg hz.2.1.le k)).trans
  rw [mul_add]
  exact add_le_add
    ((hC ⟨hz.2.1, cyl_one hz⟩ he).trans
      (mul_le_mul_of_nonneg_left (close hd hz le_rfl) hc.le))
    ((mul_le_of_le_one_left (jnorm_nonneg ..)
      (pow_le_one₀ hz.2.1.le (cyl_one hz))).trans hm.bound)

theorem kretsch [KBoundAPI] :
    ∃ C > 0, ∀ᶠ d in Backdrop.general, ∀ z ∈ Cylinder, |Coord.K (physical d.g) z| ≤ C := by
  obtain ⟨δ, hδ, B, hs⟩ := sliced
  obtain ⟨A, _, hx⟩ := factor_bound
  obtain ⟨D, hd⟩ := weighted 0
  obtain ⟨E, he⟩ := weighted 1
  obtain ⟨F, hf⟩ := weighted 2
  let M := max (max A B) (max D (max E F))
  obtain ⟨C, hc⟩ := K_bound M
  refine ⟨max C 1, lt_max_of_lt_right one_pos, ?_⟩
  filter_upwards [Backdrop.eventually_valid 2 hδ,
      Backdrop.eventually_valid 2 (by norm_num : (0:ℝ) < 1/200)] with d h h'
  intro z hz
  obtain ⟨hg, hi⟩ := hs h hz
  have hx := hx hz
  have xp := hz.2.1
  have ha : A ≤ M := le_max_of_le_left (le_max_left ..)
  apply le_max_of_le_left
  apply hc (metric h hz hg) (by simpa using hx.cd) xp
  · have e := hd (h'.mono (by decide) le_rfl) hz
    rw [pow_zero, one_mul, jnorm_zero] at e
    exact le_max_of_le_right (le_max_of_le_left e)
  · exact le_max_of_le_left (le_max_of_le_right hi)
  · have e := he (h'.mono (by decide) le_rfl) hz
    rw [pow_one] at e
    exact (mul_le_mul_of_nonneg_left
      (JBound.own (smooth h hz (by decide : 1 ≤ 2))).der.val xp.le).trans
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left e)))
  · exact (mul_le_mul_of_nonneg_left (JBound.own (smooth h hz le_rfl)).der.der.val
      (sq_nonneg _)).trans (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (hf h' hz))))
  · exact hx.der.val.trans ha
  · exact (mul_le_of_le_one_left (norm_nonneg _) (cyl_one hz)).trans (hx.der.der.val.trans ha)

end Exterior

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Horizon
