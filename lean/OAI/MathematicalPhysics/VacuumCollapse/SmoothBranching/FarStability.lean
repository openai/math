module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Conormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Jet bounds and the change of charts

* Pullback uniformly bounded on jets (compact set of base points)
* Stereo local/global metric correspondence
* `FarOutput.local_close`: recover local uniform bounds on the error in global coordinates
* Bounds across stereographic charts uniform even for unbounded t
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

namespace Coord

variable {m n k : ℕ} {F : V m → V n} {g : V n → Mat n n}

private def pullL (J : Mat n m) : Mat n n →L[ℝ] Mat m m :=
  LinearMap.toContinuousLinearMap {
    toFun A := pull A J
    map_add' _ _ := by simp [pull, Matrix.mul_add, Matrix.add_mul]
    map_smul' _ _ := by simp [pull]
  }

private theorem cd_pullL {r : ℕ∞ω} : ContDiff ℝ r (pullL (m := m) (n := n)) := by
  have e : pullL = (fun J : Mat n m => fderiv ℝ (fun A => pull A J) 0) :=
    funext fun J => (pullL J).hasFDerivAt.fderiv.symm
  rw [e]
  apply contDiff_iff_contDiffAt.mpr fun _ => ?_
  apply ContDiffAt.fderiv_succ _ contDiffAt_const
  exact (contDiffAt_fst.matrix_transpose.matrix_mul contDiffAt_snd).matrix_mul contDiffAt_fst

/-- Uniformly bounded pullback on jets for a fixed map on a compact. -/
theorem jnorm_pullback {s : Set (V m)} (hs : IsCompact s)
    (hF : ∀ x ∈ s, ContDiffAt ℝ (k + 1) F x) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃g : V n → Mat n n⦄,
      ContDiffAt ℝ k g (F x) → jnorm k (pullback F g) x ≤ C * jnorm k g (F x) := by
  let A := pullL ∘ jacmat F
  have hA : ∀ x ∈ s, ContDiffAt ℝ k A x :=
    fun x hx => cd_pullL.contDiffAt.comp x ((hF x hx).jacmat le_rfl)
  have hF' : ∀ x ∈ s, ContDiffAt ℝ k F x :=
    fun x hx => (hF x hx).of_le (self_le_add_right _ _)
  obtain ⟨M, hM, hAM⟩ := jnorm_bound hs hA
  obtain ⟨B, _, hB⟩ := jnorm_bound hs hF'
  refine ⟨_, mul_pos (mul_pos (pow_pos zero_lt_two k) hM) (jetFactor_pos k B),
    fun x hx g hg => ?_⟩
  rw [mul_assoc]
  exact (jnorm_clm_apply (hA x hx) (hg.comp x (hF' x hx))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hAM x hx) (by positivity))
      (jnorm_comp_bound hg (hF' x hx) (hB x hx))
      (jnorm_nonneg ..) (by positivity))

private theorem pullback_translate {a : V m} {b : V n} (he : ∀ x, F (x + a) = F x + b)
    (x : V m) : pullback F g (x + a) = pullback F (fun y => g (y + b)) x := by
  have hd : fderiv ℝ F (x + a) = fderiv ℝ F x := by
    rw [← fderiv_comp_add_right, funext he, fderiv_add_const]
  unfold pullback jacmat pd
  rw [hd, he]

/-- Extension of the bound to translates (even unbounded) where F is equivariant. -/
theorem jnorm_pullback_translates {s : Set (V m)} (hs : IsCompact s)
    (hF : ∀ x ∈ s, ContDiffAt ℝ (k + 1) F x) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃a b⦄, (∀ x, F (x + a) = F x + b) →
      ∀ ⦃x⦄, x - a ∈ s → ∀ ⦃g : V n → Mat n n⦄,
      ContDiffAt ℝ k g (F x) → jnorm k (pullback F g) x ≤ C * jnorm k g (F x) := by
  obtain ⟨C, hc, h⟩ := jnorm_pullback hs hF
  refine ⟨C, hc, fun a b he x hx g hg => ?_⟩
  have eq : F (x - a) + b = F x := by rw [← he, sub_add_cancel]
  have hg' : ContDiffAt ℝ k (fun y => g (y + b)) (F (x - a)) :=
    ContDiffAt.comp (f := fun y => y + b) _ (by rwa [eq]) (contDiffAt_id.add contDiffAt_const)
  have := h hx hg'
  rw [jnorm_comp_add_right, eq, ← funext (pullback_translate he), jnorm_comp_add_right,
    sub_add_cancel] at this
  exact this

end Coord

namespace Far

variable {x z : V 4} {b b' : Bool} {h h' : V 4 → Mat 4 4} {r : ℕ∞ω}

/-- Inverse to `localMetric` on the stereographic domain. -/
@[expose] def pushMetric (b : Bool) (K : V 4 → Mat 4 4) := Coord.pullback (toStereo b) K

theorem push_local (h : V 4 → Mat 4 4) (hx : x ∈ stereoDom b) :
    pushMetric b (localMetric b h) x = h x := by
  have he : stereo b ∘ toStereo b =ᶠ[𝓝 x] id :=
    ((isOpen_stereoDom b).eventually_mem hx).mono fun _ => stereo_toStereo
  unfold pushMetric localMetric
  rw [← Coord.pullback_comp ((contDiff_stereo b).differentiable one_ne_zero _)
    ((contDiffAt_toStereo hx).differentiableAt one_ne_zero),
    (Coord.pullback_congr he h).eq_of_nhds, Coord.pullback_id]

theorem local_push (b : Bool) (K : V 4 → Mat 4 4) :
    localMetric b (pushMetric b K) = K := by
  have he : toStereo b ∘ stereo b = id := funext (toStereo_stereo b)
  funext z
  unfold localMetric pushMetric
  rw [← Coord.pullback_comp
    ((contDiffAt_toStereo (stereo_mem b z)).differentiableAt one_ne_zero)
    ((contDiff_stereo b).differentiable one_ne_zero _), he, Coord.pullback_id]

theorem eventuallyEq_push_local (h : V 4 → Mat 4 4) (hx : x ∈ stereoDom b) :
    pushMetric b (localMetric b h) =ᶠ[𝓝 x] h :=
  ((isOpen_stereoDom b).eventually_mem hx).mono fun _ => push_local h

theorem cd_localMetric (hh : ContDiffAt ℝ r h (stereo b z)) :
    ContDiffAt ℝ r (localMetric b h) z :=
  Coord.contDiffAt_pullback hh (contDiff_stereo b).contDiffAt

theorem cd_localMetric_iff :
    ContDiffAt ℝ r (localMetric b h) z ↔ ContDiffAt ℝ r h (stereo b z) := by
  refine ⟨fun hh => ?_, cd_localMetric⟩
  have hx := stereo_mem b z
  apply ContDiffAt.congr_of_eventuallyEq _ (eventuallyEq_push_local h hx).symm
  exact Coord.contDiffAt_pullback (by rwa [toStereo_stereo]) (contDiffAt_toStereo hx)

theorem localMetric_sub (b : Bool) (h h' : V 4 → Mat 4 4) :
    localMetric b (h - h') = localMetric b h - localMetric b h' := by
  funext z
  simp [localMetric, Coord.pullback, pull, Matrix.mul_sub, Matrix.sub_mul]

theorem localMetric_eq_iff :
    localMetric b h z = localMetric b h' z ↔ h (stereo b z) = h' (stereo b z) := by
  constructor
  · intro eq
    rw [← push_local h (stereo_mem b z), ← push_local h' (stereo_mem b z)]
    unfold pushMetric Coord.pullback
    rw [toStereo_stereo, eq]
  · intro eq
    unfold localMetric Coord.pullback
    rw [eq]

theorem map_stereo_nhds (b : Bool) (z : V 4) :
    map (stereo b) (𝓝 z) = 𝓝 (stereo b z) :=
  (stereoHomeo b).map_nhds_eq (mem_univ _)

theorem localMetric_germ_iff :
    localMetric b h =ᶠ[𝓝 z] localMetric b h' ↔ h =ᶠ[𝓝 (stereo b z)] h' := by
  rw [← map_stereo_nhds]
  exact eventually_congr (Eventually.of_forall fun _ => localMetric_eq_iff)

/-- Local uniform error bound on the output in global coordinates, away from Y=0. -/
theorem FarOutput.local_close (k : ℕ) (d : Bool) (hx : sp x ≠ 0) (hp : 0 < x 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ y in 𝓝 x, ∀ ⦃href hgate h G T ε C⦄,
      FarOutput k d href hgate h G T ε C → y 0 ∈ Ioc 0 G → t y < T →
      ContDiffAt ℝ k href y → jnorm k (h - href) y ≤ A * ε := by
  obtain ⟨b, z, hz, ha⟩ := stereo_cover hx
  have hd : x ∈ stereoDom b := hz ▸ stereo_mem b z
  obtain ⟨s, hs, hxs, hsd⟩ :=
    exists_compact_subset (isOpen_stereoDom b) hd
  obtain ⟨P, hP, h⟩ := Coord.jnorm_pullback (k := k) hs
    (fun _ hy => contDiffAt_toStereo (hsd hy))
  let L := x 0 / 2
  let U := x 0 + 1
  let T₀ := t x + 1
  have evY : ∀ᶠ y in 𝓝 x, y 0 ∈ Icc L U :=
    (continuous_apply (0 : Fin 4)).continuousAt.eventually
      (Icc_mem_nhds (half_lt_self hp) (lt_add_one _))
  have evt : ∀ᶠ y in 𝓝 x, t y ≤ T₀ :=
    (contDiffAt_t (k := 0) hx).continuousAt.eventually (ge_mem_nhds (lt_add_one _))
  have eva : ∀ᶠ y in 𝓝 x, ‖sp (sp (toStereo b y))‖ < 2 :=
    (contDiffAt_toStereo (k := 0) hd).continuousAt.sp.sp.norm.eventually
      (gt_mem_nhds (by dsimp only; rw [← hz, toStereo_stereo]; exact ha.trans_lt one_lt_two))
  refine ⟨_, mul_pos hP (mul_pos (unzoomFee_pos k L U) (wt_pos d T₀)), ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hxs, evY, evt, eva] with y hy hY ht ha'
  intro href hgate g G T ε C hO hy0 hy1 hr
  have hg : ContDiffAt ℝ k (g - href) y :=
    ((hO.vac y (hsd hy).1 hy0 hy1).cd.of_le (by exact_mod_cast (Nat.le_add_right k 5))).sub hr
  have hg' : ContDiffAt ℝ k (localMetric b (g - href)) (toStereo b y) :=
    cd_localMetric (by rwa [stereo_toStereo (hsd hy)])
  rw [← jnorm_congr (eventuallyEq_push_local _ (hsd hy)), mul_assoc]
  refine (h hy hg').trans (mul_le_mul_of_nonneg_left ?_ hP.le)
  rw [mul_assoc]
  refine (jnorm_le_cnorm (z := toStereo b y) (half_pos hp) hY hg').trans
    (mul_le_mul_of_nonneg_left ?_ (unzoomFee_pos ..).le)
  rw [localMetric_sub, mul_comm]
  have he := (hO.error b (toStereo b y) hy0 hy1 ha').jet
  rw [toStereo_one] at he
  exact he.trans <| mul_le_mul_of_nonneg_left (wt_mono d ht)
    ((mul_nonneg_iff_of_pos_right (wt_pos d _)).mp ((cnorm_nonneg ..).trans he))

/-! ## Uniform comparison across stereo patches -/

theorem exists_major (hx : sp x ≠ 0) :
    ∃ b, x ∈ stereoDom b ∧ 1 ≤ sph.denom b (dir (sp x)) := by
  let p : sph.Points 2 := ⟨dir (sp x), rad_eq_one.mp (rad_dir hx)⟩
  have h := sph.denom_side p
  exact ⟨sph.side p, ⟨hx, (zero_lt_one.trans_le h).ne'⟩, h⟩

theorem factor_toStereo (hx : x ∈ stereoDom b) :
    sph.factor (sp (sp (toStereo b x))) = sph.denom b (dir (sp x)) := by
  rw [ang_toStereo, sph.factor_proj b (rad_eq_one.mp (rad_dir hx.1)) hx.2]

private def turn (b b' : Bool) := toStereo b' ∘ stereo b

private theorem cd_turn (hz : stereo b z ∈ stereoDom b') :
    ContDiffAt ℝ r (turn b b') z :=
  (contDiffAt_toStereo hz).comp z (contDiff_stereo b).contDiffAt

private theorem turn_translate {w : V 4} (hw : sp (sp w) = 0) :
    turn b b' (z + w) = turn b b' z + w := by
  unfold turn
  simp only [Function.comp_apply, toStereo, stereo_zero, dir_stereo, t_stereo,
    sp_add, hw, add_zero, Pi.add_apply]
  conv_rhs =>
    arg 2
    rw [← tx_sp w]
    arg 2
    rw [← tx_sp (sp w)]
  rw [← tx_add, ← tx_add, hw, add_zero]
  rfl

private theorem pull_turn (hz : stereo b z ∈ stereoDom b') :
    localMetric b h =ᶠ[𝓝 z] Coord.pullback (turn b b') (localMetric b' h) := by
  filter_upwards [(contDiff_stereo (k := 0) b).continuous.continuousAt.eventually
    ((isOpen_stereoDom b').eventually_mem hz)] with w hw
  unfold turn
  rw [Coord.pullback_comp ((contDiffAt_toStereo hw).differentiableAt one_ne_zero)
    ((contDiff_stereo b).differentiable one_ne_zero _)]
  change localMetric b h w = localMetric b (pushMetric b' (localMetric b' h)) w
  exact localMetric_eq_iff.mpr (push_local h hw).symm

private theorem compare_major (b b' : Bool) (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃z : V 4⦄, ‖sp (sp z)‖ ≤ R →
      1 ≤ sph.denom b' (dir (sp (stereo b z))) →
      ∀ ⦃h : V 4 → Mat 4 4⦄, ContDiffAt ℝ k h (stereo b z) →
      jnorm k (localMetric b h) z ≤
        C * jnorm k (localMetric b' h) (toStereo b' (stereo b z)) := by
  let s := Metric.closedBall (0 : V 2) R ∩ {a | 1 ≤ sph.denom b' (sph.param b a)}
  have hs : IsCompact s := (isCompact_closedBall _ _).inter_right (isClosed_le
    continuous_const ((sph.contDiff_denom b' 0).continuous.comp (sph.contDiff_param b 0).continuous))
  let lift (a : V 2) := tx 0 (tx 0 a)
  have spLift (a : V 2) : sp (sp (lift a)) = a := by unfold lift; rw [sp_tx, sp_tx]
  have cLift : Continuous lift := continuous_const.tx (continuous_const.tx continuous_id)
  have hd : ∀ z ∈ lift '' s, stereo b z ∈ stereoDom b' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨sp_stereo_ne_zero _ _, ?_⟩
    rw [dir_stereo, spLift]
    exact (zero_lt_one.trans_le ha.2).ne'
  obtain ⟨C, hc, h⟩ := Coord.jnorm_pullback_translates (k := k) (hs.image cLift)
    (fun z hz => cd_turn (hd z hz))
  refine ⟨C, hc, fun z ha hden g hg => ?_⟩
  have hz : stereo b z ∈ stereoDom b' :=
    ⟨sp_stereo_ne_zero _ _, (zero_lt_one.trans_le hden).ne'⟩
  rw [dir_stereo] at hden
  have ha' : sp (sp z) ∈ s := ⟨mem_closedBall_zero_iff.mpr ha, hden⟩
  let w := z - lift (sp (sp z))
  have hw : sp (sp w) = 0 := by unfold w; rw [sp_sub, sp_sub, spLift, sub_self]
  have hzw : z - w ∈ lift '' s := by
    unfold w
    rw [sub_sub_cancel]
    exact mem_image_of_mem _ ha'
  rw [jnorm_congr (pull_turn hz)]
  exact h (fun _ => turn_translate hw) hzw (cd_localMetric (by
    rwa [turn, Function.comp_apply, stereo_toStereo hz]))

/-- At any stereo point of bounded angular coordinate, estimate the jet norm
by its counterpart in a major patch (factor at least 1). No dependence on t,Y. -/
theorem estimate_from_major (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b (z : V 4), ‖sp (sp z)‖ ≤ R → ∃ b' z',
      stereo b' z' = stereo b z ∧ z' 0 = z 0 ∧ z' 1 = z 1 ∧
      1 ≤ sph.factor (sp (sp z')) ∧
      ∀ ⦃h : V 4 → Mat 4 4⦄, ContDiffAt ℝ k h (stereo b z) →
        jnorm k (localMetric b h) z ≤ C * jnorm k (localMetric b' h) z' := by
  choose P hp h using fun b b' => compare_major b b' k R
  obtain ⟨⟨i,j⟩, hmax⟩ := Finite.exists_max (Function.uncurry P)
  refine ⟨_, hp i j, fun b z hz => ?_⟩
  obtain ⟨b', hx, hd⟩ := exists_major (sp_stereo_ne_zero b z)
  exact ⟨b', _, stereo_toStereo hx, rfl, t_stereo ..,
    (factor_toStereo hx).symm ▸ hd,
    fun _ hg => (h b b' hz hd hg).trans
      (mul_le_mul_of_nonneg_right (hmax (b,b')) (jnorm_nonneg ..))⟩

end Far

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
