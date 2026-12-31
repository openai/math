module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Replay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork.HearRect

/-!
# Matched profiles have the widths needed for launch

In particular, the stamp near the compact part has the extra yaw width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

open Hear

namespace Pose

open HearWork

variable {Q : KMat 3 3} {w : ℝ} {x : KV 4}

section
omit [Loom]

def zone : Set (KV 4) := shell gate (4*ftn)

theorem roll_eq (Q φ y) : Pose.roll Q φ y = yawM Q φ *ᵥ y := by
  rw [Pose.roll, yawM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  generalize Qᵀ *ᵥ y = z
  funext i
  fin_cases i <;> simp [turntable, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · exact sub_eq_add_neg _ _
  · rfl
  · rfl

lemma zone_subset : zone ⊆ shell gate 1 := by
  intro x hx
  have ht : High 0 (4*ftn) := by zprice []
  exact ⟨hx.1, hx.2.trans (le_trans (le_abs_self _) (by simpa only [mon_zero] using ht.abs_lt_mon.le))⟩

/-- Yaw at a bowl radius, with spatial wiggle, stays in the zone. -/
lemma wiggle (hw : 0 ≤ w) (y z : KV 3) (t : K)
    (hy : edge w 7 ≤ krad y ∧ krad y ≤ 3 * ftn)
    (hz : High (w+life) (z - y)) : ktx t z ∈ zone := by
  have hd : High (w+life) (krad z - krad y) :=
    let ⟨_, h, hp⟩ := hz
    ⟨_, h, hp.krad_sub⟩
  have h1 := hd.abs_lt_mon
  have h2 := (hd.mono (le_add_of_nonneg_left hw)).abs_lt_mon
  rw [add_comm, mon_add] at h1
  change mon life * (3 + 7 * mon w) / 2 ≤ krad y ∧ krad y ≤ 3 * mon life at hy
  change (3/2) * mon life ≤ krad (ksp _) ∧ krad (ksp _) ≤ 4 * mon life
  rw [ksp_ktx]
  constructor
  · linarith only [hy.1, (abs_lt.mp h1).1, mul_pos (mon_pos life) (mon_pos w)]
  · linarith only [hy.2, (abs_lt.mp h2).2]

end

lemma pose_zone (hw : 0 ≤ w) (hQ : Qᵀ * Q = 1)
    (hx : x ∈ bowl w) {a} (ha : a ∈ poseSet w) :
    pose Q x a ∈ zone := by
  rw [pose, roll_eq]
  apply wiggle hw (yawM Q a.2.1 *ᵥ ksp x)
  · rw [krad_rot (yaw_orth hQ _)]
    exact hx
  · rw [add_sub_cancel_left]
    zprice [ha.2.2]

lemma high_rotate {M : KMat 3 3} (h : Mᵀ * M = 1) {p : ℝ} {u : KV 3} (hu : High p u) :
    High p (M *ᵥ u) := by
  obtain ⟨_, hv, hp⟩ := hu
  refine ⟨_, hv, ?_⟩
  rwa [← price_krad_iff, krad_rot h, price_krad_iff]

lemma Around.of_three [ArcTheory] [ElemTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]
    {f : KV 4 → KMat 4 4} (hw : 0 ≤ w) (hQ : Qᵀ * Q = 1)
    (ht : ∀ t y, ktx t y ∈ zone → Hol (fun s => f (ktx s y)) (disc (life - s 470) t))
    (hs : ∀ t y, ktx t y ∈ zone → Hol (fun z => f (ktx t z)) (disc (w+life) y))
    (hy : ∀ t y, ktx t y ∈ zone → Hol (fun φ => f (ktx t (roll Q φ y))) (disc 2 0)) :
    Around w Q f := by
  intro x hx a ha hm
  let φ := fun z => (a z).2.1
  have hφ {z} (hz : z ∈ delta) : Price 0 (φ z) :=
    (hm hz).2.1.price.mono (by norm_num)
  let M := fun z => yawM Q (φ z)
  have hM : Arc M := arc_yawM ha.snd.fst (fun _ hz => (hφ hz).sub (hφ zero_mem_delta)) _
  have ho z : (M z)ᵀ * M z = 1 := yaw_orth hQ _
  let t := fun z => x 0 + (a z).1
  let y := fun z => ksp x + (M z)ᵀ *ᵥ (ftn • (a z).2.2)
  have hat : Arc t := (Arc.const _).add ha.fst
  have hay : Arc y :=
    (Arc.const _).add (arc_rot (arc_tr hM) ((Arc.const _).smul ha.snd.snd))
  have dy {z} (hz : z ∈ delta) : High (w+life) (y z - ksp x) := by
    rw [show y z = _ from rfl, add_sub_cancel_left]
    exact high_rotate (orth_t (ho z)) (by zprice [(hm hz).2.2])
  have p z : pose Q x (a z) = ktx (t z) (M z *ᵥ y z) := by
    rw [pose, roll_eq]
    unfold t y
    rw [Matrix.mulVec_add, invAction (ho z)]
  simp_rw [p]
  apply arc_diag fun z u => f (ktx (t u) (M z *ᵥ y u))
  · intro z _
    let y₀ := M z *ᵥ ksp x
    have hw' := wiggle hw y₀
    have he : edge w 7 ≤ krad y₀ ∧ krad y₀ ≤ 3 * ftn := by
      rw [krad_rot (ho z)]
      exact hx
    have dd {u} (hu : u ∈ delta) : High (w+life) (M z *ᵥ y u - y₀) := by
      rw [← Matrix.mulVec_sub]
      exact high_rotate (ho z) (dy hu)
    apply arc_diag fun u v => f (ktx (t u) (M z *ᵥ y v))
    · intro u _
      exact hs _ y₀ (hw' _ _ he (by rw [sub_self]; exact .zero))
        (arc_rot (.const _) hay) (fun _ hv => dd hv)
    · intro v hv
      apply ht (x 0) _ (hw' _ _ he (dd hv)) hat
      intro u hu
      simpa only [t, mem_disc, add_sub_cancel_left] using (hm hu).1
  · intro u hu
    simp_rw [roll_eq] at hy
    apply hy _ _ (wiggle hw (ksp x) _ _ hx (dy hu)) ha.snd.fst
    intro z hz
    rw [mem_disc, sub_zero]
    exact (hm hz).2.1

end Pose

namespace HearWork

variable {R : Range} {j v : ℝ} {u : LabTen} {x : KV 4}

theorem zone_spot (hr : R.Valid j) (hx : x ∈ Pose.zone) : x ∈ R.spot ftn j := by
  change (3 / 2) * mon life ≤ krad (space x) ∧ krad (space x) ≤ 4 * mon life at hx
  have hh : 3 * mon life ≤ rhoDisk x := by unfold rhoDisk; linarith only [hx.1]
  have hp := lt_of_lt_of_le (mul_pos (by norm_num) (mon_pos _)) hh
  refine ⟨⟨hp, .inl hh⟩, ?_⟩
  have : Price life (rhoDisk x) := Price.of_le
    (show Price life (8 * mon life) by zprice []) hp.le (by unfold rhoDisk; linarith only [hx.2])
  unfold xRat
  zprice [this, inv_b hr (x 0), j_lt hr, hr.ceiling]

variable [ArcTheory] [ElemTheory] [Neck.ExpansionTheory] [Neck.NeckTheory]

theorem around (hu : R.Mantle ftn j v u) (hr : R.Valid j) (ν : Phase) :
    Pose.Around R.w R.Q (stamp ν u 0) := by
  apply Pose.Around.of_three (w_nonneg hr) hr.axes.1
  · intro t y hz a ha hm
    have hx := zone_spot hr hz
    apply patch_arc hu hr hx (.inl rfl) (arc_point ha (.const _))
    intro z h
    apply patch_point
    · rw [temporal]
      change High _ _
      zprice [(mem_disc.mp (hm h)), hr.plan.strip.floor t, hr.plan.tier.2, hr.ceiling]
    · change High _ _
      rw [spatial, sub_self, smul_zero]
      exact .zero
  · intro t y hz a ha hm
    have hx := zone_spot hr hz
    apply patch_arc hu hr hx (.inl rfl) (arc_point (.const _) ha)
    intro z h
    apply patch_point
    · rw [temporal]
      exact time_self _ _
    · change High _ _
      rw [spatial]
      zprice [mem_disc.mp (hm h), inv_past hr hx.1, mass_price (m := ftn) (.inl rfl)]
  · intro t y hz a ha hm
    have hx := zone_spot hr hz
    have hy := hu.yaw _ hx ha (fun _ h => High.mono (hm h) (by linarith [hr.plan.tier.2]))
    refine hy.congr fun z _ => ?_
    have e : ktx t (Pose.roll R.Q (a z) y) = yawPt R.Q (a z) (ktx t y) := by
      rw [Pose.roll_eq, yawPt, temporal, spatial]
    beta_reduce
    rw [e]
    exact (hu.neutral _ (yaw_spot hr hx _) _).symm

end HearWork

theorem Range.FieldOK.reach [ArcTheory] [ElemTheory] [Neck.ExpansionTheory]
    [Neck.NeckTheory] [HearTheory]
    {R : Range} {j v} {u : LabTen} {ν : Phase}
    (h : R.Full j v u) (hR : R.Valid j) (hν : Price 0 ν) :
    ReachPose R.w R.Q ν u := by
  refine ⟨?_, HearWork.around h.mantle hR ν⟩
  have hi : RegularZ (s 840) (fun x => x) (shell gate 1) :=
    ⟨.id, fun _ _ _ ha _ => ha⟩
  have hx : RegularZ (s 840) (fun x => (0 : Phase) + x 0 • ν) (shell gate 1) :=
    ⟨(LiftsOn.const _).add ((hi.apply 0).lifts.smul (.const _)),
      fun _ _ _ ha _ i => (Arc.const _).add ((ha.apply 0).smul (.const _))⟩
  refine (h.regularZ hR).comp (hx.pair hi) ?_ ?_
  · exact fun x hx => ⟨trivial, R.field_subset _ (fieldSet_ftn.symm ▸ hx)⟩
  · intro x _ y hy
    have : R.w + life ≤ (s 840 : ℝ) := by zprice [hR.width_hi]
    change High (s 840) (y - x) at hy
    rw [kBall_prod]
    refine ⟨?_, hy.mono this⟩
    change High _ ((0 + _) - (0 + _))
    rw [zero_add, zero_add, ← sub_smul]
    have he : High (s 840) (y 0 - x 0) := hy.apply 0
    zprice [he, this, hν]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
