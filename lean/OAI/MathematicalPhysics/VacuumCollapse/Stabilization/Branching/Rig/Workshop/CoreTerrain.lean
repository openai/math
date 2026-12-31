module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreApparatus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Uniform geometry for constructing charts

Consequences of compactness in Workshop. In particular frame bounds,
speed, latitude transversality.
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section
open scoped Vec

open SmoothBranching.Rig.Zoom Bench SmoothBranching.Bichar

variable {x v : Hy (V 4)}

lemma x_pos (hx : Ev (x ∈ X)) : Ev (0 < rad x) := hx.mono rad_pos_iff.mpr

lemma x_ne (hx : Ev (x ∈ X)) : Ev (x ≠ 0) := hx

lemma Mild.bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (V 4 → F)}
    (h : Mild f) (hx : Ev (x ∈ X)) : ‖f x‖ ≲[spare] 1 := by simpa using (h.jet hx).val

namespace MildMetric

variable {g : Hy Fabric} (h : MildMetric g)
include h

lemma sliced (hx : Ev (x ∈ X)) : Ev (Sliced (Cyl.met g x)) :=
  hx.mp (h.good.all x)

lemma sound (hx : Ev (x ∈ X)) : Sound spare (Cyl.met g x) :=
  let ⟨_,s,c⟩ := h.range
  ⟨h.met.bound hx,compact_band s c.left (.const Matrix.det)
    (.of_forall continuous_id.matrix_det.continuousOn)
    (c.mono fun c _ hm => (c.2.1 _ hm).det_ne) (hx.mp (c.right.right.all _))⟩

lemma velocity : ∃ C : Hy ℝ, C ≲[spare] 1 ∧ Ev (0 < C ∧ ∀ x ∈ X, ∀ v,
    bil (Cyl.met g x) v v ≤ 0 → ‖v‖ ≤ C * |v 0|) := by
  obtain ⟨K,s,c⟩ := h.range
  obtain ⟨C,t,u⟩ := (Std.ev_exists (k:=1) (by ustd [s])).mp
    (c.mono fun c => exists_uniform_speed c.1 c.2.1)
  exact ⟨C,t.level_bound,(u.and c).mono fun p =>
    ⟨p.1.1,fun _ hx => subset_of_mem_nhdsSet p.1.2 (p.2.2.2 _ hx)⟩⟩

lemma speed (hx : Ev (x ∈ X)) (hv : Ev (bil (Cyl.met g x) v v ≤ 0)) :
    ‖v‖ ≐[spare] v 0 := by
  obtain ⟨C,c,b⟩ := h.velocity
  rigrow [c,hv.mp ((hx.mp (b.right.all x)).all v),
    show Ev (‖v 0‖ ≤ ‖v‖) from .of_forall (norm_le_pi_norm ..)]

end MildMetric

/-! ## Frames with the given pole -/

lemma pull_dual {g M : Mat 4 4} (u : IsUnit M.det) :
    pull (pull g M)⁻¹ Mᵀ = g⁻¹ := by
  rw [inv_pull,pull,transpose_transpose,← mul_assoc,← mul_assoc,mul_nonsing_inv _ u,
    one_mul,mul_assoc,← transpose_mul,mul_nonsing_inv _ u,transpose_one,mul_one]

lemma frame_det {g M : Mat 4 4} (h : pull g M = eta 4) : M.det ^ 2 * g.det = -1 := by
  rw [← det_pull,h,det_eta]

lemma frame_unit {g M : Mat 4 4} (h : pull g M = eta 4) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro e
  simpa [e] using frame_det h

lemma frame_row {g M : Mat 4 4} (h : pull g M = eta 4) {u}
    (e : M *ᵥ e₀ = u) (i) :
    rad (M i) ^ 2 = g⁻¹ i i + 2 * (u i) ^ 2 := by
  rw [← pull_dual (g:=g) (frame_unit h),h,inv_eta,← bil_single (pull _ _),bil_pull,
    mulVec_single_one,bil_eta,← rad_sq,← e,e₀_single,mulVec_single_one,rad_sq']
  change _ = -(M i 0 * M i 0) + ρ (M i)^2 + 2*(M i 0)^2
  ring

lemma component {n} (x : Hy (V n)) (i : Fin n) : Ev (‖x i‖ ≤ ‖x‖) :=
  .of_forall (norm_le_pi_norm ..)

section
variable [Zoom] [Bench] {d : Hy Kit}

lemma Bank.frame (h : Bank d) (hx : Ev (x ∈ X)) {M : Hy (Mat 4 4)}
    (g : Ev (pull (met d.g x) M = eta 4)) (e : Ev (M *ᵥ e₀ = pole d x)) :
    Sound spare M := by
  have a := h.old.sound hx
  refine ⟨matrix_bound (fun i j => ?_),by rigrow [a.det,g.mono frame_det]⟩
  have k : Ev (‖(met d.g x)⁻¹ i i‖ ≤ ‖(met d.g x)⁻¹‖) :=
    .of_forall (norm_entry_le_entrywise_sup_norm _)
  rigrow [a.inv_bound,k,h.pole_mild.bound hx,component (pole d x) i,
    (g.and e).mono fun g => frame_row g.1 g.2 i, component (M i) j]

end

/-! ## Transversality -/

lemma rad_one_ne {n} {x : V n} (h : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (h.symm ▸ zero_lt_one)

lemma lat_time (x : V 4) : lat x = dir x 0 := by
  rw [lat,dir,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]

lemma d_lat {x : V 4} (hx : x ≠ 0) (v) :
    fderiv ℝ lat (dir x) v = rad x * fderiv ℝ lat x v := by
  have e := fderiv_comp_smul (f:=lat) (x:=dir x) (rad x)
  rw [funext (lat_smul (rad_pos_iff.mpr hx)),rad_smul_dir] at e
  rw [e]
  rfl

lemma wav_pos {g : Mat 4 4} {p : V 3} {u}
    (hg : Sliced g) (hp : p ≠ 0) (hu : (Cone.ofSlice g).time u) :
    0 < wav g p ⬝ᵥ u :=
  hg.good.mono_dot_pos ((wav_spec hg hp).mono hg) (wav_spec hg hp).ne hu

def collar : Set ℝ := Icc (cut 0.182) (cut 0.203)

lemma lat_tang {g : Fabric} {x p}
    (hg : Base g) (hx : x ∈ X) (hp : p ≠ 0) (hc : lat x ∈ collar) :
    0 < fderiv ℝ lat x (tang (met g x) p) :=
  hg.rising_lat hc _ (tang_causal (hg.good _ hx) hp)
    (by intro e; simpa using congrFun e 0)

namespace Bank
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.Grow

variable [Zoom] [Bench] {d : Hy Kit} (h : Bank d) (hx : Ev (x ∈ X)) {p : Hy (V 3)}
include h hx

lemma test (hp : Ev (p ≠ 0)) {S : Set Shape} (cs : IsClosed S)
    (m : Ev (shape d.g d.f (pole d) x ∈ S))
    (f : Shape × V 3 → ℝ)
    (g : ∀ (q : Shape) w, q.Good → w ≠ 0 → q ∈ S →
      ContinuousAt f (q,w) ∧ f (q,w) ≠ 0) :
    f (shape d.g d.f (pole d) x, dir p) ≐[spare] 1 := by
  obtain ⟨K,s,c⟩ := h.range
  refine compact_band (s.map fun K => (K ∩ S) ×ˢ {w | rad w = 1})
    (c.mono fun c => (c.1.inter_right cs).prod (isCompact_rad_eq _))
    (.const f)
    (c.mono fun c _ hq =>
      (g _ _ (c.2.1 _ hq.1.1) (rad_one_ne hq.2) hq.1.2).1.continuousWithinAt)
    (c.mono fun c _ hq => (g _ _ (c.2.1 _ hq.1.1) (rad_one_ne hq.2) hq.1.2).2) ?_
  filter_upwards [c,hx,hp,m] with _ c hx hp m using ⟨⟨c.2.2 _ hx,m⟩,rad_dir hp⟩

lemma angle (hp : Ev (p ≠ 0)) :
    wav (met d.g x) p ⬝ᵥ pole d x ≐[spare] rad p := by
  have u : wav (met d.g x) (dir p) ⬝ᵥ pole d x ≐[spare] 1 :=
    h.test hx hp isClosed_univ (.of_forall trivial)
      (fun z => wav z.1.2.1 z.2 ⬝ᵥ z.1.2.2.2)
      (fun q w g nw _ => ⟨(((cd_wav (n:=0) g.old nw).continuousAt.comp
        (x:=(q,w)) (f:=fun z : Shape × V 3 => (z.1.2.1,z.2))
        (continuousAt_fst.snd.fst.prodMk_nhds continuousAt_snd)).dotProduct
        continuousAt_fst.snd.snd.snd),
        (wav_pos g.old nw g.time.time).ne'⟩)
  have e : Ev (rad p * (wav (met d.g x) (dir p) ⬝ᵥ pole d x) =
      wav (met d.g x) p ⬝ᵥ pole d x) :=
    .of_forall (by intro; rw [← smul_eq_mul,← smul_dotProduct,← wav_smul _ _ (rad_nonneg _),rad_smul_dir])
  rigrow [u,e]

lemma rise (hp : Ev (p ≠ 0)) (hc : Ev (lat x ∈ collar)) :
    rad x * fderiv ℝ lat x (tang (met d.f x) p) ≐[spare] 1 := by
  have e : Ev (rad x * fderiv ℝ lat x (tang (met d.f x) p) =
      fderiv ℝ lat (dir x) (tang (met d.f x) (dir p))) :=
    hx.mono fun hx => by rw [d_lat hx,tang,tang,vel_dir]
  suffices fderiv ℝ lat (dir x) (tang (met d.f x) (dir p)) ≐[spare] 1 by ugrow [e,this]
  simp only [lat_time] at hc
  refine h.test hx hp (S := {q | q.1 0 ∈ collar}) (isClosed_Icc.preimage (by fun_prop))
    hc (fun z => fderiv ℝ lat z.1.1 (tang z.1.2.2.1 z.2)) ?_
  intro q w g nw m
  constructor
  · refine .clm_apply ?_ ?_
    · exact ((contDiffAt_lat (rad_one_ne g.unit)).fderiv_right (m:=0) le_rfl).continuousAt.comp
        (x:=(q,w)) (f:=fun z : Shape × V 3 => z.1.1) continuousAt_fst.fst
    · exact (cd_tang (n:=0) g.fake nw).continuousAt.comp
        (x:=(q,w)) (f:=fun z : Shape × V 3 => (z.1.2.2.1,z.2)) (by fun_prop)
  · obtain ⟨f,hf,y,hy,a,b⟩ := g.base
    rw [← a,← b,d_lat hy]
    exact (mul_pos (rad_pos_iff.mpr hy) (lat_tang hf hy nw (by rw [lat_time,a]; exact m))).ne'

end Bank

/-! ## Plots and nearby points -/

variable {β : Budget} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Hy (E → V 4)} {z : Hy E} {y : Hy (V 4)}

lemma Mild.plot {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (V 4 → F)}
    (h : Mild f) (c : spare ≤ β) (hp : Ev (p z ∈ X))
    (j : AllJetAt β (rad (p z)) p z) : AllJetAt β 1 (fun y => f (p y)) z := by
  have k : AllJetAt β 1 (fun y => (rad (p z))⁻¹ • (p y - p z)) z := by rijet [x_pos hp,j]
  refine (k.comp_left (((h.jet hp).mono_budget c).congr_point (.of_forall (by simp)))).congr ?_
  filter_upwards [x_pos hp] with _ hp
  exact .of_forall fun _ => by dsimp; rw [smul_inv_smul₀ hp.ne',add_sub_cancel]

lemma lat_jet (hp : Ev (p z ∈ X)) (j : AllJetAt β (rad (p z)) p z) :
    AllJetAt β 1 (fun y => lat (p y)) z := by unfold lat; rijet [j,x_pos hp,jet_rad j (x_pos hp) (.refl _)]

structure Local (β : Budget) (x y : Hy (V 4)) : Prop where
  tiny : ‖y-x‖ ≺[β] rad x

lemma Local.rad_eq (h : Local β x y) : rad y ≐[β] rad x := by rigrow! [h.tiny]
lemma Local.left (h : Local β x y) : Ev (x ∈ X) :=
  (show Ev (0 < rad x) from by rigrow [h.tiny]).mono rad_pos_iff.mp

lemma Local.symm (h : Local β x y) : Local β y x :=
  ⟨by rigrow [h.tiny,h.rad_eq,show Ev (‖x-y‖ = ‖y-x‖) from .of_forall (norm_sub_rev ..)]⟩

lemma Local.right (h : Local β x y) : Ev (y ∈ X) := h.symm.left

lemma Local.trans (h : Local β x y) (k : Local β y v) : Local β x v :=
  ⟨by rigrow [h.tiny,h.rad_eq,k.tiny,
    show Ev (v-x = v-y+(y-x)) from .of_forall (sub_add_sub_cancel ..).symm]⟩

lemma Local.lat_near (h : Local β x y) : lat y - lat x ≺[β] 1 := by
  have e : Ev (lat y - lat x = (y-x) 0 / rad y -
      (rad y - rad x) * x 0 / (rad x * rad y)) := by
    filter_upwards [x_pos h.left,x_pos h.right] with _ hx hy
    rw [lat,lat,Pi.sub_apply]
    field_simp; ring
  rigrow [e,h.tiny,h.rad_eq,component (y-x) 0,component x 0,
    show Ev (|rad y - rad x| ≤ rad (y-x)) from .of_forall (abs_rad_sub_rad_le ..)]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
