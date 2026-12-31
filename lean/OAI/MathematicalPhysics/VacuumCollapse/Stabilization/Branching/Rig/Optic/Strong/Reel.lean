module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong.Blade
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong.Transport
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong

open scoped Names

open_stabilization_methods

/-!
# Differentials on half-legs

Use displacements at an interior time in scale d.
`slide` displaces by (x,p/d). We must compare differentials of
position, and also of direction under the condition of vanishing
position differential.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar Branching.Billing SmoothBranching.Billing SmoothBranching.Rig.Zoom Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Cyl SmoothBranching.EAlg Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

scoped macro &"vtempo" "[" hs:term,* "]" : tactic =>
  `(tactic| vgrow [mac_subp, subp_poly, poly_far, b_tick, r_tick, r_small, $hs,*])

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {β : Budget}

lemma test_der {f : Hy (E → F)} {x : Hy E} {R A : Hy ℝ} {L : Hy (E →L[ℝ] F)}
    (hr : Ev (R ≠ 0))
    (h : OJet β 1 (R*A) (probe R f x) 0)
    (hd : Ev (HasFDerivAt f L x)) (v : Hy E) : ‖L v‖ ≲[β] A*‖v‖ := by
  have e : Ev (‖fderiv ℝ (probe R f x) 0‖ = |R| * ‖L‖) :=
    hd.mono fun i => by
      rw [probe_fder,Pi.smul_apply,probe_zero,i.fderiv,norm_smul,Real.norm_eq_abs]
  vgrow [e,h.deriv_value,hr]

variable {d a t : ℝ} {e : Phase}

def slide (d : ℝ) (z y : Phase) := z + rescaleL d⁻¹ y

@[simp] lemma slide_zero (d : ℝ) (z : Phase) : slide d z 0 = z := by simp [slide]

lemma slide_pad (d R : ℝ) (z y v : Phase) :
    slide d z (y + R • v) = pad R d (slide d z y) v := by
  rw [slide, map_add, map_smul, ← add_assoc]
  apply Prod.ext
  · rfl
  · rw [pad,div_eq_mul_inv,mul_smul]
    rfl

lemma slideD (d : ℝ) (z y : Phase) : HasFDerivAt (slide d z) (rescaleL d⁻¹) y :=
  (rescaleL d⁻¹).hasFDerivAt.const_add z

lemma slide_cd (d : ℝ) (z : Phase) (k : WithTop ℕ∞) :
    ContDiff ℝ k (slide d z) :=
  contDiff_const.add (rescaleL d⁻¹).contDiff

abbrev reel (f : Optic.Stream) (d a : ℝ) (e : Phase) (t : ℝ) :=
  (phaseD f a e t).comp (rescaleL d⁻¹)

lemma reelD {f : Optic.Stream} {y : Phase}
    (h : DifferentiableAt ℝ (fun w => f a w t) (slide d e y)) :
    HasFDerivAt (fun v => f a (slide d e v) t) (reel f d a (slide d e y) t) y :=
  h.hasFDerivAt.comp y (slideD d e y)

lemma pad_der {d R A : Hy ℝ} {z : Hy Phase} {f : Hy (Phase → E)}
    {L : Hy (Phase →L[ℝ] E)}
    (hr : Ev (R ≠ 0)) (h : OJet β 1 (R*A) (fun v => f (pad R d z v)) 0)
    (hd : Ev (HasFDerivAt f L z)) (v : Hy Phase) :
    ‖L (rescaleL d⁻¹ v)‖ ≲[β] A*‖v‖ := by
  have p : OJet β 1 (R*A) (probe R (fun y => f (slide d z y)) 0) 0 := by
    unfold probe
    simpa only [slide_pad,slide_zero]
  have q : Ev (HasFDerivAt (fun y => f (slide d z y)) (L.comp (rescaleL d⁻¹)) 0) :=
    hd.mono fun i => (show HasFDerivAt f L (slide d z 0) by simpa).comp 0 (slideD d z 0)
  exact test_der hr p q v

end

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout

set_option linter.unusedSectionVars false

variable {d a t cap : Hy ℝ} {g : Hy Met} {z e : Hy Phase}

lemma phase_hasD (h : Station cap g) (j : Trip cap g a e t) (pr : Bool) :
    Ev (HasFDerivAt (fun v => run pr g a v t) (phaseD (run pr g) a e t) e) :=
  (h.runJet j pr 1).cd.mono fun i => (i.differentiableAt (by simp)).hasFDerivAt

namespace TimeScale

variable (hd : TimeScale d)
include hd

lemma large (y : Hy Phase) : ‖rescaleL d⁻¹ y‖ ≲[mac] ‖y‖/d := by
  change ‖(y.1,d⁻¹ • y.2)‖ ≲[mac] _
  vtempo [hd.tick]

lemma shift (z y : Hy Phase) : ‖slide d z y - z‖ ≲[mac] ‖y‖/d := by
  simpa [slide] using hd.large y

lemma model (l : t-a ≲[mac] d) (h : Station cap g) (j : Trip cap g a e t)
    (pr : Bool) (v : Hy Phase) :
    ‖(reel (run pr g) d a e t v).1‖ ≲[mac] ‖v‖ ∧
    ‖(reel (run pr g) d a e t v).2‖ ≲[mac] ‖v‖/d := by
  have f := hd.model_fee l h j pr 1
  have m := phase_hasD h j pr
  constructor
  · exact (pad_der (f := fun v => (run pr g a v t).1)
      (r_pos.mono (·.ne')) (A := 1) (by simpa only [mul_one] using f.fst)
      (m.mono (·.fst)) v).trans (by tune [])
  · exact (pad_der (f := fun v => (run pr g a v t).2)
      (r_pos.mono (·.ne')) (A := d⁻¹) (by simpa only [← div_eq_mul_inv] using f.snd)
      (m.mono (·.snd)) v).trans (by tune [])

lemma drift (h : Station cap g) (j : Trip cap g a z t) (ne : ‖e-z‖ ≺[mac] 1)
    (pr : Bool) (v : Hy Phase) :
    ‖reel (run pr g) d a e t v - reel (run pr g) d a z t v‖ ≲[mac]
      ‖e-z‖*‖v‖/d := by
  have i : ‖phaseD (run pr g) a e t - phaseD (run pr g) a z t‖ ≲[mac] 1*‖e-z‖ :=
    lip_bridge (f := fderiv ℝ (fun y => run pr g a y t)) fun _ hu => (h.runSegment j ne pr _ hu).fderiv
  change ‖(phaseD (run pr g) a e t - phaseD (run pr g) a z t) (rescaleL d⁻¹ v)‖ ≲[mac] _
  vtempo [i,hd.large v]

end TimeScale

variable {n : ℕ} {s : Hy Stock} {P : Hy Show}

abbrev Stock.proj (s : Stock) := pRay s.model
abbrev Show.proj (P : Show) := pcRay P.g P.c

namespace Blade

variable (h : Blade n s P a e t)
include h

lemma proj_cd (k : ℕ) : Ev (ContDiffAt ℝ k (fun v => P.proj a v t) e) :=
  (h.ride.corrected_cd h.live.arena true k).mono fun i =>
    i.comp e (f := fun v => (a,v,t))
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

lemma proj_hasD :
    Ev (HasFDerivAt (fun v => P.proj a v t) (phaseD P.proj a e t) e) :=
  (h.proj_cd 1).mono fun i => (i.differentiableAt (by simp)).hasFDerivAt

variable (hd : TimeScale d) (l : t-a ≲[mac] d)
include hd l

lemma proj_cmp (v : Hy Phase) :
    ‖(reel P.proj d a e t v).1 - (reel s.proj d a e t v).1‖ ≲[subp] b^(0.4:ℝ)*‖v‖ ∧
    (P.box a e t ≐[poly] 1 →
      ‖(reel P.proj d a e t v).2 - (reel s.proj d a e t v).2‖ ≲[subp] b^(0.4:ℝ)*‖v‖/d) := by
  let f : Hy (Phase → Phase) := fun v => P.proj a v t - s.proj a v t
  have i : Ev (HasFDerivAt f (phaseD P.proj a e t - phaseD s.proj a e t) e) :=
    filter_all _ => (¡(h.proj_hasD)).sub ¡(phase_hasD h.live.station h.model true)
  obtain ⟨o,p⟩ := h.osc hd l 1
  constructor
  · exact pad_der (r_pos.mono (·.ne')) (f := fun u => (f u).1) o (i.mono (·.fst)) v
  · intro k
    exact (pad_der (r_pos.mono (·.ne')) (A := b^(0.4:ℝ)/d) (f := fun u => (f u).2)
      ((p k).mono (by tune [])) (i.mono (·.snd)) v).trans (by tune [])

end Blade

/-- Projective path returning to undressed coordinates. -/
def Show.rayP (P : Show) : Optic.Stream :=
  fun a e t => normed (P.c.undress t (P.proj a e t))

namespace Blade

variable (h : Blade n s P a e t)
include h

lemma raw : Ev (P.rayP a e t = normed (P.path a e t)) :=
  h.ride.clives.mono (·.pc_undress)

lemma exitSlip :
    ‖P.c.undress t (P.proj a e t) - P.proj a e t‖ ≲[subp] b^(0.4:ℝ) :=
  ((h.live.slip h.place).undress (e := P.proj a e t) h.project.solid).trans
    (fall_tick (h.live.size h.place.solid)).2.1

lemma exitMark : Mark s.d.cap t (P.c.undress t (P.proj a e t)) := by
  have i : Mark s.d.cap t (P.proj a e t) := h.project
  exact i.perturb (by tune [h.exitSlip])

lemma exitCD (k : ℕ) :
    Ev (ContDiffAt ℝ k (P.c.undress t) (P.proj a e t)) := by
  have i : Mark s.d.cap t (P.proj a e t) := h.project
  exact filter_all _ => (¡((h.live.seat i.stage).symm.reg k)).cd_on_slice ¡(i.solid.nz)

lemma raw_cd (k : ℕ) : Ev (ContDiffAt ℝ k (fun v => P.rayP a v t) e) :=
  filter_all _ =>
    ((cd_normed ¡(h.exitMark.solid.nz)).comp _ ¡(h.exitCD k)).comp e
      (f := fun v => P.proj a v t) ¡(h.proj_cd k)

lemma raw_hasD :
    Ev (HasFDerivAt (fun v => P.rayP a v t) (phaseD P.rayP a e t) e) :=
  (h.raw_cd 1).mono fun i => (i.differentiableAt (by simp)).hasFDerivAt

lemma raw_first (v : Hy Phase) :
    Ev ((phaseD P.rayP a e t v).1 = (phaseD P.proj a e t v).1) :=
  filter_all _ => DFunLike.congr_fun ((¡(h.raw_hasD)).fst.unique (¡(h.proj_hasD)).fst) v

lemma raw_vertical (v : Hy Phase) (vx : Ev ((phaseD P.rayP a e t v).1 = 0)) :
    ‖phaseD P.rayP a e t v - phaseD P.proj a e t v‖ ≲[subp]
      b^(0.4:ℝ)*‖phaseD P.proj a e t v‖ := by
  let p : Hy Phase := P.proj a e t
  let q : Hy Phase := P.c.undress t p
  let w : Hy Phase := phaseD P.proj a e t v
  let y : Hy Phase := fderiv ℝ (P.c.undress t) p w
  have hp : Mark s.d.cap t p := h.project
  let N := fderiv ℝ normed
  have raw : Ev (phaseD P.rayP a e t v = N q y) := by
    filter_upwards [h.proj_hasD,h.exitCD 1,h.exitMark.solid.nz] with _ i j k
    have m : DifferentiableAt ℝ normed (P.c.undress t (P.proj a e t)) :=
      (cd_normed (n := 1) k).differentiableAt (by simp)
    exact DFunLike.congr_fun ((m.hasFDerivAt.comp _
      (j.differentiableAt (by simp)).hasFDerivAt).comp e (f := fun v => P.proj a v t)
        i).fderiv v
  have fixed : Ev (w = N p w) := by
    filter_upwards [h.proj_hasD,hp.solid.nz] with _ i k
    have m : DifferentiableAt ℝ normed (P.proj a e t) :=
      (cd_normed (n := 1) k).differentiableAt (by simp)
    exact DFunLike.congr_fun (i.unique
      ((m.hasFDerivAt.comp e (f := fun v => P.proj a v t) i).congr_of_eventuallyEq
        (.of_forall (fun _ => (normed_normed _).symm)))) v
  have wx : Ev (w.1 = 0) :=
    filter_all _ => (¡(h.raw_first v)).symm.trans ¡vx
  let V : Hy (V 3 →L[ℝ] V 3) := fderiv ℝ (P.c.bwd (tx t p.1)) p.2 - .id ℝ _
  have vb : ‖V‖ ≲[subp] b^(0.4:ℝ) :=
    (h.live.vert_bwd hp.stage hp.solid.nz).trans
      (fall_tick (h.live.size hp.stage.solid)).2.1
  have vert : Ev (y-w = (0,V w.2)) := by
    filter_upwards [(h.live.seat hp.stage).symm.reg_one, hp.solid.nz, wx] with _ i j k
    have l := i.d_slice_vert j w.2
    rw [show ((0,w.2) : Phase) = w from Prod.ext k.symm rfl] at l
    change y = _ at l
    rw [l]
    exact Prod.ext (sub_eq_zero.mpr k.symm) rfl
  have yd : ‖y-w‖ ≲[subp] b^(0.4:ℝ)*‖w‖ := by vtempo [vert,vb]
  have n : ‖N q‖ ≲[mac] 1 := (h.exitMark.resetJet true).fderiv.val
  have ds : ‖q-p‖ ≲[subp] b^(0.4:ℝ) := h.exitSlip
  have d₁ : ‖q-p‖ ≺[mac] 1 := by tune [ds]
  have nl : ‖N q-N p‖ ≲[mac] 1*‖q-p‖ := lip_bridge (f := N) fun _ hu =>
    ((hp.perturb (on_segment hu d₁)).resetJet true).fderiv
  have decomp : Ev (phaseD P.rayP a e t v - w = N q (y-w) + (N q-N p) w) :=
    filter_all _ => by rw [map_sub, ¡raw,sub_apply, ← ¡fixed]; abel
  change ‖phaseD P.rayP a e t v - w‖ ≲[subp] b^(0.4:ℝ)*‖w‖
  vtempo [decomp,yd,n,nl,ds]

lemma follows (hd : TimeScale d) (l : t-a ≲[mac] d)
    (j : Trip s.d.cap s.model a z t) (de : ‖e-z‖ ≲[subp] d*b)
    (v : Hy Phase) :
    ‖(reel P.rayP d a e t v).1 - (reel s.proj d a z t v).1‖ ≲[subp] b^(0.4:ℝ)*‖v‖ ∧
    (P.box a e t ≐[poly] 1 → Ev ((reel P.rayP d a e t v).1 = 0) →
      ‖(reel P.rayP d a e t v).2 - (reel s.proj d a z t v).2‖ ≲[subp] b^(0.4:ℝ)*‖v‖/d) := by
  let out : Hy Phase := reel P.rayP d a e t v
  let corrected : Hy Phase := reel P.proj d a e t v
  have mg : ‖(reel s.proj d a e t v).2‖ ≲[mac] ‖v‖/d :=
    (hd.model l h.live.station h.model true v).2
  have drift : ‖reel s.proj d a e t v - reel s.proj d a z t v‖ ≲[subp] b*‖v‖ :=
    ((hd.drift h.live.station j (by tune [de,hd.tick]) true v).mono mac_subp).trans
      (by tune [de])
  have x : Ev (out.1 = corrected.1) := h.raw_first _
  obtain ⟨p,q⟩ := h.proj_cmp hd l v
  constructor
  · exact (p.vleft x).vtrans (drift.vfst.trans (by tune []))
  intro wide zero
  have c0 : Ev (corrected.1 = 0) := filter_all _ => (¡x).symm.trans ¡zero
  have t₁ : ‖corrected‖ ≲[subp] ‖v‖/d := by
    have t₂ : ‖corrected.2 - (reel s.proj d a e t v).2‖ ≲[subp] b^(0.4:ℝ)*‖v‖/d := q wide
    vgrow! [c0,mg,t₂,mac_subp,b_tick]
  have t₂ : ‖out-corrected‖ ≲[subp] b^(0.4:ℝ)*‖v‖/d :=
    let d₁ : ‖out-corrected‖ ≲[subp] b^(0.4:ℝ)*‖corrected‖ := h.raw_vertical _ zero
    d₁.trans (by tune [t₁])
  exact (t₂.vsnd.vtrans (q wide)).vtrans (drift.vsnd.trans (by tune [hd.tick]))

lemma oscillation (hd : TimeScale d) (l : t-a ≲[mac] d) :
    AllOsc subp r (fun v => (P.rayP a (pad r d e v) t).1) 0 := by
  intro k
  have m : OJet subp k r (fun v => (s.proj a (pad r d e v) t).1) 0 :=
    (hd.model_fee l h.live.station h.model true k).fst.mono_budget mac_subp
  have o : OJet subp k r
      (fun v => (P.rayP a (pad r d e v) t).1 - (s.proj a (pad r d e v) t).1) 0 :=
    (h.osc hd l k).1.mono (by tune [])
  simpa using o.add m

omit h in
lemma slide_osc {z y : Hy Phase} (h : Blade n s P a (slide d z y) t)
    (hd : TimeScale d) (l : t-a ≲[mac] d) :
    AllOsc subp r (probe r (fun w => (P.rayP a (slide d z w) t).1) y) 0 := by
  unfold probe
  simpa only [slide_pad] using h.oscillation hd l

end Blade

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong
