module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Nonlinear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Floor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Quarter symmetry

Symmetry of flat operators and estimates. We can average each time
we solve to enforce symmetry (in strong mode). Then `Ax` is automatic:
the projection of the vertical derivative onto the axial TT plane
is even under half turn and vanishes on axis; take a second difference.
For the jets here the transverse aperture and thin scale are both in
play; we interpolate through meridians at fixed spacetime radii.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.RealArith SmoothBranching.Rig.Pulse.PJ
  SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

def pivot (f : Fabric) : Fabric := fun z => action turn4 *ᵥ f (turn4 *ᵥ z)

def Quarter (f : Fabric) : Prop := pivot f = f

section
variable (f g : Fabric)

lemma pivot_add : pivot (f+g) = pivot f + pivot g :=
  funext fun _ => mulVec_add ..

lemma pivot_smul (a : ℝ) : pivot (a • f) = a • pivot f :=
  funext fun z => mulVec_smul _ a (f (turn4 *ᵥ z))

lemma pivot_four : pivot (pivot (pivot (pivot f))) = f := by
  funext z
  have h := turn4_period
  simp only [show 4 = 1+1+1+1 from rfl, pow_add,pow_one] at h
  simp only [pivot,mulVec_mulVec,← action_mul,← mul_assoc,h,action_one,one_mulVec]

variable {f g}

lemma Quarter.zero : Quarter 0 := funext fun _ => mulVec_zero _

lemma Quarter.add (hf : Quarter f) (hg : Quarter g) : Quarter (f+g) := by
  rw [Quarter,pivot_add,hf,hg]

lemma Quarter.smul (hf : Quarter f) (a : ℝ) : Quarter (a • f) := by
  rw [Quarter,pivot_smul,hf]

lemma Quarter.neg (hf : Quarter f) : Quarter (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

lemma Quarter.sub (hf : Quarter f) (hg : Quarter g) : Quarter (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma pd_pivot {z : X} (hf : DifferentiableAt ℝ f (turn4 *ᵥ z)) :
    pd 0 (pivot f) z = pivot (pd 0 f) z := by
  let A := mulVecB (action turn4)
  let P := mulVecB turn4
  have h := (A.hasFDerivAt.comp z (hf.hasFDerivAt.comp z P.hasFDerivAt)).fderiv
  change fderiv ℝ (pivot f) z = _ at h
  rw [pd,h]
  simp only [ContinuousLinearMap.comp_apply]
  rw [show P (Pi.single 0 1) = Pi.single 0 1 by rw [← e₀_single]; exact turn4_time]
  rfl

lemma pivot_cd {n : ℕ∞ω} (hf : ContDiff ℝ n f) : ContDiff ℝ n (pivot f) :=
  (mulVecB (action turn4)).contDiff.comp (hf.comp (mulVecB turn4).contDiff)

lemma pivot_matches (f : Fabric) (z : X) :
    Matches (turn4 *ᵥ ·) (fun _ => turn4) z (pivot f) f :=
  .of_forall fun _ => rfl

lemma pivot_warp (z : X) : Warp 1 1 (fun _ => turn4) 1 (turn4 *ᵥ ·) z := by
  have eq (x : X) : jacmat (turn4 *ᵥ ·) x = turn4 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    change jacmat (mulVecB turn4) x *ᵥ _ = _
    rw [jacmat_mulVec,(mulVecB turn4).fderiv]
    rfl
  exact {
    switch := ⟨one_ne_zero,(mulVecB turn4).contDiff.contDiffAt,by rw [eq]; exact Spatial.turn.det⟩
    near := .of_forall fun _ => ⟨Spatial.turn, by simp [eq]⟩
  }

variable [CovarianceAPI]

lemma lin_pivot (hf : ContDiff ℝ 2 f) : Lin 1 (pivot f) = pivot (Lin 1 f) := by
  funext z
  rw [(pivot_warp z).lin (pivot_matches ..) (sound_one _) hf.contDiffAt, one_pow,inv_one,one_smul]
  rfl

lemma Quarter.lin (q : Quarter f) (hf : ContDiff ℝ 2 f) : Quarter (Lin 1 f) := by
  rw [Quarter,← lin_pivot hf,q]

lemma Quarter.quad (q : Quarter f) (hf : ContDiff ℝ 2 f) : Quarter (Quad 1 f) := by
  funext z
  have e := (pivot_warp z).quad (pivot_matches ..) (sound_one _) hf.contDiffAt
  rw [one_pow,inv_one,one_smul,q] at e
  exact e.symm

lemma Quarter.op (q : Quarter f) (hf : ContDiff ℝ 2 f) (hp : ∀ z, PlaysHere (f z)) :
    Quarter (Op 1 f) := by
  funext z
  have e := (pivot_warp z).op (pivot_matches ..) (sound_one _) hf.contDiffAt (hp _)
  rw [one_pow,inv_one,one_smul,q] at e
  exact e.symm

lemma Quarter.nonlinear (q : Quarter f) (hf : ContDiff ℝ 2 f) {a : ℝ}
    (hp : ∀ z, PlaysHere (a • f z)) :
    Quarter (nonlinear 1 f a) := by
  rcases eq_or_ne a 0 with rfl|ha
  · rw [nonlinear_zero]
    exact q.quad hf
  have e : Pulse.nonlinear 1 f a = (a^2)⁻¹ • (Op 1 (a • f) - a • Lin 1 f) :=
    funext fun _ => nonlinear_ne (sound_one _) hf.contDiffAt ha
  rw [e]
  exact (((q.smul a).op (contDiff_const.smul hf) hp).sub ((q.lin hf).smul _)).smul _

end

/-! ## Profile symmetry passes to the free wave -/

section

open MeasureTheory

def realSlot : Ten ℂ →L[ℝ] H :=
  LinearMap.toContinuousLinearMap
    ⟨⟨Profile.re,Profile.re_add⟩,Profile.re_smul⟩

lemma real_slot (c : ℂ) (p : Ten ℂ) :
    realSlot (c • p) = c.re • Profile.re p - c.im • Profile.im p :=
  funext fun i => Complex.mul_re c (p i)

lemma wave_real {p : Profile} (hp : p.Good) (z : X) :
    p.wave z = (2 : ℝ) • ∫ ξ, realSlot ((Complex.exp (Complex.I *
      (Profile.freq ξ ⬝ᵥ z : ℝ)) / (rad ξ : ℂ)) • p ξ) := by
  rw [realSlot.integral_comp_comm (hp.integrable_wave z)]
  rfl

lemma integral_turn {f : V 3 → H} (hf : Integrable f) :
    (∫ ξ, f ξ) = ∫ ξ, f (turn *ᵥ ξ) := by
  have hd : turn.det = 1 := by simp [turn, det_fin_three]
  have hm : Measure.map (turn *ᵥ ·) volume = volume := by
    simpa only [hd,inv_one,abs_one,ENNReal.ofReal_one,one_smul] using!
      Real.map_matrix_volume_pi_eq_smul_volume_pi (hd.trans_ne one_ne_zero)
  have hf' : Integrable f (Measure.map (turn *ᵥ ·) volume) := by rwa [hm]
  rw [← integral_map _ hf'.1,hm]
  exact (mulVecB turn).continuous.measurable.aemeasurable

lemma quarter_wave {p : Profile} (hp : p.Good) (hq : p.Quarter) :
    Quarter p.wave := by
  funext z
  rw [pivot,wave_real hp,wave_real hp,mulVec_smul]
  congr 1
  change mulVecB (action turn4) _ = _
  have hi := realSlot.integrable_comp (hp.integrable_wave (turn4 *ᵥ z))
  rw [← ContinuousLinearMap.integral_comp_comm _ hi,
    integral_turn ((mulVecB (action turn4)).integrable_comp hi)]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have he : Profile.freq (turn *ᵥ ξ) = turn4 *ᵥ Profile.freq ξ := by
    rw [Profile.freq,Profile.freq,turn_rad,turn4_tx,mulVec_neg]
  change action turn4 *ᵥ _ = _
  dsimp only
  rw [real_slot,real_slot,mulVec_sub,mulVec_smul,mulVec_smul,hq.re,hq.im,he,
      dotProduct_mulVec,← vecMul_transpose,vecMul_vecMul,turn4_orth,vecMul_one,turn_rad]

end
/-! ## Estimates under rotation -/

section

variable {β : Budget} {w B : Hy ℝ} {z : Hy X} {f : Hy Fabric} (hw : Ev (0 < w))

include hw

lemma Thin.pivot (hf : Thin β w B f (turn4 *ᵥ z)) :
    Thin β w B (pivot f) z := by
  have l := looks_lens hw (show (1:Hy ℝ) ≲[β] 1 from by ugrow []) z
  unfold Pulse.pivot
  have h := hf.plot hw (Looks.of_quad hw
    (p := fun y => turn4 *ᵥ (lens w 1 z).go y)
    (l.center.mono fun he => by rw [he])
    (by simp only [R_turn]; pjet [l.full hw])
    (by simpa only [Q_turn,d_turn,R_turn] using l.quad hw))
  pjet [h]

lemma Reg.pivot (hf : Pulse.Reg β w B f (turn4 *ᵥ z)) :
    Pulse.Reg β w B (pivot f) z := by
  unfold Pulse.pivot
  have h := hf.plot hw (p := fun y => turn4 *ᵥ (disk (R w z) z).go y)
    (x := 0) (.of_forall (by intro; rw [Eye.center]; rfl))
    (by simp only [R_turn]; pjet [plot_disk hw β z])
  pjet [h]

lemma Polar.pivot (hf : Polar β w B f (turn4 *ᵥ z)) :
    Polar β w B (pivot f) z where
  thin := hf.thin.pivot hw
  off {h} hc := by
    have g := (hf.off (hc.mono fun hh => onCone_turn.mpr hh)).pivot hw
    simp only [R_turn] at g
    refine g.congr ?_
    have hd := hf.thin.diff hw
    refine hd.mono fun hd => ?_
    filter_upwards [(mulVecB turn4).continuous.continuousAt.eventually hd] with y hy
    rw [offTT,pd_pivot hy,Pulse.pivot,Pulse.pivot,offTT,bearing_turn,mulVec_mulVec,
        mulVec_mulVec,sub_mul,mul_sub,mul_one,one_mul,turn4_tt]

end

section

variable {p : Hy Plan} {L : ℝ}

lemma Quiet.pivot [Bench] {w : Hy ℝ} {z : Hy X}
    (hc : Quiet w z p L) (hw : weak = false) :
    Quiet w (turn4 *ᵥ z) p L := by
  simp only [Quiet,hw,onCone_turn,bearing_turn] at *
  refine hc.mono ?_
  rintro _ ⟨h,c,m⟩
  refine ⟨h,c,?_⟩
  have t : ∀ v : V 3, rad ((turn *ᵥ v) - -axis) = rad (v - -axis) :=
    fun v => by rw [← turn_rad (v - -axis),mulVec_sub,mulVec_neg,show turn *ᵥ axis = axis from turn_axis]
  unfold Plan.quiet at m ⊢
  cases hs : p.side <;> rw [hs] at m <;> cases h <;>
    first | exact m | simpa [Beam.sector,Beam.both,Beam.strong,t,turn_axis_dist,-sub_neg_eq_add] using m

/-- Basic radiating field estimate, before axial improvement. -/
def Note [Zoom] [Bench] (p : Hy Plan) (L : ℝ) (c : Hy ℝ) (f : Hy Fabric) : Prop :=
  ∀ z : Hy X, FlatSignal p L z False (c / R 1 z) f

namespace Note

variable [Zoom] [Bench] {c : Hy ℝ} {f g : Hy Fabric}

lemma pivot (hf : Note p L c f) (hw : weak = false) :
    Note p L c (pivot f) := by
  intro z
  have h := hf (turn4 *ᵥ z)
  simp only [FlatSignal,Pulse.flat,R_turn] at h
  exact ⟨h.polar.pivot (.of_forall one_pos),
    fun hc => (h.quiet (hc.pivot hw)).pivot (.of_forall one_pos),
    fun a => a.elim⟩

lemma add (hf : Note p L c f) (hg : Note p L c g) : Note p L c (f+g) :=
  fun z => (hf z).add (hg z) (.of_forall one_pos)

lemma neg (hf : Note p L c f) : Note p L c (-f) :=
  fun z => (hf z).neg (.of_forall one_pos)

lemma cd (hf : Note p L c f) (n : ℕ) : Ev (ContDiff ℝ n f) := by
  simp only [contDiff_iff_contDiffAt,ev_forall]
  exact fun z => (hf z).cd (.of_forall one_pos) n

lemma zero : Note p L c 0 :=
  fun _ => .zero (.of_forall one_pos)

end Note

/-! ## Averaging -/

def chorus (f : Fabric) : Fabric :=
  (4⁻¹ : ℝ) • (f + pivot f + pivot (pivot f) + pivot (pivot (pivot f)))

lemma quarter_chorus (f : Fabric) : Quarter (chorus f) := by
  simp only [Quarter,chorus,pivot_smul,pivot_add,pivot_four]
  congr 1
  abel

lemma lin_chorus [CovarianceAPI] {f : Fabric} (hf : ContDiff ℝ 2 f) (hz : Quarter (Lin 1 f)) :
    Lin 1 (chorus f) = Lin 1 f := by
  rw [chorus,lin_smul]
  funext z
  have h := hf.contDiffAt (x := z)
  have i := (pivot_cd hf).contDiffAt (x := z)
  have j := (pivot_cd (pivot_cd hf)).contDiffAt (x := z)
  have hi : ContDiffAt ℝ 2 (f + pivot f) z := h.add i
  have hj : ContDiffAt ℝ 2 (f + pivot f + pivot (pivot f)) z := hi.add j
  rw [Pi.smul_apply,lin_add (sound_one _) hj (pivot_cd (pivot_cd (pivot_cd hf))).contDiffAt,
    lin_add (sound_one _) hi j,lin_add (sound_one _) h i,
    lin_pivot (pivot_cd (pivot_cd hf)),lin_pivot (pivot_cd hf),lin_pivot hf,hz,hz,hz]
  module

lemma Note.chorus [Zoom] [Bench] {c : Hy ℝ} {f : Hy Fabric}
    (hf : Note p L c f) (hw : weak = false) :
    Note p L c (chorus f) := by
  have i := hf.pivot hw
  have j := i.pivot hw
  intro z
  exact (((((hf.add i).add j).add (j.pivot hw)) z).const_smul (by ugrow [] : _ ≲[_] 1)
    (.of_forall one_pos)).mono (by ugrow [])

variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {f : Hy (I → Fabric)}

lemma Streams.pivot (hf : Streams K f) :
    Streams K (fun t => pivot (f t)) :=
  fun _ ht _ _ => (Arrives.andThen (Arrives.id.map (mulVecB turn4))
    (hf.arrives ht _)).map (mulVecB (action turn4))

lemma Streams.chorus (hf : Streams K f) :
    Streams K (fun t => chorus (f t)) :=
  fun _ ht _ hz => (Arrives.constant _).smul
    ((((hf ht hz).add (hf.pivot ht hz)).add (hf.pivot.pivot ht hz)).add
      (hf.pivot.pivot.pivot ht hz))

end

/-! ## Axial gain from symmetry -/

namespace Axial

variable {β : Budget}

local notation "P" => X × ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A σ : Hy ℝ}

def Trail (β : Budget) (A : Hy ℝ) (g : Hy (P → E)) : Prop :=
  ∀ t : Hy ℝ, t ≲[β] 1 → AllJetAt β A g (0,t)

section

variable {g : Hy (P → E)}

lemma charge (t : Hy ℝ) : ‖((0 : X), t)‖ ≲[β] t := by
  simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  ugrow []

lemma Trail.slice (h : Trail β A g) {t : Hy ℝ} (ht : t ≲[β] 1) :
    AllJetAt β A (fun y => g (y,t)) 0 :=
  (h t ht).comp_centered (f := fun y => (y,t)) (by pjet [ht,charge (β:=β) t])

variable [CompleteSpace E]

lemma Trail.diff (h : Trail β A g) (hs : σ ≲[β] 1) :
    Trail β (A*σ) (fun p => g (p + (0,σ)) - g p) := by
  intro t ht
  have v := charge (β:=β) t
  have w := charge (β:=β) σ
  refine AllJetAt.comp_sub (g := fun p => p) ?_ (by pjet [hs,ht,v,w]) (by pjet [ht,v]) ?_
  · simp only [add_sub_cancel_left]
    pjet [hs,w]
  intro z hz
  have hw : Ev (z = (0,z.2) ∧ |z.2| ≤ |t| + |σ|) := by
    filter_upwards [hz] with i hz
    rcases hz with ⟨a,b,ha,hb,e,f⟩
    rw [← f]
    simp
    rw [show a * (t+σ) + b*t = t + a*σ by rw [mul_add,add_right_comm,← add_mul,e,one_mul]]
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_of_le_one_left (abs_nonneg _) (by rarith [e,hb])
  exact (h z.2 (by ugrow [hw.mono (fun e => e.2),hs,ht])).congr_point (hw.mono fun e => e.1.symm)

lemma Trail.first (h : Trail β A g) (hs : σ ≲[β] 1) :
    AllJetAt β (A*σ) (fun y => g (y,σ)-g (y,0)) 0 := by
  simpa using (h.diff hs).slice (t := 0) (by ugrow [])

lemma Trail.second (h : Trail β A g) (hs : σ ≲[β] 1) :
    AllJetAt β (A*σ*σ) (fun y => (g (y,σ)-g (y,0)) - (g (y,0)-g (y,-σ))) 0 := by
  simpa using ((h.diff hs).diff hs).slice (t := -σ) (by ugrow [hs])

end

local notation "N" => V 3

/-- Interpolate between opposite meridians through the axis,
preserving cone parameters. -/
def step (σ : ℝ) (w : N) (t : ℝ) : N :=
  w 0 • axis + (t/σ) • tran w

def path (h : Half) (σ : ℝ) (z : X) (t : ℝ) : X :=
  put h (s h z) (ρ z) (dir (step σ (bearing h z) t))

structure Cap (h : Half) (σ : ℝ) (z : X) : Prop where
  cone : OnCone h 1 z
  near : 1/2 < bearing h z 0
  pos : 0 < σ

namespace Cap

variable {h : Half} {σ : ℝ} {z : X} (p : Cap h σ z)
include p

lemma lower (t : ℝ) : 1/2 < rad (step σ (bearing h z) t) := by
  have eq : step σ (bearing h z) t 0 = bearing h z 0 := by
    simp [step,axis,tran]
  refine lt_of_lt_of_le p.near ?_
  conv_lhs => rw [← eq]
  exact (le_abs_self _).trans ((norm_le_pi_norm _ 0).trans (norm_le_rad _))

lemma unit (t : ℝ) : rad (dir (step σ (bearing h z) t)) = 1 :=
  rad_dir (rad_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans (p.lower t)))

lemma s_path (t : ℝ) : s h (path h σ z t) = s h z :=
  s_put p.cone.pos.le (p.unit _)

lemma preserves (t : ℝ) : OnCone h 1 (path h σ z t) ∧
    R 1 (path h σ z t) = R 1 z ∧ d 1 (path h σ z t) = d 1 z := by
  have l := p.s_path t
  have r : ρ (path h σ z t) = _ := ρ_put p.cone.pos.le (p.unit _)
  have c : path h σ z t 0 = z 0 := by rw [path,put,tx_zero,s,sub_add_cancel]
  simp only [OnCone,l,r,d,Q,c,R,soft,rad_sq']
  exact ⟨p.cone,trivial,trivial⟩

lemma start : path h σ z σ = z := by
  rw [path,step,div_self p.pos.ne',one_smul,tran]
  rw [add_comm,sub_add_cancel,dir,p.cone.unit,inv_one,one_smul,put_s]

lemma flip : path h σ z (-σ) = turn4 *ᵥ turn4 *ᵥ z := by
  conv_rhs => rw [← put_s h z]
  have e : step σ (bearing h z) (-σ) = turn *ᵥ turn *ᵥ bearing h z := by
    rw [turn_sq, step,neg_div,div_self p.pos.ne',neg_one_smul, tran]
    change _ = _ • axis - _
    module
  rw [path,e,dir,turn_rad,turn_rad,p.cone.unit,inv_one,one_smul,put,put,
    turn4_tx,turn4_tx,mulVec_smul,mulVec_smul]

lemma center : path h σ z 0 = put h (s h z) (ρ z) axis := by
  have ht : 0 < bearing h z 0 := lt_trans (by norm_num) p.near
  rw [path,step,zero_div,zero_smul,add_zero,dir_smul ht,dir,rad_axis,inv_one,one_smul]

lemma center_bearing : bearing h (path h σ z 0) = axis := by
  rw [p.center,bearing_put p.cone.pos rad_axis]

lemma center_fixed : turn4 *ᵥ path h σ z 0 = path h σ z 0 := by
  rw [p.center,put,turn4_tx,mulVec_smul,show turn *ᵥ axis = axis from turn_axis]

lemma cap_near : ∀ᶠ y in 𝓝 z, Cap h σ y := by
  have g : ContinuousAt (fun y => bearing h y 0) z :=
    (continuous_apply 0).continuousAt.comp (continuousAt_bearing _ p.cone.pos)
  filter_upwards [p.cone.eventually,g.eventually (lt_mem_nhds p.near)]
    using fun _ h e => ⟨h,e,p.pos⟩

end Cap

def walk (h : Half) (σ : ℝ) (z : X) (p : P) :=
  path h σ ((lens 1 σ z).go p.1) p.2

private lemma wide : Ev ((0:ℝ) < 1) := .of_forall one_pos

variable {z : Hy X} {h : Hy Half} (hp : Ev (Cap h σ z)) (hs : Opens β h 1 z σ)

include hp hs

lemma walk_looks (t : Hy ℝ) (ht : t ≲[β] 1) :
    Looks β 1 1 (path h σ z t) (walk h σ z) (0,t) := by
  have hc := hp.mono fun p => p.cone
  let y : Hy (P → X) := fun p => (lens 1 σ z).go p.1
  have l : Looks β 1 σ z y (0,t) :=
    (looks_lens wide hs.upper z).compose (.of_forall rfl)
      (by pjet [ht,charge (β:=β) t])
  have ht' : AllJetAt β σ (fun p => tran (bearing h (y p))) (0,t) :=
    (hs.tran_bearing wide hc).plot wide hs.pos l
  have k : AllJetAt β 1 (fun p => step σ (bearing h (y p)) p.2) (0,t) := by
    unfold step
    pjet [ht',l.bearing_jet wide hc,ht,charge (β:=β) t,hs.pos]
  have lb : Ev (1/2 < rad (step σ (bearing h (y (0,t))) t)) :=
    (l.center.and hp).mono fun e => by rw [e.1]; exact e.2.lower _
  have j := jet_dir k (lb.mono fun e => lt_trans (by norm_num) e) (by ugrow [lb])
  have v := hp.mono fun p => p.preserves t
  have ve := v.mono fun e => e.2
  change Looks _ _ _ _ (fun p => path h σ (y p) p.2) _
  refine Looks.of_cone (v.mono fun e => e.1)
    (l.center.mono fun e => by rw [e]) ?_ ?_
  · refine AllJetAt.mono (A := R 1 z) ?_ (by ugrow [ve])
    simp only [path,put,sp_tx]
    pjet [j,l.radius wide hc,sign_size h,ve]
  · refine ((l.normal hc).mono (by ugrow [ve])).congr ?_
    filter_upwards [hp,l.center,((l.full wide) 0).cd] with i p he g
    rw [← he] at p
    exact (g.continuousAt.eventually p.cap_near).mono fun a e => e.s_path a.2

lemma walk_trail {f : Hy (X → E)}
    (hf : ∀ t : Hy ℝ, Thin β 1 A f (path h σ z t)) :
    Trail β A (fun p => f (walk h σ z p)) :=
  fun t ht => (hf t).plot wide (walk_looks hp hs t ht)

lemma tt_gap :
    ThinAt β 1 σ σ (fun y => tt (bearing h y) - tt axis) z := by
  have g := walk_trail hp hs (fun t =>
    (reg_tt β wide (hp.mono fun p => (p.preserves t).1)).thin wide)
  have j := g.first hs.upper
  -- To use germ congruence, view the trail end values first as fields.
  change ThinAt β 1 σ (1*σ) (fun y =>
    tt (bearing h (path h σ y σ)) - tt (bearing h (path h σ y 0))) z at j
  refine (j.mono (by ugrow [])).congr ?_
  exact hp.mono fun p => p.cap_near.mono fun y c => by simp only [c.start,c.center_bearing]

def angle (g : Fabric) : Fabric := fun y => tt axis *ᵥ g y

omit hp hs in
lemma angle_turn {g : Fabric} (hg : Quarter g) (y : X) :
    angle g (turn4 *ᵥ y) = - angle g y := by
  unfold angle
  conv_rhs => rw [← hg,pivot]
  have e : tt axis * action turn4 = action turn4 * tt axis := by
    rw [turn4_tt,show turn *ᵥ axis = axis from turn_axis]
  rw [mulVec_mulVec,e,← mulVec_mulVec,show axis = Pi.single 0 1 from rfl,
    (tt_TT unit_axis_turn _).turn_axis_neg, neg_neg]

lemma angle_gain {g : Hy Fabric} (hg : Ev (Quarter g))
    (hf : ∀ t : Hy ℝ, Thin β 1 A g (path h σ z t)) :
    ThinAt β 1 σ (A*σ^2) (angle g) z := by
  have hf' (t : Hy ℝ) : Thin β 1 A (angle g) (path h σ z t) :=
    (hf t).map (mulVecB (tt axis))
  have j := (walk_trail hp hs hf').second hs.upper
  change ThinAt β 1 σ (A*σ*σ) (fun y =>
    (angle g (path h σ y σ) - angle g (path h σ y 0)) -
    (angle g (path h σ y 0) - angle g (path h σ y (-σ)))) z at j
  have k : (2:ℝ)⁻¹ ≲[β] 1 := by ugrow []
  refine ((j.const_smul k).mono (by ugrow [])).congr ?_
  filter_upwards [hp,hg] with i p hg
  filter_upwards [p.cap_near] with y c
  rw [c.start,c.flip,angle_turn hg,angle_turn hg]
  nth_rw 1 [← c.center_fixed]
  rw [angle_turn hg]
  module

lemma gain {f : Hy Fabric} (hf : Polar β 1 A f z) (hq : Ev (Quarter (pd 0 f)))
    (ht : ∀ t : Hy ℝ, Thin β 1 (A/d 1 z) (pd 0 f) (path h σ z t)) :
    ThinAt β 1 σ (A * σ^2 / d 1 z) (pd 0 f) z := by
  have b := (hf.thin.pd wide 0).narrow wide hs.upper
  have g := angle_gain hp hs hq ht
  have j := tt_gap hp hs
  have m := (hf.off (hp.mono fun p => p.cone)).narrow wide hs.upper
  have eq (f : Fabric) (h : Half) :
      pd 0 f = (fun y => offTT h f y + angle (pd 0 f) y +
        (tt (bearing h y) - tt axis) *ᵥ pd 0 f y) := by
    funext y
    rw [offTT,angle,sub_mulVec,sub_mulVec,one_mulVec]
    abel
  have w : ThinAt β 1 σ (A * σ / d 1 z) (pd 0 f) z := by
    refine Seen.congr (he := .of_forall (.of_forall (congrFun (eq f h)))) ?_
    pjet [b,g,j,m,hs.upper,hs.thick,sizes wide z]
  refine Seen.congr (he := .of_forall (.of_forall (congrFun (eq f h)))) ?_
  pjet [w,g,j,m,hs.thick,sizes wide z]

end Axial

open Axial

lemma Quarter.pd_zero {f : Fabric} (hf : Quarter f) (hd : Differentiable ℝ f) :
    Quarter (pd 0 f) := by
  funext z
  rw [← pd_pivot (hd _),hf]

/-- Quarter symmetry gives the axial improvement at basic radiating decay. -/
lemma Note.gain [Zoom] [Early] [Bench] {p : Hy Plan} {L : ℝ} {c : Hy ℝ} {f : Hy Fabric}
    (hf : Note p L c f) (hq : Ev (Quarter f)) (z : Hy X) :
    Ax (Pulse.flat z) 1 (c / R 1 z / 1) f z := by
  refine ⟨(hf z).thin, ?_⟩
  intro h σ hc ha
  have hs := opens (Pulse.flat z) ha
  by_cases hx : Ev (σ < 1/2)
  · have hp : Ev (Cap h σ z) := by
      filter_upwards [hc,ha,hx] with i hc ha hx
      refine ⟨hc, ?_, ha.1⟩
      have g := (norm_le_pi_norm (bearing h z - axis) 0).trans
        ((norm_le_rad _).trans ha.2.2.2)
      simp [axis] at g
      rarith [hx,abs_le.mp g]
    have d : Ev (Quarter (pd 0 f)) :=
      (hq.and (hf.cd 1)).mono fun e => e.1.pd_zero (e.2.differentiable (by decide))
    refine Axial.gain hp hs (hf z).polar d fun t => ?_
    have ht := hp.mono fun p => (p.preserves t).2
    refine (((hf _).thin.pd (.of_forall one_pos) 0).mono_budget ?_).mono (by ugrow [ht])
    exact FlatCost.mono (by ugrow [ht,sizes (.of_forall one_pos) z])
  · exact (((hf z).thin.pd Axial.wide 0).narrow Axial.wide hs.upper).mono
      (by ugrow [ev_not.mpr hx])

/-! ## Symmetry-preserving solver -/

variable [Zoom] [Bench]

/-- Inner field conditions, including symmetry for strong pulses. -/
structure Melody (p : Hy Plan) (L : ℝ) (c : Hy ℝ) (f : Hy Fabric) : Prop where
  note : Note p L c f
  quarter : weak = false → Ev (Quarter f)

/-- Inner source conditions, including symmetry for strong pulses. -/
structure Lyrics (p : Hy Plan) (L : ℝ) (c : Hy ℝ) (f : Hy Fabric) : Prop where
  drive (z : Hy X) : FlatDrive p L z (weak = false) (c / R 1 z) f
  quarter : weak = false → Ev (Quarter f)

section

variable {p : Hy Plan} {L M : ℝ} {c d a : Hy ℝ} {f g : Hy Fabric}

namespace Melody

lemma signal [Early] (hf : Melody p L c f) (z : Hy X) :
    FlatSignal p L z (weak = false) (c / R 1 z) f :=
  ⟨(hf.note z).polar,(hf.note z).quiet,fun h => hf.note.gain (hf.quarter h) z⟩

lemma zero : Melody p L c 0 :=
  ⟨Note.zero,fun _ => .of_forall Quarter.zero⟩

lemma add (hf : Melody p L c f) (hg : Melody p L c g) :
    Melody p L c (f+g) :=
  ⟨hf.note.add hg.note,fun h =>
    ((hf.quarter h).and (hg.quarter h)).mono fun e => e.1.add e.2⟩

lemma neg (hf : Melody p L c f) : Melody p L c (-f) :=
  ⟨hf.note.neg,fun h => (hf.quarter h).mono fun q => q.neg⟩

lemma fade [Brief] (hf : Melody p L c f) (hl : L ≤ M) :
    Melody p M c f :=
  ⟨fun z => (hf.note z).fade hl,hf.quarter⟩

lemma mono [Early] (hf : Melody p L c f) (hc : c ≲[subp] d) :
    Melody p L d f :=
  ⟨fun z => (hf.note z).mono (by ugrow [hc,FlatCost.base z]), hf.quarter⟩

lemma smul (hf : Melody p L c f) (a : Hy ℝ) : Melody p L (a*c) (a • f) :=
  ⟨fun z => ((hf.note z).const_smul (by ugrow [] : _ ≲[_] a) Axial.wide).mono (by ugrow []),
    fun h => (hf.quarter h).mono fun q => q.smul _⟩

end Melody

namespace Lyrics

lemma zero : Lyrics p L c 0 :=
  ⟨fun _ => .zero,fun _ => .of_forall Quarter.zero⟩

lemma congr (hf : Lyrics p L c f) (he : Ev (g = f)) :
    Lyrics p L c g :=
  ⟨fun z => (hf.drive z).congr (he.mono fun h => by rw [h]),
    fun h => ((hf.quarter h).and he).mono fun e => e.2.symm ▸ e.1⟩

lemma add (hf : Lyrics p L c f) (hg : Lyrics p L c g) :
    Lyrics p L c (f+g) :=
  ⟨fun z => (hf.drive z).add (hg.drive z), fun h =>
    ((hf.quarter h).and (hg.quarter h)).mono fun e => e.1.add e.2⟩

lemma neg (hf : Lyrics p L c f) : Lyrics p L c (-f) :=
  ⟨fun z => (hf.drive z).neg, fun h => (hf.quarter h).mono fun q => q.neg⟩

lemma mono [Early] (hf : Lyrics p L c f) (hc : c ≲[subp] d) :
    Lyrics p L d f :=
  ⟨fun z => (hf.drive z).mono (by ugrow [hc,FlatCost.base z]), hf.quarter⟩

lemma smul (hf : Lyrics p L c f) (a : Hy ℝ) : Lyrics p L (a*c) (a • f) :=
  ⟨fun z => ((hf.drive z).const_smul (by ugrow [] : _ ≲[_] a)).mono (by ugrow []),
    fun h => (hf.quarter h).mono fun q => q.smul _⟩

end Lyrics

end

lemma melody_solve [Depth] [Early] [Slow] [Brief] [SolverTheory] [CovarianceAPI]
    {I : Type} [TopologicalSpace I] [FirstCountableTopology I]
    {K : Hy (Set I)} (hK : Ev (IsCompact K))
    {p : Hy (I → Plan)} (hp : Steady K p)
    {L M : ℝ} (hl : Fades L M) {c : Hy ℝ} (hc : Ev (0 < c))
    {f : Hy (I → Fabric)} (hf : Streams K f)
    (hs : ∀ t : Hy I, Ev (t ∈ K) → Lyrics (p t) L c (f t))
    (hq : weak = true → ∀ t : Hy I, Ev (t ∈ K) → QuadraticStart (p t) c (f t)) :
    ∃ u : Hy (I → Fabric), Streams K u ∧ ∀ t : Hy I, Ev (t ∈ K) →
      Melody (p t) M c (u t) ∧ Ev (Lin 1 (u t) = f t) := by
  obtain ⟨u,hu,h⟩ := SolverTheory.solve_flat hK hp hl hc hf
    (fun t ht z => ((hs t ht).drive z).attenuate id False.elim) hq
  by_cases hw : weak = false
  · refine ⟨_,hu.chorus,fun t ht => ?_⟩
    have g : Note (p t) M c (u t) := (h t ht).2
    refine ⟨⟨g.chorus hw, fun _ => .of_forall (quarter_chorus _)⟩, ?_⟩
    filter_upwards [(h t ht).1,g.cd 2,(hs t ht).quarter hw] with i e d q
    rw [← e] at q ⊢
    exact lin_chorus d q
  · exact ⟨u,hu,fun t ht => ⟨⟨(h t ht).2,fun e => (hw e).elim⟩,(h t ht).1⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
