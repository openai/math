module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Floor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Long radial transport

The radial primitives and their use for TT solving (both
directions) and axial recovery.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

/-!
## Long radial primitive

Integration along a ray with anchor at (a multiple of) the pulse width,
or at radius-squared for the backward pass on an unbounded cone.
The bounds include narrow apertures. Also exact propagation
(raw derivative along the fan, with an anchor derivative term),
continuity and support. Some vertical counterparts at the end.

-/

section
open SmoothBranching.Extensions

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrate with respect to time (hence the sign). -/
def reel (w : ℝ) (h : Half) (back : Bool) (g : X → E) (z : X) : E :=
  h.sign • ∫ t in anchor w h back z..ρ z, g (atRadius h z t)

/-- Anchor derivative with respect to radius. -/
def drift (back : Bool) (z : X) : ℝ := if back then 2 * ρ z else 0

def basePt (w : ℝ) (h : Half) (back : Bool) (z : X) :=
  atRadius h z (anchor w h back z)

def driftTerm (w : ℝ) (h : Half) (back : Bool) (g : X → E) (z : X) : E :=
  drift back z • g (basePt w h back z)

open MeasureTheory

def Flows (h : Half) (g : X → E) (z : X) (v : E) : Prop :=
  HasDerivAt (fun t => g ((fan h).flow z t)) v 0

variable {w : ℝ} {h : Half} {back : Bool} {g : X → E} {z : X} {n : ℕ∞ω}

lemma smooth_anchor (hw : 0 < w) (hz : 0 < ρ z) :
    ContDiffAt ℝ n (anchor w h back) z := by
  cases back
  · exact contDiffAt_const.mul ((smooth_soft hw).contDiffAt.comp _ (smooth_s h hz))
  · exact (smooth_ρ hz).pow 2

lemma smooth_atRadius (hz : 0 < ρ z) (t : ℝ) :
    ContDiffAt ℝ n (Function.uncurry (atRadius h)) (z,t) :=
  ((smooth_s h hz |>.comp (z,t) contDiffAt_fst).add (contDiffAt_const.mul contDiffAt_snd)).tx
    ((contDiffAt_const.mul contDiffAt_snd).smul ((smooth_bearing h hz).comp (z,t) contDiffAt_fst))

lemma flow_move (h : Half) (hz : 0 < ρ z) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      s h ((fan h).flow z t) = s h z ∧
      bearing h ((fan h).flow z t) = bearing h z ∧
      ρ ((fan h).flow z t) = ρ z + h.sign * t := by
  have c : ContinuousAt (fun t => ρ z + h.sign * t) 0 := by fun_prop
  have u := rad_bearing h hz
  filter_upwards [c.eventually (lt_mem_nhds (by simpa using hz))] with t ht
  rw [fan_flow]
  exact ⟨s_put ht.le u, bearing_put ht u, ρ_put ht.le u⟩

lemma flow_ρ (hz : 0 < ρ z) : Flows h ρ z h.sign := by
  have d := ((hasDerivAt_id' (0:ℝ)).const_mul h.sign).const_add (ρ z)
  rw [mul_one] at d
  exact d.congr_of_eventuallyEq ((flow_move h hz).mono fun _ e => e.2.2)

lemma flow_anchor (hz : 0 < ρ z) :
    Flows h (anchor w h back) z (h.sign * drift back z) := by
  cases back
  · rw [show drift false z = 0 from rfl,mul_zero]
    refine (hasDerivAt_const 0 (toe w h z)).congr_of_eventuallyEq ?_
    exact (flow_move h hz).mono fun _ e => congrArg (fun a => 24 * soft w a) e.1
  · have d := (flow_ρ (h := h) hz).pow 2
    simp only [Front.flow_zero, Nat.cast_ofNat, Nat.reduceSub,pow_one,
      mul_comm _ h.sign] at d
    exact d

private lemma meas_cd {f : ℝ → E} {a : ℝ} (hf : ContDiffAt ℝ 0 f a) :
    StronglyMeasurableAtFilter f (𝓝 a) volume := by
  obtain ⟨s,hs,c⟩ := contDiffAt_zero.mp hf
  exact (c.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior _
    (mem_interior_iff_mem_nhds.mpr hs)

variable [CompleteSpace E]

private lemma deriv_interval {u v : ℝ → ℝ} {a b x : ℝ} {f : ℝ → E}
    (hu : HasDerivAt u a x) (hv : HasDerivAt v b x)
    (hf : ∀ t ∈ uIcc (u x) (v x), ContDiffAt ℝ 0 f t) :
    HasDerivAt (fun y => ∫ t in u y..v y, f t) (b • f (v x) - a • f (u x)) x := by
  have l := hf _ left_mem_uIcc
  have r := hf _ right_mem_uIcc
  have c : ContinuousOn f (uIcc (u x) (v x)) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  exact (intervalIntegral.integral_hasFDerivAt c.intervalIntegrable (meas_cd l)
    (meas_cd r) l.continuousAt r.continuousAt).comp_hasDerivAt x (hu.prodMk hv)

lemma reel_flows (hz : 0 < ρ z)
    (hg : ∀ t ∈ uIcc (anchor w h back z) (ρ z), ContDiffAt ℝ 0 g (atRadius h z t)) :
    Flows h (reel w h back g) z (g z - driftTerm w h back g z) := by
  have d := (deriv_interval (f := fun t => g (atRadius h z t))
    (flow_anchor (w := w) (back := back) (h := h) hz) (flow_ρ hz) (by
      rw [Front.flow_zero]
      exact fun t ht => (hg t ht).comp t
        ((smooth_atRadius hz t).comp t (contDiffAt_const.prodMk contDiffAt_id)))).const_smul h.sign
  rw [Front.flow_zero,show atRadius h z (ρ z) = z from put_s ..,
    smul_sub, mul_smul, smul_smul, ← sq, sign_sq, one_smul,
    smul_smul, ← sq, sign_sq, one_smul] at d
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [flow_move h hz] with t e
  simp only [Pi.smul_apply, reel, atRadius, e.1, e.2.1]

omit [CompleteSpace E] in
lemma Flows.radial (hz : 0 < ρ z) {t : ℝ} (ht : 0 < t) {v : E}
    (hg : Flows h g (atRadius h z t) v) :
    HasDerivAt (fun u => g (atRadius h z u)) (h.sign • v) t := by
  have d := (((hasDerivAt_id' t).sub_const t).const_mul h.sign)
  rw [mul_one] at d
  unfold Flows at hg
  rw [show (0:ℝ) = h.sign * (t - t) by ring] at hg
  refine (hg.scomp t d).congr_of_eventuallyEq (.of_forall fun u => ?_)
  rw [Function.comp_apply,fan_flow]
  have c := rad_bearing h hz
  rw [atRadius, s_put ht.le c, ρ_put ht.le c, bearing_put ht c,
    ← mul_assoc, ← sq, sign_sq, one_mul, add_sub_cancel]
  rfl

lemma reel_eq (hz : 0 < ρ z) {f : X → E}
    (hg : ∀ t ∈ uIcc (anchor w h back z) (ρ z), 0 < t ∧
      ContinuousAt g (atRadius h z t) ∧ Flows h f (atRadius h z t) (g (atRadius h z t))) :
    f z = reel w h back g z + f (basePt w h back z) := by
  rw [← sub_eq_iff_eq_add,reel,← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => f (atRadius h z u)),
    show atRadius h z (ρ z) = z from put_s ..]
  · rfl
  · exact fun t ht => (hg t ht).2.2.radial hz (hg t ht).1
  · exact ContinuousOn.intervalIntegrable fun t ht =>
      (continuousAt_const.smul ((hg t ht).2.1.comp
        (deriv_put_ρ ..).continuousAt)).continuousWithinAt

end

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : Hy P}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {b : Budget} {w σ : Hy ℝ} {h : Hy Half} {z : Hy X}

lemma Looks.of_put {u v : Hy (P → ℝ)} {a : Hy (P → V 3)}
    (hc : Ev (OnCone h w z))
    (he : Ev (put h (u x) (v x) (a x) = z))
    (hp : Ev (∀ᶠ y in 𝓝 x, 0 < v y ∧ rad (a y) = 1))
    (hu : AllJetAt b (d w z) u x) (hv : AllJetAt b (R w z) v x)
    (ha : AllJetAt b 1 a x)
    (ht : AllJetAt b σ (fun y => tran (a y)) x) :
    Looks b w σ z (fun y => put h (u y) (v y) (a y)) x where
  center := he
  space := by simp only [put,sp_tx]; pjet [sign_size h,hv,ha]
  thin := hu.congr (by
    filter_upwards [hc,hp] with i c p
    filter_upwards [p] with y t
    rw [tick_cone c,s_put t.1.le t.2])
  cross := by
    have j : AllJetAt b (σ * R w z) (fun y => tran (sp (put h (u y) (v y) (a y)))) x := by
      simp only [put,sp_tx,tran_smul]
      pjet [sign_size h,hv,ht]
    refine (j.sub (.const j.val)).congr (he.mono fun e => .of_forall fun _ => ?_)
    simp only [tran_sub,e]

lemma jet_soft {u : Hy (P → ℝ)} (hw : Ev (0 < w)) (hu : AllJetAt b (w + |u x|) u x) :
    AllJetAt b (soft w (u x)) (fun y => soft w (u y)) x :=
  jet_sqrt (u := fun y => w ^ 2 + u y ^ 2) (A := (w + |u x|)^2) (by pjet [hw,hu])
    (hw.mono fun h => by positivity) (by ugrow [hw])

lemma thin_toe (b : Budget) (hw : Ev (0 < w)) (hc : Ev (OnCone h w z)) :
    Thin b w (toe w h z) (toe w h) z := by
  have j := jet_soft hw ((thin_s b hw hc).jet.mono (by
    simp only [lens_zero]; ugrow [vert_size hw hc]))
  simp only [lens_zero] at j
  unfold toe
  pjet [j]

lemma thin_anchor (b : Budget) (hw : Ev (0 < w)) (hc : Ev (OnCone h w z)) (back : Bool) :
    Thin b w (anchor w h back z) (anchor w h back) z := by
  cases back
  · exact thin_toe b hw hc
  · change Thin _ _ (ρ z ^ 2) (fun y => ρ y ^ 2) z
    pjet [(reg_ρ b hw hc).thin hw,cone_sizes hw hc]

lemma thin_drift (b : Budget) (hw : Ev (0 < w)) (hc : Ev (OnCone h w z)) (back : Bool) :
    Thin b w (R w z) (drift back) z := by
  cases back
  · exact Seen.zero
  · change Thin _ _ _ (fun y => 2 * ρ y) z
    pjet [(reg_ρ b hw hc).thin hw]

end

namespace House

variable [Zoom]
variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)}
  {D : Hy (Set X)} {S : Hy Co}
variable (p : House β w α D S)
  {h : Hy Half} {z y : Hy X} {t : Hy ℝ}
variable {back : Bool} {σ A : Hy ℝ} {g : Hy (X → E)}

include p

lemma plot_spoke (hz : Ridge w D h z) (hr : Room w D back)
    (hs : Opens (β z) h w z σ) {q : Hy (P → X)}
    (hq : Looks (β z) w σ z q x) {v : Hy (P → ℝ)}
    (ht : Path w h z back (v x)) (hv : AllJetAt (β z) (w + |v x|) v x) :
    Looks (β z) w σ (atRadius h z (v x)) (fun y => atRadius h (q y) (v y)) x := by
  have hw := p.width
  have c := p.spoke hz hr ht
  refine Looks.of_put c.cone (hq.center.mono fun e => by rw [e]; rfl) ?_
    ((hq.normal hz.cone).mono c.cost.2)
    (hv.mono (by ugrow [c.radial,sizes hw (atRadius h z (v x))]))
    (hq.bearing_jet hw hz.cone)
    ((hs.tran_bearing hw hz.cone).plot hw hs.pos hq)
  filter_upwards [(hq.radius hw hz.cone 0).cd,(hv 0).cd,c.pos,hq.center,hz.cone]
    with i rq cv pv e g
  refine (cv.continuousAt.eventually (lt_mem_nhds pv)).and ?_
  have d : 0 < ρ (q x) := by rw [e]; exact g.pos
  exact (rq.continuousAt.eventually (lt_mem_nhds d)).mono fun _ h => rad_bearing _ h

lemma base_pt (hz : Ridge w D h z) (hr : Room w D back) (hs : Opens (β z) h w z σ)
    (hg : ThinAt (β z) w σ A g (basePt w h back z)) :
    ThinAt (β z) w σ A (fun y => g (basePt w h back y)) z := by
  have hw := p.width
  have v := ((thin_anchor (β z) hw hz.cone back).narrow hw hs.upper).jet
  have d := p.plot_spoke hz hr hs (looks_lens hw hs.upper z)
    (by simp only [lens_zero]; exact path_anchor)
    (v.mono (by simp only [lens_zero]; ugrow [hw]))
  simp only [lens_zero] at d
  exact hg.plot hw hs.pos d

lemma thin_reel (hz : Ridge w D h z) (hr : Room w D back) (hs : Opens (β z) h w z σ)
    (hg : ∀ t : Hy ℝ, Path w h z back t →
      ThinAt (β z) w σ (A / t) g (atRadius h z t)) :
    ThinAt (β z) w σ A (reel w h back g) z := by
  have hw := p.width
  have hi : ThinAt (β z) w σ A
      (fun y => ∫ t in anchor w h back y..ρ y, g (atRadius h y t)) z := by
    refine jet_log_integral (u := fun y => anchor w h back ((lens w σ z).go y))
      (v := fun y => ρ ((lens w σ z).go y))
      (f := fun y t => g (atRadius h ((lens w σ z).go y) t))
      hw (show ‖(0:X)‖ ≲[β z] 1 by ugrow []) ?_ ?_ ?_ ?_ ?_
    · simp only [lens_zero]
      exact ((thin_anchor (β z) hw hz.cone back).narrow hw hs.upper).jet.mono (by ugrow [hw])
    · simp only [lens_zero]
      exact ((looks_lens hw hs.upper z).radius hw hz.cone).mono
        (by ugrow [hw,cone_sizes hw hz.cone])
    · simp only [lens_zero]; exact p.log hz.mem (path_anchor.size hw hz hr _)
    · simp only [lens_zero]; exact p.logR hz.mem (by ugrow [cone_sizes hw hz.cone])
    · intro v u hi ht hv
      simp only [lens_zero] at ht
      have c := p.spoke hz hr ht
      exact ((hg _ ht).plot hw hs.pos (p.plot_spoke hz hr hs
        ((looks_lens hw hs.upper z).compose (by exact .of_forall rfl) hi) ht hv)).mono (by
          ugrow [c.radial,sizes hw (atRadius h z (v (0,u)))])
  exact (hi.const_smul (show h.sign ≲[β z] 1 by ugrow [sign_size h])).mono (by ugrow [])

lemma flows_reel [CompleteSpace E] (hz : Ridge w D h z) (hr : Room w D back)
    (hg : ∀ y : Hy X, Ridge w D h y → Ev (ContDiffAt ℝ 0 g y)) :
    Ev (Flows h (reel w h back g) z (g z - driftTerm w h back g z)) := by
  have e : Ev (∀ t ∈ uIcc (anchor w h back z) (ρ z), ContDiffAt ℝ 0 g (atRadius h z t)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => hg _ (p.spoke hz hr ht).toRidge
  exact (hz.cone.and e).mono fun c => reel_flows c.1.pos c.2

end House

/-- Vertical primitive from `s=0`. -/
def loft (h : Half) (g : X → E) : X → E :=
  vprim h (fun _ => 0) g

variable {z : Hy X} {w : Hy ℝ} {h : Hy Half} {back : Bool}

section

lemma smooth_setS {n : ℕ∞ω} {z : X} (h : Half) (hz : 0 < ρ z) (t : ℝ) :
    ContDiffAt ℝ n (Function.uncurry (setS h)) (z,t) :=
  (contDiffAt_snd.add (contDiffAt_const.mul ((smooth_ρ hz).comp (z,t) contDiffAt_fst))).tx
    contDiffAt_fst.sp

variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {u : Hy I}
  {g : Hy (I → X → E)}

lemma arrives_reel (hw : Ev (0 < w)) (hc : Ev (OnCone h w z))
    (hg : ∀ t : Hy ℝ, Path w h z back t → Arrives K g u (atRadius h z t)) :
    Arrives K (fun i => reel w h back (g i)) u z := by
  have a : Arrives K (fun _ => anchor w h back) u z :=
    .fixed fun _ => (hw.and hc).mono fun c => smooth_anchor c.1 c.2.pos
  refine (Arrives.constant h.sign).smul (a.integral (h := fun _ => ρ)
    (r := fun i y => g i (atRadius h y.1 y.2))
    (.fixed fun _ => hc.mono fun c => smooth_ρ c.pos) ?_)
  intro t ht
  exact (Arrives.fixed fun _ => hc.mono fun c => smooth_atRadius c.pos _).andThen (hg t ht)

lemma arrives_loft (hc : Ev (OnCone h w z))
    (hg : ∀ t : Hy ℝ, Ev (|t| ≤ |s h z|) → Arrives K g u (setS h z t)) :
    Arrives K (fun i => loft h (g i)) u z :=
  Arrives.zero.integral (h := fun _ => s h) (r := fun i y => g i (setS h y.1 y.2))
    (.fixed fun _ => hc.mono fun c => smooth_s h c.pos) fun t ht =>
    (Arrives.fixed fun _ => hc.mono fun c => smooth_setS h c.pos _).andThen (hg t (in_span ht))

end

def Mute (g : Hy (X → E)) (z : Hy X) : Prop :=
  Ev (g =ᶠ[𝓝 z] 0)

namespace Mute

variable {f g : Hy (X → E)}

omit [NormedSpace ℝ E] in section

lemma zero : Mute (0 : Hy (X → E)) z := .of_forall (EventuallyEq.refl _ _)

lemma add (hf : Mute f z) (hg : Mute g z) : Mute (f + g) z :=
  (hf.and hg).mono fun e => (e.1.add e.2).trans (by rw [zero_add])

lemma sub (hf : Mute f z) (hg : Mute g z) : Mute (f - g) z :=
  (hf.and hg).mono fun e => (e.1.sub e.2).trans (by rw [sub_self])

end

lemma smul (hf : Mute f z) (a : Hy (X → ℝ)) : Mute (a • f) z :=
  hf.mono fun e => ((EventuallyEq.refl _ _).smul e).trans (.of_forall fun _ => smul_zero _)

lemma seen {b : Budget} {e : Hy Eye} {A : Hy ℝ}
    (hf : Mute f e.z) : Seen b e A f := Seen.zero.congr hf

lemma lin {f : Hy Fabric} (hf : Mute f z) (S : Hy Co) : Mute (Lin S f) z :=
  Lin.silent S hf

end Mute

variable {g : Hy (X → E)}

lemma mute_reel (hw : Ev (0 < w)) (hc : Ev (OnCone h w z))
    (hg : ∀ t : Hy ℝ, Path w h z back t → Mute g (atRadius h z t)) :
    Mute (reel w h back g) z := by
  have e : Ev (∀ t ∈ uIcc (anchor w h back z) (ρ z), g =ᶠ[𝓝 (atRadius h z t)] 0) :=
    ev_forall.mpr fun t => ev_imp.mpr (hg t)
  filter_upwards [e,hw,hc] with i e hw c
  filter_upwards [germ_interval (smooth_anchor (n := 0) hw c.pos).continuousAt
    continuous_ρ.continuousAt (P := fun y t => g (atRadius h y t) = 0)
    (fun t ht => (smooth_atRadius (n := 0) c.pos _).continuousAt.eventually (e t ht))]
    with y h
  rw [reel, intervalIntegral.integral_congr (g := fun _ => 0) h,
      intervalIntegral.integral_zero, smul_zero]; rfl

lemma mute_loft (hg : ∀ t : Hy ℝ, Ev (|t| ≤ |s h z|) → Mute g (setS h z t)) :
    Mute (loft h g) z := by
  have e : Ev (∀ t ∈ uIcc 0 (s h z), g =ᶠ[𝓝 (setS h z t)] 0) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => hg t (in_span ht)
  filter_upwards [e] with i e
  filter_upwards [vertical_path continuousAt_const e] with y h
  rw [loft,vprim,intervalIntegral.integral_congr (g := fun _ => 0) h,
      intervalIntegral.integral_zero]; rfl

lemma House.loft_bound [Zoom] [CompleteSpace E]
    {β : Hy X → Budget} {α : Hy (X → ℝ)} {D : Hy (Set X)} {S : Hy Co}
    (p : House β w α D S) {A : Hy ℝ} (hz : Ev (z ∈ D)) (hc : Ev (OnCone h w z))
    (hg : ∀ t : Hy ℝ, Ev (|t| ≤ |s h z|) →
      Thin (β z) w (A / d w (setS h z t)) g (setS h z t)) :
    Thin (β z) w A (loft h g) z ∧ Ev (pd 0 (loft h g) =ᶠ[𝓝 z] g) := by
  have a : Thin (β z) w A (loft h g) z := thin_vprim_zero p.width (.of_forall one_pos)
    (by ugrow []) hc (p.log_s hz hc) hg
  exact ⟨a,germ_pd_vprim (.of_forall (by intro; exact continuousAt_const))
    (.of_forall (.of_forall fun _ _ => rfl)) (fun t ht => (hg t (in_span ht)).cd p.width 0)
      (a.cd p.width 1)⟩

end

/-!
## Radial TT solve and propagation

On the ridge we can play and read the TT traffic in the fan
using a forward radial primitive as the angle.
In the cone step we solve (up to the affordable `leak`):
take the radial primitive (in the appropriate direction)
of the postmarked source, then play.
Conversely at any constant level (such as level with vertex
improvement one), axial drive for a polarization-correct field
rigidly gives axial estimates on that field.

-/

section

abbrev Pace (β : Budget) (w α : Hy ℝ) (j k : ℕ) (g : Hy Fabric) (z : Hy X) :=
  Thin β w (level w j k z / (R w z * d w z * α^3)) g z

abbrev Volume (β : Budget) (w α : Hy ℝ) (j k : ℕ) (g : Hy Fabric) (z : Hy X) :=
  Polar β w (level w j k z / α) g z

section

variable (w : ℝ) (S : Co) (h : Half)

def gyro : X → ℝ := reel w h false ((fan h).twist S)

def stamp : Fabric → Fabric := (fan h).postmark S (gyro w S h)

def scan : Fabric → Fabric := (fan h).reading S (gyro w S h)

def broadcast : Fabric → Fabric := (fan h).play S (gyro w S h)

/-- Solve TT transport against an external force. -/
def pilot (back : Bool) (g : Fabric) : Fabric :=
  broadcast w S h (reel w h back (stamp w S h g))

def leak (back : Bool) (g : Fabric) : Fabric :=
  (fan h).rate S • broadcast w S h (driftTerm w h back (stamp w S h g))

lemma leak_front (g : Fabric) : leak w S h false g = 0 := by
  funext z
  simp [leak,broadcast,Front.play,driftTerm,drift]

lemma stamp_sub (f g : Fabric) :
    stamp w S h (f-g) = stamp w S h f - stamp w S h g := by
  funext
  simp only [stamp,Front.postmark,Pi.sub_apply,smul_sub,mulVec_sub]

variable {w S h} {z : X}

lemma stamp_leak (hr : (fan h).Ride S z) {back : Bool}
    (e : bearing h (basePt w h back z) = bearing h z)
    (g : Fabric) :
    stamp w S h (leak w S h back g) z = driftTerm w h back (stamp w S h g) z := by
  let d := driftTerm w h back (stamp w S h g)
  have e₁ : (fan h).w (basePt w h back z) = (fan h).w z := e
  calc
    _ = scan w S h (broadcast w S h d) z := by
      rw [stamp, Front.postmark, leak, Pi.smul_apply', smul_smul,
          div_mul_cancel₀ _ hr.rate_pos.ne']; rfl
    _ = tt ((fan h).w z) *ᵥ d z := Front.reading_play hr.unit hr.mass_pos.ne'
    _ = d z := by
      dsimp only [d,driftTerm,stamp,Front.postmark]
      rw [mulVec_smul, mulVec_mulVec, e₁, tt_rot hr.unit]

lemma pilot_exact [Gravity.API] (hr : (fan h).Ride S z) {back : Bool}
    (ha : Flows h (gyro w S h) z ((fan h).twist S z))
    (e : bearing h (basePt w h back z) = bearing h z)
    (g : Fabric)
    (ht : Flows h (reel w h back (stamp w S h g)) z
      (stamp w S h g z - driftTerm w h back (stamp w S h g) z))
    (hd : DifferentiableAt ℝ (pilot w S h back g) z) :
    illuminated h (TOp S (s h) (pilot w S h back g)) z =
      illuminated h (g - leak w S h back g) z := by
  refine hr.solution ha ?_ hd
  change HasDerivAt _ (stamp w S h _ z) _
  rw [stamp_sub, Pi.sub_apply, stamp_leak hr e]
  exact ht

end

/-- Bounds used for the gauge conversion at one point, one aperture. -/
structure Tuned (β : Budget) (w α : Hy ℝ) (S : Hy Co)
    (h : Hy Half) (z : Hy X) : Prop extends Medium β w α S z where
  cone : Ev (OnCone h w z)
  dial : Thin β w 1 (gyro w S h) z

namespace Tuned

variable {β : Budget} {w α : Hy ℝ} {S : Hy Co} {h : Hy Half} {z : Hy X}
  (m : Tuned β w α S h z) {g : Hy Fabric} {σ A : Hy ℝ}
include m

lemma weaken {b : Budget} (e : β ≤ b) : Tuned b w α S h z :=
  ⟨m.toMedium.mono e,m.cone,m.dial.mono_budget e⟩

lemma turn {θ : Hy (X → ℝ)} (ht : Thin β w 1 θ z) :
    Thin β w 1 (fun y => rot ((fan h).w y) (θ y)) z :=
  jet_rot ((reg_bearing β m.width m.cone).thin m.width).jet
    (by simp only [lens_zero]; exact (m.tracks m.cone).mono fun t => t.unit) ht.jet

lemma rate_bound : Thin β w (α^2)⁻¹ ((fan h).rate S) z :=
  Reg.thin (m.fan_cell m.cone).rate.fix m.width

variable (hs : σ ≲[β] 1)
include hs

lemma mass : ThinAt β w σ (α * R w z) ((fan h).mass S) z :=
  (Reg.thin (m.fan_cell m.cone).mass.fix m.width).narrow m.width hs

lemma mark (hg : ThinAt β w σ A g z) :
    ThinAt β w σ (A * α^3 * R w z) (stamp w S h g) z := by
  unfold stamp Front.postmark
  simp only [div_eq_mul_inv]
  pjet [hg,(m.turn m.dial).narrow m.width hs,m.mass hs,
    (Reg.thin (m.fan_cell m.cone).inv_rate.fix m.width).narrow m.width hs]

lemma read (hg : ThinAt β w σ A g z) :
    ThinAt β w σ (A * α * R w z) (scan w S h g) z := by
  unfold scan Front.reading
  pjet [hg,(m.turn m.dial).narrow m.width hs,m.mass hs]

lemma play (hg : ThinAt β w σ A g z) :
    ThinAt β w σ (A / (α * R w z)) (broadcast w S h g) z := by
  unfold broadcast Front.play
  pjet [hg,(m.turn m.dial.neg).narrow m.width hs,
    (Reg.thin (m.fan_cell m.cone).inv_mass.fix m.width).narrow m.width hs]

omit hs in
lemma post {j k : ℕ} (hg : Pace β w α j k g z) :
    Thin β w (level w j k z / d w z) (stamp w S h g) z :=
  (m.mark (by ugrow []) hg).mono (by ugrow [])

end Tuned

namespace House

variable [Zoom] [Calibrated]
variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)}
  {D : Hy (Set X)} {S : Hy Co}
variable (p : House β w α D S)
  {h : Hy Half} {z y : Hy X} {t : Hy ℝ}
include p

lemma twist (hz : Ridge w D h z) : Thin (β z) w (1 / R w z) ((fan h).twist S) z :=
  Reg.thin ((p.medium hz.mem).fan_cell hz.cone).twist.fix p.width

lemma tuned (hz : Ridge w D h z) : Tuned (β z) w (α z) S h z :=
  ⟨p.medium hz.mem,hz.cone,
    p.thin_reel hz room_front (.one _ p.width hz.cone) fun _ ht =>
      let c := p.spoke hz room_front ht
      ((p.twist c.toRidge).mono_budget c.budget).mono (by ugrow [c.radial])⟩

lemma gyro_flow (hz : Ridge w D h z) : Ev (Flows h (gyro w S h) z ((fan h).twist S z)) :=
  (p.flows_reel hz room_front fun _ e => (p.twist e).cd p.width 0).mono fun d => by
    simpa only [driftTerm, drift, ite_eq_right Bool.false_ne_true, zero_smul, sub_zero, gyro] using d

variable {j k : ℕ} {g : Hy Fabric} (hr : Room w D (rearward j k))
  (hg : ∀ y : Hy X, Ridge w D h y → Pace (β y) w (α y) j k g y)

include hr hg

lemma pilot_size (hz : Ridge w D h z) :
    Thin (β z) w (level w j k z / (α z * d w z)) (pilot w S h (rearward j k) g) z := by
  have m := p.tuned hz
  refine (m.play (by ugrow []) (p.thin_reel (A := level w j k z * R w z / d w z)
    hz hr (.one _ p.width hz.cone) ?_)).mono (by ugrow [])
  intro t ht
  have c := p.spoke hz hr ht
  exact (((p.tuned c.toRidge).post (hg _ c.toRidge)).mono_budget c.budget).mono
    (by ugrow [p.level_path j k hz hr ht,c.cost,c.pos])

lemma leak_size (hz : Ridge w D h z) :
    Pace (β z) w (α z) j (k+1) (leak w S h (rearward j k) g) z := by
  by_cases e : j < k
  · simp only [rearward,e,decide_true] at hr ⊢
    have m := p.tuned hz
    have c := p.spoke hz hr path_anchor
    have post := (p.tuned c.toRidge).post (hg _ c.toRidge)
    have d := (thin_drift (β z) p.width hz.cone true).smul (p.base_pt hz hr
      (.one _ p.width hz.cone) (post.mono_budget c.budget))
    exact (m.rate_bound.smul (m.play (by ugrow []) d)).mono
      (by ugrow [p.level_boundary j k e hz hr,c.cost])
  · simp only [rearward,e,decide_false,leak_front]
    exact Seen.zero

lemma pilot_law [Gravity.API] (hz : Ridge w D h z) :
    Ev (illuminated h (TOp S (s h) (pilot w S h (rearward j k) g)) z =
      illuminated h (g - leak w S h (rearward j k) g) z) := by
  filter_upwards [(p.medium hz.mem).ride hz.cone,p.gyro_flow hz,
    (p.spoke hz hr path_anchor).bearing,
    p.flows_reel hz hr (fun _ c => ((p.tuned c).post (hg _ c)).cd p.width 0),
    (p.pilot_size hr hg hz).cd p.width 1] with _ r a e f d
  exact pilot_exact r a e _ f (d.differentiableAt (by simp))

end House

section

variable {w : Hy ℝ} {h : Hy Half} {z : Hy X}

lemma pilot_tt (hc : Ev (OnCone h w z)) (S : Hy Co) (back : Bool) (g : Hy Fabric) :
    Ev (illuminated h (pilot w S h back g) =ᶠ[𝓝 z] pilot w S h back g) := by
  filter_upwards [hc] with i c
  filter_upwards [continuous_ρ.continuousAt.eventually (lt_mem_nhds c.pos)] with y hy
  exact (Front.play_tt ((fan_good h hy).unit.self_of_nhds)).tt_eq

lemma mute_pilot (hw : Ev (0 < w)) (hc : Ev (OnCone h w z)) (S : Hy Co)
    {back : Bool} {g : Hy Fabric}
    (hg : ∀ t : Hy ℝ, Path w h z back t → Mute g (atRadius h z t)) :
    Mute (pilot w S h back g) z := by
  have a : Mute (reel w h back (stamp w S h g)) z := mute_reel hw hc fun t ht =>
    (hg t ht).mono fun e => e.mono fun _ eq => by
      simp only [stamp,Front.postmark,eq,Pi.zero_apply,smul_zero,mulVec_zero]
  exact a.mono fun e => e.mono fun _ eq => by
    simp only [pilot,broadcast,Front.play,eq,Pi.zero_apply,mulVec_zero,smul_zero]

namespace Venue

variable [Zoom]
variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {u : Hy I}
  {D : Hy (I → Set X)} {S : Hy (I → Co)} {f g : Hy (I → Fabric)}
variable {β : Hy X → Budget} {α : Hy (X → ℝ)}
  (v : Venue β w α K D S) (hu : Ev (u ∈ K))

include v hu

lemma ride (hz : Ridge w (D u) h z) :
    RideBoth K (fun _ _ => fan h) (fun i _ => S i) u (0:Hy ℝ) z where
  mem := hu
  ride := (v.medium hu hz.mem).ride hz.cone
  co := .second (v.travel hu hz.mem) _
  w := .second (.fixed fun _ => hz.cone.mono fun c => smooth_bearing h c.pos) _
  phase := .second (.fixed fun _ => hz.cone.mono fun c => smooth_s h c.pos) _
  area := .second (.fixed fun _ => hz.cone.mono fun c => smooth_ρ c.pos) _

variable [Calibrated]

lemma arrives_gyro (hz : Ridge w (D u) h z) :
    Arrives K (fun i => gyro w (S i) h) u z :=
  arrives_reel v.width hz.cone fun _ ht =>
    (v.ride hu ((v.house hu).spoke hz room_front ht).toRidge).twist.fix

lemma arrives_stamp (hz : Ridge w (D u) h z) (hg : Arrives K g u z) :
    Arrives K (fun i => stamp w (S i) h (g i)) u z :=
  ((v.ride hu hz).postmark (.second (v.arrives_gyro hu hz) _) (.second hg _)).fix

lemma arrives_pilot {back : Bool} (hr : Room w (D u) back)
    (hg : ∀ y : Hy X, Ridge w (D u) h y → Arrives K g u y)
    (hz : Ridge w (D u) h z) :
    Arrives K (fun i => pilot w (S i) h back (g i)) u z :=
  ((v.ride hu hz).play (.second (v.arrives_gyro hu hz) _)
    (.second (arrives_reel v.width hz.cone fun _ ht =>
      let c := ((v.house hu).spoke hz hr ht).toRidge
      v.arrives_stamp hu c (hg _ c)) _)).fix

end Venue

end

/-! ## Axial propagation -/

section

variable {β : Budget} {w α A σ : Hy ℝ} {S : Hy Co} {z : Hy X} {h : Hy Half}
  {f : Hy Fabric}

lemma Drive.opening {q a : Prop} (hf : Drive β w α z q a A f)
    (ha : a) (hw : Ev (0 < w)) (hc : Ev (OnCone h w z))
    (hs : Opens β h w z σ) :
    ThinAt β w σ (A * σ^2 / (R w z * d w z * α^3)) (illuminated h f) z := by
  obtain ⟨τ,ht,e,v⟩ := hs.aperture hw hc
  exact ((hf.axis ha hc ht).narrow hw (opens β ht).pos hs.upper v).mono (by ugrow [e])

def beamTip (h : Half) (f : Fabric) : Fabric := illuminated h (pd 0 f)

lemma split_tip (h : Half) (f : Fabric) :
    pd 0 f = beamTip h f + offTT h f := by
  funext x
  simp [beamTip,illuminated,offTT,sub_mulVec]

def script (w : ℝ) (S : Co) (h : Half) (f : Fabric) : Fabric :=
  scan w S h (beamTip h f)

/-- Along-ray derivative of the script. -/
def scriptD (w : ℝ) (S : Co) (h : Half) (f : Fabric) : Fabric :=
  stamp w S h (illuminated h (TOp S (s h) (beamTip h f)))

namespace Tuned

variable (m : Tuned β w α S h z)
include m

lemma tip_tt (f : Hy Fabric) :
    Ev (∀ᶠ y in 𝓝 z, TT (bearing h y) (beamTip h f y)) :=
  (m.near_ride m.cone).mono fun e => e.mono fun _ t => tt_TT t.unit _

lemma tip_germ (f : Hy Fabric) :
    Ev (beamTip h f =ᶠ[𝓝 z] broadcast w S h (script w S h f)) := by
  filter_upwards [m.tip_tt f,m.near_ride m.cone] with i e r
  filter_upwards [e,r] with y e r
  exact ((Front.play_reading r.unit r.mass_pos.ne').trans e.tt_eq).symm

variable (hf : Polar β w (A / α) f z)
include hf

lemma tip_bound : Thin β w (A / α / d w z) (beamTip h f) z :=
  (hf.thin.pd m.width 0).illuminate m.width m.cone

lemma script_bound : Thin β w (A * R w z / d w z) (script w S h f) z :=
  (m.read (by ugrow []) (m.tip_bound hf)).mono (by ugrow [])

variable [Gravity.API]

lemma script_flows (ha : Ev (Flows h (gyro w S h) z ((fan h).twist S z))) :
    Ev (Flows h (script w S h f) z (scriptD w S h f z)) := by
  filter_upwards [ha,m.ride m.cone,m.tip_tt f,(m.tip_bound hf).cd m.width 1] with i a r t d
  have e : scriptD w S h f z = stamp w S h (TOp S (s h) (beamTip h f)) z :=
    r.mark_eq.mpr (tt_TT r.unit _).tt_eq
  rw [e]
  exact r.propagate a (d.differentiableAt (by simp)) t

lemma scriptD_bound [Calibrated] (hd : Drive β w α z False True A (Lin S f))
    (hs : Opens β h w z σ) :
    ThinAt β w σ (A * σ^2 / d w z) (scriptD w S h f) z := by
  have x := hd.opening trivial m.width m.cone hs
  have y := (m.lin_pulse m.cone hf).narrow m.width hs.upper
  refine (m.mark hs.upper (g := illuminated h (TOp S (s h) (beamTip h f))) ((x.sub
    (y.mono (by ugrow [hs.thick,sizes m.width z]))).congr ?_)).mono (by ugrow [])
  exact .of_forall (.of_forall fun _ => (sub_sub_cancel ..).symm)

end Tuned

end

namespace House

variable [Zoom] [Calibrated] [Gravity.API]
variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)}
  {D : Hy (Set X)} {S : Hy Co}
variable (p : House β w α D S)
  {h : Hy Half} {z y : Hy X} {t : Hy ℝ}
variable {f : Hy Fabric} {A σ : Hy ℝ}

include p

omit [Calibrated] [Gravity.API] in
lemma script_primitive (hz : Crest w D h z)
    (hd : ∀ y : Hy X, Ridge w D h y →
      Ev (ContinuousAt (scriptD w S h f) y ∧
        Flows h (script w S h f) y (scriptD w S h f y))) :
    Ev (script w S h f =ᶠ[𝓝 z] fun y =>
      reel w h false (scriptD w S h f) y + script w S h f (basePt w h false y)) := by
  have e : Ev (∀ y ∈ crest w D h, script w S h f y =
      reel w h false (scriptD w S h f) y + script w S h f (basePt w h false y)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun (hy : Crest w D h y) => ?_
    have g : Ev (∀ t ∈ uIcc (anchor w h false y) (ρ y), 0 < t ∧
        ContinuousAt (scriptD w S h f) (atRadius h y t) ∧
        Flows h (script w S h f) (atRadius h y t) (scriptD w S h f (atRadius h y t))) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
        let c := p.spoke hy.ridge room_front ht
        c.pos.and (hd _ c.toRidge)
    exact (hy.cone.and g).mono fun c => reel_eq c.1.pos c.2
  filter_upwards [e,p.crest_nhds hz] with _ e n using mem_of_superset n e

omit [Calibrated] [Gravity.API] in
/-- Along the forward path, we can widen the aperture within
the ratio of the radii (in aperture-squared). -/
lemma widen (hz : Ridge w D h z) (hs : Opens (β z) h w z σ) (ht : Path w h z false t) :
    ∃ τ : Hy ℝ, Opens (β z) h w (atRadius h z t) τ ∧
      σ ≲[β z] τ ∧ τ ^ 2 * t ≲[β z] σ ^ 2 * R w z := by
  let y : Hy X := atRadius h z t
  let τ : Hy ℝ := σ + √(d w y / R w y)
  have c := p.spoke hz room_front ht
  have hτ : Ev (0 < τ) := hs.pos.mono fun h => add_pos_of_pos_of_nonneg h (Real.sqrt_nonneg _)
  have v : σ ≲[β z] τ := by unfold τ; ugrow [hs.pos]
  refine ⟨τ,⟨hτ, ?_, ?_, ?_⟩,v,?_⟩
  · unfold τ; ugrow [hs.upper,sizes p.width y]
  · change d w y ≲[β z] τ ^ 2 * R w y
    unfold τ; ugrow [hs.pos,sizes p.width y]
  · have e : Ev (‖bearing h y - axis‖ = ‖bearing h z - axis‖) :=
      c.bearing.mono fun e => congrArg (fun x => ‖x - axis‖) e
    ugrow [e,hs.axial,v]
  · have e : Ev (t ≤ R w z) := (ht.front hz).mono fun g => g.2.trans (ρ_le_R ..)
    unfold τ y
    ugrow [e,c.radial,c.pos,c.cost,hs.thick]

variable (hf : ∀ y : Hy X, Ev (y ∈ D) →
  Polar (β y) w (A / α y) f y ∧ Drive (β y) w (α y) y False True A (Lin S f))
include hf

lemma script_axis (hz : Crest w D h z) (hs : Opens (β z) h w z σ) :
    ThinAt (β z) w σ (A * σ^2 * R w z / d w z) (script w S h f) z := by
  have r := hz.ridge
  have hw := p.width
  refine ((p.thin_reel r room_front hs ?_).add (p.base_pt r room_front hs ?_)).congr
    (p.script_primitive hz ?_)
  · intro t ht
    obtain ⟨τ,o,v,u⟩ := p.widen r hs ht
    have c := p.spoke r room_front ht
    obtain ⟨a,b⟩ := hf _ c.mem
    have d := ((p.tuned c.toRidge).weaken c.budget).scriptD_bound
      (a.mono_budget c.budget) (b.mono_budget c.budget) o
    exact (d.narrow hw o.pos hs.upper v).mono (by ugrow [c.cost,u,c.pos])
  · have c := p.spoke r room_front path_anchor
    have a := (p.tuned c.toRidge).script_bound (hf _ c.mem).1
    have e : Ev (anchor w h false z = toe w h z) := .of_forall rfl
    exact (Thin.narrow (a.mono_budget c.budget) hw hs.upper).mono
      (by ugrow [e,c.radial,c.cost,toe_sizes hw r.cone,hs.thick])
  · intro y hy
    obtain ⟨a,b⟩ := hf y hy.mem
    have m := p.tuned hy
    have g := Thin.cd (m.scriptD_bound a b (.one _ hw hy.cone)) hw 0
    exact (g.mono fun c => c.continuousAt).and (m.script_flows a (p.gyro_flow hy))

lemma restore_ax (hz : Ev (z ∈ D)) : Ax (β z) w (A / α z) f z := by
  have a := (hf _ hz).1
  have hw := p.width
  refine ⟨a.thin, ?_⟩
  intro h σ hc ho
  have hs := opens (β z) ho
  by_cases e : R w z ≲[β z] d w z
  · exact ((a.thin.pd hw 0).narrow hw hs.upper).mono
      (by ugrow [hs.thick,e,positive_d hw z])
  have c := crest_of_thin hw hz hc (show _ ≺[β z] _ by ugrow [e])
  have m := p.tuned c.ridge
  have j := (m.play hs.upper (p.script_axis hf c hs)).congr (m.tip_germ _)
  exact ((j.mono (by ugrow [])).add (((a.off hc).narrow hw hs.upper).mono
    (by ugrow [hs.thick,sizes hw z]))).congr
      (.of_forall (.of_forall fun _ => congrFun (split_tip h f) _))

end House

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
