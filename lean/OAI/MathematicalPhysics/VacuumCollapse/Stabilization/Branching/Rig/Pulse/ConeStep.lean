module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Pilot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Separator
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

open scoped Names

open_stabilization_methods

/-!
# Cone step and active-direction mask

Improved solving at the cost of a regular source remainder.
The step itself is uniform in the solver domain data; the mask
uses specific beams.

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
## Working on a cone

Assemble two fields (on opposite open crests) after gentle cutoff.
The restriction `Screened` asks the germs to vanish off cones and
in certain quiet directions.

-/

section

section

/-- Cutoff on the crest. -/
def rise (w : ℝ) (h : Half) (z : X) : ℝ :=
  Real.smoothTransition (ρ z / toe w h z - 2)

def flap (w : ℝ) (h : Half) (f : Fabric) : Fabric :=
  rise w h • f

def curtain (w : ℝ) (f : Half → Fabric) : Fabric :=
  flap w .past (f .past) + flap w .future (f .future)

lemma curtain_halves (w : ℝ) (f : Half → Fabric) (h : Half) :
    curtain w f = flap w h (f h) + flap w h.op (f h.op) := by
  cases h
  · rfl
  · exact add_comm ..

lemma transition_jet (b : Budget) (t : Hy ℝ) :
    AllJetAt b 1 Real.smoothTransition t := by
  rcases ev_or.mp (.of_forall (lt_or_ge t 0)) with h|h
  · exact AllJetAt.zero.congr (h.mono fun e =>
      (gt_mem_nhds e).mono fun _ r => Real.smoothTransition.zero_of_nonpos r.le)
  rcases ev_or.mp (.of_forall (lt_or_ge 1 t)) with l|l
  · exact (AllJetAt.const (by show ‖(1:ℝ)‖ ≲[b] 1; ugrow [])).congr (l.mono fun e =>
      (lt_mem_nhds e).mono fun _ r => Real.smoothTransition.one_of_one_le r.le)
  exact .of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiff.contDiffAt)
    (h.and l)

end

variable {w : Hy ℝ} {h : Hy Half} {z : Hy X} {D : Hy (Set X)}

lemma rise_zero (hw : Ev (0 < w)) (hz : Ev (z ∈ D)) (hc : ¬Crest w D h z) :
    Mute (rise w h) z := by
  filter_upwards [hw,hz,ev_not.mpr hc] with i p m n
  have pos : 0 < toe w h z := by unfold toe soft; positivity
  have e : ρ z / toe w h z < 2 :=
    lt_of_le_of_lt ((div_le_one pos).mpr (not_lt.mp fun l => n ⟨m,l⟩)) (by norm_num)
  exact ((continuous_ρ.continuousAt.div (continuous_toe w h).continuousAt pos.ne').eventually
    (gt_mem_nhds e)).mono fun _ l => Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr l.le)

variable {b : Budget} {A : Hy ℝ}

lemma rise_one (hw : Ev (0 < w)) (hc : Ev (OnCone h w z)) (hd : d w z ≺[b] R w z) :
    Ev (rise w h =ᶠ[𝓝 z] 1) := by
  have e : Ev (3 < ρ z / toe w h z ∧ 0 < toe w h z) := by
    rw [ev_and]
    constructor <;> ugrow [toe_sizes hw hc, cone_sizes hw hc,hd]
  exact e.mono fun t => ((continuous_ρ.continuousAt.div
    (continuous_toe w h).continuousAt t.2.ne').eventually (lt_mem_nhds t.1)).mono fun _ l =>
      Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr ((by norm_num : (1:ℝ)+2 ≤ 3).trans l.le))

lemma rise_reg (b : Budget) (hw : Ev (0 < w)) (hc : Ev (OnCone h w z)) :
    Pulse.Reg b w 1 (rise w h) z := by
  by_cases s : R w z ≲[b] d w z
  · have t := (thin_toe b hw hc).reg hw s
    have p := toe_sizes hw hc
    have e : Pulse.Reg b w 1 (fun y => ρ y / toe w h y - 2) z := by
      have c : Ev (toe w h ((disk (R w z) z).go 0) = toe w h z) :=
        .of_forall (congrArg _ ((disk ..).center))
      pjet [reg_ρ b hw hc,t,p,s,c]
    exact e.comp_left (transition_jet b _)
  · exact (Seen.const (by show ‖(1:ℝ)‖ ≲[b] 1; ugrow [])).congr
      (rise_one (z := z) (b := b) hw hc (by ugrow [s]))

lemma Mute.smul_right {p : Hy (X → ℝ)} (hp : Mute p z) (f : Hy Fabric) : Mute (p • f) z :=
  hp.mono fun e => (e.smul (EventuallyEq.refl _ _)).trans (.of_forall fun _ => zero_smul ℝ _)

lemma curtain_deep (hw : Ev (0 < w)) (hc : Ev (OnCone h w z)) (hd : d w z ≺[b] R w z)
    (f : Hy (Half → Fabric)) : Ev (curtain w f =ᶠ[𝓝 z] f h) := by
  have n : ¬Crest w univ h.op z := by
    intro c
    have e := (hc.and c.cone).exists
    rcases e with ⟨i,a,b⟩
    exact (show ∀ h : Half, h ≠ h.op from by intro h; cases h <;> decide) h (a.unique b)
  filter_upwards [rise_one hw hc hd,rise_zero hw (by exact .of_forall trivial) n] with i p v
  rw [curtain_halves _ _ h]
  filter_upwards [p,v] with y p v
  simp [flap,p,v]

section
variable {f : Hy (Half → Fabric)}

lemma curtain_mute (hw : Ev (0 < w)) (hz : Ev (z ∈ D))
    (hf : ∀ h : Hy Half, Crest w D h z → Mute (f h) z) :
    Mute (curtain w f) z := by
  have g (h : Hy Half) : Mute (flap w h (f h)) z := by
    by_cases c : Crest w D h z
    · exact (hf h c).smul _
    · exact (rise_zero hw hz c).smul_right _
  exact (g .past).add (g .future)

lemma curtain_polar (hw : Ev (0 < w)) (hz : Ev (z ∈ D))
    (hf : ∀ h : Hy Half, Crest w D h z → Polar b w A (f h) z) :
    Polar b w A (curtain w f) z := by
  have g (h : Hy Half) : Polar b w A (flap w h (f h)) z := by
    by_cases c : Crest w D h z
    · exact ((hf h c).smul (rise_reg b hw c.cone) hw).mono (by ugrow [])
    · exact Reg.polar ((rise_zero hw hz c).smul_right _).seen hw
  exact (g .past).add (g .future) hw

lemma curtain_thin (hw : Ev (0 < w)) (hz : Ev (z ∈ D))
    (hf : ∀ h : Hy Half, Crest w D h z → Thin b w A (f h) z) :
    Thin b w A (curtain w f) z := by
  have g (h : Hy Half) : Thin b w A (flap w h (f h)) z := by
    by_cases c : Crest w D h z
    · exact (((rise_reg b hw c.cone).thin hw).smul (hf h c)).mono (by ugrow [])
    · exact ((rise_zero hw hz c).smul_right _).seen
  exact (g .past).add (g .future)

end

section

variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {u : Hy I}

lemma Mute.arrives_right {p : Hy (X → ℝ)} (hp : Mute p z)
    (hu : Ev (u ∈ K)) (f : Hy (I → Fabric)) :
    Arrives K (fun i => p • f i) u z := by
  refine Arrives.zero.congr hu ?_
  filter_upwards [hp] with i e
  filter_upwards [tendsto_snd.eventually e] with y s
  rw [Pi.smul_apply',s, Pi.zero_apply, zero_smul]

lemma arrives_curtain (hw : Ev (0 < w)) (hu : Ev (u ∈ K)) (hz : Ev (z ∈ D))
    {f : Hy (I → Half → Fabric)}
    (hf : ∀ h : Hy Half, Crest w D h z → Arrives K (fun i => f i h) u z) :
    Arrives K (fun i => curtain w (f i)) u z := by
  have g (h : Hy Half) : Arrives K (fun i => flap w h (f i h)) u z := by
    by_cases c : Crest w D h z
    · exact (Arrives.fixed ((rise_reg (Budget.poly 0 1) hw c.cone).cd hw)).smul (hf h c)
    · exact (rise_zero hw hz c).arrives_right hu (fun i => f i h)
  exact (g .past).add (g .future)

end

/-! ## Angular restriction

Use `Q` for the quiet set. The field is ongoing only on
the cones and outside `Q`.
-/

def shutter (w : ℝ) (Q : Half → Set (V 3)) (z : X) : Prop :=
  ∀ h, OnCone h w z → bearing h z ∈ Q h

def Shutter (w : Hy ℝ) (Q : Hy (Half → Set (V 3))) (z : Hy X) : Prop :=
  Ev (shutter w Q z)

def Screened (w : Hy ℝ) (D : Hy (Set X)) (Q : Hy (Half → Set (V 3)))
    (g : Hy Fabric) : Prop :=
  ∀ ⦃z : Hy X⦄, Ev (z ∈ D) → Shutter w Q z → Mute g z

variable {Q : Hy (Half → Set (V 3))} {g f : Hy Fabric}

lemma shutter_of (hc : Ev (OnCone h w z)) (hq : Ev (bearing h z ∈ Q h)) :
    Shutter w Q z := by
  filter_upwards [hc,hq] with i c q h t
  rwa [t.unique c]

lemma Shutter.quiet (hs : Shutter w Q z) (hc : Ev (OnCone h w z)) :
    Ev (bearing h z ∈ Q h) :=
  (hs.and hc).mono fun t => t.1 _ t.2

lemma Shutter.move {β : Hy X → Budget} {y : Hy X} (hs : Shutter w Q z)
    (hc : Ev (OnCone h w z)) (v : Visit β w D h z y) :
    Shutter w Q y := by
  apply shutter_of v.cone
  filter_upwards [hs.quiet hc,v.bearing] with _ q e
  rwa [e]

namespace Screened

lemma zero : Screened w D Q 0 :=
  fun _ _ _ => .zero

lemma add (hf : Screened w D Q f) (hg : Screened w D Q g) : Screened w D Q (f+g) :=
  fun _ hz hs => (hf hz hs).add (hg hz hs)

lemma sub (hf : Screened w D Q f) (hg : Screened w D Q g) : Screened w D Q (f-g) :=
  fun _ hz hs => (hf hz hs).sub (hg hz hs)

lemma lin (hf : Screened w D Q f) (S : Hy Co) : Screened w D Q (Lin S f) :=
  fun _ hz hs => (hf hz hs).lin S

lemma smul (hf : Screened w D Q f) (p : Hy (X → ℝ)) : Screened w D Q (p • f) :=
  fun _ hz hs => (hf hz hs).smul p

lemma internally :
    Screened w D Q f ↔ Ev (∀ z ∈ D, shutter w Q z → f =ᶠ[𝓝 z] 0) :=
  ev_forall.trans (forall_congr' fun _ => ev_imp.trans
    (imp_congr_right fun _ => ev_imp)) |>.symm

lemma ongoing (hf : Screened w D Q f) :
    Ev (∀ z ∈ D, f z ≠ 0 → ∃ h, OnCone h w z ∧ bearing h z ∉ Q h) := by
  filter_upwards [internally.mp hf] with _ t z hz e
  by_contra! q
  exact e (t z hz q).self_of_nhds

end Screened

lemma Quiet.shutter [Bench] {p : Hy Plan} {L : ℝ} (hq : Quiet w z p L) :
    Shutter w (p.quiet weak δ L) z := by
  obtain ⟨_,t⟩ := ev_exists.mp hq
  exact shutter_of (ev_and.mp t).1 (ev_and.mp t).2

lemma deep_cone (hw : Ev (0 < w)) (hz : Ev (z ∈ D)) (hd : d w z ≺[b] R w z) :
    ∃ h : Hy Half, Crest w D h z := by
  rcases cone_cases w z with ⟨h,hc⟩ | o
  · exact ⟨h,crest_of_thin hw hz hc hd⟩
  · exfalso; ugrow [hd,off_sizes hw o,sizes hw z]

variable {j k : ℕ} {α : Hy ℝ}

namespace Pace

lemma zero : Pace b w α j k 0 z :=
  (Seen.zero : Seen b _ _ (fun _ => (0:H)))

lemma lower (hf : Pace b w α j k f z) (hw : Ev (0 < w)) {m : ℕ} (hm : m ≤ k) :
    Pace b w α j m f z :=
  hf.mono (by ugrow [level_antitone j k b hw z hm])

lemma up (hf : Pace b w α j k f z) (hw : Ev (0 < w))
    (e : R w z ≲[b] d w z) :
    Pace b w α j (k+1) f z :=
  hf.mono (by ugrow [e,sizes hw z,charge j k w z])

end Pace

namespace Volume

lemma zero (hw : Ev (0 < w)) : Volume b w α j k 0 z :=
  Reg.polar (Seen.zero : Seen b _ _ (fun _ => (0:H))) hw

lemma lower (hf : Volume b w α j k f z) (hw : Ev (0 < w)) {m : ℕ} (hm : m ≤ k) :
    Volume b w α j m f z :=
  hf.mono (by ugrow [level_antitone j k b hw z hm])

lemma lin [Gravity.API] [Calibrated] {S : Hy Co} (hf : Volume b w α j k f z)
    (m : Medium b w α S z) : Pace b w α j k (Lin S f) z :=
  (m.lin_thin hf).mono (by ugrow [])

end Volume

end

/-!
## The cone step

One gain of d/R for linear solving, keeping angular screening.
Crucially, the second part of the step only needs to match the non-TT
part of a defect. At a crest, after the first part, its projection is
paid for by lower-order terms and the possible endpoint leak.
At the end we iterate; the result is used on a source already separated
by a cutoff.

-/

section

section
variable (w : ℝ) (S : Co) (back : Bool) (g : Fabric) (h : Half)

/-- Match TT to leading order. -/
def beamPass : Fabric :=
  loft h (pilot w S h back g)

/-- Residual after the TT pass. -/
def gap : Fabric :=
  g - Lin S (beamPass w S back g h)

def sidePass : Fabric :=
  fun x => sidecar (S x) (bearing h x) *ᵥ g x

def patchPass : Fabric :=
  loft h (loft h (sidePass S g h))

/-- Correct both parts to leading order. -/
def repair : Fabric :=
  beamPass w S back g h - patchPass S (gap w S back g h) h

def step : Fabric :=
  curtain w (repair w S back g)

end

variable [Zoom]

namespace House

variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)}
  {D : Hy (Set X)} {S : Hy Co}
variable (p : House β w α D S)
  {h : Hy Half} {z y : Hy X} {t : Hy ℝ}
variable {j k : ℕ} {g : Hy Fabric}
include p

section
open SmoothBranching.Extensions

variable [Calibrated]
variable (hg : ∀ y : Hy X, Crest w D h y → Pace (β y) w (α y) j k g y)
include hg

lemma side_bound (hz : Crest w D h z) :
    Thin (β z) w (level w j k z / (R w z * d w z * α z)) (sidePass S g h) z := by
  have m := p.medium hz.mem
  unfold sidePass
  pjet [(m.side hz.cone).thin p.width,hg z hz]

lemma loft_side (hz : Crest w D h z) :
    Thin (β z) w (level w j k z / (R w z * α z)) (loft h (sidePass S g h)) z ∧
    Ev (pd 0 (loft h (sidePass S g h)) =ᶠ[𝓝 z] sidePass S g h) :=
  p.loft_bound hz.mem hz.cone fun t ht =>
    let c := p.narrow hz.mem hz.cone ht
    ((p.side_bound hg (p.crest_inner hz ht)).mono_budget c.budget).mono
      (by ugrow [c.radial,c.comp,level_vertical j k (b := β z) p.width hz.cone ht])

lemma patch_bound (hz : Crest w D h z) :
    Thin (β z) w (level w j (k+1) z / α z) (patchPass S g h) z ∧
    Ev (pd 0 (pd 0 (patchPass S g h)) =ᶠ[𝓝 z] sidePass S g h) := by
  obtain ⟨a,e⟩ := p.loft_bound (A := level w j (k+1) z / α z) hz.mem hz.cone fun t ht =>
    let c := p.narrow hz.mem hz.cone ht
    ((p.loft_side hg (p.crest_inner hz ht)).1.mono_budget c.budget).mono
      (by ugrow [c.radial,c.comp,level_vertical j k (b := β z) p.width hz.cone ht,
        charge j k w z,inner_d (β z) p.width hz.cone ht,
        positive_d p.width (setS h z t)])
  exact ⟨a,(e.and (p.loft_side hg hz).2).mono fun e => (e.1.pd 0).trans e.2⟩

lemma patch_volume (hz : Crest w D h z) :
    Volume (β z) w (α z) j k (patchPass S g h) z :=
  Thin.polar_of_gain ((p.patch_bound hg hz).1.mono (by ugrow [charge j k w z])) p.width

lemma patch_gap [Gravity.API] (hz : Crest w D h z)
    (ht : Pace (β z) w (α z) j (k+1) (illuminated h g) z) :
    Pace (β z) w (α z) j (k+1) (g + Lin S (patchPass S g h)) z := by
  obtain ⟨a,e⟩ := p.patch_bound hg hz
  have m := p.medium hz.mem
  refine (ht.add ((m.lin_mild hz.cone a).mono (by ugrow []))).congr ?_
  filter_upwards [e,m.near_ride hz.cone] with _ e r
  filter_upwards [e,r] with y e r
  have c := r.tracks.lead_sidecar
  change lead (S y) (wick (bearing h y)) * sidecar (S y) (bearing h y) = 1 - tt (bearing h y) at c
  rw [Pi.add_apply, e, sidePass, mulVec_mulVec,c,sub_mulVec,one_mulVec,illuminated]
  abel

end

section

variable [Calibrated] (hr : Room w D (rearward j k))
  (hg : ∀ y : Hy X, Ev (y ∈ D) → Pace (β y) w (α y) j k g y)

include hr hg

lemma pass (hz : Crest w D h z) :
    Volume (β z) w (α z) j k (beamPass w S (rearward j k) g h) z ∧
    Ev (illuminated h (pd 0 (beamPass w S (rearward j k) g h))
      =ᶠ[𝓝 z] pilot w S h (rearward j k) g) := by
  obtain ⟨a,e⟩ := p.loft_bound (A := level w j k z / α z) hz.mem hz.cone fun t ht =>
    let c := p.narrow hz.mem hz.cone ht
    ((p.pilot_size hr (fun y d => hg y d.mem)
      (p.crest_inner hz ht).ridge).mono_budget c.budget).mono
        (by ugrow [c.comp,level_vertical j k (b := β z) p.width hz.cone ht])
  unfold beamPass
  have q := pilot_tt hz.cone S (rearward j k) g
  refine ⟨⟨a,?_⟩,?_⟩
  · intro l hl
    refine Seen.zero.congr ?_
    filter_upwards [e,q,hz.cone,hl] with i e q x y
    rw [y.unique x]
    filter_upwards [e,q] with t e q
    rw [illuminated] at q
    rw [offTT,e,sub_mulVec,one_mulVec,q,sub_self]
  · filter_upwards [e,q] with i e q
    filter_upwards [e,q] with t e q
    rw [illuminated,e]
    exact q

variable [Gravity.API]

lemma gap_cost (hz : Crest w D h z) :
    Pace (β z) w (α z) j k (gap w S (rearward j k) g h) z :=
  (hg z hz.mem).sub ((p.pass hr hg hz).1.lin (p.medium hz.mem))

lemma gap_tt (hz : Crest w D h z) :
    Pace (β z) w (α z) j (k+1) (illuminated h (gap w S (rearward j k) g h)) z := by
  obtain ⟨a,e⟩ := p.pass hr hg hz
  have f := p.leak_size hr (fun y d => hg y d.mem) hz.ridge
  have l := (p.medium hz.mem).lin_pulse hz.cone a
  refine ((Thin.illuminate f p.width hz.cone).sub (l.mono
    (by ugrow [charge j k w z,positive_d p.width z]))).congr ?_
  let v := rearward j k
  have n : Ev (∀ y ∈ crest w D h,
      illuminated h (TOp S (s h) (pilot w S h v g)) y =
        illuminated h (g - leak w S h v g) y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun (hy : Crest w D h _) =>
      p.pilot_law hr (fun y d => hg y d.mem) hy.ridge
  filter_upwards [e,n,p.crest_nhds hz] with i e n d
  filter_upwards [e.eventuallyEq_nhds,d] with y e d
  have r := n y d
  have t := top_congr S (s h) e
  rw [illuminated_sub,illuminated,← t] at r
  change illuminated h (TOp S (s h) _) y = _ at r
  rw [gap, illuminated_sub,Pi.sub_apply,Pi.sub_apply,r,Pi.sub_apply]
  abel

lemma repairs (hz : Crest w D h z) :
    Volume (β z) w (α z) j k (repair w S (rearward j k) g h) z ∧
    Pace (β z) w (α z) j (k+1) (g - Lin S (repair w S (rearward j k) g h)) z := by
  have a := (p.pass hr hg hz).1
  have b := p.patch_volume (fun _ => p.gap_cost hr hg) hz
  refine ⟨a.sub b p.width,(p.patch_gap (fun _ => p.gap_cost hr hg)
    hz (p.gap_tt hr hg hz)).congr ?_⟩
  filter_upwards [Lin.sub (p.medium hz.mem).sound (a.thin.cd p.width 2)
    (b.thin.cd p.width 2)] with i e
  filter_upwards [e] with y e
  rw [Pi.sub_apply,repair,e,Pi.sub_apply,sub_sub_eq_add_sub,
    Pi.add_apply,gap, Pi.sub_apply]
  abel

lemma step_cost (hz : Ev (z ∈ D)) :
    Volume (β z) w (α z) j k (step w S (rearward j k) g) z ∧
    Pace (β z) w (α z) j (k+1) (g - Lin S (step w S (rearward j k) g)) z := by
  have a : Volume (β z) w (α z) j k (step w S (rearward j k) g) z :=
    curtain_polar p.width hz fun _ c => (p.repairs hr hg c).1
  refine ⟨a,?_⟩
  by_cases s : R w z ≲[β z] d w z
  · exact Pace.up ((hg z hz).sub (a.lin (p.medium hz))) p.width s
  have e : d w z ≺[β z] R w z := by ugrow [s]
  obtain ⟨h,c⟩ := deep_cone p.width hz e
  refine (p.repairs hr hg c).2.congr ?_
  exact (Lin.congr S (curtain_deep p.width c.cone e (repair w S (rearward j k) g))).mono
    fun he => (EventuallyEq.refl _ _).sub he

end

section

variable {Q : Hy (Half → Set (V 3))}

lemma mute_vertical
    (hg : ∀ y : Hy X, Crest w D h y → Shutter w Q y → Mute g y)
    (hz : Crest w D h z) (hs : Shutter w Q z) : Mute (loft h g) z :=
  mute_loft fun _ ht =>
    hg _ (p.crest_inner hz ht) (hs.move hz.cone (p.narrow hz.mem hz.cone ht).toVisit)

lemma mute_patch
    (hg : ∀ y : Hy X, Crest w D h y → Shutter w Q y → Mute g y)
    (hz : Crest w D h z) (hs : Shutter w Q z) : Mute (patchPass S g h) z := by
  refine p.mute_vertical (fun _ => p.mute_vertical (g := sidePass S g h) ?_) hz hs
  intro y hy s
  filter_upwards [hg y hy s] with i e
  filter_upwards [e] with x e
  rw [sidePass,e,Pi.zero_apply,mulVec_zero]

lemma step_screened {back : Bool} (hr : Room w D back) (hg : Screened w D Q g) :
    Screened w D Q (step w S back g) := by
  intro z hz hs
  refine curtain_mute p.width hz fun h c => ?_
  have f (y : Hy X) (hy : Crest w D h y) (s : Shutter w Q y) :
      Mute (beamPass w S back g h) y :=
    p.mute_vertical (fun _ k t => mute_pilot p.width k.cone S fun _ ht =>
      let d := p.spoke k.ridge hr ht
      hg d.mem (t.move k.cone d.toVisit)) hy s
  exact (f z c hs).sub (p.mute_patch (g := gap w S back g h)
    (fun y k t => (hg k.mem t).sub ((f y k t).lin S)) c hs)

end

end House

namespace Venue

variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {u : Hy I}
  {D : Hy (I → Set X)} {S : Hy (I → Co)} {f g : Hy (I → Fabric)}
variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)} (v : Venue β w α K D S)
variable (hu : Ev (u ∈ K)) {z : Hy X} {h : Hy Half}
include v hu

lemma arrives_loft'
    (hg : ∀ y : Hy X, Crest w (D u) h y → Arrives K g u y)
    (hz : Crest w (D u) h z) : Arrives K (fun i => loft h (g i)) u z :=
  arrives_loft hz.cone fun _ ht => hg _ ((v.house hu).crest_inner hz ht)

lemma arrives_patch
    (hg : ∀ y : Hy X, Crest w (D u) h y → Arrives K g u y)
    (hz : Crest w (D u) h z) :
    Arrives K (fun i => patchPass (S i) (g i) h) u z :=
  v.arrives_loft' hu (fun _ => v.arrives_loft' hu fun y c =>
    ((v.travel hu c.mem).side_map (.fixed fun _ => c.cone.mono fun t => smooth_bearing h t.pos)
      ((v.medium hu c.mem).tracks c.cone)).mv (hg y c)) hz

variable [Calibrated]

lemma arrives_step {back : Bool} (hr : Room w (D u) back)
    (hg : ∀ y : Hy X, Ev (y ∈ D u) → Arrives K g u y) (hz : Ev (z ∈ D u)) :
    Arrives K (fun i => step w (S i) back (g i)) u z := by
  refine arrives_curtain v.width hu hz (f := fun i => repair w (S i) back (g i)) fun h c => ?_
  have b (y : Hy X) (hy : Crest w (D u) h y) :
      Arrives K (fun i => beamPass w (S i) back (g i) h) u y :=
    v.arrives_loft' hu (fun _ e =>
      v.arrives_pilot hu hr (fun y r => hg y r.mem) e.ridge) hy
  exact (b z c).sub (v.arrives_patch hu (g := fun i => gap w (S i) back (g i) h)
    (fun y e => (hg y e.mem).sub ((v.travel hu e.mem).linearize (b y e) hu
      (v.medium hu e.mem).sturdy.det)) c)

end Venue

/-! ## Finite iteration -/

def stairs (w : ℝ) (S : Co) (j : ℕ) (g : Fabric) : ℕ → Fabric
  | 0 => 0
  | k+1 =>
    let f := stairs w S j g k
    f + step w S (rearward j k) (g - Lin S f)

omit [Zoom] in
/-- Use room at iteration length K: we only need it up to K, so for
the curved solve we can take K=j (room is then automatic). -/
lemma Room.shorter {w : Hy ℝ} {D : Hy (Set X)} {j k : ℕ}
    (hr : Room w D (rearward j (k+1))) : Room w D (rearward j k) := by
  simp only [Room, rearward, decide_eq_true_eq] at *
  exact fun h => hr (by omega)

namespace House

variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)}
  {D : Hy (Set X)} {S : Hy Co}
variable (p : House β w α D S)
  {h : Hy Half} {z y : Hy X} {t : Hy ℝ}
variable {g : Hy Fabric} {j k : ℕ} (hr : Room w D (rearward j k))
include p hr

lemma stairs_screened {Q : Hy (Half → Set (V 3))} (hg : Screened w D Q g) :
    Screened w D Q (stairs w S j g k) := by
  induction k with
  | zero => simp only [stairs]; exact .zero
  | succ k ih =>
    have f := ih hr.shorter
    simp only [stairs]
    exact f.add (p.step_screened hr.shorter (hg.sub (f.lin S)))

lemma stairs_cost [Calibrated] [Gravity.API]
    (hg : ∀ y : Hy X, Ev (y ∈ D) → Pace (β y) w (α y) j 0 g y)
    (hz : Ev (z ∈ D)) :
    Volume (β z) w (α z) j 0 (stairs w S j g k) z ∧
      Pace (β z) w (α z) j k (g - Lin S (stairs w S j g k)) z := by
  induction k generalizing z with
  | zero =>
    simp only [stairs,lin_zero,sub_zero]
    exact ⟨.zero p.width,hg _ hz⟩
  | succ k ih =>
    have a := (ih hr.shorter hz).1
    obtain ⟨b,c⟩ := p.step_cost hr.shorter (fun _ hy => (ih hr.shorter hy).2) hz
    simp only [stairs]
    refine ⟨a.add (b.lower p.width (Nat.zero_le k)) p.width,c.congr ?_⟩
    filter_upwards [Lin.add (p.medium hz).sound (a.thin.cd p.width 2) (b.thin.cd p.width 2)]
      with i e
    rw [sub_sub]
    exact (EventuallyEq.refl _ _).sub e

end House

namespace Venue

variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {u : Hy I}
  {D : Hy (I → Set X)} {S : Hy (I → Co)} {f g : Hy (I → Fabric)}
variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)} (v : Venue β w α K D S)
variable [Calibrated]
include v

lemma stairs_travel {j k : ℕ} (hr : ∀ t : Hy I, Ev (t ∈ K) → Room w (D t) (rearward j k))
    (hg : Travels K D g) :
    Travels K D (fun i => stairs w (S i) j (g i) k) := by
  induction k with
  | zero => simp only [stairs]; exact .zero
  | succ k ih =>
    have f := ih fun t e => (hr t e).shorter
    simp only [stairs]
    exact f.add (fun _ e _ => v.arrives_step e (hr _ e).shorter
      (fun _ m => (hg.sub (v.linearize f)) e m))

end Venue

end

/-!
## Angular mask and separation

Given a source, reserve the regular cost in quiet directions.
Separate it into a tower of conic corrections, always actively
avoiding (slightly smaller) quiet sets, plus less singular lees.
Also prepare the selectors for a regular solve.

-/

section

local notation "N" => V 3

section
open scoped SmoothBranching.RealArith

variable (weak : Bool) (δ L M : ℝ) (p : Plan)

/-- Active-direction mask for getting from L to M.
One off quiet L; zero near quiet M. -/
def mask (h : Half) : N → ℝ :=
  Separator.gate ((M-L) * δ / 64) (p.quiet weak δ L h)ᶜ

def selector : Selector
  | .past => mask weak δ L M p .past
  | .future => fun x => 1 - mask weak δ L M p .past x

lemma selector_partition (x : N) :
    selector weak δ L M p .past x + selector weak δ L M p .future x = 1 :=
  add_sub_cancel ..

lemma mask_smooth (h : Half) : ContDiff ℝ ∞ (mask weak δ L M p h) :=
  Separator.gate_smooth ..

lemma selector_smooth (h : Half) : ContDiff ℝ ∞ (selector weak δ L M p h) := by
  cases h
  · exact mask_smooth ..
  · exact contDiff_const.sub (mask_smooth ..)

variable {weak δ L M p} {h : Half} {x : N}

lemma mask_one (M : ℝ) (hx : x ∉ p.quiet weak δ L h) :
    mask weak δ L M p h =ᶠ[𝓝 x] 1 :=
  Separator.gate_one _ hx

lemma mask_zero (hd : 0 < δ) (e : Fades L M) (hx : x ∈ p.quiet weak δ M h) :
    mask weak δ L M p h =ᶠ[𝓝 x] 0 := by
  have hm := sub_pos.mpr e.lt
  refine Separator.gate_zero (by positivity) fun y hy => ?_
  by_contra! u
  refine hy (Plan.margin hx ((rad_le _).trans ?_))
  rw [← dist_eq_norm_sub,dist_comm]
  have t : √((3:ℕ) : ℝ) ≤ 8 := (Real.sqrt_le_iff).mpr (by norm_num)
  exact (mul_le_mul t u.le dist_nonneg (by norm_num)).trans (by rarith)

lemma selector_miss (hd : 0 < δ) (e : Fades L M) (h : Half) :
    Function.support (selector false δ L M p h) ⊆ (p.quiet false δ M h)ᶜ := by
  intro y hy hq
  apply hy
  cases h
  · exact (mask_zero hd e hq).self_of_nhds
  · exact sub_eq_zero.mpr (mask_one M (fun hp => disjoint_left.mp (Plan.opposite hd p)
      (Plan.quiet_mono hd e.zero hp)
      (Plan.quiet_mono hd (e.zero.trans e.lt.le) hq))).self_of_nhds.symm

end

lemma half_cases (h : Hy Half) : Ev (h = .past) ∨ Ev (h = .future) :=
  ev_or.mp (.of_forall (by intro; cases (h : Half) <;> simp))

section

variable [Zoom]

lemma Clear.mono {S S' : Hy (Set N)} {x : Hy N} (c : Clear S x) (e : Ev (S' ⊆ S)) :
    Clear S' x :=
  let ⟨d,v,g⟩ := c
  ⟨d,v,(g.and e).mono fun t => ⟨t.1.1,fun _ hy => t.1.2 _ (t.2 hy)⟩⟩

variable [Bench] [Early] [Brief]
variable {L M : ℝ} {x : Hy N} {p : Hy Plan} {h : Hy Half}

private lemma Fades.cost (e : Fades L M) : 1 ≲[subp] (M-L) * δ := by
  have t : Ev (0 < M-L) := .of_forall (sub_pos.mpr e.lt)
  ugrow [δ_tick,mac_subp,t]

lemma clear_quiet (e : Fades L M) (hx : Ev (x ∈ p.quiet weak δ M h)) :
    Clear (p.quiet weak δ L h)ᶜ x := by
  refine ⟨(M-L)*δ/8, by ugrow [e.cost], ?_⟩
  filter_upwards [δ_pos,hx] with i hd hx
  have t := sub_pos.mpr e.lt
  exact ⟨by positivity,fun y hy _ => le_of_not_ge fun u =>
    hy (Plan.margin hx (by rwa [rad_sub_comm]))⟩

lemma mask_jet (e : Fades L M) (p : Hy Plan) (h : Hy Half) (x : Hy N) :
    AllJetAt subp 1 (mask weak δ L M p h) x :=
  Separator.gate_jet (by ugrow [e.cost]) _ _

lemma selector_selects (e : Fades L M) (p : Hy Plan) :
    Selects (selector weak δ L M p) where
  partition := .of_forall (fun _ _ => selector_partition ..)
  smooth := .of_forall (fun _ => selector_smooth ..)
  jet h x := by
    have v := mask_jet e p .past x
    rcases half_cases h with t|t
    · exact v.congr (t.mono fun t => by rw [t]; exact .rfl)
    · exact ((AllJetAt.const (by show ‖(1:ℝ)‖ ≲[subp] 1; ugrow [])).sub v).congr
        (t.mono fun t => by rw [t]; exact .rfl)

lemma clear_selector {J : ℝ} (e : Fades L M) (e' : Fades M J)
    (hx : Ev (x ∈ p.quiet weak δ J h)) (hw : weak = false) :
    Clear (Function.support (selector weak δ L M p h)) x :=
  (clear_quiet e' hx).mono (δ_pos.mono fun hd => by rw [hw]; exact selector_miss hd e h)

end

/-! ## Skim the active directions -/

section
variable (weak : Bool) (δ L M : ℝ) (p : Plan)

def masked (h : Half) : X → ℝ :=
  fun z => mask weak δ L M p h (bearing h z)

variable (w : ℝ)

/-- Part of a source to treat by cone solving. -/
def skim (g : Fabric) : Fabric :=
  curtain w fun h => masked weak δ L M p h • g

/-- Regular part paid for by quiet estimates. -/
def lees (g : Fabric) : Fabric :=
  g - skim weak δ L M p w g

def rush (S : Co) (j : ℕ) (g : Fabric) : ℕ → Fabric :=
  stairs w S j (skim weak δ L M p w g)

end

section

variable [Bench] {L M : ℝ} {p : Hy Plan} {w : Hy ℝ}
  {h : Hy Half} {z : Hy X}

lemma masked_one (M : ℝ) (hc : Ev (OnCone h w z)) (hq : ¬ Quiet w z p L) :
    Ev (masked weak δ L M p h =ᶠ[𝓝 z] 1) := by
  filter_upwards [hc,ev_not.mpr hq] with i c n
  exact (continuousAt_bearing h c.pos).eventually
    (mask_one (h := h) M (fun q => n ⟨_,c,q⟩))

variable [Brief]

lemma masked_zero (e : Fades L M) (hc : Ev (OnCone h w z))
    (hs : Shutter w (p.quiet weak δ M) z) : Mute (masked weak δ L M p h) z := by
  filter_upwards [hc,hs.quiet hc,δ_pos] with i c q d
  exact (continuousAt_bearing h c.pos).eventually (mask_zero d e q)

variable [Zoom] [Early]

lemma masked_reg (e : Fades L M) (p : Hy Plan)
    {β : Budget} (hb : subp ≤ β) (hw : Ev (0 < w)) (hc : Ev (OnCone h w z)) :
    Pulse.Reg β w 1 (masked weak δ L M p h) z :=
  ((reg_bearing subp hw hc).comp_left (mask_jet e p h _)).mono_budget hb

end

namespace House

variable [Zoom] [Bench] [Brief]
variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)}
  {D : Hy (Set X)} {S : Hy Co}
variable (p : House β w α D S)
  {h : Hy Half} {z y : Hy X} {t : Hy ℝ}
variable {q : Hy Plan} {L M : ℝ} (e : Fades L M) {j k : ℕ} {g : Hy Fabric}
include p e

lemma skim_screened (q : Hy Plan) (g : Hy Fabric) :
    Screened w D (q.quiet weak δ M) (skim weak δ L M q w g) :=
  fun _ hz hs => curtain_mute p.width hz fun _ c => (masked_zero e c.cone hs).smul_right _

lemma rush_screened (hr : Room w D (rearward j k)) (q : Hy Plan) (g : Hy Fabric) :
    Screened w D (q.quiet weak δ M) (rush weak δ L M q w S j g k) :=
  p.stairs_screened hr (p.skim_screened e q g)

variable [Early] {a : Prop}

lemma skim_pace (hz : Ev (z ∈ D)) (hg : Pace (β z) w (α z) j 0 g z) (q : Hy Plan) :
    Pace (β z) w (α z) j 0 (skim weak δ L M q w g) z :=
  curtain_thin p.width hz fun _ c =>
    (((masked_reg e q (p.base z) p.width c.cone).thin p.width).smul hg).mono (by ugrow [])

lemma lees_reg (hz : Ev (z ∈ D))
    (hg : Drive (β z) w (α z) z (Quiet w z q L) a (level w j 0 z) g) :
    Pulse.Reg (β z) w (level w j 0 z / (R w z ^ 2 * α z ^ 3)) (lees weak δ L M q w g) z := by
  by_cases s : R w z ≲[β z] d w z
  · exact (Thin.reg (hg.thin.sub (p.skim_pace e hz hg.thin q)) p.width s).mono (by ugrow [s])
  have t : d w z ≺[β z] R w z := by ugrow [s]
  obtain ⟨h,c⟩ := deep_cone p.width hz t
  have v : Ev (skim weak δ L M q w g =ᶠ[𝓝 z] masked weak δ L M q h • g) :=
    curtain_deep p.width c.cone t _
  by_cases f : Quiet w z q L
  · have b := hg.quiet f
    exact b.sub ((((masked_reg e q (p.base z) p.width c.cone).smul b).congr v).mono (by ugrow []))
  · refine Seen.zero.congr ?_
    filter_upwards [v,masked_one M c.cone f] with i v m
    filter_upwards [v,m] with y v m
    rw [lees,Pi.sub_apply,v,Pi.smul_apply',m, Pi.one_apply,one_smul,sub_self]

variable [Gravity.API] [Calibrated]

lemma rush_cost (hr : Room w D (rearward j k)) (q : Hy Plan)
    (hg : ∀ y : Hy X, Ev (y ∈ D) → Pace (β y) w (α y) j 0 g y) (hz : Ev (z ∈ D)) :
    Signal (β z) w (α z) z (Quiet w z q M) False (level w j 0 z)
      (rush weak δ L M q w S j g k) ∧
    Pace (β z) w (α z) j k
      (skim weak δ L M q w g - Lin S (rush weak δ L M q w S j g k)) z := by
  obtain ⟨b,c⟩ := p.stairs_cost hr (fun y hy => p.skim_pace e hy (hg y hy) q) hz
  exact ⟨⟨b, fun qt => (p.rush_screened e hr q g hz qt.shutter).seen, False.elim⟩, c⟩

end House

section

variable {I : Type} [TopologicalSpace I] {K : Hy (Set I)} {u : Hy I}
  {D : Hy (I → Set X)} {S : Hy (I → Co)} {f g : Hy (I → Fabric)}
variable {β : Hy X → Budget} {w : Hy ℝ} {α : Hy (X → ℝ)}
variable {q : Hy (I → Plan)}

lemma Steady.map {J : Type*} (hq : Steady K q) (F : Hy (Plan → J)) :
    Ev (∀ t ∈ K, ∀ᶠ s in 𝓝[K] t, F (q s) = F (q t)) :=
  hq.mono fun h _ e => (h _ e).mono fun _ i => congrArg F i

variable [Bench]

lemma Steady.arrives_masked (hq : Steady K q) (L M : ℝ) (hu : Ev (u ∈ K))
    {h : Hy Half} {z : Hy X} (hc : Ev (OnCone h w z)) :
    Arrives K (fun i => masked weak δ L M (q i) h) u z := by
  refine (Arrives.fixed (v := masked weak δ L M (q u) h) fun n =>
    hc.mono fun c => (contDiffAt_infty.mp (mask_smooth ..).contDiffAt n).comp _
      (smooth_bearing h c.pos)).congr hu ?_
  filter_upwards [hq,hu] with _ e k
  filter_upwards [tendsto_fst.eventually (e _ k)] with y e using (by rw [e])

lemma skim_travel (L M : ℝ) (hw : Ev (0 < w)) (hq : Steady K q) (hg : Travels K D g) :
    Travels K D (fun i => skim weak δ L M (q i) w (g i)) :=
  fun _ hu _ hz => arrives_curtain hw hu hz fun _ c =>
    (hq.arrives_masked L M hu c.cone).smul (hg hu hz)

lemma Venue.rush_travel [Zoom] [Calibrated] (v : Venue β w α K D S)
    (L M : ℝ) {j k : ℕ} (hr : ∀ t : Hy I, Ev (t ∈ K) → Room w (D t) (rearward j k))
    (hq : Steady K q) (hg : Travels K D g) :
    Travels K D (fun i => rush weak δ L M (q i) w (S i) j (g i) k) :=
  v.stairs_travel hr (skim_travel L M v.width hq hg)

end

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
