module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Route
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Skein.RoutePacket -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicVoiceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondTailTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailRigTail

-- internal

/-!
# Exterior packet propagation

Incoming: phase either retarded or cut data; amplitude retarded
after subtracting prescribed incident lead. The past-ray dependence
of retarded solutions gives support and the echo conditions.

Outgoing: regular compact integral in ray coordinates. Also outgoing
homogeneous corrections can be sent through the wider width.

Then use the packet sewing of RoutePacket. Definitions: Route. Public
results in final section. Hypotheses prefixed with underscores are retained
to indicate the intended context (the solvers are more general).

* W: widest packets, for geometry.
* U: full working width, e.g., all required estimates, seed and
  correction amplitudes. V: estimates after one use of a leg solver,
  before sewing restores them through U. J: guaranteed equation width.
* `out_phase` + `in_phase` + packet sewing → `Play.phase`.
* `out_amp` + `in_amp`: the two legs.
* `sew_amp`: final amplitude leg assembly (all cases); e.g., sewing
  of the above pair gives `Track.Fits.wave`.
* `vertex_arc`: leg verification for the other cases, seed (`melody`)
  and outgoing correction (`send`), using direct vertex propagation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

noncomputable section

-- begin internal

section
namespace Skein

open Gauge
open Veil ER Set Filter Topology
open Corner hiding Pt
open scoped Matrix Matrix.Norms.Elementwise Accelerate
open Job.Venue

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
variable {i : j.Id} {x p : Pt} {b w : ℝ}
variable {t : ℝ} {B : Branch}

local notation "W" => (32*j.w)
local notation "β" => (j.beam i)
local notation "γ" => Axis.fire (Beam.a (j.beam i)) j.G

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Scale} {late : Bool}

local notation "U" => (4*j.w)
local notation "V" => (3.9*j.w)
local notation "J" => (2*j.w)

-- Uniform Ready and normed-space hypotheses.

set_option linter.unusedSectionVars false

/-! ## Implementation
### Equations and linearity on the packet

`At`: event in the wide packet, reference coordinates.
-/

lemma gradEq {f g : Pt → E} (h : JEq p ⊤ f g) :
    grad4 f p = grad4 g p := funext fun k => h.jets [k] le_top

lemma phaseEq {f g : ScalF} (h : JEq p ⊤ f g) :
    eOp j i f p = eOp j i g p := by rw [eOp, eOp, gradEq h]

lemma ampEq {f g : Pt → Ten ℂ} (h : JEq p ⊤ f g) :
    aOp j i f p = aOp j i g p := by
  unfold aOp Frozen.cfront; rw [gradEq h, h.value]

lemma spool_add (z y : Ten ℂ) : spool i x t (z+y) = spool i x t z + spool i x t y := by
  simp [spool, Matrix.mulVec_add]

lemma feed_zero : feed i x t 0 = 0 := by simp [feed, spool]

lemma feed_add (z y : Ten ℂ) : feed i x t (z+y) = feed i x t z + feed i x t y := by
  simp [feed, spool_add]

namespace At
variable (h : At v i p)
include h

lemma ampDeriv {f : Pt → Ten ℂ} (hf : CAt ⊤ f p) :
    HasDerivAt (fun u => spool i ((β).dec p) u (f (γ ((β).dec p) u)))
      (feed i ((β).dec p) (p 0) (aOp j i f p)) (p 0) := by
  simpa only [h.back] using h.onRay.chain_amp h.ne (f := f)
    (by rw [h.back]; exact hf.lower le_top)

lemma ampAdd {f g : Pt → Ten ℂ} (hf : CAt ⊤ f p) (hg : CAt ⊤ g p) :
    aOp j i (f+g) p = aOp j i f p + aOp j i g p := by
  apply h.onRay.feed_inj h.ne
  rw [feed_add]
  refine (h.ampDeriv (f := f+g) (hf.add hg)).unique ?_
  simp only [Pi.add_apply, spool_add]
  exact (h.ampDeriv hf).add (h.ampDeriv hg)

lemma ampZero : aOp j i 0 p = 0 := by
  have e := h.ampAdd (f := 0) (g := 0) contDiffAt_const contDiffAt_const
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

lemma ampLeft {f : Pt → Ten ℂ} (hf : CAt ⊤ f p)
    (hz : ∀ u ≤ p 0, f (γ ((β).dec p) u) = 0) :
    aOp j i f p = 0 := by
  apply h.onRay.feed_inj h.ne
  rw [feed_zero]
  refine (uniqueDiffWithinAt_Iic _).eq_deriv _ (h.ampDeriv hf).hasDerivWithinAt ?_
  apply (hasDerivWithinAt_const _ _ (0 : Ten ℂ)).congr_of_mem
  · intro u hu; simp [hz u hu, spool]
  · simp

lemma decGerm : ∀ᶠ u in 𝓝 (p 0), (β).dec (γ ((β).dec p) u) = (β).dec p :=
  ((continuousAt_const.prodMk continuousAt_id).eventually
    (h.onRay.decodes h.ne).forward).mono fun _ e => e h.lab.1

end At

lemma now_mono (n : ℤ) : Monotone (j.now n) := fun _ _ he => by unfold Job.now; gcongr

namespace Play
variable (h : Play v)
include h

lemma jv : J ∈ Ioo 0 V := by constructor <;> linarith only [h.pos]
lemma vu : V ≤ U := by linarith only [h.pos]
lemma uw : U < W := by linarith only [h.pos]
lemma vw : V < W := h.vu.trans_lt h.uw

end Play

/-! ### The regular outgoing leg

An ordinary bounded interval of integration in ray coordinates.
For estimates we write this over a fixed parameter interval.
-/

local notation "τ" => cutTime v i Branch.outgoing

lemma Play.segment_leg (h : Play v) (hw : w ≤ W)
    (hp : p ∈ leg v i .outgoing w) (ht : t ∈ uIcc τ (p 0)) :
    γ ((β).dec p) t ∈ leg v i .outgoing w ∧ (β).dec (γ ((β).dec p) t) = (β).dec p ∧ t ≤ p 0 := by
  have a := h.atBand hw hp.1
  have g := a.onRay.segment (h.cut_on .outgoing a.lab) ht
  rw [uIcc_of_le (a.late hp.2)] at ht
  have l := h.fire_leg (B := .outgoing) hw (a.label_of hp.1) ht.1 g.end_le g.arena
  exact ⟨l, (h.atBand hw l.1).decodes a.lab (by rw [Axis.fire_time]), ht.2⟩

def pour (v : j.Venue) (f : Tag j E) : Tag j E := fun k n y =>
  ∫ u in v.cutTime k .outgoing..y 0,
    f k n ((j.beam k).a.fire j.G ((j.beam k).dec y) u)

lemma Play.pour_deriv [CompleteSpace E] (h : Play v) (hw : w ≤ W)
    (f : Tag j E) (hp : p ∈ leg v i .outgoing w) (n : ℤ) (hf : COn ⊤ (f i n) (leg v i .outgoing w)) :
    HasDerivAt (pour v f i n ∘ γ ((β).dec p)) (f i n p) (p 0) := by
  have a := h.atBand hw hp.1
  let g := f i n ∘ γ ((β).dec p)
  have s (u) (hu : u ∈ uIcc τ (p 0)) : CAt ⊤ g u :=
    (CAt.thenPost (contDiffAt_const.prodMk contDiffAt_id)
      (a.onRay.segment (h.cut_on .outgoing a.lab) hu).ray_reg).thenPost
        (hf _ (h.segment_leg hw hp hu).1)
  rw [show f i n p = g (p 0) by simp [g, a.back]]
  apply (integral_hasDerivAt s).congr_of_eventuallyEq
  filter_upwards [a.decGerm] with u e
  rw [Function.comp_apply, pour, Axis.fire_time, e]
  rfl

lemma silk_integral [CompleteSpace E] (G : Gauge) (x : ℋ Pt)
    (f : ℋ (Pt → ℝ → E)) (hf : ∀ u : ℋ ℝ, Ev (u ∈ uIcc (0 : ℝ) 1) →
      Silk G (Function.uncurry f) (x, u)) :
    Silk G (fun y => ∫ u in (0 : ℝ)..1, f y u) x := by
  constructor
  · exact (sym_intervalIntegral (f := f) (fun u hu => (hf u hu).sym.uc)
      (fun u hu => Sym.comp (f := fun y => (y, u)) (hf u hu).sym
        (Drift.id.prodMk (Drift.const _)).fits_one)).mono
        (by simp only [sub_zero, mul_one]; exact Dom.refl)
  · have s : Ev (∀ u ∈ uIcc (0 : ℝ) 1, CAt ⊤ (Function.uncurry f) (x, u)) :=
      Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => (hf u hu).smooth
    exact s.mono fun h => cAt_intervalIntegral h

lemma plays.add {f g : Tag j E} (hf : plays v B late w f) (hg : plays v B late w g) :
    plays v B late w (f+g) :=
  fun _ _ hx =>
    ⟨fun l n e => by simp [(hf _ _ hx).before l n e, (hg _ _ hx).before l n e],
      fun l n => congrArg₂ (·+·) ((hf _ _ hx).again l n) ((hg _ _ hx).again l n)⟩

/-- Outgoing tag with unit estimates, smoothness, echo condition. -/
structure Plume (v : j.Venue) (K : Scale) (late : Bool) (w : ℝ)
    (f : ℋ (Tag j E)) : Prop where
  beat : Ev (plays v .outgoing late w f)
  silk (k : j.Id) (n : ℋ ℤ) (y : ℋ Pt) (_ : Ev (y ∈ leg v k .outgoing w)) :
    Silk K.g (f k n) y

namespace Plume
variable {f g : ℋ (Tag j E)}

lemma proper (hf : Plume v K late w f) : Ev (Proper v .outgoing late w f) := by
  evt [tag_smooth hf.silk, hf.beat] with a b
  exact ⟨a, b⟩

lemma unit (hf : Plume v K late w f) : OutUnit v K w f :=
  fun _ _ _ hy => (hf.silk _ _ _ hy).sym

lemma add (hf : Plume v K late w f) (hg : Plume v K late w g) :
    Plume v K late w (f + g) where
  silk _ _ _ hy := (hf.silk _ _ _ hy).add (hg.silk _ _ _ hy)
  beat := by
    evt [hf.beat, hg.beat] with a b
    exact a.add b

lemma narrow {u : ℝ} (hf : Plume v K late w f) (hu : u ≤ w) :
    Plume v K late u f :=
  ⟨hf.beat.mono fun h _ _ hy => h _ _ (leg_mono hu hy),
    fun _ _ _ hy => hf.silk _ _ _ (hy.mono fun g => leg_mono hu g)⟩

end Plume

namespace Play
variable (h : Play v) (hw : w ≤ 32*j.w)
include h hw

lemma silk_pour [CompleteSpace E] {f : ℋ (Tag j E)} (hf : Plume v K late w f)
    (n : ℋ ℤ) (y : ℋ Pt) (hy : Ev (y ∈ leg v i .outgoing w)) :
    Silk K.g (pour v f i n) y := by
  let d := fun y : Pt => y 0 - τ
  have ds (p) : CAt ⊤ d p := (contDiffAt_pi.mp contDiffAt_id 0).sub contDiffAt_const
  let P := fun y u => γ ((β).dec y) (d y * u + τ)
  let D := leg v i .outgoing w ×ˢ uIcc (0 : ℝ) 1
  have reg : ∀ z ∈ D, P z.1 z.2 ∈ leg v i .outgoing w ∧ CAt ⊤ (Function.uncurry P) z := by
    rintro ⟨p, u⟩ ⟨hp, hu⟩
    have a := h.atBand hw hp.1
    have ht : d p * u + τ ∈ uIcc τ (p 0) := by
      simpa only [image_const_mul_uIcc, image_add_const_uIcc, mul_zero, mul_one, zero_add,
        d, sub_add_cancel] using mem_image_of_mem (· + τ) (mem_image_of_mem (d p * ·) hu)
    refine ⟨(h.segment_leg hw hp ht).1, ?_⟩
    exact CAt.thenPost
      (a.dec_reg.fst'.prodMk (((ds p).fst'.mul contDiffAt_snd).add contDiffAt_const))
      (a.onRay.segment (h.cut_on .outgoing a.lab) ht).ray_reg

  have c := h.leg_compact hw i
  refine ((Silk.fixed (Safe.of_compact c hy) (fun p _ => ds p)).smul
    (silk_integral K.g y (fun y u => f i n (P y u)) ?_)).congr ?_
  · intro u hu
    have z : Ev ((y, u) ∈ D) := by evt [hy, hu]; exact ⟨hy, hu⟩
    exact (Silk.fixed (Safe.of_compact (c.prod isCompact_uIcc) z)
      (fun _ e => (reg _ e).2)).chain (hf.silk i n _ (z.mono fun e => (reg _ e).1))
  · evt []
    refine .of_forall fun p => ?_
    simpa [d, P, pour] using (intervalIntegral.smul_integral_comp_mul_add
      (a := 0) (b := 1) (fun t => f i n (γ ((β).dec p) t)) (d p) τ).symm

lemma pour_zero (f : Tag j E) (hp : p ∈ leg v i .outgoing w) (n : ℤ)
    (hz : ∀ q ∈ leg v i .outgoing w, (β).dec q = (β).dec p → q 0 ≤ p 0 → f i n q = 0) :
    pour v f i n p = 0 := by
  rw [pour, intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro u hu
    obtain ⟨a, b, c⟩ := h.segment_leg hw hp hu
    exact hz _ a b (by rw [Axis.fire_time]; exact c)

lemma plume_pour [CompleteSpace E] {f : ℋ (Tag j E)} (hf : Plume v K late w f) :
    Plume v K late w (pour v f) where
  silk _ := h.silk_pour hw hf
  beat := by
    evt [hf.beat] with beat
    intro k p hp
    constructor
    · intro l n e
      exact h.pour_zero hw f hp n fun q hq _ t => (beat k _ hq).before l n ((now_mono n t).trans e)
    · intro l n
      exact intervalIntegral.integral_congr fun u hu =>
        (beat k _ (h.segment_leg hw hp hu).1).again l n

lemma trim_pour {f : ℋ (Tag j E)} (hf : Trim v .outgoing b w f) :
    Trim v .outgoing b w (pour v f) := by
  intro a ha
  evt [hf _ ha] with hf
  intro k n p hp no
  exact h.pour_zero hw f hp n fun q hq eq _ => hf k n q hq (eq.symm ▸ no)

lemma plume_tag {g : ℋ (Pt → E)} (hg : Idle v K late g) :
    Plume v K late w (tag j g) where
  beat := hg.beat.mono fun e => h.tag_play e
  silk k n y hy := by
    obtain ⟨_, p, c⟩ := exists_cv_mem (h.leg_compact hw k) hy
    refine ⟨h.awake hg (hy.mono fun e => e.1.1) p.1.1 c n, ?_⟩
    evt [hg.smooth, hy] with s hy
    exact (s _ ((v.echo_exterior h.deck n).mpr hy.1.1)).chain (j.echo_reg n y)

end Play

def dec (f : Tag j E) : Tag j E := fun k n => f k n ∘ (j.beam k).dec

namespace Play
variable (h : Play v)
include h

lemma dec_silk {f : ℋ (Tag j E)} (hf : Tag.Good K late f)
    {r : Set Pt} (hc : IsCompact r) (hs : r ⊆ v.band i U)
    (n : ℋ ℤ) (y : ℋ Pt) (hy : Ev (y ∈ r)) :
    Silk K.g (dec f i n) y :=
  (Silk.fixed (Safe.of_compact hc hy) fun _ e =>
    (h.atBand h.four (hs e)).dec_reg).chain
      (tag_silk hf i n _ (hy.mono fun e => (h.atBand h.four (hs e)).label_of (hs e)))

lemma plume_dec (hl : late = true → v.Seams)
    {f : ℋ (Tag j E)} (hf : Tag.Good K late f) : Plume v K late U (dec f) where
  silk k := h.dec_silk hf (h.leg_compact h.four k) inter_subset_left
  beat := by
    evt [hf.beat] with b
    intro k p hp
    have lab := (h.atBand h.four hp.1).label_of hp.1
    constructor
    · intro l n e
      specialize b k n; rw [ite_eq_left l] at b
      exact b (h.early_out (hl l) (leg_mono h.four hp) n e) lab
    · intro l n
      specialize b k n; rw [ite_eq_right (by simp [l])] at b
      exact b lab

lemma trim_dec {f : ℋ (Tag j E)} (ht : Tag.Tight v b f) :
    Trim v .outgoing b U (dec f) :=
  fun a ha => (ht a ha).mono fun h' k n _ hp no =>
    not_ne_iff.mp (mt (h' k n _ ((h.atBand h.four hp.1).label_of hp.1)) no)

end Play

/-! ### Integrating factors

`twist` applies pointwise factors to leg fields (tags).
* `kick`: phase RHS → derivative along rays.
* `pull`: amplitude RHS → derivative along rays in the vertex
  frame.
* `push`: from vertex frame to actual amplitude (`spin`).
-/

def twist (m : j.Id → Pt → E → E) (f : Tag j E) : Tag j E :=
  fun k n p => m k p (f k n p)

lemma twist_beat (m : j.Id → Pt → E → E) (hm : ∀ k p, m k p 0 = 0)
    {f : Tag j E} (hf : plays v B late w f) : plays v B late w (twist m f) :=
  fun k p hp => ⟨fun l n e => by rw [twist, (hf k p hp).before l n e, hm],
    fun l n => congrArg (m k p) ((hf k p hp).again l n)⟩

lemma Trim.twist (m : j.Id → Pt → E → E) (hm : ∀ k p, m k p 0 = 0)
    {f : ℋ (Tag j E)} (hf : Trim v B b w f) :
    Trim v B b w (twist m f) :=
  fun a ha => (hf a ha).mono fun h k n p hp no =>
    (congrArg (m k p) (h k n p hp no)).trans (hm k p)

section
variable (i p)

def factor (l : ℕ) := ((rhoD i ((β).dec p) (p 0))^l * (2 * nu i ((β).dec p) (p 0)))⁻¹
def kick (z : ℝ) := factor i p 1 * z
def push := spin i ((β).dec p) (p 0)
def pull := feed i ((β).dec p) (p 0)
def span := p 0 - (β).dec p 0
def prop := Conic.RC (β).a j.base.ice j.base.pull ((β).dec p) (p 0)

end

lemma push_zero (k : j.Id) (p : Pt) : push k p 0 = 0 := by simp [push, spin]
lemma pull_zero (k : j.Id) (p : Pt) : pull k p 0 = 0 := feed_zero

namespace At
variable (h : At v i p)
include h

lemma coord : CAt ⊤ (fun q => ((β).dec q, q 0)) p :=
  h.dec_reg.prodMk (contDiffAt_pi.mp contDiffAt_id 0)

lemma factor_reg (l : ℕ) : CAt ⊤ (fun q => factor i q l) p := by
  exact (((h.coord.thenPost h.onRay.det_reg).pow l).mul
    (contDiffAt_const.mul (h.coord.thenPost h.onRay.normal_reg))).inv
    (mul_ne_zero (pow_ne_zero _ h.onRay.det) (mul_ne_zero two_ne_zero h.onRay.normal))

lemma span_reg : CAt ⊤ (span i) p :=
  (contDiffAt_pi.mp contDiffAt_id 0).sub (contDiffAt_pi.mp h.dec_reg 0)

lemma span_inv : CAt ⊤ (fun y => (span i y)⁻¹) p :=
  h.span_reg.inv (sub_ne_zero.mpr h.ne)

lemma prop_reg : CAt ⊤ (prop i) p := h.coord.thenPost h.onRay.good.smoothC
lemma prop_inv : CAt ⊤ (fun y => (prop i y)⁻¹) p :=
  h.coord.thenPost h.onRay.good.smoothInvC

end At

namespace Play
variable (h : Play v) (hw : w ≤ 32*j.w)
include h hw

lemma outSilk (K : Scale) {y : ℋ Pt} (hy : Ev (y ∈ leg v i .outgoing w))
    {f : Pt → E} (hf : ∀ p, At v i p → CAt ⊤ f p) :
    Silk K.g f y :=
  Silk.fixed (Safe.of_compact (h.leg_compact hw i) hy) fun p hp =>
    hf p (h.atBand hw hp.1)

lemma plume_kick {f : ℋ (Tag j ℝ)} (hf : Plume v K late w f) :
    Plume v K late w (twist kick f) where
  beat := hf.beat.mono fun b => twist_beat kick (fun _ _ => mul_zero _) b
  silk k n _ hy := (h.outSilk hw K hy (fun _ e => e.factor_reg 1)).smul (hf.silk k n _ hy)

lemma plume_push {f : ℋ (Tag j (Ten ℂ))} (hf : Plume v K late w f) :
    Plume v K late w (twist push f) where
  beat := hf.beat.mono fun b => twist_beat push push_zero b
  silk k n _ hy :=
    (h.outSilk hw K hy (fun _ e => e.span_inv)).smul
      ((h.outSilk hw K hy (fun _ e => e.prop_reg)).mv (hf.silk k n _ hy))

lemma plume_pull {f : ℋ (Tag j (Ten ℂ))} (hf : Plume v K late w f) :
    Plume v K late w (twist pull f) where
  beat := hf.beat.mono fun b => twist_beat pull pull_zero b
  silk k n _ hy := without_expected_type
    (h.outSilk hw K hy (fun _ e => e.factor_reg 3)).smul
      ((h.outSilk hw K hy (fun _ e => e.span_reg)).smul
        ((h.outSilk hw K hy (fun _ e => e.prop_inv)).mv (hf.silk k n _ hy)))

end Play

namespace At
variable (h : At v i p)
include h

lemma push_solve (f : Tag j (Ten ℂ)) (n : ℤ)
    (s : CAt ⊤ (twist push f i n) p) (g : Ten ℂ)
    (d : HasDerivAt (f i n ∘ γ ((β).dec p)) (pull i p g) (p 0)) :
    aOp j i (twist push f i n) p = g := by
  apply h.onRay.feed_inj h.ne
  refine (h.ampDeriv s).unique (d.congr_of_eventuallyEq ?_)
  filter_upwards [h.decGerm, h.onRay.undo_germ h.ne] with u e undo
  rw [twist, push, e, Axis.fire_time, undo]
  rfl

lemma kick_solve {f : ScalF} (s : CAt ⊤ f p) (g : ℝ)
    (d : HasDerivAt (f ∘ γ ((β).dec p)) (kick i p g) (p 0)) : eOp j i f p = g := by
  have e := (h.onRay.chain_phase h.ne (f := f)
    (by rw [h.back]; exact s.lower le_top)).unique d
  rw [kick, factor, h.back, pow_one] at e
  exact mul_left_cancel₀ (by simp [h.onRay.det, h.onRay.normal]) e

lemma dec_deriv (f : Tag j E) (n : ℤ) :
    HasDerivAt (dec f i n ∘ γ ((β).dec p)) 0 (p 0) :=
  (hasDerivAt_const _ (dec f i n p)).congr_of_eventuallyEq
    (h.decGerm.mono fun _ e => congrArg (f i n) e)

end At

/-! ### Outgoing solution: `pour` from cut to observation,
with integrating factors -/

def solves (v : j.Venue) (B : Branch) (w : ℝ)
    (op : j.Id → (Pt → E) → Pt → E) (g : Pt → E) (f : Tag j E) :=
  ∀ k n, EqOn (op k (f k n)) (tag j g k n) (leg v k B w)

def stamp (v : j.Venue) (B : Branch) (f d : Tag j E) :=
  Tag.Along (fun k n => f k n ∘ v.cutPt k B) d

/-- Localized amplitude leg solving the equation. -/
structure Arc (v : j.Venue) (B : Branch) (late : Bool) (b w : ℝ)
    (g : ℋ (Pt → Ten ℂ)) (f : ℋ (Tag j (Ten ℂ))) : Prop where
  trim : Trim v B b w f
  ev : Ev (Proper v B late w f ∧ solves v B w (aOp j) g f)

/-- Incoming (rig) estimate at depth order `m`. Includes internal
classical estimates. -/
def Test (v : j.Venue) (K : Scale) (w m : ℝ) (f : ℋ (Tag j E)) : Prop :=
  ∀ k, v.RigTest K k w m (f k)

namespace Play
variable (h : Play v)
include h

lemma out_phase (hl : late = true → v.Seams)
    {g : ℋ ScalF} (hg : Idle v K late g)
    {p : ℋ (Tag j ℝ)} (hp : Tag.Good K late p) :
    ∃ f : ℋ (Tag j ℝ), Plume v K late V f ∧
      Ev (solves v .outgoing V (eOp j) g f ∧ stamp v .outgoing f p) := by
  let z : ℋ (Tag j ℝ) := twist kick (tag j g)
  have hw := h.vw.le
  have q := h.plume_kick hw (h.plume_tag hw hg)
  have s := (h.plume_pour hw q).add ((h.plume_dec hl hp).narrow h.vu)
  refine ⟨pour v z + dec p, s, ?_⟩
  evt [q.proper, s.proper] with q s
  constructor
  · intro k n y hy
    have a := h.atBand hw hy.1
    refine a.kick_solve (s.smooth _ _ _ hy) _ ?_
    have d := (h.pour_deriv hw z hy n (q.smooth k n)).add (a.dec_deriv p n)
    rw [add_zero] at d; exact d
  · intro k n x hx
    have e := h.cut_dec .outgoing (labels_mono (h.two_lt.le.trans h.four) hx)
    simp [pour, dec, e, show v.cutPt k .outgoing x 0 = _ from Axis.fire_time ..]

lemma out_amp {g : ℋ (Pt → Ten ℂ)} (hg : Idle v K late g)
    (hb : b < W) (ha : Aim v b g) :
    ∃ f : ℋ (Tag j (Ten ℂ)), Arc v .outgoing late b V g f ∧ OutUnit v K V f := by
  have hw := h.vw.le
  have q := h.plume_pull hw (h.plume_tag hw hg)
  have s := h.plume_push hw (h.plume_pour hw q)
  refine ⟨_, ⟨(h.trim_pour hw ((h.trim hb hw ha).twist pull pull_zero)).twist push push_zero, ?_⟩,
    s.unit⟩
  evt [q.proper, s.proper] with q s
  refine ⟨s, fun k n p hp => ?_⟩
  exact (h.atBand hw hp.1).push_solve _ n (s.smooth _ _ _ hp) _
    (h.pour_deriv hw _ hp n (q.smooth k n))

end Play

def legs (f g : Tag j E) : Branch → Tag j E
  | .incoming => f
  | .outgoing => g

/-! ### Incoming

The dependence of retarded solutions on the past ray suffices,
even for tapering. -/

namespace Play
variable (h : Play v)
include h

lemma fly_of (hp : p ∈ leg v i .incoming V) :
    ∃ z ∈ strip v i V, v.fly i z = p := by
  rw [← h.rig_eq h.vw.le] at hp; exact hp

lemma earlier {z : Pt} (hz : z ∈ strip v i V) (hp : p ∈ v.rigPast i z) :
    p ∈ leg v i .incoming V ∧ (β).dec p = (β).dec (v.fly i z) ∧ p 0 ≤ (v.fly i z) 0 := by
  obtain ⟨⟨t, ht⟩, rfl⟩ := hp
  dsimp only
  change t ≤ z 0 at ht
  have l : X.cons t (X.tail z) ∈ strip v i V :=
    ⟨by rw [X.cons_zero]; exact ht.trans hz.1, by rw [X.tail_cons]; exact hz.2.1, mem_univ _⟩
  have hw := h.vw.le
  refine ⟨h.fly_leg hw l, ?_, ?_⟩
  · rw [(h.atStrip hw l).label, (h.atStrip hw hz).label, X.tail_cons]
  · rwa [fly_time, fly_time, X.cons_zero]

lemma top_cut (hx : x ∈ Labels (β).o V) :
    v.cutPt i .incoming x ∈ v.rigTop i V :=
  ⟨(h.rig_eq h.vw.le i).symm ▸ h.cut_leg h.vw.le .incoming hx,
    by simp [cutPt, Axis.fire_time, cut_in]⟩

lemma top_silk {f : ℋ (Tag j E)} (hf : Tag.Good K false f) (y : ℋ Pt)
    (hy : Ev (y ∈ v.rigTop i V)) : Silk K.g (dec f i 0) y := by
  have hw := h.vw.le
  have c := (labels_compact (β).o V).image_of_continuousOn (f := v.cutPt i .incoming)
    (fun x hx => (h.cut_reg (labels_mono hw hx)).continuousAt.continuousWithinAt)
  refine h.dec_silk hf c (image_subset_iff.mpr fun _ hx =>
    band_mono h.vu (h.cut_leg hw .incoming hx).1) 0 y ?_
  evt [hy]
  have m := hy.1; rw [h.rig_eq hw] at m
  have a := h.atBand hw m.1
  exact ⟨_, a.label_of m.1, by rw [cutPt, cut_in, ← hy.2, a.back]⟩

lemma in_phase (gr : Ground j)
    {g : ℋ ScalF} (hg : Idle v K late g)
    (hr : Test v K U (bonus c - 1) (tag j g))
    {p : ℋ (Tag j ℝ)} (hp : Tag.Good K late p) :
    ∃ f : ℋ (Tag j ℝ), (∀ k, v.RigEik K k V (f k)) ∧
      Ev (Proper v .incoming late V f ∧ solves v .incoming V (eOp j) g f ∧
        (late = false → stamp v .incoming f p)) := by
  have eq := h.rig_eq h.vw.le
  cases late
  · choose f r q using fun k =>
      h.eCut_solve gr (hr k) (h := dec p k 0)
        (Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => (h.top_silk hp y hy).smooth)
        (fun y hy => (h.top_silk hp y hy).sym)
    refine ⟨fun k _ => f k, r, ?_⟩
    have a : Ev (∀ k, v.RigSolved k (eOp j k) (tag j g k 0) (f k) ∧
        EqOn (f k) (dec p k 0) (v.rigTop k V)) := Ev.forall_finite.mpr q
    evt [a, hg.beat, hp.beat] with a b t
    refine ⟨⟨fun k _ => eq k ▸ (a k).1.smooth, fun _ _ _ => ⟨by simp, fun _ _ => rfl⟩⟩,
      fun k n y hy => ((a k).1.eq ((eq k).symm ▸ hy)).trans
        ((h.tag_play b k y hy).again rfl n).symm, ?_⟩
    intro _ k n x hx
    specialize t k n; rw [ite_eq_right (by simp)] at t
    have l := labels_mono h.jv.2.le hx
    dsimp only
    rw [Function.comp_apply, (a k).2 (h.top_cut l), dec, Function.comp_apply,
      h.cut_dec _ (labels_mono h.vw.le l), t (labels_mono h.two_lt.le hx)]
  · let f : ℋ (Tag j ℝ) := fun k => v.eRet k ∘ tag j g k
    have a : Ev (∀ k n, v.RigSolved k (eOp j k) (tag j g k n) (f k n)) :=
      Ev.forall_finite.mpr fun k => (h.eRet_solve gr (hr k)).2
    refine ⟨f, fun k => (h.eRet_solve gr (hr k)).1, ?_⟩
    evt [a, hg.beat] with a b
    refine ⟨⟨fun k n => eq k ▸ (a k n).smooth, ?_⟩,
      fun k n => eq k ▸ (a k n).eq, by simp⟩
    intro k y hy
    obtain ⟨z, hz, rfl⟩ := h.fly_of hy
    refine ⟨fun _ n l => h.eRet_zero gr hz ?_, by simp⟩
    intro y hy
    exact (h.tag_play b k y (h.earlier hz hy).1).before rfl n
      ((now_mono n (h.earlier hz hy).2.2).trans l)

lemma phase (gr : Ground j) (hl : late = true → v.Seams)
    {g : ℋ ScalF} (hg : Idle v K late g)
    (hr : Test v K U (bonus c - 1) (tag j g))
    {p : ℋ (Branch → Tag j ℝ)} (hp : ∀ B, Tag.Good K late (p B)) :
    ∃ φ : ℋ ScalF, ClearPhase v K φ ∧
      Ev (Scroll.Repeat v late φ ∧ v.PhaseRoute φ g ∧
        ∀ B, (late = false ∨ B = .outgoing) → Tag.Along (v.mark B φ) (p B)) := by
  obtain ⟨f, r, a⟩ := h.in_phase gr hg hr (hp .incoming)
  obtain ⟨d, s, t⟩ := h.out_phase hl hg (hp .outgoing)
  obtain ⟨φ, c, e⟩ := h.phase_post h.vw h.jv (legs f d)
    (by evt [a, s.proper] with a s; exact Branch.rec a.1 s)
    r s.unit
  refine ⟨φ, c, ?_⟩
  evt [a, t, e]; refine ⟨e.1, ?_, ?_⟩
  · intro k n y hy
    refine (phaseEq (e.2 _ k n y ⟨hy, rfl⟩)).trans ?_
    have eq : ∀ B, solves v B V (eOp j) g (legs f d B) := Branch.rec a.2.1 t.1
    exact eq _ k n ⟨band_mono h.jv.2.le hy, rfl⟩
  · intro B hB k n x hx
    refine (e.2 B k n _ (h.cut_leg (h.two_lt.le.trans h.four) B hx)).value.trans ?_
    cases B
    · exact a.2.2 (hB.resolve_right (by decide)) k n hx
    · exact t.2 k n hx

/-- Retarded amplitude error component with a given source.
`earlier` and the causality properties of the retarded solution
preserve trimming and the echo condition. -/
lemma return_amp (gr : Ground j) (f : ℋ (Tag j (Ten ℂ)))
    (hf : Ev (plays v .incoming late V f))
    (hr : Test v K U (j.m + bonus c - 1) f)
    (ht : Trim v .incoming b V f) :
    ∃ d : ℋ (Tag j (Ten ℂ)), Trim v .incoming b V d ∧
      Test v K V (j.m + bonus c) d ∧
      Ev (Proper v .incoming late V d ∧
        ∀ k n, EqOn (aOp j k (d k n)) (f k n) (leg v k .incoming V)) := by
  let d : ℋ (Tag j (Ten ℂ)) := fun k => v.aRet k ∘ f k
  have a : Ev (∀ k n, v.RigSolved k (aOp j k) (f k n) (d k n)) :=
    Ev.forall_finite.mpr fun k => (h.aRet_solve gr (hr k)).2
  refine ⟨d, ?_, fun k => (h.aRet_solve gr (hr k)).1, ?_⟩
  · intro u hu
    evt [ht u hu] with t
    intro k n y hy no
    obtain ⟨z, hz, rfl⟩ := h.fly_of hy
    refine h.aRet_zero gr hz (fun q hq => ?_)
    exact t k n q (h.earlier hz hq).1 ((h.earlier hz hq).2.1.symm ▸ no)
  · evt [a, hf]
    have eq := h.rig_eq h.vw.le
    refine ⟨⟨fun k n => eq k ▸ (a k n).smooth, ?_⟩, fun k n => eq k ▸ (a k n).eq⟩
    intro k y hy
    obtain ⟨z, hz, rfl⟩ := h.fly_of hy
    refine ⟨fun l n e => h.aRet_zero gr hz ?_, fun l n => h.aRet_congr gr hz ?_⟩
    · exact fun q hq => (hf k q (h.earlier hz hq).1).before l n
        ((now_mono n (h.earlier hz hq).2.2).trans e)
    · exact fun q hq => (hf k q (h.earlier hz hq).1).again l n

end Play

lemma Proper.add {f g : Tag j E} (hf : Proper v B late w f) (hg : Proper v B late w g) :
    Proper v B late w (f+g) where
  smooth k n x hx := (hf.smooth k n x hx).add (hg.smooth k n x hx)
  beat := hf.beat.add hg.beat

lemma Trim.add {f g : ℋ (Tag j E)} (hf : Trim v B b w f) (hg : Trim v B b w g) :
    Trim v B b w (f + g) := by
  intro a ha
  evt [hf a ha, hg a ha] with f' g'
  intro k n y hy no
  simp [f' k n y hy no, g' k n y hy no]

/-! ### The incident profile

Track the incoming amplitude via its error relative to a prescribed
profile (`Pulse`). In the general step we

* solve the error equation, which takes the given source minus
  `starOp` of the profile;
* add it back to the profile to solve the original equation (`in_amp`).

Echo control uses that, in the late (pinned) case, the source and
profile already vanish on nonpositive time. Then `starOp` of the profile
also vanishes there by a left derivative along the ray (`ampLeft`).
-/

/-- The profile vanishes as a germ off the small aperture,
even through the width used solely for bounds. -/
def hush (v : j.Venue) (a : ℝ) (f : Tag j E) :=
  ∀ k n y, At v k y → (j.beam k).dec y ∉ (v.hub k 0).cap a → f k n =ᶠ[𝓝 y] 0

lemma hush.jet {a : ℝ} {f : Tag j E} (q : hush v a f) (h : At v i p)
    (n : ℤ) (hn : (β).dec p ∉ (v.hub i 0).cap a) : JEq p ⊤ (f i n) 0 :=
  (JEq.of_eq contDiffAt_const (q i n p h hn).symm).symm

def Hush (v : j.Venue) (b : ℝ) (f : ℋ (Tag j E)) :=
  ∀ a : ℝ, b < a → Ev (hush v a f)

lemma Play.hush_trim (h : Play v) (hw : w ≤ W)
    {f : ℋ (Tag j E)} (q : Hush v b f) : Trim v B b w f :=
  fun a ha => (q a ha).mono fun t _ n _ hp no => (t.jet (h.atBand hw hp.1) n no).value

def starOp (f : Tag j (Ten ℂ)) : Tag j (Ten ℂ) := fun k n => aOp j k (f k n)

/-- Echo property for every reference point, not just on the leg. -/
def Wake (late : Bool) (f : Tag j E) :=
  ∀ k p, Repeats late j (f k) p

structure Pulse (v : j.Venue) (K : Scale) (b : ℝ)
    (f : ℋ (Tag j (Ten ℂ))) : Prop where
  quiet : Hush v b f
  bound : Test v K U j.m f

namespace Play
variable (h : Play v)
include h

lemma test_smooth {f : ℋ (Tag j E)} (hf : Test v K U b f) :
    Ev (∀ k n, COn ⊤ (f k n) (leg v k .incoming U)) := by
  refine Ev.forall_finite.mpr fun k => ?_
  evt [(hf k).classic] with a
  intro n y hy
  exact ((h.rig_iff h.four).mp (a (j.now n (y 0)+1) n) y
    (Ev.all ⟨hy, lt_add_one (j.now n (y 0))⟩)).uc.cAt

lemma pulse_proper {f : ℋ (Tag j (Ten ℂ))} (hf : Pulse v K b f)
    (wake : Ev (Wake late f)) :
    Ev (Proper v .incoming late V f) := by
  evt [h.test_smooth hf.bound, wake] with s d
  exact ⟨fun _ _ _ hp => s _ _ _ (leg_mono h.vu hp), fun k p _ => d k p⟩

lemma source_beat {f : ℋ (Tag j (Ten ℂ))} (hf : Pulse v K b f)
    (wake : Ev (Wake late f))
    {g : ℋ (Pt → Ten ℂ)} (hg : Idle v K late g) :
    Ev (plays v .incoming late V (tag j g - starOp f)) := by
  evt [h.test_smooth hf.bound, wake, hg.beat] with s d g'
  intro k y hy
  have g' := h.tag_play g' k y hy
  constructor
  · intro l n e
    simp only [Pi.sub_apply, starOp, g'.before l n e, sub_eq_zero]
    refine ((h.atBand h.vw.le hy.1).ampLeft (s _ _ _ (leg_mono h.vu hy)) ?_).symm
    intro u hu
    exact (d k _).before l n (by rw [Axis.fire_time]; exact (now_mono n hu).trans e)
  · intro l n
    have e : f k n = f k 0 := funext fun _ => (d k _).again l n
    simp [starOp, e, g'.again l n]

lemma source_trim {f : ℋ (Tag j (Ten ℂ))} (hf : Pulse v K b f)
    {g : ℋ (Pt → Ten ℂ)} (hb : b < W) (ha : Aim v b g) :
    Trim v .incoming b V (tag j g - starOp f) := by
  intro a r
  evt [hf.quiet a r, h.trim (B := .incoming) hb h.vw.le ha a r] with q t
  intro k n y hy no
  have m := h.atBand h.vw.le hy.1
  simp [t k n y hy no, starOp, ampEq (q.jet m n no), m.ampZero]

lemma in_amp (gr : Ground j)
    {d : ℋ (Tag j (Ten ℂ))} (hd : Pulse v K b d) (wake : Ev (Wake late d))
    {g : ℋ (Pt → Ten ℂ)} (hg : Idle v K late g)
    (hb : b < W) (ha : Aim v b g)
    (hr : Test v K U (j.m + bonus c - 1) (tag j g - starOp d)) :
    ∃ f : ℋ (Tag j (Ten ℂ)), Arc v .incoming late b V g f ∧ Test v K V (j.m + bonus c) (f-d) := by
  obtain ⟨z, t, r, e⟩ := h.return_amp gr _ (h.source_beat hd wake hg) hr (h.source_trim hd hb ha)
  refine ⟨d + z, ⟨(h.hush_trim h.vw.le hd.quiet).add t, ?_⟩, ?_⟩
  · evt [h.pulse_proper hd wake, e] with s e
    refine ⟨s.add e.1, fun k n y hy => ?_⟩
    rw [Pi.add_apply, Pi.add_apply,
      (h.atBand h.vw.le hy.1).ampAdd (s.smooth _ _ _ hy) (e.1.smooth _ _ _ hy), e.2 k n hy]
    exact add_sub_cancel ..
  · simpa using r

/-! ### Sewing amplitudes

* `err_twin`: jet transmission certificate for the error. Inner leg:
  sewing keeps jets. Outside: both terms of the error have zero jets
  (here using `Pulse.quiet`).
* `total_test`: incident+error; convert via `rig_iff` to event costs
  and use that the depth is ≤1.
-/

lemma err_twin
    {f g : ℤ → Pt → E} (t : TwinJet v i w f g)
    {d : Tag j E} (s : ∀ n, COn ⊤ (d i n) (leg v i .incoming w))
    (q : hush v w d) :
    TwinJet v i w (f - d i) (g - d i) where
  width := t.width
  inner n y hy := (t.inner n y hy).sub (.refl (s n y hy))
  outer n y hy no := by
    have a := h.atBand le_rfl hy.1
    have e := q.jet a n fun r => no (a.band_of ((v.hub i 0).cap_subset_labels w r))
    simpa using (t.outer n y hy no).sub e

lemma total_bd (G : Gauge) (I : Set ℝ) (n : ℋ ℤ)
    (f d : ℋ (Pt → E))
    (hd : v.RigBd G I i n U j.m (d ∘ v.fly i))
    (err : v.RigBd G I i n U (j.m + bonus c) ((f-d) ∘ v.fly i)) :
    v.RigBd G I i n U j.m (f ∘ v.fly i) := by
  rw [h.rig_iff h.four] at hd err ⊢
  intro y hy
  have step : G.Dom (j.ρ y ^ (j.m + bonus c)) (j.ρ y ^ j.m) := by
    apply Dom.of_le
    evt [hy]
    have p := j.ρ_mem h.soundD hy.1.1.1.1.2
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg p.1.le _)]
    exact (Real.rpow_le_rpow_of_exponent_ge p.1 p.2 (le_add_of_nonneg_right
      (by unfold bonus Source.Config.α; positivity))).trans (le_abs_self _)
  simpa using ((err y hy).mono step).add (hd y hy)

lemma total_test {f d : ℋ (Tag j E)}
    (hd : Test v K U j.m d)
    (err : Test v K U (j.m + bonus c) (f-d)) :
    Test v K U j.m f := by
  intro k
  refine ⟨fun n => h.total_bd _ _ _ _ _ ((hd k).now n) ((err k).now n), ?_⟩
  evt [(hd k).classic, (err k).classic] with a b
  exact fun l n => h.total_bd _ _ _ _ _ (a l n) (b l n)

/-- Amplitude leg assembly. We take a common width for the two legs,
between target and full working widths. For the incoming leg only
error control is needed (incident and total at the principal order,
error at a better order). -/
lemma sew_amp (lo : J ≤ w) (hi : w ≤ U) (hb : b < w)
    {g : ℋ (Pt → Ten ℂ)} {f o d : ℋ (Tag j (Ten ℂ))}
    (hd : Pulse v K b d)
    (hf : Arc v .incoming late b w g f)
    (err : Test v K w (j.m + bonus c) (f-d))
    (ho : Arc v .outgoing late b w g o)
    (out : OutUnit v K w o) :
    ∃ F : ℋ (Pt → Ten ℂ), FineAmp v K b F ∧ Test v K U j.m (tag j F) ∧
      Test v K U (j.m + bonus c) (tag j F - d) ∧
      Ev (Scroll.Repeat v late F ∧ v.AmpRoute F g ∧ ∀ B, Stitch v B w (legs f o B) F) := by
  have hw := hi.trans_lt h.uw
  obtain ⟨F, a, t⟩ := h.amp_weave ⟨h.jv.1.trans_le lo, hw⟩ hb (legs f o)
    (by evt [hf.ev, ho.ev] with e l; exact Branch.rec e.1 l.1)
    (Branch.rec hf.trim ho.trim)
  have cv := a.mono fun x => x.1
  have e : Test v K U (j.m + bonus c) (tag j F - d) := by
    intro k; refine h.twin_test h.four ?_ (err k)
    evt [a, h.test_smooth hd.bound, hd.quiet w hb] with a s q
    exact h.err_twin (h.twin hw.le a.1 (a.2 .incoming) k)
      (fun n y hy => s k n y (leg_mono hi hy)) q
  have r := h.total_test hd.bound e
  have u := collar_of (a.mono fun x => x.2 .outgoing) out
  refine ⟨F, ⟨cv.mono (fun x => x.smooth), h.bounds_of_tests _ hw.le hi cv r u, t⟩, r, e, ?_⟩
  evt [a, hf.ev, ho.ev] with a hf ho
  refine ⟨a.1.beat, ?_, a.2⟩
  intro k n p hp
  have l : p ∈ leg v k (flank k p) w := ⟨band_mono lo hp, rfl⟩
  have eq : ∀ B, solves v B w (aOp j) g (legs f o B) := Branch.rec hf.2 ho.2
  exact (ampEq (a.2 _ k n p l)).trans (eq _ k n l)

end Play

lemma test_zero : Test v K w b (0 : ℋ (Tag j E)) :=
  fun _ => ⟨fun _ _ _ => Sym.zero, Ev.all fun _ _ _ _ => Sym.zero⟩

lemma pulse_zero : Pulse v K b 0 where
  quiet _ _ := Ev.all fun _ _ _ _ _ => .rfl
  bound := test_zero

/-! ### Hushing and strumming

The harp support constraint gives `Silent` on labels; composing
with decoder this even gives vanishing as a germ, used here with
the strum (seed) and the incident lead.

`tune` is the strum as a leg tag, repeating without late switch.
`tune_arc` verifies **both** homogeneous legs. The strum agrees
with propagation of the *negative* tip datum because our vertex
frame uses signed duration.
-/

def Silent (v : j.Venue) (a : ℝ) (m : ℤ) (u : Harp j) : Prop :=
  ∀ k x, Label x → x ∉ (v.hub k 0).cap a → u k m x = 0

namespace Silent
variable {a : ℝ} {m : ℤ} {u : Harp j} (s : Silent v a m u)
include s

lemma germ (h : At v i p) (hn : (β).dec p ∉ (v.hub i 0).cap a) :
    ∀ᶠ y in 𝓝 p, u i m ((β).dec y) = 0 := by
  let r := v.hub i 0
  let D := fun x : Pt => max |x 0 - r.t| (len (X.tail x - r.d))
  have c : Continuous D := by unfold D; fun_prop
  have l : a < D ((β).dec p) := lt_of_not_ge fun e => hn ⟨h.lab.1, max_le_iff.mp e⟩
  filter_upwards [h.dec_reg.continuousAt.eventually
    (c.continuousAt.eventually (lt_mem_nhds l)), h.near_label] with y ly lab
  exact s _ _ lab fun hy => (not_lt_of_ge (max_le_iff.mpr hy.2)) ly

lemma strum : hush v a (fun k _ => v.strum u k m) := by
  intro k n y h hn
  filter_upwards [s.germ h hn] with q e
  exact show v.strum u k m q = 0 from by rw [Job.Venue.strum, e, blend.zero]

end Silent

lemma hush_lead (e : Tick) (u : Harp j) (d : Logbook c) (t : Tone) (s : Silent v b t.k u) :
    hush v b (j.lead e u d t) := by
  intro k n y h hn
  filter_upwards [s.germ h hn] with q eq
  rw [Job.lead]; split
  · rw [eq, blend.zero]; rfl
  · rfl

lemma silent (v : j.Venue) {u : ℋ (Harp j)} (h : Harp.OK j K b u)
    (m : ℤ) (a : ℝ) (ha : b < a) : Ev (Silent v a m u) := by
  exact Ev.forall_finite.mpr fun k =>
    (h.support k m a ha).mono fun e y hy no =>
      not_ne_iff.mp fun nz => no ⟨hy, e y hy nz⟩

def tune (v : j.Venue) (u : Harp j) (m : ℤ) : Tag j (Ten ℂ) :=
  fun k _ => v.strum u k m

namespace Play
variable (h : Play v)
include h

lemma vertex_arc {f : ℋ (Tag j (Ten ℂ))}
    (t : Trim v B b U f) (s : Ev (Proper v B late U f))
    (d : ℋ (Tag j (Ten ℂ))) (e : Ev (f = twist push (dec d))) :
    Arc v B late b U 0 f := by
  refine ⟨t, ?_⟩
  evt [s, e]
  rw [e] at s ⊢
  refine ⟨s, fun k n y hy => ?_⟩
  have a := h.atBand h.four hy.1
  refine a.push_solve _ n (s.smooth _ _ _ hy) 0 ?_
  rw [pull_zero]; exact a.dec_deriv d n

lemma song_site (hp : p ∈ v.band i U) :
    p ∈ j.arena ∩ (β).punct j.G (8*j.w) := by
  have e := band_mono (show U ≤ 8*j.w by linarith only [h.pos]) hp
  exact ⟨hp.1.1, h.exterior_punct (by linarith only [h.pos]) e.2 hp.1⟩

variable {u : ℋ (Harp j)} (hu : Harp.OK j K b u) (m : ℤ)
include hu

lemma tune_arc (B : Branch) : Arc v B false b U 0 (tune v u m) := by
  refine h.vertex_arc (h.hush_trim h.four (fun a ha =>
    (silent v hu m a ha).mono fun s => s.strum)) ?_ (fun k _ x => -v.tip u k m x) ?_
  · evt [Ev.forall_finite.mpr (fun k => hu.smooth k m)] with s
    refine ⟨fun k n y hy => ?_, fun _ _ _ => ⟨by simp, fun _ _ => rfl⟩⟩
    have g := h.atBand h.four hy.1
    have a := h.voice h.deck
    exact blend.reg (a.regular k y (h.song_site hy.1)) ((s k _ g.lab.1).chain g.dec_reg)
  · evt []
    funext k n y
    simp only [tune, strum_eq, twist, push, dec, Function.comp_apply, spin,
      Matrix.mulVec_neg, smul_neg, ← neg_smul, ← inv_neg, neg_sub]

lemma tune_unit : OutUnit v K U (tune v u m) := by
  intro k n y hy
  have c := Safe.of_compact (G := K.g) (h.leg_compact h.four k) hy
  have d := c.sym (f := (j.beam k).dec) fun _ e => (h.atBand h.four e.1).dec_reg
  have z := hu.sym k m ((j.beam k).dec y)
    (hy.mono fun e => (h.atBand h.four e.1).lab.1)
  exact blend.sym (c.sym fun y e => (h.voice h.deck).regular k y (h.song_site e.1))
    (Sym.comp (f := (j.beam k).dec) (x := y) z d.drift.fits_one)

end Play

/-! ### Fitted drivers -/

namespace Drivers
variable {s : Track j} (h : s.Fits) {m : ℋ (World j)} {r : Tone}
include h

local notation "L" => (s.pin && r.δ)
local notation "D" => j.lead s.e s.u m.scroll.toLogbook r

lemma seams : L = true → s.v.Seams :=
  fun e => h.seams (Bool.and_eq_true _ _ |>.mp e).1

lemma narrow : s.b < V := by linarith only [h.width.2, h.sound.pos]

lemma pulse (hm : s.Healthy m) : Pulse s.v s.K s.b D where
  quiet a ha := (silent s.v h.harp r.k a ha).mono fun z => hush_lead _ _ _ _ z
  bound := h.lead_bound hm r

lemma wake (hm : s.Healthy m) : Ev (Wake L D) := by
  by_cases l : L = true
  · exact (h.lead_late hm r l).mono fun d k p => ⟨fun _ n => d k n p, by simp [l]⟩
  · exact (h.lead_echo hm r (by simpa using l)).mono fun d k p =>
      ⟨by simp [l], fun _ n => congrFun (d k n) p⟩

omit h in
lemma tracks {F : ℋ (Pt → Ten ℂ)}
    (a : Test s.v s.K U j.m (tag j F))
    (e : Test s.v s.K U (j.m + bonus c) (tag j F - D)) : Tracks s m r F := by
  refine ⟨⟨fun k => (a k).now, fun k => (e k).now⟩, ?_⟩
  evt [Ev.forall_finite.mpr (fun k => (a k).classic),
    Ev.forall_finite.mpr (fun k => (e k).classic)] with u v
  exact fun l => ⟨fun k => u k l, fun k => v k l⟩

end Drivers
end Skein
end

-- end internal

/-! ## Routing API -/

public section

open Veil ER Set
open Corner hiding Pt

open Skein -- internal

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
variable {K : Scale} {b : ℝ} {late : Bool}

namespace Scene
variable (hs : Scene v)
include hs

/-! ### Cuts -/

/-- Incoming propagation right up to the cut. -/
lemma fire_in {i : j.Id} {x : Pt} {w t : ℝ}
    (hw : w ≤ 32*j.w) (hx : x ∈ Labels (j.beam i).o w)
    (ht : t ≤ v.cutTime i .incoming) : (j.beam i).a.fire j.G x t ∈ v.band i w := /-impl-/ by
  rw [Skein.Play.cut_in] at ht
  exact ((Skein.play hs).fire_in hw hx ht).1

lemma cutPt_mem (i : j.Id) (B : Branch) {x : Pt}
    (hx : x ∈ Labels (j.beam i).o (4*j.w)) :
    v.cutPt i B x ∈ v.band i (4*j.w) := /-impl-/
  ((Skein.play hs).cut_leg (Skein.play hs).four B hx).1

lemma cut_good {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hl : late = true → v.Seams) {f : ℋ (Pt → E)}
    (hf : Idle v K late f) (B : Branch) :
    Tag.Good K late (v.mark B f) := /-impl-/
  (Skein.play hs).cut_good hl hf B

lemma cut_tight {E : Type} [Zero E] {f : ℋ (Pt → E)}
    (hb : b ∈ Ico 0 (j.w/8)) (hf : Aim v b f) (B : Branch) :
    Tag.Tight v b (v.mark B f) := /-impl-/
  (Skein.play hs).cut_tight hb hf B

/-- Given cut data, get data to propagate from the vertex.
`projectTag` uses absolute duration normalization; required match
is only through the equation width. -/
lemma relay (_hb : b ∈ Ico 0 (j.w/8)) {p : ℋ (Tag j (Ten ℂ))}
    (hg : Tag.Good K late p) (ht : Tag.Tight v b p) (B : Branch) :
    ∃ q : ℋ (Tag j (Ten ℂ)), Tag.Good K late q ∧ Tag.Tight v b q ∧
      Ev (Tag.Along (v.projectTag B q) p) ∧
      ∀ (i : j.Id) (n : ℋ ℤ), Trace.OK (v.hub i b) K (q i n) := /-impl-/
  (Skein.play hs).relay hg ht B

/-- Extend real cut data for use in corner control. -/
lemma dispatch {p : ℋ (Tag j ℝ)}
    (hp : Tag.Good K true p) :
    ∃ q : ℋ (Tag j ℝ), Control.Fine K q ∧ Ev (Tag.Along q p) := /-impl-/
  (Skein.play hs).dispatch hp

/-! ### Propagation -/

theorem base_phase (K : Scale) :
    ∃ φ : ℋ ScalF, ClearPhase v K φ ∧
      Ev (Fundamental v φ ∧ Scroll.Repeat v false φ) := /-impl-/
  (Skein.play hs).base_phase K

/-- Send an outgoing correction. -/
theorem send (hl : late = true → v.Seams) (hb : b ∈ Ico 0 (j.w/8))
    {p : ℋ (Tag j (Ten ℂ))} (hg : Tag.Good K late p) (ht : Tag.Tight v b p) :
    ∃ f : ℋ (Pt → Ten ℂ), FineAmp v K b f ∧
      Ev (Scroll.Repeat v late f ∧ v.AmpRoute f 0 ∧ v.Sent p f) := /-impl-/ by
  have h := play hs
  have hd := h.plume_push h.four (h.plume_dec hl hg)
  have hi : Proper v .incoming late (4*j.w) (0 : Tag j (Ten ℂ)) :=
    ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩⟩
  have i : Arc v .incoming late b (4*j.w) 0 0 :=
    ⟨fun _ _ => Ev.all fun _ _ _ _ _ => rfl,
      Ev.all ⟨hi, fun _ _ _ hy => (h.atBand h.four hy.1).ampZero⟩⟩
  have o := h.vertex_arc ((h.trim_dec ht).twist push push_zero) hd.proper p (Ev.all rfl)
  obtain ⟨F, m, -, -, a⟩ := h.sew_amp h.two_lt.le le_rfl (by linarith only [hb.2, h.pos])
    pulse_zero i (by simpa using test_zero) o hd.unit
  refine ⟨F, m, ?_⟩
  evt [a]
  refine ⟨a.1, a.2.1, ?_⟩
  intro k n y hy
  split
  · next e =>
      have l : flank k y = .outgoing := ite_eq_left e
      refine (a.2.2 _ k n y ⟨hy, l⟩).value.trans ?_
      rw [Job.project, abs_of_pos (sub_pos.mpr ((h.atBand h.four hy).after l))]
      rfl
  · next e => exact (a.2.2 .incoming k n y ⟨hy, ite_eq_right e⟩).value

end Scene

namespace Track.Fits
variable {s : Track j} (hf : s.Fits) {w : ℋ (World j)}
include hf

/-- Seed amplitude at the injection tick. -/
theorem melody (hw : s.Healthy w) (t : Tone) (ht : t.tick = s.e) :
    ∃ f : ℋ (Pt → Ten ℂ), FineAmp s.v s.K s.b f ∧
      Tracks s w t f ∧
      Ev (Scroll.Repeat s.v false f ∧ s.v.AmpRoute f 0 ∧
        ∀ i n, EqOn (f ∘ j.echo n) (s.v.strum s.u i t.k) (s.v.band i (4*j.w))) := /-impl-/ by
  have h := play hf.toScene
  have arc := h.tune_arc hf.harp t.k
  obtain ⟨F, a, r, d, e⟩ := h.sew_amp h.two_lt.le le_rfl ((Drivers.narrow hf).trans_le h.vu)
    (Drivers.pulse hf hw) (arc _) (hf.strum_error hw ht) (arc _) (h.tune_unit hf.harp _)
  refine ⟨F, a, Drivers.tracks r d, ?_⟩
  evt [e]
  refine ⟨e.1, e.2.1, fun k n y hy =>
    (e.2.2 _ k n y ⟨hy, rfl⟩).value.trans ?_⟩
  cases flank k y <;> rfl

variable {t : Tone}
local notation "L" => (s.pin && t.δ)

/-- The phase transport. The incoming cut is prescribed unless
we are in a pinned variation. -/
theorem phase (hr : Routed s w t.tick)
    (_hz : 0 < t.n) (_hk : t.k = 0)
    (_h0 : Ev ((w t.tick).phase = 0))
    (hg : Idle s.v s.K L (w.gapF t))
    {p : ℋ (Branch → Tag j ℝ)} (hp : ∀ B, Tag.Good s.K L (p B)) :
    ∃ φ : ℋ ScalF, ClearPhase s.v s.K φ ∧
      Ev (Scroll.Repeat s.v L φ ∧ s.v.PhaseRoute φ (w.gapF t) ∧
        ∀ B, (L = false ∨ B = .outgoing) → Tag.Along (s.v.mark B φ) (p B)) := /-impl-/
  (play hf.toScene).phase hf.ground (Drivers.seams hf) hg
    (fun k => hf.eik_driver hr.healthy t k hr.dug) hp

/-- Amplitude transport; no cut data prescribed. -/
theorem wave (hr : Routed s w t.tick)
    (hi : ∀ a : Tone, a.tick < t.tick →
      World.Incident s.v s.K s.e s.u w a)
    (_hz : 0 < t.n) (hk : t.k ≠ 0)
    (h0 : Ev (w.scroll.A t = 0))
    (hg : Idle s.v s.K L (w.gapA t)) (ha : Aim s.v s.b (w.gapA t)) :
    ∃ f : ℋ (Pt → Ten ℂ), FineAmp s.v s.K s.b f ∧
      Tracks s w t f ∧
      Ev (Scroll.Repeat s.v L f ∧ s.v.AmpRoute f (w.gapA t)) := /-impl-/ by
  have h := play hf.toScene
  have hb := Drivers.narrow hf
  have hd := Drivers.pulse hf hr.healthy (r := t)
  obtain ⟨f, i, e⟩ := h.in_amp hf.ground hd (Drivers.wake hf hr.healthy)
    hg (hb.trans h.vw) ha
    (fun k => hf.amp_driver hr.healthy t hk k hr.dug hr.reads hi h0)
  obtain ⟨g, o, u⟩ := h.out_amp hg (hb.trans h.vw) ha
  obtain ⟨F, a, r, d, l⟩ := h.sew_amp h.jv.2.le h.vu hb hd i e o u
  exact ⟨F, a, Drivers.tracks r d, l.mono fun x => ⟨x.1, x.2.1⟩⟩

end Track.Fits

/-! ### Ray equations -/

namespace Scene
open Job.Venue
variable (hs : Scene v) {i : j.Id} {x : Pt}
variable (hx : x ∈ Labels (j.beam i).o (4*j.w))
include hs hx

local notation "pRay" => Axis.fire (Beam.a (j.beam i)) j.G x
local notation "Γ" => j.base.pull

variable {t : ℝ} (ht : t ≤ (j.beam i).hi) (hd : (j.beam i).a.fire j.G x t ∈ j.arena)
include ht hd

-- begin internal

private lemma onRay : Skein.On v i x t :=
  ⟨Skein.play hs, labels_mono (Skein.play hs).four hx, ht, hd⟩

-- end internal

theorem ray_good : Conic.Good (j.beam i).a j.base.ice Γ x t := /-impl-/
  (onRay hs hx ht hd).good

theorem ray_phase (hne : t ≠ x 0) {w : TenF} {f : ScalF}
    (hf : CAt 1 f (pRay t))
    (he : let p := pRay t
          eOp j i f p = Raw.det (Γ p) *
            Raw.quad (w p) (Raw.mv (invTen (Γ p)) (grad4 (j.beam i).phase p))) :
    HasDerivAt (f ∘ pRay) (Kernel.rate j.G w (.onAxis (j.beam i).a x) t) t := /-impl-/
  (onRay hs hx ht hd).phase_rate hne hf he

variable {s : ℝ} (hs' : s ≤ (j.beam i).hi) (hd' : (j.beam i).a.fire j.G x s ∈ j.arena)
variable (hne : x 0 ∉ uIcc s t)
include hs' hd' hne

theorem unique_phase {f : ScalF}
    (hf : ∀ r ∈ uIcc s t, CAt 1 f (pRay r) ∧ eOp j i f (pRay r) = 0)
    (h0 : f (pRay s) = 0) : f (pRay t) = 0 := /-impl-/
  (onRay hs hx ht hd).unique_phase (onRay hs hx hs' hd') hne hf h0

theorem unique_amp {f : Pt → Ten ℂ}
    (hf : ∀ r ∈ uIcc s t, CAt 1 f (pRay r) ∧ aOp j i f (pRay r) = 0)
    (h0 : f (pRay s) = 0) : f (pRay t) = 0 := /-impl-/
  (onRay hs hx ht hd).unique_amp (onRay hs hx hs' hd') hne hf h0

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
