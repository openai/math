module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.Analysis.AsymptoticField.MovingDomain.KernelBoundsOnDiscs
import OAI.Analysis.AsymptoticField.MovingDomain.RegularizedNewtonPotential
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.TrueAndTrialPlacementBounds
import OAI.Analysis.AsymptoticField.CauchyInvariants
import OAI.Analysis.AsymptoticField.MovingDomain.KernelSeparationPaths
import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.AsymptoticField SmoothRepresentative
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Geo

open Analysis.AsymptoticField MovingDomain Set Filter Function
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology FastMatrix

variable [Scale]

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "PathY" => ST → AsymptoticVector3
local notation "Spatial" => AsymptoticVector3 → AsymptoticVector3

namespace Recovery
variable (c : Recovery)

/-! ## Velocity response for reboot
-/

def anchorCurl : Spatial :=
  curlAt c.y (freeze (MovingDomain.dot c.Y) c.o.t)

/-- Source density for trial placement. By Cauchy, at the actual
placement it gives the actual label vorticity. -/
def payload (z : Spatial) (a : AsymptoticVector3) : AsymptoticVector3 :=
  jacAt c.y z a *ᵥ c.anchorCurl a

/-- Incident plus pullback of the Biot–Savart response. -/
def response (s : 𝓡) (z : Spatial) (a : AsymptoticVector3) : AsymptoticVector3 :=
  c.H (s, z a) + c.generated z (c.payload z) a

def respond (τ : 𝓡 → 𝓡) (Z : PathY) (p : ST) : AsymptoticVector3 :=
  c.response (τ p.1) (freeze Z p.1) p.2

lemma curl_reg : RegularOn c.anchorCurl c.Ω := (c.velocity c.o.mem).reg_curl

lemma curl_norm {a} (ha : a ∈ c.Ω) : ‖c.anchorCurl a‖ ≤ c.K :=
  c.vort (c.o.t, a) ⟨c.o.mem, ha⟩

lemma payload_reg {z} (hz : RegularOn z c.Ω) : RegularOn (c.payload z) c.Ω :=
  (c.place.reg_jacAt hz).mulVec c.curl_reg

lemma payload_inside (z) : Inside c.Ω (fibre c.W c.o.t) (c.payload z) :=
  (c.velocity c.o.mem).inside.of_imp (fun a _ he => by
    change c.anchorCurl a = 0 at he
    rw [payload, he, Matrix.mulVec_zero])

namespace Trial
variable {c} {z} (hz : c.Trial z) {a : AsymptoticVector3}

include hz

lemma payload_norm (ha : a ∈ c.Ω) : ‖c.payload z a‖ ≤ c.K :=
  (norm_mulVec_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (hz.jac_norm ha)).trans
    (c.curl_norm ha))

variable [NearlyInternal.ColKernelTheory] {s : 𝓡}

lemma region_mem (hs : s ∈ c.o.ball) (ha : a ∈ c.Ω) {x} (hx : x ∈ (c.patch (z a)).ball) :
    (s, x) ∈ c.region :=
  c.patch_mem hs ha ((hz.patch_eq ha).symm.subset hx)

lemma bound (hs : s ∈ c.o.ball) : c.Bound c.y (c.response s z) c.fee :=
  let f := c.bound_H (fun _ ha _ hx => hz.region_mem hs ha hx)
  let g := c.generated_bound hz.change (fun _ => hz.det) (fun _ => hz.norm)
    (c.velocity c.o.mem).inset (c.payload_reg hz.reg) (c.payload_inside _)
    (fun _ => hz.payload_norm)
  (f.add g).base (fun _ _ => hz.iso)

end Trial

lemma lift {E : Type} {E₀} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {u : AsymptoticVector3 → E} (hu : RegularOn u c.Ω) : RegularOn (fun p => u p.2) c.D :=
  hu.comp (f := Prod.snd) (by fun_prop) fun _ h => h.2

def load (Z : PathY) (p : ST) : AsymptoticVector3 := c.payload (freeze Z p.1) p.2

namespace Warp
variable {c} {Z : PathY} (hz : c.Warp Z)

include hz

lemma bound [NearlyInternal.ColKernelTheory] {τ} (ht : MapsTo τ c.o.ball c.o.ball) {s}
    (hs : s ∈ c.o.ball) : c.Bound c.y (freeze (c.respond τ Z) s) c.fee :=
  (hz.trial hs).bound (ht hs)

lemma lading : Lading c.o.ball c.D (c.load Z) := by
  refine (Inlage.prod (OpenRep.ball ..) c.place.op (c.velocity c.o.mem).inset).lading ?_ ?_
  · exact ((hz.regular.frame c.op.isOpen).matMul
      (c.lift c.place.reg_invJac)).mulVec (c.lift c.curl_reg)
  · exact fun _ hp h => ⟨hp.1, c.payload_inside _ hp.2 h⟩

variable {a b : AsymptoticVector3}

lemma relative (ha : a ∈ c.Ω) :
    LineExtensionBound c.o.sheet (fun s => jacAt c.y (freeze Z s) a) 1 :=
  hz.clear.jac hz.regular (fun _ hs _ hb => by
    rw [one_mul]
    exact ((hz.trial hs).iso hb ha).le) ha

lemma load_lineExtensionBound (ha : a ∈ c.Ω) :
    LineExtensionBound c.o.sheet (fun t => c.load Z (t, a)) c.K :=
  ((hz.relative ha).mulVec (.const _ (c.anchorCurl a))).mono
    (by rw [one_mul]; exact c.curl_norm ha)

lemma keel (ha : a ∈ c.Ω) (hb : b ∈ c.Ω) {s v} (hr : Ray c.o.sheet s v) :
    Keel (fun t => Z (s + t • v, a) - Z (s + t • v, b)) := by
  have l := (hz.clear.sub_fixed _).pair hz.near ha hb
  refine (Keel.const (c.y a - c.y b)).perturb_rel
    ((l.fare hr).congr fun t _ => ?_) c.slack_one
  exact sub_sub_sub_comm ..

variable [NearlyInternal.ColKernelTheory]

/-- Trial-generated velocity: each temporal ray extends in Fare because
source, observer and density all do, with Keel on all observer-source pairs. -/
lemma self (ha : a ∈ c.Ω) :
    LineExtensionBound c.o.sheet
      (fun t => pullOp NearlyInternal.cBs c.D Z (c.load Z) (t, a)) (c.K * c.K) := by
  have k := c.pos.le
  refine LineExtensionBound.mk' (mul_nonneg k k)
    (c.line_reg (COp.reg_pullOp door_cBs.op hz.travel hz.lading) ha).ni (fun s v hr => ?_)
  let g := fun t : 𝓡 => s + t • v
  have r : RegularOn g slit := by unfold g; fun_prop
  have m : MapsTo g slit c.o.ball := hr.stays
  have t := hz.trial (m zero_mem_slit)
  have q := (c.line_reg hz.regular ha).comp r m
  refine door_cBs.cargo.fare_emit_line hz.travel hz.lading r m
    (fun _ h => fibre_prod_of_mem (m h) _) q (fun _ hb => (t.det hb).ge) k k
    (fun _ hb => (hz.load_lineExtensionBound hb).fare hr)
    (fun _ hb _ => ⟨hz.keel ha hb hr, ?_⟩)
  rw [pow_one]
  exact um_sub (t.norm ha) (t.norm hb)

end Warp

lemma decomposition {τ Z} (p) (hp : p ∈ c.D) :
    c.respond τ Z p = c.H (τ p.1, Z p) + pullOp NearlyInternal.cBs c.D Z (c.load Z) p := by
  unfold respond response generated
  change _ = _ + NearlyInternal.cBs
    (denPush (fibre c.D p.1) (freeze Z p.1) (freeze (c.load Z) p.1)) (Z p)
  rw [show fibre c.D p.1 = c.Ω from fibre_prod_of_mem hp.1 _]
  rfl

/-- Also need analyticity for response at fixed ambient time while placement
varies. Allow harmless time changes when reading the incident field. -/
structure Chrono (τ : 𝓡 → 𝓡) : Prop where
  reg : RegularOn τ c.o.ball
  maps : MapsTo τ c.o.ball c.o.ball
  jet : ∀ s ∈ c.o.ball, PositiveOrderJetBound c.o.cap τ s c.o.cap

lemma chrono_id : c.Chrono (fun s => s) :=
  ⟨.id, mapsTo_id _, fun _ _ => .id (norm_zero.trans_le c.o.rad.le) Subset.rfl⟩

lemma chrono_const {s} (hs : s ∈ c.o.ball) : c.Chrono (fun _ => s) :=
  ⟨.const s, fun _ _ => hs, fun _ _ => .const _ (norm_zero.trans_le c.o.rad.le)⟩

namespace Warp
variable [NearlyInternal.ColKernelTheory] {c} {Z : PathY} {τ : 𝓡 → 𝓡}
  (hz : c.Warp Z) (ht : c.Chrono τ)
include hz ht

lemma in_region {p} (hp : p ∈ c.D) : (τ p.1, Z p) ∈ c.region :=
  (hz.trial hp.1).region_mem (ht.maps hp.1) hp.2 (c.patch _).mem

lemma imposed : RegularOn (fun p => c.H (τ p.1, Z p)) c.D :=
  c.atmos.regular.comp
    ((ht.reg.comp (f := Prod.fst) (by fun_prop) fun _ h => h.1).prod hz.regular)
    fun _ => hz.in_region ht

lemma reg_response : RegularOn (c.respond τ Z) c.D :=
  ((hz.imposed ht).add (COp.reg_pullOp door_cBs.op hz.travel hz.lading)).congr (c.decomposition · ·)

lemma incident {a} (ha : a ∈ c.Ω) :
    LineExtensionBound c.o.sheet (fun s => c.H (τ s, Z (s, a))) c.K := by
  refine c.o.loan (c.line_reg (hz.imposed ht) ha) fun s hs => ?_
  have p := c.o.jet ((hz.clear.sub_fixed _).loan hz.near ha) hs

  have q : PositiveOrderJetBound c.o.cap (fun s => Z (s, a)) s {v | ‖v‖ ≤ c.K⁻¹} :=
    ((p.mono c.slack_less.le).map.add_const (c.y a)).congr
      (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
  exact (c.atmos.jet _ (hz.in_region ht (p := (s, a)) ⟨hs, ha⟩)).comp
    (f := fun s => (τ s, Z (s, a))) (x := s) ((ht.jet s hs).prod q)

lemma clear_response : c.Clear (c.respond τ Z) :=
  fun a ha => (((hz.incident ht ha).add (hz.self ha)).congr
    (fun s hs => c.decomposition (s, a) ⟨hs, ha⟩)).filed

end Warp

/-! ## Paying for small differences of responses

A Cauchy estimate at the level of trial placements via affine interpolation:
given two trials at seminorm distance at most e (e < slack), construct a Warp path covering
them at relative time distance e/slack. Use analyticity of response with the
ambient time held fixed. Thus the response as map of trials is Lipschitz at
cost fee/slack, uniformly across ambient times.
-/

section

def interpolate (z u : Spatial) (d : 𝓡) (p : ST) : AsymptoticVector3 :=
  ((p.1 - c.o.t) * d⁻¹) • (z p.2 - u p.2) + u p.2

lemma interpolate_left (z u : Spatial) (d : 𝓡) : freeze (c.interpolate z u d) c.o.t = u := by
  funext a
  simp [interpolate, freeze]

lemma interpolate_right (z u : Spatial) {d : 𝓡} (hd : d ≠ 0) :
    freeze (c.interpolate z u d) (c.o.t + d) = z := by
  funext a
  simp [interpolate, freeze, hd]

lemma warp_interpolate {z u} (hz : c.Trial z) (hu : c.Trial u)
    {e} (he : 0 < e) (hb : c.Bound c.y (fun a => z a - u a) e)
    {d : 𝓡} (hd : ‖d‖ = c.o.r * (e * c.fee)) :
    c.Warp (c.interpolate z u d) := by
  have x := c.lift hz.reg
  have y := c.lift hu.reg
  refine ⟨?_, fun s hs => ?_, fun a _ => ?_⟩
  · exact (((RegularOn.id (S := c.D)).fst.sub (.const _)).mul (.const _)).smul (x.sub y) |>.add y
  · have m : ‖(s - c.o.t) * d⁻¹‖ * e ≤ c.slack := by
      trop [hd, c.pos, c.o.rad, he, (c.o.centered c.o.mem).mp hs]
    exact (((hb.smul _).mono m).add hu.near).congr (fun _ _ => add_sub_assoc ..)
  · exact (((c.o.displacement.mul (.const _ d⁻¹)).smul (.const _ (z a - u a))).add
      (.const _ (u a))).filed

variable [NearlyInternal.ColKernelTheory]

lemma response_diff {z u} (hz : c.Trial z) (hu : c.Trial u)
    {s} (hs : s ∈ c.o.ball)
    {e} (he : 0 < e) (he' : e < c.slack)
    (hb : c.Bound c.y (fun a => z a - u a) e) :
    c.Bound c.y (fun a => c.response s z a - c.response s u a) ((c.fee * c.fee) * e) := by
  have ha := c.o.rad
  have k := c.fee_pos
  have p := mul_pos ha (mul_pos he k)
  obtain ⟨d, -, hd⟩ := exists_billet p
  have ne : d ≠ 0 := norm_pos_iff.mp (p.trans_eq hd.symm)
  have mem := c.o.step c.o.mem (v := d) (by trop [hd, ha, he, he', c.pos])
  have w := c.warp_interpolate hz hu he hb hd
  have t := c.chrono_const hs
  have h := (w.clear_response t).variation (fun _ => w.bound t.maps) mem
  simp only [respond, interpolate_left, interpolate_right _ _ _ ne, add_sub_cancel_left, hd] at h
  exact h.mono (by trop [c.pos, ha, he])

/-- Varying time at the anchor placement changes only the incident field.
On each patch, use the value bound on the time derivative to recover a
small price on the whole *spatial* lens. -/
lemma response_time {s} (hs : s ∈ c.o.ball) :
    c.Bound c.y (fun a => c.response s c.y a - c.response c.o.t c.y a) (c.o.r * c.fee) := by
  rw [fee, sq, ← mul_assoc]
  refine (c.local_bound (f := fun x => c.H (s, x) - c.H (c.o.t, x))
    (mul_nonneg c.o.rad.le c.pos.le) (fun a ha => ?_)).congr ?_

  · have p {t} (ht : t ∈ c.o.ball) := c.patch_H (fun _ => c.patch_mem ht ha)
    refine (c.patch _).improve ((p hs).sub (p c.o.mem)).filed (fun x hx => ?_)
    have r := c.atmos.regular.comp (f := (·, x)) (by fun_prop) (fun _ ht => c.patch_mem ht ha hx)
    refine c.excursion r.ni ?_ (fun _ ht => c.atmos.dt _ (c.patch_mem ht ha hx)) hs
    intro t ht
    exact (c.atmos.jet _ (c.patch_mem ht ha hx)).reg.hasDerivAt_dot
  · exact fun _ _ => add_sub_add_right_eq_sub ..

end

/-! ## Picard contraction recovers analytic time motion
-/

section

abbrev v := MovingDomain.dot c.Y

lemma payload_true {s a} (hs : s ∈ c.o.ball) (ha : a ∈ c.Ω) :
    c.payload (freeze c.Y s) a = curlY c.Y c.v (s, a) := by
  have m {s} (h : s ∈ c.o.ball) := c.sub (show (s, a) ∈ c.D from ⟨h, ha⟩)
  have t := c.euler.cauchy_free (p := (s, a))
    (fun _ ht => m (c.o.ord.uIcc_subset c.o.mem hs ht))
    (fun _ _ => curlY_const 0)
  have v {s} (h : s ∈ c.o.ball) := c.euler.reg.regAt (c.euler.move.nhds (m h))
  unfold Recovery.v
  rw [← c.euler.move.frame_swirl (v hs) (m hs), t,
    c.euler.move.swirl_eq (v c.o.mem) (m c.o.mem), Matrix.mulVec_mulVec]
  rfl

lemma equation {s a} (hs : s ∈ c.o.ball) (ha : a ∈ c.Ω) :
    c.v (s, a) = c.response s (freeze c.Y s) a := by
  have v := c.velocity hs
  refine (v.velo a ha).trans (congrArg₂ (· + ·)
    (c.incident (show (s, a) ∈ c.D from ⟨hs, ha⟩)) ?_)
  rw [glowAt, generated, comp_apply, ← v.place.denPush_eq]
  exact congrArg (fun f => NearlyInternal.cBs f _) (v.place.denPush_congr (eqOn_refl ..)
    fun _ hb => (c.payload_true hs hb).symm)

lemma star : TimeStar c.D c.o.t :=
  fun _ hp _ ht => ⟨c.o.ord.uIcc_subset c.o.mem hp.1 ht, hp.2⟩

variable [NearlyInternal.ColKernelTheory]

/-- Integrating trial velocity from anchor yields another Warp. -/
lemma update {Z} (hz : c.Warp Z) :
    ∃ Z', c.Warp Z' ∧ (∀ a, Z' (c.o.t, a) = c.y a) ∧
      ∀ a ∈ c.Ω, ∀ s ∈ c.o.ball,
        HasDerivAt (fun t => Z' (t, a)) (c.respond id Z (s, a)) s := by
  let V := c.respond id Z
  have vr : RegularOn V c.D := hz.reg_response c.chrono_id
  have vc : c.Clear V := hz.clear_response c.chrono_id
  have vb : ∀ s ∈ c.o.ball, c.Bound c.y (freeze V s) c.fee := fun _ => hz.bound (mapsTo_id _)
  let X := fun p : ST => intervalIntegral c.o.t p.1 (fun s => V (s, p.2))
  have xr : RegularOn X c.D := vr.timePrimitive c.op.isOpen c.star
  let Z' := fun p : ST => X p + c.y p.2
  have r : RegularOn Z' c.D := xr.add (c.lift c.place.reg)
  have i a : Z' (c.o.t, a) = c.y a := by simp [Z', X]
  have d a (ha : a ∈ c.Ω) s (hs : s ∈ c.o.ball) :
      HasDerivAt (fun t => Z' (t, a)) (V (s, a)) s :=
    (hasDerivAt_primitive c.op.isOpen c.star vr.ni (p := (s, a)) ⟨hs, ha⟩).add_const (c.y a)
  have t s (hs : s ∈ c.o.ball) : c.Trial (freeze Z' s) := by
    refine ⟨c.freeze_reg r hs, ?_⟩
    simpa only [freeze, i] using (c.excursion_bound r d vb hs).mono c.inset.le
  refine ⟨Z', ⟨r, fun _ hs => (t _ hs).near, fun a ha => ?_⟩, i, d⟩
  exact (c.o.primitive (vc.loan vb ha) (c.line_reg r ha).ni (d a ha)
    (fun _ hs => (t _ hs).norm ha)
    (((c.inset.trans c.slack_one).trans c.large).le)).filed

/-- Approximate the true motion in size and paired differences. -/
def Within (e : ℝ) :=
  ∃ Z, c.Warp Z ∧ ∀ s ∈ c.o.ball, c.Bound c.y (fun a => c.Y (s, a) - Z (s, a)) e

lemma improve {e} (he : c.Within e) (hp : 0 < e) (hs : e < c.slack) :
    c.Within (c.o.r * (c.fee * c.fee) * e) := by
  obtain ⟨Z, hz, h⟩ := he
  obtain ⟨Z', hz', i, d⟩ := c.update hz
  refine ⟨Z', hz', fun t ht => ?_⟩
  have p := c.excursion_bound (c.regular.sub hz'.regular)
    (V := fun p => c.v p - c.respond id Z p)
    (fun _ ha _ ht => (c.time_deriv c.regular ha ht).sub (d _ ha _ ht))
    (fun _ ht => (c.response_diff (c.trial ht) (hz.trial ht) ht hp hs (h _ ht)).congr
      fun _ ha => congrArg (· - _) (c.equation ht ha)) ht
  change c.Bound c.y (fun a => _ - (c.y a - _)) _ at p
  simpa only [i, sub_self, sub_zero, ← mul_assoc] using p

lemma close (ε : ℝ) (hε : 0 < ε) : c.Within ε := by
  let q := c.o.r * (c.fee * c.fee)
  let e := c.o.r * c.fee
  have qp : 0 < q := mul_pos c.o.rad (mul_pos c.fee_pos c.fee_pos)
  have ep : 0 < e := mul_pos c.o.rad c.fee_pos
  have h (n : ℕ) : c.Within (q ^ n * e) := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      refine ⟨fun p => c.y p.2, ⟨c.lift c.place.reg, fun _ _ => ?_,
        fun a _ => (LineExtensionBound.const _ (c.y a)).filed⟩, fun _ => c.near⟩
      exact (Bound.zero c.slack_pos.le).congr (fun _ _ => sub_self _)
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact c.improve ih (mul_pos (pow_pos qp _) ep)
        ((mul_le_of_le_one_left ep.le (pow_le_one₀ qp.le c.contraction.le)).trans_lt c.inset)
  obtain ⟨n, -, hn⟩ := exists_power_small qp.le c.contraction e hε
  obtain ⟨Z, w, b⟩ := h n
  exact ⟨Z, w, fun _ ht => (b _ ht).mono hn⟩

/-- Recover the true position as analytic by closure. -/
lemma position {a} (ha : a ∈ c.Ω) : LineExtensionBound c.o.sheet (fun t => c.Y (t, a)) c.K := by
  apply LineExtensionBound.of_approx
  intro ε he
  obtain ⟨Z, w, b⟩ := c.close ε he
  exact ⟨fun t => Z (t, a), c.o.improve (w.clear a ha)
    (fun _ ht => ((w.trial ht).norm ha).trans (le_add_of_nonneg_right he.le)),
    fun _ ht => (b _ ht).single a ha⟩

lemma warp : c.Warp c.Y :=
  ⟨c.regular, fun _ ht => (c.trial ht).near, fun _ ha => (c.position ha).filed⟩

lemma clear_v : c.Clear c.v :=
  fun _ ha => ((c.warp.clear_response c.chrono_id _ ha).loan.congr
    (fun _ ht => c.equation ht ha)).filed

/-- Velocity variation still gains one factor of time-radius. -/
lemma osc {s} (hs : s ∈ c.o.ball) :
    c.Bound c.y (fun a => c.v (s, a) - c.v (c.o.t, a)) (c.o.r * c.K ^ 6) := by
  have p := c.response_diff (c.trial hs) (c.trial c.o.mem) hs
    (mul_pos c.o.rad c.fee_pos) c.inset (c.near hs)
  rw [show c.fee * c.fee * (c.o.r * c.fee) = c.o.r * c.K ^ 6 by unfold fee; ring] at p
  have q := (c.response_time hs).mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ c.large.le (show 2 ≤ 6 by decide)) c.o.rad.le)
  exact (p.trans q).congr (fun _ ha =>
    congrArg₂ (· - ·) (c.equation hs ha) (c.equation c.o.mem ha))

end

/-! ## Closing estimates

Differentiate the velocity variation bound for acceleration (with pairs).
Pair estimates convert into frame relative to anchor frame; use to control
dynamic gradients of velocity and acceleration.
-/

abbrev accel := MovingDomain.dot c.v

lemma regular_v : RegularOn c.v c.D := c.euler.reg.mono c.sub

lemma regular_accel : RegularOn c.accel c.D :=
  c.regular_v.timeDot c.op.isOpen

/-- Differentiate a bound, allowing a constant offset. -/
lemma deriv_lineExtensionBound {f f' : 𝓡 → AsymptoticVector3} {A} {x : AsymptoticVector3}
    (h : LineExtensionBound c.o.sheet (fun s => f s - x) (c.o.r * A))
    (hd : ∀ s ∈ c.o.ball, HasDerivAt f (f' s) s) :
    LineExtensionBound c.o.sheet f' A := by
  have g := c.o.cd h 1
  rw [dirDerivWithin_deriv, norm_one, ← div_eq_mul_one_div, mul_div_cancel_left₀ _ c.o.rad.ne'] at g
  exact g.congr fun _ hs => ((hd _ hs).sub_const x).deriv.symm

variable [NearlyInternal.ColKernelTheory]

lemma accel_lineExtensionBound {a} (ha : a ∈ c.Ω) :
    LineExtensionBound c.o.sheet (fun s => c.accel (s, a)) (c.K ^ 6) :=
  c.deriv_lineExtensionBound (x := c.v (c.o.t, a))
    ((c.clear_v.sub_fixed (fun a => c.v (c.o.t, a))).loan (fun _ h => c.osc h) ha)
    (fun _ => c.time_deriv c.regular_v ha)

lemma accel_bound {s} (hs : s ∈ c.o.ball) : c.Bound c.y (freeze c.accel s) (c.K ^ 6) := by
  refine ⟨fun _ ha => (c.accel_lineExtensionBound ha).bound hs, fun a b ha hb => ?_⟩
  have p := (c.clear_v.sub_fixed (fun a => c.v (c.o.t, a))).pair (fun _ h => c.osc h) ha hb
  rw [mul_assoc] at p
  exact (c.deriv_lineExtensionBound (x := c.v (c.o.t, a) - c.v (c.o.t, b))
    (p.congr (fun _ _ => sub_sub_sub_comm ..))
    (fun _ ht => (c.time_deriv c.regular_v ha ht).sub (c.time_deriv c.regular_v hb ht))).bound hs

lemma relative_inv {a} (ha : a ∈ c.Ω) :
    LineExtensionBound c.o.sheet (fun s => (jacAt c.y (freeze c.Y s) a)⁻¹) 1 := by
  refine ((c.warp.relative ha).inv_unit_det ?_).mono (one_pow _).le
  intro s hs
  rw [jacAt, Matrix.det_mul, Matrix.det_nonsing_inv, c.place.vol _ ha,
    Ring.inverse_one, (c.velocity hs).place.vol _ ha, mul_one]

lemma spatial {U : PathY} {A} (hr : RegularOn U c.D) (hf : c.Clear U)
    (hb : ∀ s ∈ c.o.ball, c.Bound c.y (freeze U s) A) {a} (ha : a ∈ c.Ω) :
    LineExtensionBound c.o.sheet (fun s => jacY c.Y U (s, a)) A := by
  have g := hf.jac hr (fun _ hs _ h => (hb _ hs).pair h ha) ha
  refine ((g.matMul (c.relative_inv ha)).mono (mul_one _).le).congr fun s _ => ?_
  unfold jacAt
  beta_reduce
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (c.det ha),
    ← mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ (c.det ha)]
  rfl

lemma gradient {a} (ha : a ∈ c.Ω) :
    LineExtensionBound c.o.sheet (fun s => strain c.Y (s, a)) c.fee :=
  c.spatial c.regular_v c.clear_v (fun _ => c.vel_bound) ha

lemma dot_gradient {a} (ha : a ∈ c.Ω) :
    LineExtensionBound c.o.sheet (fun s => MovingDomain.dot (strain c.Y) (s, a)) (c.K ^ 6) := by
  have p := c.gradient ha
  have q := c.spatial c.regular_accel (fun _ h => (c.accel_lineExtensionBound h).filed)
    (fun _ => c.accel_bound) ha
  have e : c.fee * c.fee ≤ c.K ^ 6 := by
    rw [fee, ← pow_add]
    exact pow_le_pow_right₀ c.large.le (by decide)
  refine (q.sub_same ((p.matMul p).mono e)).congr fun s hs => ?_
  exact c.euler.move.dot_jacY (c.regular_v.regAt (c.op.isOpen.mem_nhds ⟨hs, ha⟩))
    (c.sub (show (s, a) ∈ c.D from ⟨hs, ha⟩))

lemma caught : Catch c.Y c.Ω c.o.t c.o.r (c.K ^ 64) := by
  have p : c.K ^ 6 ≤ c.K ^ 64 := pow_le_pow_right₀ c.large.le (by decide)
  have q : c.fee ≤ c.K ^ 64 := pow_le_pow_right₀ c.large.le (by decide)
  have b s (hs : s ∈ c.o.ball) := c.vel_bound hs
  refine ⟨fun _ ha => c.o.jet ((c.position ha).mono (c.cheap.le.trans q)) c.o.mem,
    fun _ ha => c.o.jet ((c.clear_v.loan b ha).mono q) c.o.mem,
    fun _ ha => c.o.jet ((c.accel_lineExtensionBound ha).mono p) c.o.mem,
    fun _ ha => c.o.jet ((c.gradient ha).mono q) c.o.mem,
    fun _ ha => c.o.jet ((c.dot_gradient ha).mono p) c.o.mem,
    ?_, fun _ ha => c.o.jet (c.warp.relative ha) c.o.mem⟩
  exact fun _ ha _ hb => c.o.jet ((c.clear_v.pair b ha hb).mono
    (mul_le_mul_of_nonneg_right q (norm_nonneg _))) c.o.mem

end Recovery

omit [Scale]

public theorem reboot_theory [NearlyInternal.ColKernelTheory] : RebootTheory where
  reboot hr k s e slice atmos inc pos vort :=
    Recovery.caught ⟨⟨_, _, hr⟩, _, _, _, _, _, _, _, k, s, e, slice, atmos, inc, pos, vort⟩

end PressureFeedback.Geo

end

end OAI.MathematicalPhysics.NavierStokes
