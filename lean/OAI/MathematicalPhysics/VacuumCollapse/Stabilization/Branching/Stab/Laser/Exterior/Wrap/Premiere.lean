module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.StageDoor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Projector
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.WrapPassive
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.InsideAccent
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap

/-!
# Final readout: bordered test expansions

Provider of the pinned `Dark` and `Projector` APIs.
As in `Loom`, aperture agreement lets us test on the dressed exterior;
here we return the film estimates for both paths and tangents and compare
at passive points.

## Pin with and without border

Guide to the **exterior** part of bordered WKB response. Compare IV,
especially K7.1, Hl2.2 and Hl3.2–3 (TeX labels `iv:K7.1` etc.). Here is the
version for the IV application, not claiming the intermediate results in
the paper in their full generality.

`Aperture.Answer` is at approximate-solution level. It is a linearized
response at the *laser* background, with twist z. Its equation is written
in the Eulerian variables: on the zone, variation of F (including wired
actuation) equals source error plus a⁴ times a target force. Here a⁴=1/K;
`F` has the acceleration normalization; the actuation target (entering via
`Take.extra`) is also scaled by a⁴. At pin the response page vanishes (no
tape control; this is the sense of "no controls" in the pin bullet of
`Request`). Along with the negligible source and polynomial field bounds,
we get the linearized slot law; see `Stint`. At pin these bounds are on
compact time intervals since z needn't be unit. `Request.TargetOK` includes
smoothness, subpower bounds and support conditions on both targets (e.g.
force away from the red ray).

* Unbordered test: `Aperture.Good.pin` for `Pinning … false` (outside the
  hole, if applicable).
* `Pole.Dark.border`: bordered test (`Pinning … true`, window at the
  putative pole). We can still solve, but may pay extra force along the
  columns of the lamp, with subpower coefficients; i.e. we *add* it to the
  force target. The columns have the right twist and are incorporated as
  Eulerian, not moving, force profiles. We do **not** fix any normalization
  vector for the laser response.
* `Pole.Projector.flash`: again the bordered test, but prescribe a
  *macroscopic* response s at the original background with these
  devices/parameters (`Key.Broadcast`, at offset zero; s is its
  through-wave part). Here take an actuation target of zero, and force
  target vanishing even on whole diamonds. We can realize this response to
  leading order. First, our extra force is O(a) in coefficients. Note that
  s itself may already correspond to a force including lamp columns: one
  just has to meet the flash hypotheses for that *combined* target.

Here O allows subpower losses. The field conclusion is in `Flash`, with
`Screening` for the background. (We test variations in their two real
channels.) Think of `l`, `dl` as exterior slow representatives, `l₀`, `dl₀`
as their versions for the original solution and s. `Reads` ties the latter
variation to s (field agreement in the exterior, slot agreement). Their
films (including aligned fields and slots) have the following accuracy: the
background films differ by O(a); the variations `l.dfilm dl`, `l₀.dfilm dl₀`
include the alignment variation: divide the laser variation by a⁴ and
again the difference is O(a). See `LiltGrade` for the jet senses and twist
weights (in particular the scaled tests in the band). Slots of the slow
representatives give actual slots. And at passive points we get comparison
up to negligible errors, in value, between slow representative and actual
(still approximate-solution level) laser field or response: tested at `l.Y x`,
for x in the exterior clear region away from the lanes; here variation
means Eulerian variation (at that point), and the error allows a
`fee` factor for twist growth. See the passive file (`pleat`, `freeze` path in
this module). These data are for further readout comparisons; we do not
require a general assertion of agreement through derivatives of the final
passive readings here. Nor do we require differentiating flash responses in
parameters. These tests allow varying parameter and twist (hyper notation).

## How to earn it

Unknown border payment: augment the exterior raw state `Ink` with a credit.
`mix` takes account of the corresponding extra columns in the defect, for
the whole coefficient recursion, including the effects of the moving
alignment. This works particularly well:

* the columns vanish on the interior diamonds, so they don't interfere with
  any matching;
* the extra term has the same form as a force target, with all required jet
  bounds even in family tests. `Treasury`: price the columns down first so
  credits can be treated as bounded in tests, at a mere subpower cost in
  the solve;
* credit fits right into the slow rating of the raw state (`slowInk`).

Now play the same matching games as without the border. Recall the key
step: in a mean solve (stage A, even row n, in pin), solve for the given
compatible obstruction S (`Handbill.pinned`, `Revue.pin`). We use the
messages from each diamond: through-forcing and provisional incoming phase.
As usual, we can peel off a provisional backed mean in the exterior, to
reduce to a global smooth forcing F matching those local through-forcings.
Compute the offset: tentative exterior incoming phase (including that
provisional mean) minus interior provisional phase, at the seam.

Now call macro playback for F and this offset. It is *here* that the border
is needed: playback may pay credits to change F, hence we will include
those same credits in the row. `DuetPlan.accompany` captures the
obligation. The macro through-wave gives the rest of the backed mean
correction; see `Prelude.fill`. On the exterior, mean equation
schematically: `S + hum(mean) - credit columns + shift stress = 0`. The
mean and credit go in at order n. The stress is supplied by the order n−1
shift (cross term with the background kick). Adding that through-wave's
long read minus short read changes the tentative incoming phase to the one
we deliver (on duty on each seam): see `Pays`. So the remaining game,
including the interior receipt law and the polynomial outgoing shift reply,
closes in the same way as without border (`Broadcast.receipt`,
`ShiftPlayer`). Thus this still implements the simultaneous correction of
K7.1, with short/long decomposition at the seam.

Prescribed leading term (flash case): `Exhibit`, n=4. Here the clearance
condition (`IPin`, `Clear`) lets us assume *both* initial messages zero.
And S is pure forcing (`Scene.first`, `pure_test`). So now instead take
provisional mean zero. We can use offset zero. Use the prescribed broadcast
itself and charge **no credit** at this step. This fixes a label for the
slow leading term including zero credit. See `Handbill.opening`.

Tracking: this extra identification fits into the existing exterior engine
by a special badge (`Tour.ribbon` for the request; `Tour.solo` a raw lift
of the prescribed macro response). See `Engine.Rig.Rate.premium`: in pin
the raw slow part, including credit, is O(a⁴) (label-free case), or O(a⁵)
after subtracting a⁴ times our label. Indeed shifts are invisible in this
screen; so are pure wave corrections, and label propagation also plays well
with log interpolation and completion (global game + saturation, as in
`GlobalK.Engine`). There is no need to preserve the identity of the
prescribed broadcast in the diamonds at readout.

Readout: `tipJar` is the extra payment after undoing the scaling.
`Encore.flash` (`Accent`-style Taylor argument) gets the afterimage, the
prescribed leading term after decoding from raw state to films. This gives
`Process.PremiumAPI`. As usual, we still pass through postprocessing
(dressing for the tip, aperture) to get actual answers. Here we join
`Premium` and `Outer.Link` for the *same* request. We have used a
payment-adjusted force throughout the answering process (see `finalForce`).

Breadcrumbs (browse also by declaration names above):

* `GlobalK`: `Request`, `Game`, `Receipt`, `Pin`, `Engine`.
  For macro specs: Port/Control (`Broadcast`, `Playback`).
* Exterior coefficient solves: `Inside` (e.g. `Mixer`, `Cantabile`,
  `Arrangement`, `Tour`). Engine propagation: `Algebra`.
* Premium decoding: `Inside` (`Flashback`, `Recording`), `StageDoor`.
* Here (`Wrap`): `makeDarkAPI`, `makeProjectorAPI`.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Board Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open Aperture (Outer)
open Branching.Stab.Laser.GlobalK (Request probe)
open Branching.Stab.Pole SmoothBranching.Stab.Pole
open scoped SmoothBranching.Weyl.Fast Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.Cx
sb_fix_matrix

attribute [local instance] makeOuter makeData

variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount]
variable [Process] [Finale] [Cusp.Engine]
variable [Tracks] [Lamp] [GlobalK.Bouquet] [Aperture.Data]
variable {e : Cal.Env}

local notation "P" => Cue e
local notation "B" => board e
local notation "U" => disk e
local notation "H" => (e.θ.prominence : ℝ)
local notation "l₀" => Process.root e
local notation "l(" q ")" => Scroll.l (Process.path e q)
local notation "τ" => Base.show0 e

variable [Layout.Suit]

section

variable [Requested] [Outer.Link] [Process.PremiumAPI]

omit [Layout.Suit] in
lemma paid (he : Requested.valid e) {r : Request e} (hr : Asked r)
    (hp : r.kind = .pin) (hb : r.border) :
    ∃ c : Hy (Cx (V e.n)), ∃ d, Process.Premium r c ∧
      Aperture.Answer (((Aperture.band e).fn r.point).take (τ).toTake)
        (Album.Base.venue e + 4) (Aperture.zone e r.point) r.kind r.twist
        (r.force + (Lamp.source e).send (τ).P r.twist c) r.act d ∧
      ∀ i, Ev (Outer.Agree e (d (probe i)) (Outer.response r (probe i))) := by
  obtain ⟨d, hd, agree⟩ := Outer.Link.answer he (r := r) ⟨hr.good, hr.linear, hr.disk⟩
  obtain ⟨c, hc⟩ := Process.PremiumAPI.premium he hr hp
  refine ⟨c,d,hc,?_,fun i => agree _ (.const _)⟩
  have eqn [UIdx] :
      Outer.paid r = r.force + (Lamp.source e).send (τ).P r.twist c := by
    rw [Outer.paid,ite_eq_left hb]
    exact hc.paid
  simpa only [eqn] using hd

public theorem makeDarkAPI : DarkAPI where
  dark he := by
    constructor
    intro p z q m hp hz ht
    obtain ⟨c,d,hc,hd,_⟩ := paid he (r := .target .pin p z q m true 0)
      ⟨.of_pin (Loom.limited (Loom.mem.mp hp)) hz ht,(by intro h; cases h),hp⟩ rfl rfl
    exact ⟨c,d,hc.cost,hd⟩

end

variable [Capsule.ForwardAPI] [Capsule.ClipAPI] [MoldAPI] [MoldStencilAPI]
variable [Cusp.EmitAPI] [Cusp.LocatorAPI]

namespace Knot

variable (h : Knot e)
include h

section
open scoped SmoothBranching.Ultra.Grow
omit [Lamp] [GlobalK.Bouquet]

omit [Capsule.ForwardAPI] [Capsule.ClipAPI] [MoldAPI] [MoldStencilAPI]
  [Cusp.EmitAPI] [Cusp.LocatorAPI] in
lemma in_front {p : Hy P} (hp : Ev (p ∈ U)) {x : Hy Sp} (hx : Ev (x ∈ passive e)) :
    Ev (l(p).Y x ∈ (B).front l(p)) := by
  filter_upwards [h.fit hp, hx] with _ hf hx
  exact (h.axle.Y_face hf x).mpr ⟨hx.1.1.1, hx.1.2⟩

lemma coherent {p : Hy P} (hp : Ev (p ∈ U)) :
    Ev (∀ t, deriv l(p).frame t =
      Frame.field (Reduced.decode ∘ l(p).under) (B).tag.r t (l(p).frame t)) := by
  filter_upwards [h.aux_field hp] with _ k t
  rw [← Ground.uncurry_curry l(p).under]
  exact (k t trivial).deriv

lemma screen {p : Hy P} (hp : Ev (p ∈ U)) :
    Screening e p l₀ l(p) where
  root := h.compliant.origin
  alignment := .of_forall rfl
  slots := h.slots_eq hp
  origin := h.root_proper
  proper := h.licensed hp
  coherent := h.coherent hp
  coherent₀ t := eventually_const.mp (by
    filter_upwards [h.coherent Loom.zero, h.compliant.start] with _ k j
    rw [← j.slow]
    exact k t)
  rate := by
    have k := Accent.decrease h.axle
      (show H ≤ H+4 by exact le_add_of_nonneg_right (by norm_num)) h.compliant.roll.lilt
    exact (k.freeze Loom.zero).rescale (c := 1) (by ugrow [])
      (h.compliant.start.mono fun g _ => by rw [g.slow,one_smul])
  change := by
    obtain ⟨_,a,_⟩ := h.compliant.ahead
    obtain ⟨b,_,hb,k⟩ := a.diff
    have hg : b ≺ pulse.σ := hb
    refine (k.freeze hp).combine (a.rate.freeze hp) (c := 1)
      (d := pulse.σ) ⟨?_,?_⟩ (.of_forall (fun _ => ?_))
    · ugrow [hg,pulse.σ_sub,pulse.a_sub]
    · ugrow [pulse.σ_sub,pulse.a_sub]
    · rw [one_smul]; exact (sub_add_cancel _ _).symm
  passive_eval x hx := by
    refine h.pleat.passive hp (hx.mono fun t => t.1.1) (hx.mono fun t => t.2) ?_
    filter_upwards [h.u_eq hp, h.in_front hp hx] with _ hu hy
    rw [h.outside_eq] at hu
    exact hu hy

end

lemma glimpse {r : Request e} (hr : Asked r) (hw : Tour.Wants r)
    {c : Hy (Cx (V e.n))} (hc : Process.Premium r c)
    {d : Hy (Cx (Laser.Band e.θ))}
    (hd : ∀ i, Ev (Outer.Agree e (d (probe i)) (Outer.response r (probe i)))) :
    ∃ dl₀ dl, Pole.Flash e l₀ l(r.point) r.twist r.song d dl₀ dl := by
  obtain ⟨dl₀,j,read⟩ := hc.flash hw
  have hp := Loom.point hr
  have align (i) : Ev (Outer.Agree e (d (probe i)) (shuttle r i)) := by
    filter_upwards [hd i] with _ k
    rw [← response_key]
    cases i <;> exact k
  have ht : Ev ((0 : ℝ) ∈ Metric.ball 0 6) := .of_forall Accent.ball_zero
  refine ⟨dl₀, fun i => (Process.response r i).l,
    j.origin, ?_, read, fun i => (align i).mono fun a => a.slots,
    fun i => (j.rate i).freeze ht, fun i => (j.change i).freeze ht, ?_⟩
  · filter_upwards [(h.compliant.pair_roll hr).proper,hp] with _ k hp
    exact (k r.point hp).lilt
  intro i x hx
  refine (h.freeze hr).passive_d (h.twist hr) hp (hx.mono fun t => t.1.1)
    (hx.mono fun t => t.2) i ?_
  filter_upwards [align i,h.in_front hp hx,h.fit hp] with _ a hy hf
  exact (a.u (h.visible r.point hy)).trans (h.axle.dsew_front hf hy)

variable [Requested] [Outer.Link] [Process.PremiumAPI]

lemma projector (he : Requested.valid e) {p : Hy P} (hp : Ev (p ∈ U)) :
    Projector e p l₀ l(p) where
  toScreening := h.screen hp
  flash {z q s w Z} hz ht hc hb := by
    let r : Request e := .target .pin p z q 0 true s
    have hr : Asked r :=
      ⟨.of_pin (Loom.limited hp) hz ht,(by intro h; cases h),Loom.mem.mpr hp⟩
    have hw : Tour.Wants r := ⟨.of_forall rfl,hc,w,Z,hb⟩
    obtain ⟨c,d,k,a,g⟩ := paid he hr rfl rfl
    exact ⟨c,d,k.cheap hw,a,h.glimpse hr hw k g⟩

end Knot

public theorem makeProjectorAPI
    [Requested] [Optics.Threats] [Layout.World] [Layout.Basic]
    [Mount.API] [Spot] [Plan.API] [Album.Media] [SilverAPI] [Process.API] [Finale.API]
    [Aperture.API] [Outer.Link] [Process.PremiumAPI] :
    ProjectorAPI where
  showtime he _ hp := ⟨_,_, (knot he).projector he (Loom.mem.mp hp)⟩

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Wrap.makeDarkAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Wrap.makeProjectorAPI
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap
