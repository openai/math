module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.ForceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Theatre.Publish

-- internal

/-!
# Mixed source estimates through the print interaction

1. Symbol/plot bounds on the proper source even in dirty calculations.
2. Gauge refinement used for sharp results in the clean setting. Always
unchanged nominal wave; only information on its variation gets adjusted.
`publish` sends data in additional channels to certify the gauge change
through retarded synthesis.
3. Formulas for nominal and variation under the incident response
assumptions on the two beams.

The force estimates here at the level
of actual burst fields are derived from the priced LF algebra
statements in `Canon.Engine`. Files in `Canon.Scene`, namespace `Theatre`:

* `Spaces`: slow differential algebra, completeness and plots,
  rig geometry and nominal phases;
* `Calibration`: lineup transfer (scaling + untwisting), nominal
  solution and dirty estimates; physical velocity, solving the
  actual shell over dual numbers too;
* `Decor`: dual rig geometry, construction of the input and
  solution of the Engine in LF units;
* `Publish`: response back to actual fields, and extracting sharp
  estimates using the spectral readings.

In particular, the construction is carried out in an algebra of
families over all the inputs. This allows us to coordinate the
published channels on all the requested plots, even though solutions of
the Engine are not uniquely prescribed.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false
open scoped Dominance

open ER
open Ep (K)

open Theatre -- internal

-- begin internal

section
variable [Epoch] {e d : ℝ}

private def litPacket (p : Polar) (u v : Burst) (w : Window) : Packet .lit := ⟨p, u, v, w⟩

private def light [Ladder] (f : Speeds e d) : Theatre .lit := ⟨e, d, f⟩

open Classical in
private def prepare [Cur] (e d : ℝ) : Packet .lit → Printout :=
  if _ : Ladder then
    if f : Speeds e d then (light f).draft else 0
  else 0

end

-- end internal

/-- Lineup publication rule: output of the lit theatre (with fallback
and override of actual force channels, so total and printing those
channels exactly). -/
def publish [Epoch] [Cur] (e d : ℝ) (p : Polar) (u v : Burst) (w : Window) : Printout := /-impl-/
  override (litPacket p u v w) (prepare e d (litPacket p u v w))

variable [Epoch]

theorem publish_F [Cur] (e d : ℝ) (p : Polar) (u v : Burst) (w : Window)
    (x : X 4) (i : IdS) :
    publish e d p u v w x (.F i) = u.force x i := /-impl-/
  Eq.refl _

theorem publish_dF [Cur] (e d : ℝ) (p : Polar) (u v : Burst) (w : Window)
    (x : X 4) (i : IdS) :
    publish e d p u v w x (.dF i) = v.force x i - (4*w.reset) • u.force x i := /-impl-/
  Eq.refl _

variable {e d h : ℝ} {n : ℋ Base} {p : ℋ Polar} {u v : ℋ Burst}
variable {w : ℋ Window} {t : ℋ Payload} {x : ℋ (X 4)}

-- begin internal

private lemma speeds_of (s : Valid e d n p u h) : Speeds e d :=
  ⟨s.polar.slow, s.polar.gap, s.polar.hi⟩

private lemma pack_modt (g : Base.Ok n) (hx : World x) : K.Modt (n.pack x) := by
  unfold Base.pack
  dominance only [(g.g x hx).kval, (g.a x hx).kval, (g.s x hx).kval, (g.lam x hx).kval,
    (g.f x hx).kval]

private lemma pack_plot {u : ℋ (ℝ → Burst)} {m : PlotKind} {p : ℋ (ℝ → Polar)}
    (g : Base.Ok (u 1).b) (slots : Burst.Path m p u) (hx : World x) :
    K.Plot m (fun t => (u t).b.pack x) :=
  (Scale.Plot.const (pack_modt g hx)).congr (fun t ht =>
    (slots.fixed t ht).mono (fun e => by rw [e]))

-- end internal

variable [ladder : Ladder]
include ladder

namespace Valid

/-- Even dirty, the peeled top force is a symbol. -/
theorem force_sym (s : Valid e d n p u h) (hx : World x) :
    K.Sym d (2 + 4*h) (p.strip u.force) x := /-impl-/
  (strip_mild _).regular ((dimSample (speeds_of s) s).pt hx)

theorem force_mute (s : Valid e d n p u h) (hx : World x)
    {i : Slot} (m : Burst.Mute p u i x) :
    K.Negl (u.force x) := /-impl-/
  ((dimSample (speeds_of s) s).pt hx).force_mute m

theorem force_plot {p : ℋ (ℝ → Polar)} {u : ℋ (ℝ → Burst)} {m : PlotKind}
    (s : ∀ t : ℋ ℝ, K.PlotDom m t → Valid e d n (p t) (u t) h)
    (path : Polar.Path m p)
    (slots : Burst.Path m p u)
    (hx : World x) :
    K.Plot m (fun t => (p t).strip (u t).force x) := /-impl-/ by
  have g := s 1 .one
  let q : (dim (speeds_of g) h).Move := {
    m := m
    path := fun t => ⟨p t, u t, n⟩
    adm := fun t ht => (dimSample _ (s t ht)).adm
    polar := path
    fixed := fun _ _ => Ev.all rfl
    base := fun _ => pack_plot g.regular.toOk slots
    single := slots.single
    help := trivial }
  exact (strip_mild _).plot q x hx

end Valid

-- begin internal

private def litSample (s : Lit e d p u v w) : (light (speeds_of s.valid)).Sample :=
  ⟨litPacket p u v w, s⟩

private lemma publish_out (f : Speeds e d) (p : Polar) (u v : Burst) (w : Window) [Cur] :
    publish e d p u v w = (light f).out (litPacket p u v w) := by
  rw [publish, prepare, dite_eq_left ladder, dite_eq_left f]; rfl

-- end internal

namespace Lit

/-- The published channels satisfy the compatibility
and covariance equations up to tiny errors. -/
theorem cert (s : Lit e d p u v w) :
    Certified u.b v.b w.chart (publish e d p u v w) := /-impl-/ by
  simp only [publish_out (speeds_of s.valid)]
  exact (litSample s).cert

theorem sym (s : Lit e d p u v w) (hx : World x) :
    K.Sym d 10000 (p.strip (publish e d p u v w)) x := /-impl-/ by
  simp only [publish_out (speeds_of s.valid)]
  exact (light _).stripped_mild.regular ((litSample s).pt hx)

theorem mute (s : Lit e d p u v w) (hx : World x)
    {i : Slot} (m : Burst.Mute p u i x) (m' : Burst.Mute p v i x) :
    K.Negl (publish e d p u v w x) := /-impl-/ by
  simp only [publish_out (speeds_of s.valid)]
  exact out_mute ((litSample s).pt hx) m m'

theorem plot {p : ℋ (ℝ → Polar)} {u v : ℋ (ℝ → Burst)} {m : PlotKind}
    (s : ∀ t : ℋ ℝ, K.PlotDom m t → Lit e d (p t) (u t) (v t) w)
    (path : Polar.Path m p)
    (slots : Burst.Path m p u)
    (vel : Burst.Path m p v)
    (hx : World x) :
    K.Plot m (fun t => (p t).strip (publish e d (p t) (u t) (v t) w) x) := /-impl-/ by
  have g := (s 1 .one).valid
  have f := speeds_of g
  simp only [publish_out f]
  let q : (light f).Move := {
    m := m
    path := fun t => litPacket (p t) (u t) (v t) w
    adm := fun t ht => (litSample (s t ht)).adm
    polar := path
    fixed := slots.fixed
    base := fun _ => pack_plot g.regular.toOk slots
    single := slots.single
    help := ⟨vel, fun _ _ => .all rfl⟩ }
  exact (light f).stripped_mild.plot q x hx

/-- The L²-scaled and peeled nominal force is calibrated by
incoming intensities and the frozen dust column. -/
theorem calibration (s : Lit e d p u v w) (f : Fits d p u v w t) (hx : World x) :
    K.Bd 0 (p.L^2 • p.strip u.force x) ∧
    K.Bd (-0.4 * Ep.l) (p.L^2 • p.strip u.force x - calibrate p u w t x) := /-impl-/
  Focus.calibration ⟨(litSample s).pt hx, t, f⟩

/-- Given discrepancy bounds, the L²-scaled and peeled
canonical force variation is predicted by the whole nominal
force times the incoming discrepancy. (This variation is after
the reset.) -/
theorem discrepancy (s : Lit e d p u v w) (f : Fits d p u v w t) (hx : World x)
    {r : ℝ} (sz : DiscBound e d p u v w x r) :
    let du : ℋ CT := newForce (publish e d p u v w)
    K.Bd r (incoming p u v w x) ∧
    K.Bd (r - 0.8*e)
      (p.L^2 • (p.strip du x - incoming p u v w x • p.strip u.force x)) := /-impl-/ by
  simp only [publish_out (speeds_of s.valid)]
  exact Focus.discrepancy ⟨(litSample s).pt hx, t, f⟩ sz

end Lit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
