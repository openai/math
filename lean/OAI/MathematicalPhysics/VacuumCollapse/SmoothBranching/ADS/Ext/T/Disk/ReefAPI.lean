module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.BowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterToll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderFront
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Seat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Private disk recipes and power
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
## Recipes for private disk beams

Data adjunct to `Engine`: we will make the stave of a pen via the lens,
feeding in the shots built via the near-flat beam mechanism (`Bow`).
This file specifies how we parametrize the stave through all the uses
(even the preliminary private-disk calculations without an end taper)
and in real rendering. Compare ADS `tprivate`, especially the renewal
of the long chords.

One pen (cell), given a ticket print, gets a `Raft`; beyond this it
only needs the metric and a taper switch (wax). With the wax on, there
is an extra cutoff of the beam near the edge of the disk. At 0 the
extra cutoff vanishes, and at 1 it is fully active as a pair of ramps
in the last band. Through this deformation the light cutoff and the
canvas cutoff are compatible.
-/

section
open Ultra ZoomCalc
open Bow

/-- Setup of the beam in belt coordinates, and wall coordinate as
a function of those coordinates. The `awake` bit is replaced in use. -/
structure Raft (A : Type) where
  kit : Setup A
  zone : Space A → A

namespace Raft

variable {A : Type}

def setup (d : Raft A) (e : Bool) : Setup A :=
  { d.kit with awake := !e }

variable [Field A]

def wallCore (o : Ops A) (wax x : A) : A :=
  1 - ramp o 0.2 0.4 wax * (1 - ramp o 0.4 0.5 x)

def lightCore (o : Ops A) (wax x : A) : A :=
  1 - ramp o 0.5 0.7 wax * (1 - ramp o 0.2 0.3 x)

def loading (d : Raft A) (o : Ops A) (g : Metric A) (wax : A) : Load A where
  g := g
  wall U := wallCore o wax (d.zone U)
  wallLight U := lightCore o wax (d.zone U)

variable [Zoom]

def load (d : Raft K) (g : Metric K) (wax : K) : Load K :=
  d.loading Bow.ops g wax

def loadR (d : Raft ℝ) (g : Metric ℝ) (wax : ℝ) : Load ℝ :=
  d.loading Bow.rawOps g wax

def stave (d : Raft K) (g : Metric K) (wax : K) : Stave K where
  tiled := false
  port := 1 / 10^9
  sail := ⟨0, 0⟩
  wing e := Relay.Lens.lens.wing ((d.setup e).shot (d.load g wax))

def staveR (d : Raft ℝ) (g : Metric ℝ) (wax : ℝ) : Stave ℝ where
  tiled := false
  port := 1 / 10^9
  sail := ⟨0, 0⟩
  wing e := Relay.Lens.raw.wing ((d.setup e).raw (d.loadR g wax))

/-- Rendering inputs for the two shots. -/
structure Renders (d : Raft K) (D : Hy (Raft ℝ)) : Prop where
  kit : d.kit.Renders D.kit
  zone : Models d.zone D.zone

variable {D : Hy (Raft ℝ)} {d : Raft K}

theorem Renders.setup (h : d.Renders D) (e) : (d.setup e).Renders (D.setup e) :=
  ⟨h.kit.mount, h.kit.len, .of_forall rfl, h.kit.port, h.kit.scan, h.kit.share,
    h.kit.tau, h.kit.diag, h.kit.fine⟩

open OfScientific in
private theorem literal {n b e} :
    Reads (ofScientific n b e : K) (fun [UIdx] => ofScientific n b e) := by
  have h : K.real (ofScientific n b e) = ofScientific n b e := by
    erw [NNRatCast.toOfScientific_def, map_nnratCast]
    rfl
  rw [← h]
  exact Reads.real _

private theorem ramp_reads {a b x : K} {S T X : Hy ℝ}
    (ha : Reads a S) (hb : Reads b T) (hx : Reads x X) (h : b - a ≠ 0) :
    Reads (ramp ops a b x) (ramp rawOps S T X) :=
  ((hx.sub ha).div (hb.sub ha) h).smoothTransition

theorem Renders.load (h : d.Renders D)
    {g : Metric K} {G : Hy (Metric ℝ)} {x : K} {X : Hy ℝ}
    (hg : Models g G) (hx : Reads x X) :
    (d.load g x).Renders (D.loadR G X) := by
  refine ⟨hg, ?_, ?_⟩
  all_goals
    intro u hu U hU
    have hy := h.zone hu hU
    refine Reads.one.sub ((ramp_reads literal literal hx ?_).mul
      (Reads.one.sub (ramp_reads literal literal hy ?_))) <;> karith

omit [Zoom] in
private theorem b_eq {B : Hy Bool} {a b : Bool} (h : Ev (B = a)) (k : Ev (B = b)) : a = b :=
  ev_const.mp ((h.and k).mono fun ⟨x, y⟩ => x.symm.trans y)

private theorem mount_eq {M : Hy (Mount ℝ)} {a b : Mount K}
    (h : a.Renders M) (k : b.Renders M) : a = b := by
  change Mount.mk a.inner a.ℓ a.b = _
  rw [b_eq h.inner k.inner, h.ℓ.uniq k.ℓ, h.b.uniq k.b]

omit [Zoom] in
private theorem eq_of_model {X Y R S : Type} [Reps X R] [Reps Y S]
    {F : Hy (R → S)} {a b : X → Y} (h : Models a F) (k : Models b F) : a = b :=
  (Set.eqOn_univ _ _).mp (h.uniq k)

private theorem kit_eq {F : Hy (Setup ℝ)} {a b : Setup K}
    (h : a.Renders F) (k : b.Renders F) : a = b := by
  change Setup.mk a.mount a.len a.awake a.port a.scan a.share a.tau a.diag a.fine = _
  rw [mount_eq h.mount k.mount, h.len.uniq k.len, b_eq h.awake k.awake,
    eq_of_model h.port k.port, funext fun i => eq_of_model (h.scan i) (k.scan i),
    funext fun i => eq_of_model (h.share i) (k.share i),
    h.tau.uniq k.tau, h.diag.uniq k.diag, h.fine.uniq k.fine]

theorem Renders.uniq {d' : Raft K} (h : d.Renders D) (k : d'.Renders D) : d = d' := by
  change Raft.mk d.kit d.zone = _
  rw [kit_eq h.kit k.kit, eq_of_model h.zone k.zone]

/-- Building a foundry: take the shadow, unique when it exists.
No soundness needed for recipes on malformed prints. -/
@[no_expose] def shadow (F : Hy (Raft ℝ)) : Raft K :=
  haveI : Nonempty (Raft K) := ⟨⟨⟨⟨false, 0, 0⟩, 0, false, 0, 0, 0, 0, 0, 0⟩, 0⟩⟩
  Classical.epsilon (fun r => r.Renders F)

theorem shadow_eq (h : d.Renders D) : shadow D = d :=
  Renders.uniq (Classical.epsilon_spec (p := fun r => Renders r D) ⟨_, h⟩) h

end Raft

/-- Recipes for all prints. -/
class Foundry [Request] [Design] [Forecast] [Block] where
  raft [Zoom] : Hy Print → Year.Cell → Raft K
  raw : Print → Year.Cell → Raft ℝ

namespace Foundry
variable [Request] [Design] [Forecast] [Block] [Foundry]

/-- Alignment with the engine. -/
class Aligned [Engine] : Prop where
  cells : Engine.cells = Net.cells
  staveK [Zoom] (p g a) : Engine.staveK p g a = (raft p a).stave g 1
  stave (p g a) : Engine.stave p g a = (raw p a).staveR g 1
  bandK [Zoom] (p g a) : Engine.bandK p g a = 1e-12
  band (p g a) : Engine.band p g a = 1e-12

@[instance_reducible] def engine : Engine where
  cells := Net.cells
  staveK p g a := (raft p a).stave g 1
  stave p g a := (raw p a).staveR g 1
  bandK _ _ _ := 1e-12
  band _ _ _ := 1e-12

attribute [local instance] engine

theorem aligned_engine : Aligned where
  cells := rfl
  staveK _ _ _ := rfl
  stave _ _ _ := rfl
  bandK _ _ _ := rfl
  band _ _ _ := rfl

end Foundry

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Disk.Foundry.engine SmoothBranching.ADS.Ext.T.Disk.Foundry.aligned_engine

/-!
## Locking meshes to the angular lattices

In the time and azimuthal stamp directions we round frequencies
up to exact meshes, and we add the corresponding small linear
correction to the mask phase. This allows all the chart shifts.
The rounding is done before zoom, and we reason at zoom from the
one-sided rounding bounds; we don't require exact rounding after
zoom.
-/

section
namespace Reef
open Ultra ZoomCalc

open Bow
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast

variable [Zoom]

/-- Allowable changes of longitude branch in the chart. -/
def deck (len : K) := {q | IntK ((len / 3 * q) / (2 * K.pi))}

/-- Lattice increments for time and azimuthal translation of
stamp coordinates in a lens shot. -/
structure Jumps (c : Setup K) (ratio mz : K) : Prop where
  mz_int : IntK mz
  time {t : K} : IntK (t / (2*K.pi)) →
    IntK (c.diag 0 * (t / K.real (√3))) ∧
    IntK ((c.fine 0 + ratio) * (t / K.real (√3)))
  az {z : K} : IntK (mz*z / (2*K.pi)) →
    IntK (c.diag 1 * (3*z)) ∧ IntK ((c.fine 1 - ratio*c.mount.b) * (3*z))

theorem Jumps.deck {c ratio mz} (j : Jumps c ratio mz)
    {p} (hp : p ∈ deck c.len) :
    IntK (c.diag 1 * (c.len * p)) ∧
    IntK ((c.fine 1 - ratio * c.mount.b) * (c.len * p)) := by
  rw [show c.len * p = 3 * (c.len / 3 * p) by karith]
  apply j.az
  rw [mul_div_assoc]
  exact j.mz_int.mul hp

section
variable [Request] [Design] [Forecast]

/-- Pitch, jumps and affordable mesh correction on any qualifying gear. -/
structure Pitch (w : ℝ) (c : Setup K) (y : Slip) (a : Year.Cell) (mz : K) :
    Prop extends Jumps c (y.leaflet.ratio a) mz where
  nonneg : 0 ≤ w
  tau_pos : 0 < c.tau
  tau : ExactPrice (y.year.pen a 20000) c.tau
  diag : w < y.year.pen a 45000 → ∀ i, ExactPrice (- y.year.pen a 45000) (c.diag i)
  fine : Price (-w) c.fine

/-- Mounting the setup in the beam theorem (all wall-cutoff checks external). -/
theorem Pitch.fit {w c y a mz} (hp : Pitch w c y a mz)
    {ρ : Type} {g : (ρ → K) → Load K} {t : Toll} {port : K} :
    let r := t.gear y.year y.leaflet a port false
    Port w (deck c.len) c →
    (∀ v, Wall (deck c.len) (g v)) →
    UniformZ (r.b/2) (fun z : (ρ → K) × Space K => (g z.1).wall z.2) →
    UniformZ (r.b/2) (fun z : (ρ → K) × Space K => (g z.1).wallLight z.2) →
    r.Valid → 10 ^ 210 * w ≤ r.b →
    Fit w (deck c.len) c g r := by
  intro r p wall cw lw valid room
  have hw : w ≤ r.b :=
    (le_mul_of_one_le_left hp.nonneg (one_le_pow₀ (by karith))).trans room
  have h : w < r.stitch := by
    karith [valid.lt_stitch, valid.lt_pitch, hw, hp.nonneg]
  exact ⟨p, wall, cw, lw, valid, rfl, room,
    hp.tau_pos, hp.tau, hp.diag h, hp.fine.mono (neg_le_neg hw),
    fun h => (hp.toJumps.deck h).1, fun h => (hp.toJumps.deck h).2⟩

end

namespace Mesh
open scoped ZoomCalc.KRing

def gap (x : ℝ) : ℝ := ⌈x⌉ - x
def adjust (l x : ℝ) := l * gap (x/l)

structure Locked (p : ℝ) (l x : K) (e : K) (E : Hy ℝ) : Prop where
  reads : Reads e E
  price : Price p e
  period {t : K} : IntK (l*t) → IntK ((x+e)*t)

private theorem lock {l x : K} {L X : Hy ℝ} {p : ℝ}
    (hl : Reads l L) (hx : Reads x X) (h : l ≠ 0) (hp : Price p l) :
    ∃ e, Locked p l x e (adjust L X) := by
  let g := K.of (gap (X/L))
  have hb : Ev (0 ≤ gap (X/L)) := .of_forall (sub_nonneg.mpr (Int.le_ceil _))
  have ht : Ev (gap (X/L) ≤ 1) :=
    .of_forall (by intro u; unfold gap; karith [Int.ceil_lt_add_one (X/L)])
  have r : Reads g (gap (X/L)) := ((Moderate.const 1).of_bound (.of_le hb ht)).reads
  have s : Price 0 g := Price.one.of_le (r.nonneg hb) (r.le .one ht)
  refine ⟨l*g, hl.mul r, by simpa only [add_zero] using hp.mul s, ?_⟩
  have i : IntK (x/l + g) :=
    ⟨⌈X/L⌉, ((hx.div hl h).add r).congr (.of_forall (by intro u; unfold gap; karith))⟩
  intro t it
  rw [show (x+l*g)*t = (x/l + g)*(l*t) by kring [h]]
  exact i.mul it

def tick := √3 / (2*Real.pi)
def arc := 1 / (6*Real.pi)

private theorem tick_ne : K.real tick ≠ 0 :=
  (ExactPrice.real (by unfold tick; positivity)).ne_zero

private theorem arc_ne : K.real arc ≠ 0 :=
  (ExactPrice.real (by unfold arc; positivity)).ne_zero

private theorem tease_time (t : K) : K.real tick * (t / K.real (√3)) = t / (2*K.pi) := by
  have hr : K.real (√3) ≠ 0 := (ExactPrice.real (by positivity)).ne_zero
  rw [tick, map_div₀, map_mul, map_ofNat, K.pi]
  kring +merge [hr]

private theorem tease_az (mz z : K) :
    (K.real arc * mz) * (3*z) = mz*z / (2*K.pi) := by
  rw [arc, map_div₀, map_mul, map_ofNat, map_one, K.pi]
  kring

variable [Request] [Design] [Forecast]

def diag (p : Print) (a : Year.Cell) :=
  let x := (p.al.leaflet.mesh a)⁻¹
  ![x + adjust tick x, x + adjust (arc * p.hall.mz) x, x]

def fine (p : Print) (a : Year.Cell) (b : ℝ) :=
  let r := p.al.leaflet.ratio a
  ![adjust tick r, adjust (arc * p.hall.mz) (-(r*b)), 0]

/-- Put the mesh fields in a beam setup with pitch `b`. -/
theorem supply {w : ℝ} {p : Hy Print} {y : Slip} {mz b : K} {B : Hy ℝ}
    (w0 : 0 ≤ w)
    (good : y.leaflet.Good y.year) (link : y.toAlmanac.Link p.al)
    (rm : Reads mz p.hall.mz) (pm : Price (-w) mz) (nm : mz ≠ 0) (im : IntK mz)
    (rb : Reads b B) (a : Year.Cell) :
    Reads (y.leaflet.tau a) (p.al.leaflet.tau a) ∧
    ∃ d f, Reads d (diag p a) ∧ Reads f (fine p a B) ∧
      ∀ c : Setup K, c.mount.b = b → c.tau = y.leaflet.tau a →
        c.diag = d → c.fine = f → Pitch w c y a mz := by
  let x := (y.leaflet.mesh a)⁻¹
  have l : y.leaflet.Link p.al.leaflet := ⟨link.page, link.X⟩
  have rx : Reads x (p.al.leaflet.mesh a)⁻¹ :=
    (l.knob good a 45000).inv (good.knob_pos ..).ne'
  have pt := (Price.real tick).mono (neg_nonpos.mpr w0)
  have ra := (Reads.real arc).mul rm
  have na := mul_ne_zero arc_ne nm
  have pa := (Price.real arc).mul pm
  rw [zero_add] at pa
  obtain ⟨s, hs⟩ := lock (Reads.real tick) rx tick_ne pt
  obtain ⟨u, hu⟩ := lock ra rx na pa
  have rr := l.ratio good a
  obtain ⟨v, hv⟩ := lock (Reads.real tick) rr tick_ne pt
  obtain ⟨z, hz⟩ := lock ra (rr.mul rb).neg na pa
  refine ⟨l.knob good .., ![x+s, x+u, x], ![v, z, 0], reads_pi_iff.mpr ?_, reads_pi_iff.mpr ?_, ?_⟩
  · intro i; fin_cases i
    · exact rx.add hs.reads
    · exact rx.add hu.reads
    · exact rx
  · intro i; fin_cases i
    · exact hv.reads
    · exact hz.reads
    · exact Reads.zero
  intro c hc ht hd hf
  refine ⟨⟨im, ?_, ?_⟩, w0, ht.symm ▸ good.knob_pos .., ht.symm ▸ good.knob .., ?_, ?_⟩
  · intro t it
    rw [hd, hf, add_comm _ (y.leaflet.ratio a)]
    rw [← tease_time] at it
    exact ⟨hs.period it, hv.period it⟩
  · intro t it
    rw [hc, hd, hf, sub_eq_add_neg, add_comm _ (-_)]
    rw [← tease_az] at it
    exact ⟨hu.period it, hz.period it⟩
  · intro lt i
    rw [hd]
    have h := (good.knob a 45000).inv
    fin_cases i
    · exact h.add (hs.price.high (neg_lt_neg lt))
    · exact h.add (hu.price.high (neg_lt_neg lt))
    · exact h
  · rw [hf]
    apply price_pi_iff.mpr
    intro i
    fin_cases i
    · exact hv.price
    · exact hz.price
    · exact Price.zero

end Mesh

end Reef
end

/-!
## Private disk beam power

Warm metrics, setup and rendering receipts, at any step on a
private lane of the compact iteration. See also `Foundry` for
the relation with the engine. ADS `tprivate`.
-/

open Ultra ZoomCalc

open Glide Stage Silo
open Bow ZoomCalc.Cart
open scoped Matrix Matrix.Norms.Elementwise
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast

namespace Reef

variable [Request] [Design] [Block]

/-- Width charged to warm-up with `g` of taut width `w`. -/
def cost (dw w : ℝ) : ℝ := dw * s 476.7 + w

section
variable [Zoom]

/-- Small parameter in the beam estimates. -/
def eps (b : Belt) : K := b.mag.pow (hVal/10000)

/-- Smallness for the beam lemma and downstream uses. -/
structure Tiny [Forecast] [Net] (ε : K) : Prop where
  cut : ε ≤ K.real Bow.cutoffValue
  abs : ε ≤ 1e-30
  gap : ε ≤ K.real Net.gap * 1e-8

end

variable [Forecast] [Ridge] [Loop] [Net]

section
variable [Zoom]

/-- Port properties. The beam only uses the core of the map;
globally the port has good spatial range independent of longitude. -/
structure Pier (β : ℝ) (d : Seat) (c : Setup K) : Prop where
  port : Port β (deck c.len) c
  width : UniformZ β c.port
  len : c.len = d.belt.len
  len_pos : 0 < c.len
  len_le : c.len ≤ 0.1
  len_low : Low β c.len
  map {U} : mer U ≤ 5 → c.port U = d.map U
  J {U} : mer U ≤ 5 → c.J U = d.frame U
  J_price {U} : mer U ≤ 5 → Price 0 (c.J U)
  J_low {U} : mer U ≤ 5 → Low 0 (c.J U).det
  range (U) : AxK.srad (c.port U) ≤ 4
  share {x} : 4 ≤ AxK.srad x → ∀ i, c.share i x = 0
  far {x y} : 4 ≤ AxK.srad x → 4 ≤ AxK.srad y → x 0 = y 0 →
    ∀ i, c.scan i x = c.scan i y
  port_shift (U t z) :
    c.port (U + shift (t / (K.real (√3) * c.len)) (3*z/c.len)) =
      (Rotate.Iso.az t z).pos (c.port U)
  shift' {x y r} : 0 ≤ r → High r (x-y) → High r (c.port x - c.port y)

namespace Pier
omit [Forecast] [Net]
variable {β : ℝ} {d : Seat} {c : Setup K}

theorem metric (p : Pier β d c) (g : Load K) {U} (hu : mer U ≤ 5) :
    c.metric g U = d.metric g.g U := by
  rw [Setup.metric, p.map hu, p.J hu]
  rfl

/-- Convenience also when bootstrapping *different* metrics. -/
theorem warm {ρ : Type} {g : (ρ → K) → Load K} {ε : K}
    (p : Pier β d c)
    (h : WarmBounds β ε c.mount (fun v => c.metric (g v)))
    (w : UniformZ β (fun z : (ρ → K) × Space K => (g z.1).g z.2))
    (s : ∀ v x, ((g v).g x).IsSymm) (r : ∀ v x, Price 0 ((g v).g x)) :
    WarmInput β ε c g :=
  ⟨h, p.len_pos, p.len_le, p.len_low, p.width, p.J_price, p.J_low, w, s, r⟩

end Pier

/-- Static receipt for using the beam tool on this setup, including
for meshes locked to the given gears (see `Pitch.fit`). -/
structure Receipt (β : ℝ) (d : Seat) (h : Hall K) (y : Slip)
    (c : Setup K) : Prop extends Pier β d c where
  pitch : Pitch β c y d.cell h.mz
  mount : c.mount = d.mount y.odd
  ready : c.mount.Ready β (eps d.belt)
  tiny : Tiny (eps d.belt)

/-- Power of a recipe. `warm` allows arbitrary load wall fields:
those play a role for `Fit`, not for geometry. -/
structure Powered (dw w : ℝ) (d : Seat) (h : Hall K) (y : Slip) (venue : Metric K)
    (r : Raft K) (R : Hy (Raft ℝ)) : Prop where
  render : r.Renders R
  receipt (e) : Receipt (cost dw w) d h y (r.setup e)
  zone (e U) : r.zone U = h.level ((r.setup e).port U) / y.dial.Hdiam
  regular : d.belt.Regular (dw * DVal)
  warm (e) {g : (Fin 3 → K) → Load K} {f : K → Metric K} :
    (∀ v, (g v).g = f (v 2)) → Taut w h venue f →
    WarmInput (cost dw w) (eps d.belt) (r.setup e) g

end

end Reef

/-! ## On a private lane of a compact iteration -/

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [AlmanacTables] [Script] [Ridge] [Loop] [Net] [Foundry] [Early]

attribute [local instance] Scenario.calendar

class Reef : Prop where
  get [Zoom] [Desk] [Desk.Compact] [Scenario] (y : Ticket) (a : Year.Cell) {w : ℝ} :
    Scenario.lane ≠ .main → (y = nowTicket ∨ y = nextTicket) → 0 ≤ w →
    Reef.Powered Calendar.dw w ⟨Scenario.belt, a⟩ Scenario.hall y.slip Scenario.venue
      (Foundry.raft (diskPrint y.print) a)
      (Foundry.raw (diskPrint y.print) a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
