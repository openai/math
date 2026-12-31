module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule

/-!
# Pen interface

Here is the equipment for one ordinary packet of the exterior WKB
calculation (ADS bchirp and breact). The packet writes waves in two
wings with programmable phases or intensities. There are three
axes to eliminate: hard, mask, tile (in that order).

* `Chief` supplies a device at a snapshot. Pilots for each axis,
  glyphs to make seeds on the hard axis, and scalar filters for
  the optical calculation.
* `Rig` specifies this equipment, the stamps of the degrees,
  and other data, in the context of a score. By `Rig.line` the
  equipment can be used with any `Permitted` pigment.
* `Sound` packages some hypotheses for use in that context. For
  example, `Commission` is where this pen needs to be compatible
  with palettes for earlier packets (transmission). Waypoints
  for the verification include the chirped move pairing at a
  ticket, and the single-mode response equations.

This is just the interface; correctness will also require further
hypotheses such as optical checks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc
open Score (Cases)

section
variable [Zoom]

/-- Scalar filtering data for optical calculations. These data
matter for an *alternative* aperture regime around a pen beam:
a scalar grammar closed for these filters can also be used there. -/
structure FilterData (i : Type) where
  /-- Multipliers for primitive inversion. -/
  μ : Bool → Clock i → K4 → KC
  /-- Acceptable scalar profiles. -/
  fine : (Clock i × K4 → KC) → Prop

/-- Equipment at a snapshot. Argument order for clocks is tile,
mask, hard. -/
structure Device (s : Staff) where
  hard : K → K → Score.Pilot (Fin 23)
  mask : K → Score.Pilot (Fin 1)
  tile : Score.Pilot (Fin 1)
  page : K → K → Clock (Fin 23) → K4 → Page s
  hardFilter : K → K → FilterData (Fin 23)
  maskFilter : K → FilterData (Fin 1)
  tileFilter : FilterData (Fin 1)

end

/-- Factory for devices; independent of movement guards. -/
class Chief where
  make [Zoom] {s : Staff} : Key → Snap s K → Device s
  free [Zoom] {s : Staff} (k : Key) (p : Snap s K) : make k p.free = make k p

variable [Zoom] {s : Staff}

def Snap.device [Chief] (k : Key) (p : Snap s K) : Device s :=
  Chief.make k p

theorem Snap.device_free [Chief] (k : Key) (p : Snap s K) :
    p.free.device k = p.device k :=
  Chief.free k p

/-! ## Seeds at a snapshot -/

namespace Device
variable (g : Device s) (ct cm : K) (f : Fog s) (d : Drum KC) (p : Ink K KC)

/-- Write from one nib. -/
def write (n : Nib s) (j : Bool → ℕ) : MP (Fin 23) :=
  fun z => (g.page ct cm z.1 z.2 n).write f n d p j

/-- Sum of all writes through `k`. -/
def play (k : ℕ) : MP (Fin 23) :=
  fun z => (g.page ct cm z.1 z.2).play f d p k

theorem play_eq (k : ℕ) :
    g.play ct cm f d p k = ∑ n : Nib s, ∑ j ∈ n.jobs k, g.write ct cm f d p n j := by
  funext z
  simp only [Finset.sum_apply]
  rfl

/-- Possible hard seeds. Use finite sums of writes, instead of all
writes to a given depth; this allows choosing a grade. -/
inductive Well : MP (Fin 23) → Prop
  | zero : Well 0
  | add {a b} : Well a → Well b → Well (a + b)
  | write {n : Nib s} {j} : n.Takes j → Well (g.write ct cm f d p n j)

variable {σ : Type}

/-- Emission at a degree. Uses the given stamps. -/
def emit (stamp : Coin s.size → σ) (m : MI σ) : MP (Fin 23) :=
  fun z => (g.page ct cm z.1 z.2).emit f d p stamp m

open Classical in
theorem emit_eq (stamp : Coin s.size → σ) (m : MI σ) :
    g.emit ct cm f d p stamp m =
      ∑ n : Nib s, if n.On stamp m then g.write ct cm f d p n (n.counts stamp m) else 0 := by
  funext z
  rw [emit, Page.emit, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  split <;> rfl

theorem emit_zero (stamp : Coin s.size → σ) :
    g.emit ct cm f d p stamp 0 = 0 :=
  funext fun _ => Page.emit_zero _ _ _ _ _

theorem sum_emit [Finite σ] {stamp : Coin s.size → σ} (hinj : Function.Injective stamp)
    (k : ℕ) :
    ∑ m ∈ MI.cap k, g.emit ct cm f d p stamp m = g.play ct cm f d p k := by
  funext z
  rw [Finset.sum_apply]
  exact Page.sum_emit _ _ _ _ hinj _

namespace Well

theorem sum {g : Device s} {ct cm f d p} {t : Finset σ} {x : σ → MP (Fin 23)}
    (h : ∀ i ∈ t, g.Well ct cm f d p (x i)) :
    g.Well ct cm f d p (∑ i ∈ t, x i) :=
  Finset.sum_induction _ _ (fun _ _ => Well.add) .zero h

theorem play (k : ℕ) :
    g.Well ct cm f d p (g.play ct cm f d p k) := by
  rw [play_eq]
  exact sum fun _ _ => sum fun _ hj => .write (Nib.mem_jobs.mp hj).2

theorem emit (stamp : Coin s.size → σ) (m : MI σ) :
    g.Well ct cm f d p (g.emit ct cm f d p stamp m) := by
  rw [emit_eq]
  refine sum fun n _ => ?_
  split
  · exact .write (‹n.On stamp m›.2)
  · exact .zero

end Well
end Device

/-! ## Ignoring non-lanes -/

def Ink.Same (s : Staff) (p q : Ink K KC) : Prop :=
  ∀ (l : s.Lane) e t, p l e t = q l e t

structure Fog.Same (f f' : Fog s) : Prop where
  ψ : f.ψ = f'.ψ
  γ : f.γ = f'.γ
  miss : f.miss = f'.miss
  trial : f.trial.Same s f'.trial

theorem Ink.Same.refl (s : Staff) (p : Ink K KC) : p.Same s p :=
  fun _ _ _ => rfl

theorem Fog.Same.refl (f : Fog s) : f.Same f :=
  ⟨rfl, rfl, rfl, .refl _ _⟩

namespace Glyph
variable (a : Glyph) {f f' : Fog s} {p p' : Ink K KC}

theorem twist_same (h : f.Same f') (l : s.Lane) (e : Bool) (m : Label) :
    a.twist f l e m = a.twist f' l e m := by
  simp only [twist, trial, mark, Fog.angle, Fog.char, Fog.power, h.ψ, h.γ, h.miss,
    h.trial l e]

theorem write_same (h : f.Same f') (hp : p.Same s p') (n : Nib s) (d j) :
    a.write f n d p j = a.write f' n d p' j := by
  simp only [write, dial, twist_same a h, extra, spot, mark, Fog.angle, h.ψ, hp n.lane]

end Glyph

namespace Device
variable (g : Device s) (ct cm : K) {f f' : Fog s} {p p' : Ink K KC} {σ : Type}

theorem write_same (h : f.Same f') (hp : p.Same s p') (d n j) :
    g.write ct cm f d p n j = g.write ct cm f' d p' n j :=
  funext fun _ => Glyph.write_same _ h hp n d j

theorem emit_same (h : f.Same f') (hp : p.Same s p') (d stamp) (m : MI σ) :
    g.emit ct cm f d p stamp m = g.emit ct cm f' d p' stamp m := by
  simp only [emit_eq, write_same g ct cm h hp]

theorem play_same (h : f.Same f') (hp : p.Same s p') (d k) :
    g.play ct cm f d p k = g.play ct cm f' d p' k := by
  simp only [play_eq, write_same g ct cm h hp]

end Device

/-! ## Pilot and seed in a tune -/

variable {t : Tune} {σ β ρ : Type}

namespace Device
variable (g : Device s) (a : t.Seat .pen)

/-- Pilot on each note. -/
def pilot : (i : Fin 3) → Clocks t.key → Score.Pilot (t.key (a.note i))
  | 0, θ => g.hard (θ a.tile 0) (θ a.mask 0)
  | 1, θ => g.mask (θ a.tile 0)
  | 2, _ => g.tile

theorem pilot_hard (θ) : g.pilot a 0 θ = g.hard (θ a.tile 0) (θ a.mask 0) := rfl
theorem pilot_mask (θ) : g.pilot a 1 θ = g.mask (θ a.tile 0) := rfl
theorem pilot_tile (θ) : g.pilot a 2 θ = g.tile := rfl

theorem pilot_stable (i : Fin 3) (θ θ' : Clocks t.key)
    (h : ∀ c, a.note i < c → θ c = θ' c) : g.pilot a i θ = g.pilot a i θ' := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl | rfl | rfl
  · rw [pilot_hard, pilot_hard, h _ a.hard_lt_tile, h _ a.hard_lt_mask]
  · rw [pilot_mask, pilot_mask, h _ a.mask_lt_tile]
  · rfl

variable (f : Clocks t.key → Fog s) (d : Drum KC) (p : Clocks t.key → Ink K KC)
  (stamp : Coin s.size → σ)

/-- Seed for the hard axis. -/
def hardSeed : Logic.Meter σ t.key :=
  ⟨fun m z =>
    let θ := z.1
    g.emit (θ a.tile 0) (θ a.mask 0) (f θ) d (p θ) stamp m (θ a.hard, z.2)⟩

/-- Seed on each note. -/
def seed (i : Fin 3) : Logic.Meter σ t.key :=
  if i = 0 then g.hardSeed a f d p stamp else 0

theorem hardSeed_zero : g.hardSeed a f d p stamp 0 = 0 :=
  funext fun z => congrFun (g.emit_zero ..) (z.1 a.hard, z.2)

theorem seed_zero (i) : g.seed a f d p stamp i 0 = 0 := by
  unfold seed
  split
  · exact hardSeed_zero ..
  · rfl

theorem focus_hardSeed (θ : Clocks t.key)
    (hf : ∀ h, (f (Function.update θ a.hard h)).Same (f θ))
    (hp : ∀ h, (p (Function.update θ a.hard h)).Same s (p θ)) (m : MI σ) :
    Clocks.focus a.hard (g.hardSeed a f d p stamp m) θ =
      g.emit (θ a.tile 0) (θ a.mask 0) (f θ) d (p θ) stamp m := by
  funext z
  let η := Function.update θ a.hard z.1
  change g.emit (η a.tile 0) (η a.mask 0) (f η) d (p η) stamp m (η a.hard, z.2) = _
  rw [emit_same _ _ _ (hf z.1) (hp z.1)]
  dsimp only [η]
  rw [Function.update_self, Function.update_of_ne a.hard_lt_tile.ne',
    Function.update_of_ne a.hard_lt_mask.ne']
  rfl

theorem eval_hardSeed [Finite σ] (hinj : Function.Injective stamp) (k : ℕ)
    (θ : Clocks t.key) (x : K4) :
    (g.hardSeed a f d p stamp).eval k (θ, x) =
      g.play (θ a.tile 0) (θ a.mask 0) (f θ) d (p θ) k (θ a.hard, x) := by
  rw [← sum_emit _ _ _ _ _ _ hinj, Finset.sum_apply, Series.eval, Finset.sum_apply]
  rfl

theorem focus_eval_hardSeed [Finite σ] (hinj : Function.Injective stamp) (k : ℕ)
    (θ : Clocks t.key)
    (hf : ∀ h, (f (Function.update θ a.hard h)).Same (f θ))
    (hp : ∀ h, (p (Function.update θ a.hard h)).Same s (p θ)) :
    Clocks.focus a.hard ((g.hardSeed a f d p stamp).eval k) θ =
      g.play (θ a.tile 0) (θ a.mask 0) (f θ) d (p θ) k := by
  rw [← sum_emit _ _ _ _ _ _ hinj]
  funext z
  rw [Series.eval, Clocks.focus, Finset.sum_apply]
  let z' : Clock (Fin 23) × K4 := z
  refine Eq.trans ?_ (Finset.sum_apply z' (MI.cap k)
    (g.emit (θ a.tile 0) (θ a.mask 0) (f θ) d (p θ) stamp)).symm
  exact Finset.sum_congr rfl fun _ _ =>
    congrFun (focus_hardSeed _ _ _ _ _ _ _ hf hp _) z

end Device

/-! ## Rig and setup -/

/-- Equipment and seed data (except pigments) in a score. -/
structure Rig (t : Tune) (σ β ρ : Type) (s : Staff) where
  seat : t.Seat .pen
  key : Key
  snap : Cases β ρ → Snap s K
  stamp : Coin s.size → σ
  drum : Drum KC
  veil : Cases β ρ → Clocks t.key → Fog s

/-- Parameters for insertion into a grammar. -/
structure Setup (t : Tune) (σ β ρ : Type) (s : Staff) where
  gear : Stave.Gear
  mill : Mill s K
  mast : Cases β ρ → Mast
  air : Ground β ρ → Prop
  book : Grammar σ β t.key ρ
  /-- Upper bound for earlier bands. -/
  U : ℝ
  /-- This pen's band. -/
  band : ℝ
  /-- Base width for offsets in inputs. -/
  u : ℝ
  frugal : Set (MI σ)
  noPay : Prop

/-- Pigments for the pen, families of inks. -/
abbrev Pigment (t : Tune) (β ρ : Type) := Cases β ρ → Clocks t.key → Ink K KC

/-- Uniform price test for pigment on actual lanes. -/
def Pigment.Pays (s : Staff) (w : ℝ) (p : Pigment t β ρ) : Prop :=
  ∀ b θ, (p b θ).Pays s w

theorem Pigment.Pays.zero (s : Staff) (w : ℝ) : (0 : Pigment t β ρ).Pays s w :=
  fun _ _ => .zero _ _

/-- Joint field of offset, shifts, spectators and spacetime. -/
def Pigment.joint (p : Pigment t β ρ) (l : ℕ) (e n : Bool) (b : β)
    (x : K × Site t.key ρ) : KC :=
  p (b, x.2.2.1) x.2.1 l e n (x.1, x.2.2.2)

/-- Sheet at a given offset. -/
def Pigment.sheet (p : Pigment t β ρ) (l : ℕ) (e n : Bool) (z : K) : Sheet β t.key ρ :=
  fun b x => p.joint l e n b (z, x)

/-! ## Legible pigments, legal decorations -/

namespace Rig
variable (r : Rig t σ β ρ s)

/-- Bare conditions on a pigment. -/
structure Legible (u : ℝ) (p : Pigment t β ρ) : Prop where
  periodic (b θ) : (r.snap b).Periodic (p b θ)
  skip (b θ i) : i ∈ r.seat.packet.post → ∀ h,
    (p b (Function.update θ i h)).Same s (p b θ)
  lifts (l : s.Lane) (e n b) : Lifts (p.joint l e n b)
  hol (l : s.Lane) (e n b z x) :
    Hol (p.joint l e n b) (disc u z ×ˢ disc (r.key.w 200) x)

/-- Decoration trial, as a pigment. -/
def trial : Pigment t β ρ := fun b θ => (r.veil b θ).trial

/-- Legality of decorations. Rotations are allowed to vary with
the scenario index; the choice of missing species is fixed. -/
structure Veiled (u : ℝ) : Prop where
  miss (b θ b' θ') : (r.veil b θ).miss = (r.veil b' θ').miss
  ψ (b v θ v' θ') : (r.veil (b, v) θ).ψ = (r.veil (b, v') θ').ψ
  γ (b v θ v' θ') : (r.veil (b, v) θ).γ = (r.veil (b, v') θ').γ
  trial : r.Legible u r.trial
  tiny : ∃ ε > 0, r.trial.Pays s ε

theorem Legible.zero (u) : r.Legible u 0 where
  periodic _ _ := .zero _
  skip _ _ _ _ _ := .refl _ _
  lifts _ _ _ _ := .const _
  hol _ _ _ _ _ _ := fun _ _ _ => Arc.const 0

variable {r}

theorem Veiled.zero (h : r.veil = 0) (u) : r.Veiled u := by
  have e : r.trial = 0 := by unfold Rig.trial; rw [h]; rfl
  exact {
    miss := by intros; rw [h]; rfl
    ψ := by intros; rw [h]; rfl
    γ := by intros; rw [h]; rfl
    trial := by rw [e]; exact .zero _ _
    tiny := by rw [e]; exact ⟨_, zero_lt_one, .zero _ _⟩ }

theorem Veiled.skip {u} (h : r.Veiled u) (b θ i) (hi : i ∈ r.seat.packet.post) (t) :
    (r.veil b (Function.update θ i t)).Same (r.veil b θ) :=
  ⟨h.ψ b.1 b.2 _ b.2 _, h.γ b.1 b.2 _ b.2 _, h.miss .., h.trial.skip b θ i hi t⟩

/-! ## Pigment permission -/

variable (r)

/-- Degree of a stamp. -/
def point (c : Coin s.size) : MI σ := MI.basis (r.stamp c)

/-- Marker degree. -/
def mark (l : s.Lane) (n : Bool) : MI σ := r.point (Coin.marker (s.batch l) n)

/-- Component matches guard requirement: an input with a light marker
can matter only where both guards are one. -/
def Permissive (p : Pigment t β ρ) (l : s.Lane) (e n : Bool) : Prop :=
  ∀ b θ z a,
    let w := (r.snap b).stave.wing e
    flare 1 (w.chart.light a) ≠ 0 →
    p b θ l e n (z, w.chart.pos a) ≠ 0 →
      w.warp.plus (w.warp.bend a) = 1 ∧ w.warp.minus (w.warp.bend a) = 1

variable (o : Setup t σ β ρ s)

/-- Pigment permissions. For each program that can contribute:

* its admission is requested in the post grammar via the book;
* in transaction lanes movement guards are respected (unless
  frugal, when two such contributions couldn't be combined);
* in transaction lanes it's zero if in no-pay mode. -/
structure Permitted (D : Set (MI σ)) (p : Pigment t β ρ) : Prop where
  legible : r.Legible o.u p
  booked (l : s.Lane) (e n) : r.mark l n ∈ D →
    ∀ z, o.book (r.mark l n) (p.sheet l e n z)
  guards (l : s.Lane) (e n) : r.mark l n ∈ D → s.solo l = false →
    r.mark l n ∉ o.frugal → r.Permissive p l e n
  dry (l : s.Lane) (e n) : r.mark l n ∈ D → s.solo l = false →
    o.noPay → ∀ b θ, p b θ l e n = 0

/-! ## Matching the board

Here we require commissioning of this pen (for the palette
language of effective kernels) and payment checks for its stamps.
-/

end Rig

/-- Width for tile carriers as function of the movement ticket. -/
def Setup.offset (o : Setup t σ β ρ s) {N : ℕ} (q : Ticket t.Color N) : ℝ :=
  o.u + o.gear.offset * (1 + 2 * Ticket.mass q)

namespace Rig
variable (r : Rig t σ β ρ s) (o : Setup t σ β ρ s)

/-- Pen's palette on a wing. -/
def palette (e : Bool) : Palette β ρ where
  band := o.band
  rule b v :=
    let w := (r.snap (b,v)).stave.wing e
    ⟨w.chart, w.warp⟩

/-- Compatibility for an earlier palette. -/
structure Admires (p : Palette β ρ) : Prop where
  quality : ∃ w η cost, w ≤ r.key.w 0 ∧ η ≤ r.key.w 0 ∧ cost ≤ r.key.w 0 ∧
    p.Quality w η cost
  band : p.band ≤ o.U
  installed : ∃ W, p.band ≤ W ∧ p.Installed W o.air
  against : ∃ H, p.band ≤ H ∧ Stave.Against o.air o.gear
    (fun b v => (r.snap (b,v)).nom) (fun b v => (r.snap (b,v)).stave)
    (fun b v => o.mast (b,v)) H p.chart p.velocity

/-- Commission of the rig. We ask for specific edges for the pen's
colors, and that earlier packets' edges are amongst those earned
by palettes with compatibility. -/
structure Commission (B : Score.Board t σ β ρ) : Prop where
  nonneg : 0 ≤ o.U
  band : o.U + o.gear.cost ≤ o.band
  entry : o.band ≤ r.key.w 0
  base : o.gear.offset + o.U ≤ o.u
  cap : o.offset (N := B.cap) ⊤ ≤ o.gear.cap
  stocked : Stave.Stocked o.air o.gear (fun b v => (r.snap (b,v)).nom)
    (fun b v => (r.snap (b,v)).stave) (fun b v => o.mast (b,v))
  edges (e) : B.edges (r.seat.wing e) = (r.palette o e).edges
  installed (e) : ∃ W, o.band + o.gear.cost ≤ W ∧ (r.palette o e).Installed W o.air
  earlier {i : t.Color} {op} : i.packet < r.seat.packet → op ∈ B.edges i →
    ∃ p, r.Admires o p ∧ op ∈ p.edges

end Rig

/-- Wave stamps. -/
def Coin.leaves (n : ℕ) : Finset (Coin n) :=
  Finset.univ.filter (fun c => c.Wave)

/-- Total charge at the wave stamps. -/
def leaves {n : ℕ} (stamp : Coin n → σ) (d : MI σ) : ℕ :=
  ∑ c ∈ Coin.leaves n, d (stamp c)

namespace Rig
variable (r : Rig t σ β ρ s) (o : Setup t σ β ρ s)

/-- Missing a transaction species everywhere in the downset. -/
def Missing (D : Set (MI σ)) (b : Fin s.size) (i : Fin 24) : Prop :=
  ∀ n, r.point (.wave b i n) ∉ D

/-- Match to board (additional requirements, such as optical
clearance, will be needed). -/
structure Sound (B : Score.Board t σ β ρ) : Prop where
  aligned : Aligned r.key o.gear o.mill
  mill (b) : (r.snap b).mill = o.mill
  good (b) : Good o.gear (fun v => r.snap (b,v)) (fun v => o.mast (b,v))
  commission : r.Commission o B
  injective : Function.Injective r.stamp
  tests {d} : d ∈ B.D → leaves r.stamp d ≤ o.mill.tests
  count {d} : d ∈ B.D → ∀ e, leaves r.stamp d ≤ B.count d (r.seat.wing e)
  wave (c) : r.point c ∈ B.D → c.Wave → o.book (r.point c) 1
  air {f} : o.air f → o.book 0 (Ground.inert f)
  frugal {d d'} : d ∈ o.frugal → d' ∈ o.frugal → d + d' ∉ B.D
  missing : o.noPay → ∀ b, ∃ i j, i ≠ j ∧ r.Missing B.D b i ∧ r.Missing B.D b j
  veiled : r.Veiled o.u

/-! ## Lines -/

/-- Room for insertion. -/
def room : Score.Room β ρ where
  entry := r.key.w 0
  fee := r.key.w 999000
  area b := (r.snap b).area

/-- Metric at degree zero must be close to nominal on the area. -/
def Accepts (g : Cases β ρ → MF) : Prop :=
  ∀ b, (r.snap b).Accepts r.key (g b)

variable [Chief]

abbrev device (b : Cases β ρ) := (r.snap b).device r.key

def pilot (i : Fin 3) (b : Cases β ρ) (θ : Clocks t.key) :=
  (r.device b).pilot r.seat i θ

def emit (p : Pigment t β ρ) (b : Cases β ρ) : Logic.Meter σ t.key :=
  (r.device b).hardSeed r.seat (r.veil b) r.drum (p b) r.stamp

def seed (p : Pigment t β ρ) (i : Fin 3) (b : Cases β ρ) : Logic.Meter σ t.key :=
  (r.device b).seed r.seat (r.veil b) r.drum (p b) r.stamp i

/-- Lines supplied to the score. -/
def line (D : Set (MI σ)) : Score.Part σ β ρ r.seat.packet := fun i => {
  pilot := r.pilot i
  accepts := r.Accepts
  takes m :=
    if i = 0 then ∃ p, r.Permitted o D p ∧ m = r.emit p
    else m = 0 }

theorem seed_hard (p : Pigment t β ρ) : r.seed p 0 = r.emit p := rfl

theorem seed_mask (p : Pigment t β ρ) : r.seed p 1 = 0 := rfl
theorem seed_tile (p : Pigment t β ρ) : r.seed p 2 = 0 := rfl

theorem takes_hard (D m) :
    (r.line o D 0).takes m ↔ ∃ p, r.Permitted o D p ∧ m = r.emit p := Iff.rfl

theorem takes_mask (D m) : (r.line o D 1).takes m ↔ m = 0 := Iff.rfl
theorem takes_tile (D m) : (r.line o D 2).takes m ↔ m = 0 := Iff.rfl

theorem pilot_stable (i : Fin 3) (b) (θ θ' : Clocks t.key)
    (h : ∀ c, r.seat.note i < c → θ c = θ' c) :
    r.pilot i b θ = r.pilot i b θ' :=
  Device.pilot_stable _ _ i _ _ h

theorem emit_zero (p b) : r.emit p b 0 = 0 := Device.hardSeed_zero ..

variable {r o}

theorem takes_zero {D} {i : Fin 3} {m} (h : (r.line o D i).takes m) (b) :
    m b 0 = 0 := by
  dsimp only [line] at h
  split at h
  · rcases h with ⟨p, _, rfl⟩
    exact r.emit_zero p b
  · rw [h]; rfl

theorem Permitted.takes {D p} (h : r.Permitted o D p) (i) :
    (r.line o D i).takes (r.seed p i) := by
  dsimp only [line]
  split
  · subst i
    exact ⟨_, h, rfl⟩
  · rename_i hi
    exact funext fun _ => ite_eq_right hi

theorem Legible.focus_emit {u p} (h : r.Legible u p) (v : r.Veiled u) (b θ d) :
    Clocks.focus r.seat.hard (r.emit p b d) θ =
      (r.device b).emit (θ r.seat.tile 0) (θ r.seat.mask 0) (r.veil b θ) r.drum
        (p b θ) r.stamp d :=
  have he : r.seat.hard ∈ r.seat.packet.post := le_refl r.seat.packet
  Device.focus_hardSeed _ _ _ _ _ _ _ (v.skip b θ _ he) (h.skip b θ _ he) _

theorem Legible.focus_eval_emit [Finite σ] {u p} (h : r.Legible u p) (v : r.Veiled u)
    (hi : Function.Injective r.stamp) (b θ k) :
    Clocks.focus r.seat.hard ((r.emit p b).eval k) θ =
      (r.device b).play (θ r.seat.tile 0) (θ r.seat.mask 0) (r.veil b θ) r.drum
        (p b θ) k :=
  have he : r.seat.hard ∈ r.seat.packet.post := le_refl r.seat.packet
  Device.focus_eval_hardSeed _ _ _ _ _ _ hi _ _ (v.skip b θ _ he) (h.skip b θ _ he)

end Rig

/-! ## Charge calculations -/

section
omit [Zoom]
variable {n : ℕ}

theorem Coin.mem_leaves {c : Coin n} : c ∈ Coin.leaves n ↔ c.Wave = true := by
  simp [Coin.leaves]

theorem Coin.wave_leaf (b : Bool × Fin n) (i : Fin 24) (t) :
    (Coin.leaf b i t).Wave = true := by
  rcases b with ⟨_ | _, _⟩ <;> rfl

variable (stamp : Coin n → σ)

theorem leaves_zero : leaves stamp 0 = 0 :=
  Finset.sum_const_zero

theorem leaves_mono {d d' : MI σ} (h : d ≤ d') :
    leaves stamp d ≤ leaves stamp d' :=
  Finset.sum_le_sum fun _ _ => h _

theorem leaves_add (d d' : MI σ) :
    leaves stamp (d + d') = leaves stamp d + leaves stamp d' :=
  Finset.sum_add_distrib

variable {stamp}

theorem leaves_le_size [Finite σ] (hi : Function.Injective stamp) (d : MI σ) :
    leaves stamp d ≤ MI.size d := by
  classical
  calc
    _ = ∑ i ∈ (Coin.leaves n).image stamp, d i := (Finset.sum_image hi.injOn).symm
    _ ≤ MI.size d := Finset.sum_le_sum_of_subset fun i _ => MI.mem_letters i

namespace Coin

/-- Coins counted for one allowance coordinate. -/
def pair (b : Bool × Fin n) (i : Fin 24) : Finset (Coin n) :=
  if b.1 && i != 0 then ∅ else {Coin.leaf b i false, Coin.leaf b i true}

theorem pair_subset (b : Bool × Fin n) (i : Fin 24) :
    pair b i ⊆ Coin.leaves n := by
  unfold pair
  split
  · exact Finset.empty_subset _
  · simp [Finset.insert_subset_iff, mem_leaves, wave_leaf]

theorem pair_disjoint (b : Bool × Fin n) {i j : Fin 24} (h : i ≠ j) :
    Disjoint (pair b i) (pair b j) := by
  rcases b with ⟨_ | _, _⟩
  · simp [pair, leaf, h.symm]
  · by_cases hi : i = 0
    · subst i
      simp [pair, h.symm]
    · simp [pair, hi]

end Coin

theorem allowance_eq (b : Bool × Fin n) (d : Coin n → ℕ) (i) :
    allowance b d i = ∑ c ∈ Coin.pair b i, d c := by
  unfold allowance Coin.pair
  split
  · rw [Finset.sum_empty]
  rw [Finset.sum_pair]
  rcases b with ⟨_ | _, _⟩ <;> intro e <;> cases e

end

namespace Rig
variable (r : Rig t σ β ρ s)

/-- Allowance at the batch of a lane. -/
def allowance (l : s.Lane) (d : MI σ) : Fin 24 → ℕ :=
  Pen.allowance (s.batch l) (d ∘ r.stamp)

abbrev Heard (l : s.Lane) (d : MI σ) : Label → Prop :=
  Audible (r.allowance l d)

theorem allowance_sum (l d i) :
    r.allowance l d i = ∑ c ∈ Coin.pair (s.batch l) i, d (r.stamp c) :=
  allowance_eq ..

theorem allowance_add (l d d') :
    r.allowance l (d + d') = r.allowance l d + r.allowance l d' := by
  funext i
  simp only [Pi.add_apply, allowance_sum, Finset.sum_add_distrib]

theorem allowance_mono {d d' : MI σ} (h : d ≤ d') (l) :
    r.allowance l d ≤ r.allowance l d' := by
  intro i
  rw [allowance_sum, allowance_sum]
  exact Finset.sum_le_sum fun _ _ => h _

theorem allowance_le (l d i) : r.allowance l d i ≤ leaves r.stamp d := by
  rw [allowance_sum]
  exact Finset.sum_le_sum_of_subset (Coin.pair_subset ..)

theorem allowance_pair (l d) {i j} (h : i ≠ j) :
    r.allowance l d i + r.allowance l d j ≤ leaves r.stamp d := by
  rw [allowance_sum, allowance_sum, ← Finset.sum_union (Coin.pair_disjoint _ h)]
  exact Finset.sum_le_sum_of_subset (Finset.union_subset (Coin.pair_subset ..) (Coin.pair_subset ..))

theorem allowance_solo {l i} (d) (hl : s.solo l = true) (hi : i ≠ 0) :
    r.allowance l d i = 0 := by
  unfold Staff.solo at hl
  simp [allowance, Pen.allowance, hl, hi]

theorem heard_nib (n : Nib s) (h : n.Active) (d)
    (hd : r.point n.leaf ≤ d) : r.Heard n.lane d n.label := by
  apply Audible.single
  have hc : n.leaf ∈ Coin.pair (s.batch n.lane) n.i := by
    have hfalse : ¬((s.batch n.lane).1 && n.i != 0) = true := by simp; exact h
    rw [Coin.pair, ite_eq_right hfalse]
    unfold Nib.leaf Nib.batch
    cases n.neg <;> simp
  rw [allowance_sum]
  calc
    _ = 1 := by cases n.neg <;> rfl
    _ ≤ d (r.stamp n.leaf) := MI.basis_le_iff.mp hd
    _ ≤ _ := Finset.single_le_sum (f := fun c => d (r.stamp c)) (fun _ _ => Nat.zero_le _) hc

variable {r} {D : Set (MI σ)} {d d' : MI σ} {l : s.Lane} {h h' : Label}

theorem Heard.add (e : r.Heard l d h) (e' : r.Heard l d' h') :
    r.Heard l (d+d') (h+h') := by
  rw [Heard, allowance_add]
  exact Audible.add e e'

theorem Heard.mono (e : r.Heard l d h) (hd : d ≤ d') :
    r.Heard l d' h :=
  Audible.mono e (r.allowance_mono hd l)

theorem Heard.small (e : r.Heard l d h) {k : ℕ} (hk : leaves r.stamp d ≤ k) :
    h.Small k :=
  Audible.small e fun _ _ h => (r.allowance_pair _ _ h).trans hk

theorem Heard.positive (e : r.Heard l d h) (hne : h ≠ 0) :
    0 < leaves r.stamp d := by
  by_contra! hn
  exact hne (funext fun j => by simpa using (e.small hn j))

theorem Heard.solo (e : r.Heard l d h) (hl : s.solo l = true) :
    ∃ n, h = Label.single 0 n :=
  Audible.solo e fun _ => r.allowance_solo d hl

theorem Missing.count {b i} (h : r.Missing D b i) (down : MI.Down D)
    (hd : d ∈ D) (n) :
    d (r.stamp (.wave b i n)) = 0 := by
  by_contra! hc
  exact h n (down.mem hd (MI.basis_le_iff.mpr (Nat.pos_of_ne_zero hc)))

theorem Missing.zero {i} (h : r.Missing D (s.batch l).2 i) (hl : s.solo l = false)
    (down : MI.Down D) (hd : d ∈ D) :
    r.allowance l d i = 0 := by
  have hb : s.batch l = (false, (s.batch l).2) := Prod.ext hl rfl
  rw [allowance, hb]
  simp [Pen.allowance, Coin.leaf, h.count down hd]

namespace Sound
variable {o : Setup t σ β ρ s} {B : Score.Board t σ β ρ}

theorem prepared (h : r.Sound o B) (b) :
    Prepared r.key o.gear o.mill (fun v => r.snap (b,v)) (fun v => o.mast (b,v)) :=
  ⟨h.good b, h.aligned, fun _ => h.mill _⟩

theorem ready [Finite ρ] (h : r.Sound o B) (b) :
    (r.snap b).Ready r.key :=
  (h.prepared b.1).ready b.2

theorem fee (h : r.Sound o B) : 0 ≤ o.gear.b :=
  h.aligned.valid.cost_nonneg.trans h.aligned.valid.cost_le

theorem le_band (h : r.Sound o B) : o.U ≤ o.band :=
  (le_add_of_nonneg_right h.aligned.valid.cost_nonneg).trans h.commission.band

theorem palette_quality (h : r.Sound o B) (e) :
    (r.palette o e).Quality o.gear.b o.gear.b o.gear.cost where
  band := h.commission.nonneg.trans h.le_band
  nonneg := h.fee
  fee := h.fee
  cost_nonneg := h.aligned.valid.cost_nonneg
  chart b := ((h.good b).stave.wing e).chart
  warp b := ((h.good b).stave.wing e).warp

/-! ### Width charges -/

theorem le_base (h : r.Sound o B) : o.gear.offset ≤ o.u :=
  (le_add_of_nonneg_right h.commission.nonneg).trans h.commission.base

theorem base_nonneg (h : r.Sound o B) : 0 ≤ o.u :=
  h.aligned.valid.offset_nonneg.trans h.le_base

theorem offset_low (h : r.Sound o B) (q : Ticket t.Color B.cap) :
    o.u + o.gear.offset ≤ o.offset q :=
  add_le_add_right (le_mul_of_one_le_right h.aligned.valid.offset_nonneg
    (le_add_of_nonneg_right (by positivity))) _

theorem offset_mono (h : r.Sound o B) : Monotone (o.offset (N := B.cap)) := by
  intro p q hp
  refine add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
    h.aligned.valid.offset_nonneg) _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Ticket.mass_mono hp) (by norm_num)

theorem offset_strict (h : r.Sound o B) {p q : Ticket t.Color B.cap} (hp : p < q) :
    o.offset p + 2 * o.gear.offset ≤ o.offset q := by
  have hm : 1 + (p.mass : ℝ) ≤ q.mass := by
    rw [add_comm]
    exact_mod_cast Ticket.mass_lt hp
  unfold Setup.offset
  linarith only [mul_le_mul_of_nonneg_left hm h.aligned.valid.offset_nonneg]

theorem offset_high (h : r.Sound o B) (q : Ticket t.Color B.cap) :
    o.offset q ≤ o.gear.cap :=
  (h.offset_mono le_top).trans h.commission.cap

end Sound
end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
