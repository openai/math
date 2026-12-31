module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLogicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Assembling vacuum and optical eliminations

One formal computation in the exterior WKB proof (ADS bchirp and breact).
At each note we eliminate one axis of fast oscillation. For the Einstein
equation this is a genuine simultaneous problem (`Logic`); given the
resulting full metric we do a follow-on elimination to get the effective
Hamiltonian (`Avg`).

Here:

* the `Score`, which dictates the actual algorithms;
* a `Chain` certificate for legality, involving grammars at packet
  boundaries;
* the `Board` system for **building** a chain packet-by-packet starting
  from just its terminal grammar;
* correctness interface.

In particular, we can combine heterogeneous packets. An ordinary pen,
for example, will constitute one packet; its hard, mask and tile algorithms
can be verified regardless of which other pens or additional packets we
run concurrently (provided conditions like the ruling and width conditions
are met). And by changing even just the terminal grammar, we can prove
different assertions about the **same** fields. The supporting structures
like grammars and domains are freely replaceable; the fields depend only
on the score and the input series (`Ink`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set ZoomCalc

variable [Zoom] {t : Tune} {σ β ρ : Type}

structure Score.Pipe (i : Type) where
  ops : Raw.Ops (Clock i)
  device : Avg.Device i

structure Score (t : Tune) where
  Λ : KC
  pipe : (a : t.Note) → Clocks t.key → Score.Pipe (t.key a)

namespace Score

structure Ink (t : Tune) (σ : Type) where
  bed : Series σ MF
  seed : Logic.Threads σ t.key

abbrev Cases (β ρ : Type) := β × (ρ → K)

/-! ## Hamiltonian -/

def form (m : KM) (p : K4) : KC :=
  ∑ i, ∑ j, m i j * (p i : KC) * (p j : KC)

def Q (g : MF) : OH := fun z => form ((g z.1)⁻¹) z.2

def principal [Finite σ] (m : Logic.Meter σ t.key) : Series σ (GO t.key) :=
  ⟨fun n p => form (Logic.upper m n (p.1, p.2.1)) p.2.2⟩

/-! ## Algorithms -/

section

variable (s : Score t) (k : Ink t σ)

def loom : Logic.Loom t.key where
  Λ := s.Λ
  ops a := Raw.Ops.act a (fun θ => (s.pipe a θ).ops)

def rig : Avg.Rig t.key where
  dev a θ := (s.pipe a θ).device

def Ink.meter : Logic.Meter σ t.key := ⟨fun n => inert (k.bed n)⟩

abbrev Ink.lead : MF := k.bed 0

variable [Finite σ]

def wave : Logic.Threads σ t.key := s.loom.solve k.meter k.seed

def fabric : Logic.Meter σ t.key := s.loom.fabric k.meter k.seed

def corr : Logic.Meter σ t.key := s.loom.corr k.meter k.seed

def dens : Logic.Meter σ t.key := Logic.dens s.Λ (s.fabric k)

/-- After eliminating a cut: the mean metric. -/
def h (u : Set t.Note) : Logic.Meter σ t.key :=
  ⟨fun n => Clocks.before u (s.fabric k n)⟩

/-- After eliminating a cut: the mean Einstein density. -/
def e (u : Set t.Note) : Logic.Meter σ t.key :=
  ⟨fun n => Clocks.before u (s.dens k n)⟩

/-- After eliminating a cut: the effective Hamiltonian. -/
def ham (u : Set t.Note) : Series σ (GO t.key) :=
  s.rig.cut (principal (s.fabric k)) u

@[simp] theorem wave_zero (a : t.Note) : s.wave k a 0 = 0 :=
  s.loom.solve_zero _ _ _

@[simp] theorem fabric_zero : s.fabric k 0 = inert k.lead := s.loom.fabric_zero k.meter k.seed

@[simp] theorem corr_zero : s.corr k 0 = 0 := s.loom.corr_zero _ _

theorem fabric_eq (n : MI σ) : s.fabric k n = inert (k.bed n) + ∑ a, s.wave k a n :=
  Logic.stitch_apply k.meter _ _

@[simp] theorem h_zero (u : Set t.Note) : s.h k u 0 = inert k.lead := by
  change Clocks.before u (s.fabric k 0) = _
  rw [fabric_zero, Clocks.before_inert]

theorem h_empty : s.h k ∅ = s.fabric k := Series.ext fun _ => Clocks.before_empty _

theorem e_empty : s.e k ∅ = s.dens k := Series.ext fun _ => Clocks.before_empty _

theorem ham_empty : s.ham k ∅ = principal (s.fabric k) := s.rig.cut_empty _

end

/-! ## Parameters for a legality certificate -/

structure Hall (σ β ρ : Type) where
  D : Set (MI σ)
  Λ : Cases β ρ → KC
  /-- Crude vacuum fee. -/
  w : ℝ
  /-- Optical fee (can be different either way). -/
  ow : ℝ
  gain : ℝ
  Ω : Cases β ρ → Avg.Port
  ether : Lucid.Ether β ρ

open DSL

abbrev Gr (t : Tune) (σ β ρ : Type) := Grammar σ β t.key ρ

abbrev Cuts (t : Tune) (σ β ρ : Type) := Set t.Packet → Gr t σ β ρ

abbrev Inputs (t : Tune) (σ β ρ : Type) := Cases β ρ → Ink t σ

namespace Inputs
variable (k : Inputs t σ β ρ)
abbrev meter (b : Cases β ρ) := (k b).meter
abbrev lead (b : Cases β ρ) := (k b).lead
abbrev q (b : Cases β ρ) := Q (k b).lead
abbrev seed (b : Cases β ρ) := (k b).seed
end Inputs

abbrev Area (β ρ : Type) := Cases β ρ → Set K4

abbrev BroadAt (r : ℝ) (U : Area β ρ) (f : Sheet β t.key ρ) : Prop :=
  ∀ (b : Cases β ρ) (θ : Clocks t.key), ∀ x ∈ U b, Hol (f b.1) (disc r (θ, b.2, x))

/-- Width (joint in all site coordinates) on a region. -/
def Reach (D : Set (MI σ)) (r : ℝ) (U : Area β ρ) (G : Gr t σ β ρ) : Prop :=
  ∀ ⦃n⦄, n ∈ D → ∀ ⦃f⦄, G n f → BroadAt r U f

namespace Hall
variable (H : Hall σ β ρ)

def view (b : Cases β ρ) : Set K4 := Prod.fst '' H.Ω b

def constant : Sheet β t.key ρ := fun b p => H.Λ (b, p.2.1)

/-- Optical frame. -/
def opt (G : Gr t σ β ρ) := Lucid.frame H.ether H.D G H.Ω H.ow H.gain

structure OK : Prop where
  down : MI.Down H.D
  pos : 0 < H.gain
  le_w : H.gain ≤ H.w
  le_ow : H.gain ≤ H.ow
  lambda (b) : Price (-H.w) (H.Λ b)
  fluid : H.ether.Fluid
  covers : H.ether.Covers H.Ω H.ow

  wide (b) : Avg.Wide H.ow (H.Ω b)
  momentum (b) (z) : z ∈ H.Ω b → Price (-(H.ow / 100)) z.2

structure Vigil (G : Gr t σ β ρ) : Prop where
  uniform {n f} : n ∈ H.D → G n f → ∀ b, UniformZ H.w (f b)
  reach : Reach H.D H.ow H.view G

structure Stage (u : Set t.Note) (G : Gr t σ β ρ) : Prop where
  vigil : H.Vigil G
  sound : Sound H.D u G

/-- Checks on the leading metric. -/
structure Head (G : Gr t σ β ρ) (g : Cases β ρ → MF) : Prop where
  ok : Logic.OK G.sliced 0 (fun b => inert (g b))
  det : G.sliced 0 (fun b p => (g b p.2).det⁻¹)
  vol : G.sliced 0 (fun b p => Raw.vol (g b) p.2)
  vac (b x) : Logic.Background H.w (g b x)
  opt (b x) : x ∈ H.view b → Logic.Background (H.ow / 100) (g b x)

end Hall

/-! ## Per-axis checks

We overlay each pipe with additional predicates. In particular:

* `strict`: possibly stronger sanity check on a density, useful in recovering
  the untested equations.
* `accepts`: eligible leading metrics.
* `takes`: permissible seeds.

All of these are specified **before** doing a closure verification with
grammars. Thus they can be held fixed when varying the grammars (and one
can vary the ink after the grammar checks).
-/

structure Pilot (i : Type) extends Pipe i where
  zone : Raw.Zone (Clock i)
  wt : ℝ → MP i → Prop
  strict : MP i → Prop
  guard : Avg.Port → Avg.Guard i

/-- Complex homogeneity on admissible profiles (to go along with the
additivity checks). -/
structure IsScaled {Θ : Type} (u : Raw.Ops Θ) (z : Raw.Zone Θ) : Prop where
  smulY {y} (c : KC) : z.saneY y → z.saneY (c • y)
  smulF {f} (c : KC) : z.saneF f → z.saneF (c • f)
  C_smul {y} (c : KC) : z.saneY y → u.C (c • y) = c • u.C y
  T_smul {f} (c : KC) : z.saneF f → u.T (c • f) = c • u.T f

/-- Complex linearity on admitted profiles, on the phase domain. -/
structure LinearOn {i : Type} [Finite i] (b : Avg.Guard i) (D : Avg.Device i)
    (Ω : Avg.Port) : Prop where
  admit_smul {f} (c : KC) : b.Admit Ω f → b.Admit Ω (c • f)
  J_smul {f} (c : KC) : b.Admit Ω f → EqOn (D.J (c • f)) (c • D.J f) (Avg.over Ω)
  J_sub {f g} : b.Admit Ω f → b.Admit Ω g →
    EqOn (D.J (f - g)) (D.J f - D.J g) (Avg.over Ω)

/-- The guard admits at least as many profiles when considering
a smaller phase domain. -/
def Pilot.Shrinks {i : Type} [Finite i] (p : Pilot i) : Prop :=
  ∀ ⦃Ω Ω' : Avg.Port⦄, Ω' ⊆ Ω → ∀ ⦃f⦄, (p.guard Ω).Admit Ω f → (p.guard Ω').Admit Ω' f

/-- Checks on a pilot at a single focus. -/
structure Pilot.OK {i : Type} [Finite i] (p : Pilot i) (Λ : KC) (w gain : ℝ) : Prop where
  contracts : p.ops.Contracts p.zone Λ w gain p.wt
  scaled : IsScaled p.ops p.zone
  strict_zero : p.strict 0
  strict_add {f g} : p.strict f → p.strict g → p.strict (f + g)
  symm {y} : p.zone.saneY y → ∀ z, (y z).IsSymm
  shrinks : p.Shrinks

/-- The refreshed leading metric will also be eligible. -/
structure Pilot.Safe {i : Type} (p : Pilot i) (w : ℝ) (g : MF) : Prop where
  gw : p.zone.gw g
  robust {g' : MF} : UniformZ w g' → (∀ x, Logic.Background w (g' x)) →
    Price (10^12 * w) (g' - g) → p.zone.gw g'

structure Line (σ β ρ : Type) (a : t.Note) where
  pilot : Cases β ρ → Clocks t.key → Pilot (t.key a)
  accepts : (Cases β ρ → MF) → Prop
  takes : (Cases β ρ → Logic.Meter σ t.key) → Prop

namespace Line
variable {a : t.Note} (l : Line σ β ρ a)

section
variable (b : Cases β ρ)

def ops : Raw.Ops (Clocks t.key) :=
  Raw.Ops.act a (fun θ => (l.pilot b θ).ops)

def zone : Raw.Zone (Clocks t.key) :=
  Raw.Zone.act a (fun θ => (l.pilot b θ).zone)

def wt : ℝ → GM t.key → Prop :=
  Raw.allFocus a (fun θ => (l.pilot b θ).wt)

def strict (f : GM t.key) : Prop :=
  ∀ θ, (l.pilot b θ).strict (Clocks.focus a f θ)

abbrev dev (θ) := (l.pilot b θ).device

end

variable (H : Hall σ β ρ)

abbrev guard (b : Cases β ρ) (θ) := (l.pilot b θ).guard (H.Ω b)

structure YOK (G : Gr t σ β ρ) (n : MI σ) (y : Cases β ρ → GM t.key) : Prop where
  ok : Logic.OK G.sliced n y
  only (b) : Clocks.Only a (y b)
  sane (b) : (l.zone b).saneY (y b)

/-- On a fast-side grammar `G`, the vacuum closure conditions for one note. -/
structure Closure (G : Gr t σ β ρ) : Prop where
  sane {n f} : n ∈ H.D → Logic.OK G.sliced n f → (∀ b, Clocks.Only a (f b)) →
    ∀ b, (l.zone b).saneF (f b) ∧ l.strict b (f b)
  T {n f} : n ∈ H.D → Logic.OK G.sliced n f → (∀ b, Clocks.Only a (f b)) →
    l.YOK G n (fun b => (l.ops b).T (f b))
  C {n y} : n ∈ H.D → l.YOK G n y → l.YOK G n (fun b => (l.ops b).C (y b))
  lim {n} {v : ℕ → Cases β ρ → GM t.key} {y} :
    n ∈ H.D → (∀ k, l.YOK G n (v k)) → Convs v y →
    Logic.OK G.sliced n y → (∀ b, Clocks.Only a (y b)) → ∀ b, (l.zone b).saneY (y b)
  seed_zero {m} : l.takes m → ∀ b, m b 0 = 0
  seed {m} : l.takes m → ∀ n ∈ H.D, l.YOK G n (fun b => m b n)

/-- The optical closure conditions, on the fast-side grammar `G`, given metric. -/
abbrev Optical (G : Gr t σ β ρ) (g : Cases β ρ → MF) :=
  (H.opt G).At a l.dev (l.guard H) (fun b => Q (g b))

/-- Verification obligations at one note, with a fast-side grammar `G`
and slow-side grammar `J`. -/
structure Fit (G J : Gr t σ β ρ) : Prop where
  stable (b θ θ') : (∀ c, a < c → θ c = θ' c) → l.pilot b θ = l.pilot b θ'
  ok (b θ) : (l.pilot b θ).OK (H.Λ b) H.w H.gain
  linear (b θ) : LinearOn (l.guard H b θ) (l.dev b θ) (H.Ω b)
  closure : l.Closure H G
  safe {g} : H.Head J g → l.accepts g → ∀ b θ, (l.pilot b θ).Safe H.w (g b)
  optical {g} : H.Head J g → l.accepts g → l.Optical H G g

variable {l H}

theorem Fit.scaled {G J} (h : l.Fit H G J) (b) :
    IsScaled (l.ops b) (l.zone b) where
  smulY c hy θ := (h.ok b θ).scaled.smulY c (hy θ)
  smulF c hf θ := (h.ok b θ).scaled.smulF c (hf θ)
  C_smul c hy := funext fun z => congrFun ((h.ok b z.1).scaled.C_smul c (hy _)) (z.1 a, z.2)
  T_smul c hf := funext fun z => congrFun ((h.ok b z.1).scaled.T_smul c (hf _)) (z.1 a, z.2)

end Line

/-! ## Chains -/

abbrev Lines (t : Tune) (σ β ρ : Type) := (a : t.Note) → Line σ β ρ a

abbrev Part (σ β ρ : Type) (p : t.Packet) := (i : Fin p.voice.notes) → Line σ β ρ (p.note i)

abbrev Lines.part (L : Lines t σ β ρ) (p : t.Packet) : Part σ β ρ p :=
  fun i => L (p.note i)

abbrev Lines.join (P : (p : t.Packet) → Part σ β ρ p) : Lines t σ β ρ :=
  fun a => P a.packet a.idx

def Part.Fit {p : t.Packet} (l : Part σ β ρ p)
    (H : Hall σ β ρ) (G J : Gr t σ β ρ) : Prop :=
  ∀ i, (l i).Fit H G J

namespace Hall

section
variable (H : Hall σ β ρ) (L : Lines t σ β ρ)

def score (b : Cases β ρ) : Score t where
  Λ := H.Λ b
  pipe a θ := ((L a).pilot b θ).toPipe

abbrev looms (b) := (H.score L b).loom
abbrev rigs (b) := (H.score L b).rig

def vac (G : Gr t σ β ρ) : Logic.Frame σ (Cases β ρ) t.key where
  D := H.D
  G := G.sliced
  w := H.w
  gain := H.gain
  zone b a := (L a).zone b
  wt b a := (L a).wt b

/-- Certificates only at packet boundaries. -/
structure Chain (G : Cuts t σ β ρ) : Prop where
  ok : H.OK
  stage {s} : IsLowerSet s → H.Stage (t.cut s) (G s)
  lambda : G univ 0 H.constant
  link (p : t.Packet) : Link H.D p.pre p.post (G (Iio p)) (G (Iic p))
  fit (p : t.Packet) : (L.part p).Fit H (G (Iio p)) (G (Iic p))

/-- Checks for the ink, using only the terminal grammar. -/
structure Allowed (J : Gr t σ β ρ) (k : Inputs t σ β ρ) : Prop where
  head : H.Head J k.lead
  bed {n} : n ∈ H.D → Logic.OK J.sliced n (fun b => k.meter b n)
  bound {n} : n ∈ H.D → ∃ p, ∀ b, Price p ((k b).bed n)
  accepts (a) : (L a).accepts k.lead
  takes (a) : (L a).takes (fun b => k.seed b a)
  seed_bound {n} : n ∈ H.D → ∃ p, ∀ b a, Price p (k.seed b a n)

/-- Full certificate. -/
structure Played (G : Cuts t σ β ρ) (k : Inputs t σ β ρ) : Prop where
  chain : H.Chain L G
  allowed : H.Allowed L (G univ) k

end
end Hall

def Lines.guards (L : Lines t σ β ρ) (H : Hall σ β ρ) (b : Cases β ρ) : Avg.Guards t.key :=
  fun a => (L a).guard H b

/-! ## Building a chain

Our calculations also need control of widths at intermediate cuts (in
particular to verify the algorithms in a packet). We can specify a
"room" for each packet: an entry width which it needs on a region
and a width fee for its new fields, whose influence must be confined
to the region. This is at top ticket (no movement limit).
Then a reach condition at a cut follows if:

* it's met at the terminal grammar;
* for each packet after the cut, either its fee is good enough
  or its region is away from the target.

See `Board.Inserts` for all the verification obligations in one packet.

We can arrange to check extra promises as we build, e.g. certain roots
provided in the grammar (a "book"). In particular we do lifting of
books from slower to faster at the bottom ticket.
-/

structure Room (β ρ : Type) where
  entry : ℝ
  fee : ℝ
  area : Area β ρ

namespace Room
variable (r : Room β ρ)

/-- New fields can spill over the width, but only on the specified
region and only at cost up to the fee. -/
def Spill (D : Set (MI σ)) (G J : Gr t σ β ρ) : Prop :=
  ∀ ⦃n⦄, n ∈ D → ∀ ⦃f⦄, G n f →
    ∃ g, J n g ∧ (∀ b, UniformZ r.fee ((f - g) b)) ∧
      ∀ (b : Cases β ρ) (θ : Clocks t.key), EqOn (freeze (f.slice b) θ) (freeze (g.slice b) θ)
        (r.area b)ᶜ

def Clear (w : ℝ) (U : Area β ρ) : Prop :=
  r.fee ≤ w ∨
    ∀ (b : Cases β ρ) (x), x ∈ U b →
      ∀ p ∈ disc w (b.2, x), p.2 ∉ r.area (b.1, p.1)

end Room

abbrev Edges (t : Tune) (β ρ : Type) :=
  t.Color → Set (Sheet β t.key ρ → Sheet β t.key ρ)

structure Board (t : Tune) (σ β ρ : Type) extends Hall σ β ρ where
  cap : ℕ
  count : MI σ → t.Color → ℕ
  edges : Edges t β ρ

namespace Board
variable (B : Board t σ β ρ)

structure OK : Prop where
  hall : B.toHall.OK
  counts : Counts B.D B.cap B.count

abbrev Page := Ticket t.Color B.cap → Gr t σ β ρ
abbrev Stack := Set t.Packet → B.Page

abbrev read (G : B.Page) : Gr t σ β ρ := counted B.count G

def earlier (s : Set t.Packet) : Edges t β ρ :=
  fun i => {op | i.packet ∈ s ∧ op ∈ B.edges i}

theorem earlier_univ : B.earlier univ = B.edges :=
  funext fun _ => Set.ext fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩

def sub (G J : Gr t σ β ρ) : Prop :=
  ∀ ⦃n⦄, n ∈ B.D → ∀ ⦃f⦄, G n f → J n f

abbrev Theory (s : Set t.Packet) := DSL.Theory B.D (t.cut s) (B.earlier s) (N := B.cap)

structure At (s : Set t.Packet) (G : B.Page) : Prop where
  theory : B.Theory s G
  vigil : B.Vigil (G ⊤)
  lambda : G 0 0 B.constant

abbrev Holds (book : Gr t σ β ρ) (G : B.Page) : Prop := B.sub book (G 0)

/-- Data to propagate, one packet adjacency. -/
structure Step (p : t.Packet) (r : Room β ρ) (G J : B.Page) : Prop where
  link : Link B.D p.pre p.post (B.read G) (B.read J)
  lift : B.sub (J 0) (G 0)
  spill : r.Spill B.D (G ⊤) (J ⊤)

structure RoomOK (r : Room β ρ) : Prop where
  fee : r.fee ≤ B.w
  clear : r.Clear B.ow B.view

/-- Verification obligations, one packet.

Given a post grammar (`At`, additional `need`, and a width in the room),
we can insert the packet to get a pre grammar, satisfying the step relation,
the per-note legality checks, and an additional `bonus`.

In particular the spill part of `Step` will already ensure the `Vigil`
part of `At`. -/
def Inserts {p : t.Packet} (l : Part σ β ρ p) (r : Room β ρ)
    (need : B.Page → Prop) (bonus : B.Page → B.Page → Prop) : Prop :=
  B.OK → B.RoomOK r → ∀ J, B.At (Iic p) J → need J → Reach B.D r.entry r.area (J ⊤) →
    ∃ G, B.At (Iio p) G ∧ B.Step p r G J ∧
      l.Fit B.toHall (B.read G) (B.read J) ∧ bonus G J

/-- A special case, just needing commitments in post grammar. -/
abbrev Engine {p : t.Packet} (l : Part σ β ρ p) (r : Room β ρ)
    (book : Gr t σ β ρ) (bonus : B.Page → B.Page → Prop) : Prop :=
  B.Inserts l r (B.Holds book) bonus

structure Houses (r : t.Packet → Room β ρ) (J : B.Page) : Prop where
  ok (p) : B.RoomOK (r p)
  reach (p) : Reach B.D (r p).entry (r p).area (J ⊤)
  pair {p q} : p < q → (r q).Clear (r p).entry (r p).area

abbrev cuts (G : B.Stack) (s) := B.read (G s)

/-- A full stack of grammars in working order. -/
structure Built (L : Lines t σ β ρ) (r : t.Packet → Room β ρ) (G : B.Stack) : Prop where
  ok : B.OK
  houses : B.Houses r (G univ)
  valid {s} : IsLowerSet s → B.At s (G s)
  step (p) : B.Step p (r p) (G (Iio p)) (G (Iic p))
  fit (p) : (L.part p).Fit B.toHall (B.cuts G (Iio p)) (B.cuts G (Iic p))

end Board

/-! ### Construction theorem -/

section
omit [Zoom]
variable {α : Type} [LinearOrder α] [Finite α]

theorem cutBackward {P : Set α → Prop} {s : Set α} (hs : IsLowerSet s)
    (terminal : P univ)
    (step : ∀ a, P (Iic a) → P (Iio a)) : P s := by
  rw [← compl_compl s]
  refine Clocks.cutInduction (α := αᵒᵈ) (motive := fun s _ => P sᶜ)
    sᶜ (fun _ _ h => hs.compl h) ?_ ?_
  · change P (∅ : Set α)ᶜ
    rwa [compl_empty]
  · intro a
    change P (Ioi (OrderDual.ofDual a))ᶜ → P (Ici (OrderDual.ofDual a))ᶜ
    rw [compl_Ioi, compl_Ici]
    exact step _

theorem buildBackward {X : Type} (P : Set α → X → Prop) (R : α → X → X → Prop)
    (x : X) (last : P univ x)
    (step : ∀ a y, P (Iic a) y → ∃ z, P (Iio a) z ∧ R a z y) :
    ∃ f : Set α → X, f univ = x ∧ (∀ s, IsLowerSet s → P s (f s)) ∧ ∀ a, R a (f (Iio a)) (f (Iic a)) := by
  classical
  let g (a : α) (y : X) : X := if h : P (Iic a) y then (step a y h).choose else x
  let F (s : Set α) : X := Clocks.fold (α := αᵒᵈ) g s x
  let f (s : Set α) : X := F sᶜ
  have end_eq : f univ = x := by
    dsimp only [f]
    rw [compl_univ]
    exact Clocks.fold_empty (α := αᵒᵈ) g x

  have prev (a : α) (h : P (Iic a) (f (Iic a))) :
      P (Iio a) (f (Iio a)) ∧ R a (f (Iio a)) (f (Iic a)) := by
    have rec_eq : f (Iio a) = g a (f (Iic a)) := by
      dsimp only [f]
      rw [compl_Iio, compl_Iic]
      exact Clocks.fold_Iic (α := αᵒᵈ) g a x
    rw [rec_eq]
    dsimp only [g]
    rw [dite_eq_left h]
    exact (step a _ h).choose_spec
  have inv (s) (hs : IsLowerSet s) : P s (f s) :=
    cutBackward (P := fun s => P s (f s)) hs (by rwa [end_eq]) fun a h => (prev a h).1
  exact ⟨f, end_eq, inv, fun a => (prev a (inv _ (isLowerSet_Iic a))).2⟩

end

section
variable {D : Set (MI σ)} {G J : Gr t σ β ρ}

theorem Reach.sub {r U} (h : Reach D r U J)
    (hsub : ∀ ⦃n f⦄, n ∈ D → G n f → J n f) :
    Reach D r U G :=
  fun _ hn _ hf => h hn (hsub hn hf)

theorem Reach.mono {r r' U V} (h : Reach D r U G)
    (hr : r ≤ r') (hv : ∀ b, V b ⊆ U b) : Reach D r' V G :=
  fun _ hn _ hf b θ _ hx =>
    (h hn hf b θ _ (hv b hx)).mono (disc_anti hr)

theorem Room.Spill.reach {r : Room β ρ} {u U} (step : r.Spill D G J)
    (clear : r.Clear u U) (hj : Reach D u U J) :
    Reach D u U G := by
  intro n hn f hf b θ x hx
  obtain ⟨g, hg, wide, eq⟩ := step hn hf
  have hol := hj hn hg b θ x hx
  rcases clear with h | h
  · exact ((((wide b.1).hol _).mono (disc_anti h)).add hol).congr fun _ _ =>
      sub_add_cancel _ _
  · exact hol.congr fun p hp =>
      (eq (b.1, p.2.1) p.1 (h b x hx _ (High.snd hp))).symm

end

namespace Hall
variable {H : Hall σ β ρ} {G J : Gr t σ β ρ}

theorem Vigil.reach_all (v : H.Vigil G) (U : Area β ρ) :
    Reach H.D H.w U G :=
  fun _ hn _ hf _ _ _ _ => (v.uniform hn hf _).hol _

theorem Vigil.sub (v : H.Vigil J) (h : ∀ ⦃n f⦄, n ∈ H.D → G n f → J n f) :
    H.Vigil G where
  uniform hn hf := v.uniform hn (h hn hf)
  reach := v.reach.sub h

theorem Vigil.of_uniform (h : ∀ ⦃n f⦄, n ∈ H.D → G n f → ∀ b, UniformZ H.w (f b))
    (h' : H.w ≤ H.ow) : H.Vigil G where
  uniform hn := h hn
  reach _ hn _ hf _ _ _ _ := ((h hn hf _).hol _).mono (disc_anti h')

end Hall

namespace Board
variable {B : Board t σ β ρ}

theorem sub.refl {K} : B.sub K K := fun _ _ _ h => h

theorem sub.trans {J K K'} (h : B.sub J K) (k : B.sub K K') :
    B.sub J K' :=
  fun _ hn _ hf => k hn (h hn hf)

theorem sub.vigil {J K} (h : B.sub J K) (k : B.Vigil K) :
    B.Vigil J := k.sub fun _ _ hn hf => h hn hf

theorem sub.reach {J K} (h : B.sub J K) {u U} (k : Reach B.D u U K) :
    Reach B.D u U J := k.sub fun _ _ hn hf => h hn hf

namespace At
variable {s : Set t.Packet} {J : B.Page}

theorem floor_read (h : B.At s J) : B.sub (J 0) (B.read J) :=
  fun _ hn _ hf => h.theory.mono (fun _ => Nat.zero_le _) hn hf

theorem read_top (h : B.At s J) : B.sub (B.read J) (J ⊤) :=
  fun _ hn _ hf => h.theory.mono le_top hn hf

theorem vigil_at (h : B.At s J) (q) : B.Vigil (J q) :=
  h.vigil.sub fun _ _ hn => h.theory.mono le_top hn

theorem vigil_read (h : B.At s J) : B.Vigil (B.read J) :=
  h.read_top.vigil h.vigil

theorem stage (h : B.At s J) (ok : B.OK) : B.Stage (t.cut s) (B.read J) where
  vigil := h.vigil_read
  sound := h.theory.sound_counted ok.counts

theorem lambda_read (h : B.At s J) : B.read J 0 B.constant :=
  h.floor_read (h.theory.sound 0).down.zero h.lambda

theorem terminal (h : B.At univ J) :
    DSL.Theory B.D univ B.edges J := by
  rw [← B.earlier_univ]
  exact h.theory

theorem last (h : DSL.Theory B.D univ B.edges J)
    (v : B.Vigil (J ⊤)) (l : J 0 0 B.constant) :
    B.At univ J :=
  ⟨by unfold Theory; rw [earlier_univ]; exact h, v, l⟩

end At

theorem RoomOK.vigil {r : Room β ρ} (ok : B.RoomOK r) {G J : Gr t σ β ρ}
    (sp : r.Spill B.D G J) (v : B.Vigil J)
    (lift : ∀ ⦃n f⦄, n ∈ B.D → G n f → Hull.Good f) :
    B.Vigil G where
  uniform hn hf b := by
    have h := sp.reach (.inl ok.fee) (v.reach_all (fun _ => univ)) hn hf
    exact ⟨lift hn hf b, fun p => h (b, p.2.1) p.1 _ trivial⟩
  reach := sp.reach ok.clear v.reach

namespace Step
variable {p : t.Packet} {r : Room β ρ} {G J : B.Page}

theorem faster (h : B.Step p r G J) (ok : B.RoomOK r) (j : B.At (Iic p) J)
    (g : B.Theory (Iio p) G) :
    B.At (Iio p) G where
  theory := g
  vigil := ok.vigil h.spill j.vigil fun _ _ hn => ((g.sound ⊤).stable hn).good
  lambda := h.lift (g.sound 0).down.zero j.lambda

theorem holds (h : B.Step p r G J) {book} (hb : B.Holds book J) :
    B.Holds book G :=
  sub.trans hb h.lift

end Step

variable {r : t.Packet → Room β ρ} {L : Lines t σ β ρ}

/-- Promise of terminal lifts and width. -/
structure Promise (B : Board t σ β ρ) (r : t.Packet → Room β ρ)
    (T : B.Page) (s : Set t.Packet) (G : B.Page) : Prop where
  holds : B.Holds (T 0) G
  reach {u U} : Reach B.D u U (T ⊤) → (∀ p ∉ s, (r p).Clear u U) →
    Reach B.D u U (G ⊤)

namespace Promise
variable {T : B.Page}

theorem last : B.Promise r T univ T where
  holds := sub.refl
  reach h _ := h

theorem step {p G J} (h : B.Promise r T (Iic p) J) (k : B.Step p (r p) G J) :
    B.Promise r T (Iio p) G where
  holds := k.holds h.holds
  reach hu hc :=
    k.spill.reach (hc p (lt_irrefl p)) (h.reach hu fun q hq =>
      hc q fun l => hq (show q ≤ p from le_of_lt l))

theorem entry {p J} (h : B.Promise r T (Iic p) J) (k : B.Houses r T) :
    Reach B.D (r p).entry (r p).area (J ⊤) :=
  h.reach (k.reach p) fun _ hn => k.pair (not_le.mp hn)

end Promise

namespace Built
variable {G : B.Stack}

theorem chain (h : B.Built L r G) :
    B.Chain L (B.cuts G) where
  ok := h.ok.hall
  stage hs := (h.valid hs).stage h.ok
  lambda := (h.valid isLowerSet_univ).lambda_read
  link p := (h.step p).link
  fit := h.fit

theorem promise (h : B.Built L r G) {s} (hs : IsLowerSet s) :
    B.Promise r (G univ) s (G s) :=

  cutBackward (P := fun t => B.Promise r (G univ) t (G t)) hs
    .last (fun p ih => ih.step (h.step p))

theorem reach (h : B.Built L r G) {s} (hs : IsLowerSet s)
    {u U} (hu : Reach B.D u U (G univ ⊤)) (hc : ∀ p ∉ s, (r p).Clear u U) :
    Reach B.D u U (B.cuts G s) :=
  (h.valid hs).read_top.reach ((h.promise hs).reach hu hc)

end Built

/-- Adjust an insertion argument. -/
theorem Inserts.consequence {p : t.Packet} {l : Part σ β ρ p} {r n n' e e'}
    (ins : B.Inserts l r n e)
    (h : ∀ J, B.At (Iic p) J → n' J → n J)
    (k : ∀ G J, B.Step p r G J → n' J → e G J → e' G J) :
    B.Inserts l r n' e' := by
  intro ok room J post need reach
  obtain ⟨G, pre, step, fit, b⟩ := ins ok room J post (h J post need) reach
  exact ⟨G, pre, step, fit, k G J step need b⟩

/-- Construction theorem. We can carry an arbitrary invariant in addition
to the promise, and record an arbitrary "bonus" at each packet. -/
theorem build (L : Lines t σ β ρ)
    (T : B.Page)
    (inv : Set t.Packet → B.Page → Prop)
    (bonus : t.Packet → B.Page → B.Page → Prop)
    (ok : B.OK)
    (houses : B.Houses r T)
    (last : B.At univ T) (base : inv univ T)

    (engine : ∀ p, B.Inserts (L.part p) (r p)
      (fun J => B.Promise r T (Iic p) J ∧ inv (Iic p) J)
      (fun G J => inv (Iio p) G ∧ bonus p G J)) :
    ∃ G : B.Stack, G univ = T ∧ B.Built L r G ∧
      (∀ s, IsLowerSet s → inv s (G s)) ∧
      ∀ p, bonus p (G (Iio p)) (G (Iic p)) := by
  obtain ⟨G, he, hg, step⟩ := buildBackward
    (fun s G => B.At s G ∧ B.Promise r T s G ∧ inv s G)
    (fun p G J => B.Step p (r p) G J ∧
      (L.part p).Fit B.toHall (B.read G) (B.read J) ∧ bonus p G J)
    T ⟨last, .last, base⟩ (by
      intro p J post
      obtain ⟨G, pre, st, fit, inv, b⟩ :=
        engine p ok (houses.ok p) J post.1 post.2 (post.2.1.entry houses)
      exact ⟨G, ⟨pre, post.2.1.step st, inv⟩, st, fit, b⟩)
  refine ⟨G, he, ?_, fun s hs => (hg s hs).2.2, fun p => (step p).2.2⟩
  exact ⟨ok, he.symm ▸ houses, fun hs => (hg _ hs).1, fun p => (step p).1,
    fun p => (step p).2.1⟩

/-- Simpler construction with just a book. -/
theorem build_engine (L : Lines t σ β ρ)
    (T : B.Page)
    (book : t.Packet → Gr t σ β ρ)
    (bonus : t.Packet → B.Page → B.Page → Prop)

    (ok : B.OK)
    (houses : B.Houses r T)
    (last : B.At univ T)
    (books : ∀ p, B.Holds (book p) T)
    (engine : ∀ p, B.Engine (L.part p) (r p) (book p) (bonus p)) :
    ∃ G : B.Stack, G univ = T ∧ B.Built L r G ∧
      ∀ p, bonus p (G (Iio p)) (G (Iic p)) := by
  obtain ⟨G, he, hg, -, b⟩ := build L T (fun _ _ => True) bonus ok houses last trivial
    (fun p => Inserts.consequence (engine p)
      (fun _ _ h => sub.trans (books p) h.1.holds)
      (fun _ _ _ _ e => ⟨trivial, e⟩))
  exact ⟨G, he, hg, b⟩

end Board

/-! ## Correctness

All certificates here are qualitative as to the price of non-leading
terms. One can do pricing runs with varied tariffs.
-/

def Ink.Symmetric (k : Ink t σ) (D : Set (MI σ)) : Prop :=
  ∀ ⦃n⦄, n ∈ D → ∀ x, (k.bed n x).IsSymm

namespace Hall

variable (H : Hall σ β ρ) (L : Lines t σ β ρ) (G : Cuts t σ β ρ)

/-- Transport in a chain, master grammar closure, static checks at the
fastest grammar. -/
structure Guided : Prop where
  link {s v} : IsLowerSet s → IsLowerSet v → s ⊆ v →
    Link H.D (t.cut s) (t.cut v) (G s) (G v)
  vac {s} : IsLowerSet s → Logic.Master H.D (G s).sliced H.w
  opt {s} : IsLowerSet s → (H.opt (G s)).Master
  fit (p) : (L.part p).Fit H (G ∅) (G univ)
  works : Logic.Works (H.vac L (G ∅)) (H.looms L)

variable [Finite σ] (k : Inputs t σ β ρ)

/-- Solver assumptions checked, and resulting closure at all cuts. -/
structure Correct : Prop where
  ready : Logic.Ready (H.vac L (G ∅)) (H.looms L) k.meter k.seed
  logic : Logic.Correct (H.vac L (G ∅)) (H.looms L) k.meter k.seed
  armed : (H.opt (G ∅)).Armed (H.rigs L) (L.guards H) k.q
  start : (H.opt (G ∅)).Start k.q (fun b => principal ((H.score L b).fabric (k b)))

  h {s u n} : IsLowerSet s → IsLowerSet u → t.cut s ⊆ u → n ∈ H.D →
    Logic.OK (G s).sliced n (fun b => (H.score L b).h (k b) u n)
  e {s u n} : IsLowerSet s → IsLowerSet u → t.cut s ⊆ u → n ∈ H.D →
    Logic.OK (G s).sliced n (fun b => (H.score L b).e (k b) u n)
  ham {s u} : IsLowerSet s → IsLowerSet u → t.cut s ⊆ u →
    (H.opt (G s)).Start k.q (fun b => (H.score L b).ham (k b) u)
  corr {n} : n ∈ H.D → Logic.OK (G univ).sliced n (fun b => (H.score L b).corr (k b) n)
  h_free {u n} : IsLowerSet u → n ∈ H.D → ∀ b, Clocks.Free u ((H.score L b).h (k b) u n)
  e_free {u n} : IsLowerSet u → n ∈ H.D → ∀ b, Clocks.Free u ((H.score L b).e (k b) u n)
  ham_free {u n} : IsLowerSet u → n ∈ H.D → ∀ b, Clocks.Free u ((H.score L b).ham (k b) u n)
  h_univ {n} : n ∈ H.D → ∀ b, (H.score L b).h (k b) univ n = inert ((k b).bed n)
  h_step {n} : n ∈ H.D → ∀ b a, (H.score L b).h (k b) (Iio a) n =
    (H.score L b).h (k b) (Iic a) n + (H.score L b).wave (k b) a n
  wave_symm {n} : n ∈ H.D → ∀ b a z, ((H.score L b).wave (k b) a n z).IsSymm

  fabric_symm {b} : (k b).Symmetric H.D → ∀ n ∈ H.D, ∀ z, ((H.score L b).fabric (k b) n z).IsSymm
  dens_symm {b} : (k b).Symmetric H.D → ∀ n ∈ H.D, ∀ z, ((H.score L b).dens (k b) n z).IsSymm
  corr_symm {b} : (k b).Symmetric H.D → ∀ n ∈ H.D, ∀ z, ((H.score L b).corr (k b) n z).IsSymm
  strict {n} : n ∈ H.D → ∀ b a, (L a).strict b (Clocks.proj a ((H.score L b).dens (k b) n))
  focus {n} : n ∈ H.D → ∀ b a θ,
    let p := (L a).pilot b θ
    let y := Clocks.focus a ((H.score L b).wave (k b) a n) θ
    let f := Clocks.focus a (Clocks.proj a ((H.score L b).dens (k b) n)) θ
    p.zone.saneY y ∧ p.zone.saneF f ∧
      y = Clocks.focus a (k.seed b a n) θ + p.ops.C y - p.ops.T f

end Hall

class Theory : Prop where
  guided [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    (h : H.Chain L G) : H.Guided L G
  correct [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {H : Hall σ β ρ} {L : Lines t σ β ρ} {G : Cuts t σ β ρ}
    {k : Inputs t σ β ρ}
    (h : H.Played L G k) : H.Correct L G k

namespace Hall.Chain
export Score.Theory (guided)
end Hall.Chain

namespace Hall.Played
export Score.Theory (correct)
end Hall.Played

/-! ## Transport lemmas -/

section
variable {D : Set (MI σ)} {G J : Gr t σ β ρ} {u v : Set t.Note} {n : MI σ}

variable {a : t.Note} {L : Line σ β ρ a} {H : Hall σ β ρ}

theorem lower_only (l : Link D u v G J) (ha : v ⊆ Iio a) (hn : n ∈ D)
    {f} (hf : Logic.OK G.sliced n f) (h : ∀ b, Clocks.Only a (f b)) :
    Logic.OK J.sliced n f :=
  l.ok_of_free hn hf (fun b => (h b).free.mono ha)

theorem Line.YOK.lift (l : Link D u v G J) (hn : n ∈ D) {y} (h : L.YOK J n y) :
    L.YOK G n y :=
  ⟨l.ok_lift hn h.ok, h.only, h.sane⟩

theorem Line.YOK.lower (l : Link D u v G J) (ha : v ⊆ Iio a) (hn : n ∈ D)
    {y} (h : L.YOK G n y) : L.YOK J n y :=
  ⟨lower_only l ha hn h.ok h.only, h.only, h.sane⟩

/-- Axis closure can be verified just before the axis and then used at
a faster grammar. -/
theorem Line.Closure.lift (l : Link H.D u v G J) (ha : v ⊆ Iio a)
    (h : L.Closure H J) : L.Closure H G where
  sane hn hf k := h.sane hn (lower_only l ha hn hf k) k
  T hn hf k := (h.T hn (lower_only l ha hn hf k) k).lift l hn

  C hn hy := (h.C hn (hy.lower l ha hn)).lift l hn
  lim hn hv hc hy k :=
    h.lim hn (fun n => (hv n).lower l ha hn) hc (lower_only l ha hn hy k) k
  seed_zero := h.seed_zero
  seed t n hn := (h.seed t n hn).lift l hn

variable {K' : Gr t σ β ρ}

theorem Line.Fit.lift [Finite ρ] [Lucid.LucidTheory] (l : Link H.D u v G J)
    (down : MI.Down H.D) (ha : v ⊆ Iio a)
    (h : L.Fit H J K') :
    L.Fit H G K' where
  stable := h.stable
  ok := h.ok
  linear := h.linear
  closure := h.closure.lift l ha
  safe := h.safe
  optical hg ha' := Lucid.liftAxis l down ha (h.optical hg ha')

theorem Hall.Head.lift (l : Link H.D u v G J) (down : MI.Down H.D)
    {g} (h : H.Head J g) : H.Head G g where
  ok := l.ok_lift down.zero h.ok
  det := l.lift down.zero h.det
  vol := l.lift down.zero h.vol
  vac := h.vac
  opt := h.opt

theorem Line.Fit.lower (l : Link H.D u v G J) (down : MI.Down H.D)
    (h : L.Fit H K' G) : L.Fit H K' J where
  stable := h.stable
  ok := h.ok
  linear := h.linear
  closure := h.closure
  safe hg := h.safe (hg.lift l down)
  optical hg := h.optical (hg.lift l down)

theorem Hall.Allowed.lift (l : Link H.D u v G J) (down : MI.Down H.D)
    {ls k} (h : H.Allowed ls J k) : H.Allowed ls G k where
  head := h.head.lift l down
  bed hn := l.ok_lift hn (h.bed hn)
  bound := h.bound
  accepts := h.accepts
  takes := h.takes
  seed_bound := h.seed_bound

/-- Mean clause of `Line.Optical`. -/
theorem opt_mean [Finite ρ] [Lucid.LucidTheory] (l : Link H.D u v G J)
    (hu : u ⊆ Iic a) (hv : Iic a ⊆ v) (hn : n ∈ H.D)
    {f} (hf : (H.opt G).G n f) (k : ∀ b, Clocks.Free (Iio a) (f b)) :
    (H.opt G).G n (fun b => Clocks.mean a (f b)) := by
  have e : (fun b => Clocks.before (Iic a) (f b)) = (fun b => Clocks.mean a (f b)) := by
    funext b
    rw [Clocks.before_Iic, (k b).before_eq]
  rw [← e]
  exact Lucid.before hf (fun _ => l.before (isLowerSet_Iic a) hu hv hn)

end

theorem hol_slice {f : Sheet β t.key ρ} {b : Cases β ρ} {x θ r}
    (h : Hol (f b.1) (disc r (θ, b.2, x))) :
    Hol (f.slice b) (disc r (θ, x)) := by
  refine h.comp (Hol.id.fst.pair ((Hol.const b.2).pair Hol.id.snd)) ?_
  intro y hy
  have he : High r (b.2 - b.2) := by rw [sub_self]; exact .zero
  exact (High.fst hy).pair (he.pair (High.snd hy))

namespace Hall
variable {H : Hall σ β ρ} {G : Gr t σ β ρ} {u : Set t.Note}

theorem Vigil.broad (v : H.Vigil G) : Lucid.Broad H.D G :=
  ⟨H.w, fun _ hn _ hf => v.uniform hn hf⟩

theorem Vigil.roomy (v : H.Vigil G) : Lucid.Roomy H.D G H.Ω H.ow :=
  fun _ hn _ hf b z hz θ => hol_slice (v.reach hn hf b θ _ ⟨z, hz, rfl⟩)

theorem Stage.master [Finite ρ] [Lucid.LucidTheory]
    (h : H.Stage u G) (ok : H.OK) : (H.opt G).Master :=
  Lucid.master ok.fluid h.sound h.vigil.broad ok.covers h.vigil.roomy ok.wide ok.pos ok.le_ow

theorem OK.w_pos (ok : H.OK) : 0 < H.w := ok.pos.trans_le ok.le_w

theorem OK.ow_pos (ok : H.OK) : 0 < H.ow := ok.pos.trans_le ok.le_ow

end Hall

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
