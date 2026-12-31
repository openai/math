module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Ops
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Common
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Toolkit

@[expose] public section
noncomputable section

open Metric Set

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

/-- Ghost branch for a paired door. Acts from sending box to receiving box.
This is *not* a through version; it serves to arrange the gate shunt. -/
def Door.ghost {d : ℕ} (a : Door d) : Version d :=
  ⟨a.box false, .translate (a.center true - a.center false)⟩

namespace Exec

variable {d : ℕ}

abbrev Aut (d : ℕ) := PC d ≃ PC d

/-- Chamber address field. -/
abbrev Bits (n : ℕ) := Fin (2800 * n) → Bool

abbrev Color (n : ℕ) := Bits n × Bits n

/-- Address and label fields (besides color bits and lane). -/
structure Ports where
  High : Type
  Low : Type
  Reg : Type
  gate : High × Low

/-- Hardware parameters fixed before programming. -/
structure Config (d : ℕ) extends Ports where
  C : ℕ
  n : ℕ
  req : Problem d
  radius : ℝ
  lanes : Lanes d
  Tok : Type
  slot : Tok → Slot d
  air : Tok

variable {c : Config d}

namespace Config

def N (c : Config d) : ℝ := resolution c.n
def M (c : Config d) : ℝ := radix c.C c.n
def ell (c : Config d) : ℝ := c.N ^ 24 * c.M⁻¹

/-- Allowed data extent, per home address. -/
def room (c : Config d) : Set (PC d) := closedBall 0 (c.N ^ 5)

abbrev Port (c : Config d) := ↥c.req.doors
abbrev Label (c : Config d) := c.High × c.Low
abbrev Bin (c : Config d) := c.lanes.Bin
abbrev Chamber (c : Config d) := c.High × Color c.n

/-- A label is active when its high field matches that of the gate.
Exposed tick occurrences must be at active phases; the requirement to match
responses across labels will concern active labels. -/
def active (c : Config d) (p : c.Label) : Prop := p.1 = c.gate.1

open Classical in
/-- Include the ghost translation for scripting; not a version in the final machine. -/
def overlay (c : Config d) (t : c.Tok) : Slot d :=
  if t = c.air then (c.slot t ∪ Door.ghost '' c.req.doors) else c.slot t

structure Valid (c : Config d) : Prop where
  finite_tok : Finite c.Tok
  finite_low : Finite c.Low
  finite_reg : Finite c.Reg
  lows : Nat.card c.Low ≤ resolution c.n ^ 65
  regs : resolution c.n ^ 600 ≤ Nat.card c.Reg
  radius : c.req.q.radius < c.radius
  regular (t : c.Tok) : RegularSlot (c.slot t) c.req.patch
  clean (t : c.Tok) : CleanSlot c.req.q (c.slot t)
  input : ∀ t, ∀ v ∈ c.slot t, v.K ⊆ ball 0 c.radius
  output : ∀ t, ∀ v ∈ c.slot t, v.image ⊆ ball 0 c.radius
  wait : ∀ v ∈ c.slot c.air, v.word = [] ∧ Disjoint v.K c.req.holes

end Config

@[ext]
structure Key (c : Config d) where
  low : c.Low
  cache : Option c.Tok
  reg : c.Reg

abbrev Config.Small (c : Config d) := Key c × c.Bin

abbrev Config.Addr (c : Config d) := c.High × c.Small

def Config.addr (c : Config d) (p : c.Label) (u : Option c.Tok) (r : c.Reg)
    (b : c.Bin) : c.Addr :=
  (p.1, ⟨p.2, u, r⟩, b)

/-! ## Operations -/

inductive Sealer (c : Config d)
  /-- Brute-force recoding on small fields. -/
  | route (perm : Equiv.Perm c.Small)
  /-- Clear cache if `undo`, otherwise fill. -/
  | fetch (undo : Bool)
  /-- Conditional label shift. -/
  | shift (back : Bool) (keys : Set c.Reg)

/-- One (parallel) exposure operation. Eligible keys each assigned a different color.
These keys send *all* their bins in `bins` for exposure. -/
structure Call (c : Config d) where
  selects : Key c → Color c.n → Prop
  unique {k a b} : selects k a → selects k b → a = b
  inj {k l a} : selects k a → selects l a → k = l
  bins : Set c.Bin
  ticks : List (Tick d)
  short : ticks.length ≤ resolution c.n ^ 48

def Call.participates (a : Call c) (x : c.Addr) : Prop :=
  (∃ color, a.selects x.2.1 color) ∧ x.2.2 ∈ a.bins

inductive Op (c : Config d)
  | seal (s : Sealer c)
  | call (a : Call c)
  /-- Gate excursion from these addresses. -/
  | mid (x : c.Port ↪ c.Addr)

def Op.mids : Op c → ℕ
  | .mid _ => 1
  | _ => 0

def mids (ops : List (Op c)) : ℕ := (ops.map Op.mids).sum

/-! ## Tick realization -/

/-- One constituent of a tick, performed in parallel at every chamber. -/
structure Shot (c : Config d) where
  token : c.Tok
  ver : c.Chamber → Version d
  before : c.Chamber → Aut d
  site : c.Chamber → PC d

/-- An itinerary through the constituent versions of a tick. -/
def Follows (a : c.Chamber) : Aut d → List (Shot c) → Aut d → Prop
  | f, [], g => f = g
  | f, s :: l, g => f = s.before a ∧ Follows a ((s.before a).trans (s.ver a).G) l g

def dark (n : ℕ) : Bits n := fun _ => false

/-- Additive-bit dependence of a constituent, varying a field it doesn't inspect. -/
structure Shot.Free (s : Shot c) (sweep : Bits c.n → c.Chamber) : Prop where
  ver (y) : s.ver (sweep y) = s.ver (sweep (dark _))
  site (y) : s.site (sweep y) = s.site (sweep (dark _))
  offsets :
    ∃ v : Fin (2800 * c.n) → PC d, ∀ y z,
      s.before (sweep y) z =
        s.before (sweep (dark _)) z + ∑ i, if y i then v i else 0

structure Shot.Valid (s : Shot c) : Prop where
  mem (a) : s.ver a ∈ c.slot s.token
  convex (a) : Convex ℝ (s.ver a).K
  site_mem (a) : s.site a ∈ interior (s.ver a).K
  fits (a) : MapsTo (s.before a) (closedBall 0 c.N) (interior (s.ver a).K)
  poly (a) : IsPoly 2 (s.before a)
  small (a) : ∀ z : PC d, ‖z‖ ≤ 1 → ‖s.before a z - s.site a‖ ≤ (c.N ^ 4)⁻¹
  free (h : c.High) :
    (∀ x, s.Free (fun y => (h, x, y))) ∨ (∀ y, s.Free (fun x => (h, x, y)))

structure TickPlan (c : Config d) where
  origin : c.Chamber → PC d
  shots : Tick d → List (Shot c)

def TickPlan.box (w : TickPlan c) (a : c.Chamber) : Aut d :=
  (dil c.ell).trans (Equiv.addRight (w.origin a))

/-- Where data is placed on a lane for exposure. -/
def TickPlan.dock (w : TickPlan c) (a : c.Chamber) (b : c.Bin) : Aut d :=
  (c.lanes.enter c.N b).trans (w.box a)

/-- Calibration tick: just one version, across all chambers. -/
def TickPlan.Single (w : TickPlan c) (t : Tick d) : Prop :=
  ∃ s : Shot c, w.shots t = [s] ∧ ∃ v, ∀ a, s.ver a = v

structure TickPlan.Valid (w : TickPlan c) : Prop where
  follows (t a) : Follows a (w.box a) (w.shots t) (t.equiv.trans (w.box a))
  short (t) : (w.shots t).length ≤ resolution c.n
  valid (t) : ∀ s ∈ w.shots t, s.Valid
  q (i) : w.Single (Tick.Q i)
  p (i) : w.Single (Tick.P i)

def TickPlan.stream (w : TickPlan c) (ts : List (Tick d)) : List c.Tok :=
  (ts.flatMap w.shots).map Shot.token

/-! ## Execution environment -/

/-- Affine placement of bounded distortion. -/
def IsAffineBound (R : ℝ) (f : Aut d) : Prop :=
  ∃ L : PC d →L[ℝ] PC d, ‖L‖ ≤ R ∧ ∀ z, f z = f 0 + L z

/-- A small affine placement. Used during sealed routing. -/
abbrev Tight (N : ℝ) (f : Aut d) : Prop := IsAffineBound (N ^ 7)⁻¹ f

/-- Environment on a hardware configuration, after programming.
Labels serve as phases of the machine; in particular they now receive
a cyclic order (`next`) and instruction table (`token`). -/
structure Env (c : Config d) where
  next : Equiv.Perm c.Label
  cut : c.Label
  token : c.Label → c.Tok
  home : c.Addr → Aut d
  plan : TickPlan c

def Env.machine (e : Env c) : Machine d where
  Phase := c.Label
  next := e.next
  slot p := c.slot (e.token p)
  gate := c.gate
  cut := e.cut
  radius := c.radius

structure Env.Valid (e : Env c) : Prop where
  enlarges : e.machine.Enlarges c.req.q c.req.patch c.req.holes
  air (p) : e.token p = c.air ↔ p = c.gate
  tight (x) : Tight c.N (e.home x)
  offset (x z) : e.home x z = e.home x 0 + c.M⁻¹ • z
  placement (x) : IsPlacement c.M (e.home x)
  room (x) : MapsTo (e.home x) c.room (ball 0 c.radius)
  disjoint : Pairwise (fun x y => Disjoint (e.home x '' c.room) (e.home y '' c.room))
  tick : e.plan.Valid
  reps (t) : ∀ s ∈ e.plan.shots t, ∃ p, c.active p ∧ e.token p = s.token

/-! ## Traversals -/

/-- A traversal between placements and phases, on given data. -/
structure PathOn {m : Machine d} (K : Set (PC d))
    (p : m.Phase) (f : Aut d) (rs : List (Read m)) (q : m.Phase) (g : Aut d) : Prop where
  trail : m.Trail p (rs.map Read.edge) q
  along : Along f rs g
  fits : ∀ r ∈ rs, MapsTo r.before K (interior r.edge.K)
  convex : ∀ r ∈ rs, Convex ℝ r.edge.K

namespace Env

/-- Sealed traversal: affine along the way, with room for data, fixing sites at
the zero-data positions. `n` counts slots. -/
def Sealed (e : Env c) (p : c.Label) (f : Aut d) (q : c.Label) (g : Aut d) (n : ℕ) : Prop :=
  ∃ rs : List (Read e.machine),
    rs.length = n ∧ PathOn c.room p f rs q g ∧
    ∀ r ∈ rs, Tight c.N r.before ∧ r.site = r.before 0

/-- Placing tokens in active slots (used for exposed intervals). -/
def Active (e : Env c) : c.Label → List c.Tok → c.Label → Prop
  | p, [], q => p = q
  | p, t :: ts, q => c.active p ∧ e.token p = t ∧ Active e (e.next p) ts q

/-! ## Operation semantics -/

def filled (e : Env c) (p : c.Label) (full : Bool) (r : c.Reg) (b : c.Bin) : c.Addr :=
  c.addr p (if full then some (e.token p) else none) r b

open Classical in
def shifted (e : Env c) (back : Bool) (keys : Set c.Reg) (p : c.Label) (r : c.Reg) :
    c.Label :=
  if r ∈ keys then orient back e.next p else p

/-- Addresses to be connected in a sealing operation. -/
inductive Route (e : Env c) : Sealer c → c.Addr → c.Addr → Prop
  | route (perm) (x) : e.Route (.route perm) x (x.1, perm x.2)
  | fetch (undo) (p r b) :
    e.Route (.fetch undo) (e.filled p undo r b) (e.filled p (!undo) r b)
  | shift (back keys) (p u r b) :
    e.Route (.shift back keys) (c.addr p u r b) (c.addr (e.shifted back keys p r) u r b)

/-- Execute the tick list of a call. Route participants to and from the dock;
the rest wait for this whole operation. -/
structure Called (e : Env c) (p q : c.Label) (n : ℕ) (a : Call c) : Prop where
  wait (x) : ¬ a.participates x → e.Sealed p (e.home x) q (e.home x) n
  expose :
    ∃ i j n₁ n₂,
      n = n₁ + (e.plan.stream a.ticks).length + n₂ ∧
      e.Active i (e.plan.stream a.ticks) j ∧
      ∀ h k color, a.selects k color → ∀ b ∈ a.bins,
        e.Sealed p (e.home (h, k, b)) i (e.plan.dock (h, color) b) n₁ ∧
        e.Sealed j (e.plan.dock (h, color) b) q (e.home (h, k, b)) n₂

/-- Gate excursion, all other addresses sealed.

At the participating address for door `i`, we see data on its sending band.
The left path reaches the sending gate on that band; the right receives from the
receiving gate with arguments translated from sending to receiving band. After the
right path we are back at that address with data still in sending coordinates. -/
structure Excursion (e : Env c) (p q : c.Label) (n : ℕ) (x : c.Port ↪ c.Addr) : Prop where
  wait (y) : y ∉ Set.range x → e.Sealed p (e.home y) q (e.home y) n
  mid (i : c.Port) :
    ∃ l r : List (Read e.machine), l ≠ [] ∧ r ≠ [] ∧
      n = l.length + 1 + r.length ∧
      PathOn (i.val.band c.M false) p (e.home (x i)) l
        c.gate (i.val.model c.M false) ∧
      PathOn (i.val.band c.M false) (e.next c.gate)
        (i.val.ghost.G.trans (i.val.model c.M true)) r q (e.home (x i)) ∧
      ∀ a ∈ l ++ r, IsAffineBound (c.M ^ 2) a.before

def Runs (e : Env c) (p q : c.Label) (n : ℕ) : Op c → Prop
  | .seal s => ∀ x y, e.Route s x y → e.Sealed p (e.home x) q (e.home y) n
  | .call a => e.Called p q n a
  | .mid x => e.Excursion p q n x

/-- Execution of program between two phases, with specified duration. -/
inductive Drives (e : Env c) : c.Label → List (Op c) → c.Label → ℕ → Prop
  | nil (p) : e.Drives p [] p 0
  | cons {p q r n m op ops} : 0 < n → e.Runs p q n op → e.Drives q ops r m →
    e.Drives p (op :: ops) r (n + m)

end Env

def Programmable (c : Config d) : Prop :=
  ∀ ops : List (Op c), ops.length ≤ c.n → mids ops = 1 →
  ∃ e : Env c, e.Valid ∧
    Nat.card c.Label ≤ resolution c.n ^ 10000 ∧
    e.Drives e.cut ops e.cut (Nat.card c.Label)

/-! ## Proposition supplied by digit hardware -/

def Config.Modeled (c : Config d) (B : ℕ) (T : c.Tok → Template d) : Prop :=
  ∀ t, (T t).Fits c.n B (c.overlay t)

open Filter in
/-- Choose templates (independent of resolution). After deciding lane count,
choose lane offsets. Then for all sufficiently high resolutions, give programmable
hardware with slots fitting these templates. -/
def Hardware : Prop :=
  ∀ {d C : ℕ}, 2 ≤ d → 100000000 ≤ C → ∀ req : Problem d, req.Valid →
  ∃ (Tok : Type) (T : Tok → Template d) (B : ℕ) (radius : ℝ),
    Finite Tok ∧ (∀ t, (T t).Valid) ∧ req.q.radius < radius ∧
    ∀ w : ℕ, ∃ lanes : Lanes d, lanes.Valid ∧ lanes.w = w ∧
      ∀ᶠ n : ℕ in atTop,
      ∃ ports slot air,
        let c : Config d :=
          { toPorts := ports, C, n, req, radius, lanes, Tok, slot, air }
        c.Valid ∧ c.Modeled B T ∧ Programmable c

end Exec
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

/-!
# Basic API for the hardware interface

Ghosts; concatenation of paths; precomposition.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Exec

variable {d : ℕ} {m : Machine d}

/-! ## Ghost branches -/

namespace Door

variable (a : Door d)

theorem ghost_G :
    a.ghost.G = Equiv.addRight (a.center true - a.center false) :=
  Equiv.ext (Word.act_translate _)

theorem ghost_offset (x) :
    a.ghost.G x - a.center true = x - a.center false := by
  rw [a.ghost_G]
  change x + (a.center true - a.center false) - a.center true = _
  rw [← add_sub_assoc, sub_right_comm, add_sub_cancel_right]

theorem ghost_box (x) : a.ghost.G x ∈ a.box true ↔ x ∈ a.box false := by
  simp only [box, mem_ofPred_eq, ghost_offset]

theorem ghost_image : a.ghost.image = a.box true :=
  Set.ext fun x => by
    obtain ⟨x, rfl⟩ := a.ghost.G.surjective x
    rw [ghost_box, Version.image, a.ghost.G.injective.mem_set_image]
    rfl

theorem ghost_band (M x) : a.ghost.G x ∈ a.band M true ↔ x ∈ a.band M false := by
  simp only [band, mem_ofPred_eq, ghost_offset]

theorem ghost_band_maps (M) : MapsTo a.ghost.G.symm (a.band M true) (a.band M false) :=
  fun x hx => (a.ghost_band ..).mp (by rwa [Equiv.apply_symm_apply])

theorem Valid.ghost_dyadic {a : Door d} (h : a.Valid) : a.ghost.word.Dyadic :=
  Word.dyadic_translate ((h.center true).sub (h.center false))

end Door

/-! ## Precomposing reads -/

/-- Same nominal read with `z` replaced by `f z`. -/
def Read.pre (r : Read m) (f : Aut d) : Read m :=
  { r with before := f.trans r.before }

def preReads (f : Aut d) (l : List (Read m)) : List (Read m) :=
  l.map (fun r => r.pre f)

theorem Along.pre {g h : Aut d} {l : List (Read m)}
    (h₁ : Along g l h) (f : Aut d) :
    Along (f.trans g) (preReads f l) (f.trans h) := by
  induction l generalizing g with
  | nil => exact congrArg f.trans h₁
  | cons r l ih =>
    rw [Along] at h₁
    exact ⟨congrArg f.trans h₁.1, ih h₁.2⟩

@[simp]
theorem length_preReads (f : Aut d) (l : List (Read m)) :
    (preReads f l).length = l.length := List.length_map _

theorem edges_preReads (f : Aut d) (l : List (Read m)) :
    (preReads f l).map Read.edge = l.map Read.edge := by
  rw [preReads, List.map_map]
  rfl

namespace Exec

/-! ## Paths -/

namespace PathOn

variable {K D : Set (PC d)} {p q r : m.Phase} {f g h : Aut d} {l u : List (Read m)}

theorem nil : PathOn K p f [] p f :=
  ⟨by rw [List.map_nil, Machine.Trail], by rw [Along],
    fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

theorem single (r : Read m)
    (hr : MapsTo r.before K (interior r.edge.K)) (hc : Convex ℝ r.edge.K) :
    PathOn K r.edge.src r.before [r] r.edge.tgt (r.before.trans r.edge.G) where
  trail := by
    rw [List.map_cons, Machine.Trail, List.map_nil, Machine.Trail]
    exact ⟨rfl, rfl⟩
  along := by
    rw [Along, Along]
    exact ⟨rfl, rfl⟩
  fits r' h := List.mem_singleton.mp h ▸ hr
  convex r' h := List.mem_singleton.mp h ▸ hc

theorem append (h₁ : PathOn K p f l q g) (h₂ : PathOn K q g u r h) :
    PathOn K p f (l ++ u) r h where
  trail := by rw [List.map_append]; exact h₁.trail.append h₂.trail
  along := h₁.along.append h₂.along
  fits := List.forall_mem_append.mpr ⟨h₁.fits, h₂.fits⟩
  convex := List.forall_mem_append.mpr ⟨h₁.convex, h₂.convex⟩

theorem mono (h₁ : PathOn K p f l q g) (h₂ : D ⊆ K) :
    PathOn D p f l q g :=
  ⟨h₁.trail, h₁.along, fun s hs => (h₁.fits s hs).mono_left h₂, h₁.convex⟩

theorem pre (h₁ : PathOn K p g l q h) (hf : MapsTo f D K) :
    PathOn D p (f.trans g) (preReads f l) q (f.trans h) where
  trail := by rw [edges_preReads]; exact h₁.trail
  along := h₁.along.pre f
  fits s hs := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact (h₁.fits t ht).comp hf
  convex s hs := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact h₁.convex t ht

end PathOn

/-! ## Hardware programs -/

variable {c : Config d}

@[simp]
theorem mids_nil : mids ([] : List (Op c)) = 0 := rfl

@[simp]
theorem mids_cons (o : Op c) (os : List (Op c)) :
    mids (o :: os) = o.mids + mids os := rfl

theorem mids_append (os us : List (Op c)) : mids (os ++ us) = mids os + mids us := by
  simp only [mids, List.map_append, List.sum_append]

namespace Env

variable {e : Env c} {p q r : c.Label} {f g h : Aut d} {i j n : ℕ}

theorem Sealed.nil : e.Sealed p f p f 0 :=
  ⟨[], rfl, PathOn.nil, fun _ h => (List.not_mem_nil h).elim⟩

theorem Sealed.single {v : Version d}
    (hv : v ∈ c.slot (e.token p)) (hfit : MapsTo f c.room (interior v.K))
    (hc : Convex ℝ v.K) (hf : Tight c.N f) (hout : f.trans v.G = g) :
    e.Sealed p f (e.next p) g 1 := by
  subst g
  let s : Read e.machine := ⟨⟨v, p, hv⟩, f, f 0⟩
  refine ⟨[s], rfl, PathOn.single s hfit hc, fun t ht => ?_⟩
  rw [List.mem_singleton.mp ht]
  exact ⟨hf, rfl⟩

theorem Sealed.append (h₁ : e.Sealed p f q g i) (h₂ : e.Sealed q g r h j) :
    e.Sealed p f r h (i + j) := by
  obtain ⟨l, rfl, hl, hl'⟩ := h₁
  obtain ⟨u, rfl, hu, hu'⟩ := h₂
  exact ⟨l ++ u, List.length_append, hl.append hu, List.forall_mem_append.mpr ⟨hl', hu'⟩⟩

namespace Active
variable {ts us : List c.Tok}

theorem append (h₁ : e.Active p ts q) (h₂ : e.Active q us r) :
    e.Active p (ts ++ us) r := by
  induction ts generalizing p with
  | nil =>
    rw [Active] at h₁
    rwa [List.nil_append, h₁]
  | cons t ts ih =>
    rw [Active] at h₁
    rw [List.cons_append, Active]
    exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

theorem split (h : e.Active p (ts ++ us) r) :
    ∃ q, e.Active p ts q ∧ e.Active q us r := by
  induction ts generalizing p with
  | nil => exact ⟨p, by rw [Active], h⟩
  | cons t ts ih =>
    rw [List.cons_append, Active] at h
    obtain ⟨q, hq, hr⟩ := ih h.2.2
    refine ⟨q, ?_, hr⟩
    rw [Active]
    exact ⟨h.1, h.2.1, hq⟩

end Active

namespace Drives

variable {o : Op c} {os us : List (Op c)}

theorem single (hi : 0 < i) (h : e.Runs p q i o) :
    e.Drives p [o] q i :=
  cons hi h (.nil _)

theorem runs (h : e.Drives p [o] q i) : 0 < i ∧ e.Runs p q i o := by
  cases h with
  | cons hi ho h => cases h; exact ⟨hi, ho⟩

theorem append (h₁ : e.Drives p os q i) (h₂ : e.Drives q us r j) :
    e.Drives p (os ++ us) r (i + j) := by
  induction h₁ with
  | nil => rwa [List.nil_append, Nat.zero_add]
  | cons hi ho _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact cons hi ho (ih h₂)

theorem split (h : e.Drives p (os ++ us) r n) :
    ∃ q i j, n = i + j ∧ e.Drives p os q i ∧ e.Drives q us r j := by
  induction os generalizing p n with
  | nil => exact ⟨p, 0, n, (Nat.zero_add _).symm, .nil _, h⟩
  | cons o os ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hi ho h =>
      obtain ⟨q, i, j, rfl, hq, hr⟩ := ih h
      exact ⟨q, _, _, (Nat.add_assoc ..).symm, cons hi ho hq, hr⟩

end Drives
end Env
end Exec
end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
