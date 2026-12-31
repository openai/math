module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Range

/-!
# Optical wiring graph

For Cc3/Cc5. A circuit has logic gates (including inter-bank transfers)
and write gates; every gate has four input terminals. Logic outputs feed
terminals via wires. A **different**, acyclic, graph has the bridge vertices
and link edges along the wires:

* Each logic output has an initial head chain common to all its wires.
  It includes polarizers (parallel pairs of links). We allow two polarizers.
* Then a private body chain per wire.
* Then a final tail chain per terminal, where the wires merge.

Thus a full path from logic output to terminal is indexed simply by
(wire, polarizer bits). Crucially every directed walk lies on one
such full path, despite the branching and joining.

This description is with `shortcuts = 0`, as used for all layouts.
For other applications (Paper IV), we permit additional "shortcut"
links from earlier to later nodes on the same private body chain.
This preserves acyclicity and in fact the whole reachability relation;
`paths` will still refer to paths as above not using any shortcuts.

Index types are fixed; use membership in the Finsets (`gates`, `terms`, `wires`,
`paths`, `nodes`, `links`) to express validity. Path type is `Route`.
Some basic lengths/positions are fixed here, but no lens or calendar data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false
@[expose] public section
noncomputable section

inductive Kind
  | ordinary | transfer | write
  deriving Inhabited, DecidableEq

/-- Bank is a Bool, referring to the input terminals. -/
structure Gate where
  bank : Bool
  kind : Kind
  num : ℕ
  deriving Inhabited, DecidableEq

abbrev Gate.Emits (g : Gate) : Prop := g.kind ≠ .write

def Gate.outBank (g : Gate) : Bool := if g.kind = .transfer then !g.bank else g.bank

structure Terminal where
  gate : Gate
  slot : Fin 4
  deriving Inhabited, DecidableEq

structure Wire where
  src : Gate
  dst : Terminal
  num : ℕ
  deriving Inhabited, DecidableEq

structure Route where
  wire : Wire
  alt : Fin 2 → Bool
  deriving Inhabited, DecidableEq

inductive Node
  | head (g : Gate) (i : ℕ)
  | body (w : Wire) (i : ℕ)
  | tail (t : Terminal) (i : ℕ)
  deriving Inhabited, DecidableEq

structure Link where
  src : Node
  dst : Node
  bit : Bool
  color : ℕ  -- positive for shortcuts
  deriving Inhabited, DecidableEq

def Node.bank : Node → Bool
  | .head g _ => g.outBank
  | .body w _ => w.dst.gate.bank
  | .tail t _ => t.gate.bank

def Gate.start (g : Gate) : Node := .head g 0

/-- Position of polarizer j. -/
def polar (j : Fin 2) : ℕ := 10 * (j.val + 1)

theorem polar_lt (j) : polar j + 1 < 50 := by unfold polar; omega

def Route.bit (p : Route) (i : ℕ) : Bool :=
  decide (∃ j, polar j = i ∧ p.alt j = true)

theorem Route.bit_polar (p : Route) (j) : p.bit (polar j) = p.alt j := by
  have inj : Function.Injective polar := by
    intro a b e; unfold polar at e; exact Fin.ext (by omega)
  simp only [bit, inj.eq_iff, exists_eq_left, Bool.decide_eq_true]

structure Circuit where
  gates : Finset Gate
  wires : Finset Wire
  bodyLen : Wire → ℕ
  tailLen : Terminal → ℕ
  shortcuts : ℕ

def Link.shortcut (w : Wire) (i j a : ℕ) : Link :=
  ⟨.body w i, .body w j, false, a + 1⟩

namespace Circuit

variable (c : Circuit)

def emitters : Finset Gate := c.gates.filter Gate.Emits

def terms : Finset Terminal :=
  c.gates.biUnion fun g => Finset.univ.image (Terminal.mk g)

def paths : Finset Route :=
  c.wires.biUnion fun w => Finset.univ.image (Route.mk w)

def tailStart (w : Wire) := 50 + c.bodyLen w

/-- Length counts nodes (bridges), not links. -/
def len (w : Wire) := c.tailStart w + c.tailLen w.dst

def tip (t : Terminal) : Node := .tail t (c.tailLen t - 1)

def node (w : Wire) (i : ℕ) : Node :=
  if i < 50 then .head w.src i
  else if i < c.tailStart w then .body w (i - 50)
  else .tail w.dst (i - c.tailStart w)

def link (p : Route) (i : ℕ) : Link :=
  ⟨c.node p.wire i, c.node p.wire (i + 1), p.bit i, 0⟩

def nodes : Finset Node :=
  c.wires.biUnion fun w => (Finset.range (c.len w)).image (c.node w)

def links : Finset Link :=
  (c.paths.biUnion fun p => (Finset.range (c.len p.wire - 1)).image (c.link p)) ∪
    c.wires.biUnion fun w =>
      (Finset.range (c.bodyLen w)).biUnion fun j =>
        (Finset.range j).biUnion fun i =>
          (Finset.range c.shortcuts).image (Link.shortcut w i j)

/-- Every logic output wired, every terminal fed; wires are within their bank.
Durations are consistent for each (logic output, terminal) pair. -/
structure Valid : Prop where
  src {w} : w ∈ c.wires → w.src ∈ c.emitters
  dst {w} : w ∈ c.wires → w.dst ∈ c.terms
  wired {g} : g ∈ c.emitters → ∃ w ∈ c.wires, w.src = g
  fed {t} : t ∈ c.terms → ∃ w ∈ c.wires, w.dst = t
  bank {w} : w ∈ c.wires → w.src.outBank = w.dst.gate.bank
  transfer {w} : w ∈ c.wires → w.src.kind = .transfer → w.dst.gate.Emits
  body_pos {w} : w ∈ c.wires → 0 < c.bodyLen w
  tail_pos {t} : t ∈ c.terms → 0 < c.tailLen t
  len_eq {w w'} : w ∈ c.wires → w' ∈ c.wires →
    w.src = w'.src → w.dst = w'.dst → c.len w = c.len w'

theorem mem_emitters {g} : g ∈ c.emitters ↔ g ∈ c.gates ∧ g.Emits :=
  Finset.mem_filter

theorem mem_terms {t} : t ∈ c.terms ↔ t.gate ∈ c.gates := by
  cases t; simp [terms]

theorem mem_paths {p} : p ∈ c.paths ↔ p.wire ∈ c.wires := by
  cases p; simp [paths]

theorem mem_nodes {n} :
    n ∈ c.nodes ↔ ∃ w ∈ c.wires, ∃ i < c.len w, c.node w i = n := by
  simp only [nodes, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]

theorem mem_links {e} :
    e ∈ c.links ↔
      (∃ p ∈ c.paths, ∃ i, i + 1 < c.len p.wire ∧ c.link p i = e) ∨
      (∃ w ∈ c.wires, ∃ j < c.bodyLen w, ∃ i < j, ∃ a < c.shortcuts, Link.shortcut w i j a = e) := by
  simp only [links, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    Nat.lt_sub_iff_add_lt]

theorem mem_links_of_zero (h : c.shortcuts = 0) {e} :
    e ∈ c.links ↔ ∃ p ∈ c.paths, ∃ i, i + 1 < c.len p.wire ∧ c.link p i = e := by
  simp [mem_links, h]

theorem node_mem {w i} (hw : w ∈ c.wires) (hi : i < c.len w) :
    c.node w i ∈ c.nodes := c.mem_nodes.mpr ⟨w, hw, i, hi, rfl⟩

theorem link_mem {p i} (hp : p ∈ c.paths) (hi : i + 1 < c.len p.wire) :
    c.link p i ∈ c.links := c.mem_links.mpr (.inl ⟨p, hp, i, hi, rfl⟩)

theorem shortcut_mem {w i j a} (hw : w ∈ c.wires) (hij : i < j)
    (hj : j < c.bodyLen w) (ha : a < c.shortcuts) :
    Link.shortcut w i j a ∈ c.links :=
  c.mem_links.mpr (.inr ⟨w, hw, j, hj, i, hij, a, ha, rfl⟩)

theorem head_le (w) : 50 ≤ c.tailStart w := Nat.le_add_right ..
theorem tailStart_le (w) : c.tailStart w ≤ c.len w := Nat.le_add_right ..
theorem len_ge (w) : 50 ≤ c.len w := (c.head_le _).trans (c.tailStart_le _)
theorem len_pos (w) : 0 < c.len w := lt_of_lt_of_le (by decide) (c.len_ge _)

theorem node_head (w) {i} (hi : i < 50) : c.node w i = .head w.src i := ite_eq_left hi

theorem node_body (w) {i} (hi : i < c.bodyLen w) :
    c.node w (50 + i) = .body w i := by
  unfold node tailStart; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem node_tail (w i) : c.node w (c.tailStart w + i) = .tail w.dst i := by
  unfold node tailStart; rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem node_zero (w) : c.node w 0 = w.src.start := rfl

theorem node_eq_head {w g i j} :
    c.node w i = .head g j ↔ w.src = g ∧ j < 50 ∧ i = j := by
  constructor
  · unfold node; split
    · rintro ⟨⟩; exact ⟨rfl, ‹_›, rfl⟩
    · split <;> rintro ⟨⟩
  · rintro ⟨rfl, h, rfl⟩; exact c.node_head w h

theorem node_eq_body {w w' i j} :
    c.node w i = .body w' j ↔ w = w' ∧ j < c.bodyLen w ∧ i = 50 + j := by
  constructor
  · unfold node tailStart; split
    · rintro ⟨⟩
    · split
      · rintro ⟨⟩; exact ⟨rfl, by omega, by omega⟩
      · rintro ⟨⟩
  · rintro ⟨rfl, h, rfl⟩; exact c.node_body w h

theorem node_eq_tail {w t i j} :
    c.node w i = .tail t j ↔ w.dst = t ∧ i = c.tailStart w + j := by
  constructor
  · unfold node; split
    · rintro ⟨⟩
    · split
      · rintro ⟨⟩
      · rintro ⟨⟩; exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; exact c.node_tail w j

theorem node_injective (w) : Function.Injective (c.node w) := by
  intro i j e
  generalize hj : c.node w j = n at e
  cases n <;> simp only [c.node_eq_head, c.node_eq_body, c.node_eq_tail] at hj e <;> omega

namespace Valid

variable {c} (h : c.Valid)
include h

theorem node_bank {w} (hw : w ∈ c.wires) (i) : (c.node w i).bank = w.dst.gate.bank := by
  unfold node; split
  · exact h.bank hw
  · split <;> rfl

theorem tailStart_lt {w} (hw : w ∈ c.wires) : c.tailStart w < c.len w :=
  Nat.lt_add_of_pos_right (h.tail_pos (h.dst hw))

theorem node_last {w} (hw : w ∈ c.wires) : c.node w (c.len w - 1) = c.tip w.dst := by
  have := h.tail_pos (h.dst hw)
  unfold tip len
  exact c.node_eq_tail.mpr ⟨rfl, by omega⟩

theorem head_mem {g i} : Node.head g i ∈ c.nodes ↔ g ∈ c.emitters ∧ i < 50 := by
  constructor
  · intro hn
    obtain ⟨w, hw, _, _, e⟩ := c.mem_nodes.mp hn
    obtain ⟨rfl, hi, _⟩ := c.node_eq_head.mp e
    exact ⟨h.src hw, hi⟩
  · rintro ⟨hg, hi⟩
    obtain ⟨w, hw, rfl⟩ := h.wired hg
    rw [← c.node_head w hi]
    exact c.node_mem hw (hi.trans_le (c.len_ge w))

theorem tail_mem {t i} : Node.tail t i ∈ c.nodes ↔ t ∈ c.terms ∧ i < c.tailLen t := by
  constructor
  · intro hn
    obtain ⟨w, hw, j, hj, e⟩ := c.mem_nodes.mp hn
    obtain ⟨rfl, rfl⟩ := c.node_eq_tail.mp e
    exact ⟨h.dst hw, Nat.lt_of_add_lt_add_left hj⟩
  · rintro ⟨ht, hi⟩
    obtain ⟨w, hw, rfl⟩ := h.fed ht
    rw [← c.node_tail w]
    exact c.node_mem hw (Nat.add_lt_add_left hi _)

theorem start_mem {g} (hg : g ∈ c.emitters) : g.start ∈ c.nodes :=
  h.head_mem.mpr ⟨hg, by decide⟩

theorem tip_mem {t} (ht : t ∈ c.terms) : c.tip t ∈ c.nodes :=
  h.tail_mem.mpr ⟨ht, Nat.pred_lt (h.tail_pos ht).ne'⟩

end Valid

theorem body_mem {w i} : Node.body w i ∈ c.nodes ↔ w ∈ c.wires ∧ i < c.bodyLen w := by
  constructor
  · intro hn
    obtain ⟨_, hw, _, _, e⟩ := c.mem_nodes.mp hn
    obtain ⟨rfl, hi, _⟩ := c.node_eq_body.mp e
    exact ⟨hw, hi⟩
  · rintro ⟨hw, hi⟩
    rw [← c.node_body w hi]
    exact c.node_mem hw ((Nat.add_lt_add_left hi 50).trans_le (c.tailStart_le w))

/-! ### Splicing paths -/

/-- Result of splicing wires at a common node. -/
private theorem splice_wire {u v i j} (hu : u ∈ c.wires) (hv : v ∈ c.wires)
    (e : c.node u i = c.node v j) :
    ∃ w ∈ c.wires, w.src = u.src ∧ w.dst = v.dst ∧
      c.len w + j = c.len v + i ∧
      (∀ a ≤ i, c.node w a = c.node u a) ∧
      (∀ a, c.node w (i + a) = c.node v (j + a)) ∧
      (i = j ∨ (50 ≤ i ∧ 50 ≤ j)) := by
  generalize hj : c.node v j = n at e
  cases n with
  | head g k =>
    obtain ⟨rfl, h, rfl⟩ := c.node_eq_head.mp e
    obtain ⟨hsrc, _, rfl⟩ := c.node_eq_head.mp hj
    refine ⟨v, hv, hsrc, rfl, rfl, fun a ha => ?_, fun _ => rfl, .inl rfl⟩
    rw [c.node_head _ (ha.trans_lt h), c.node_head _ (ha.trans_lt h), hsrc]
  | body b k =>
    obtain ⟨rfl, _, rfl⟩ := c.node_eq_body.mp e
    obtain ⟨rfl, _, rfl⟩ := c.node_eq_body.mp hj
    exact ⟨_, hu, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, .inl rfl⟩
  | tail t k =>
    obtain ⟨rfl, rfl⟩ := c.node_eq_tail.mp e
    obtain ⟨hd, rfl⟩ := c.node_eq_tail.mp hj
    refine ⟨u, hu, rfl, hd.symm, ?_, fun _ _ => rfl, fun a => ?_, .inr ?_⟩
    · unfold len; rw [hd]; omega
    · rw [Nat.add_assoc, Nat.add_assoc, c.node_tail, c.node_tail, hd]
    · unfold tailStart; constructor <;> omega

/-- Result of splicing paths at a common node. -/
structure Splice (p : Route) (i : ℕ) (q : Route) (j : ℕ) (r : Route) : Prop where
  mem : r ∈ c.paths
  src : r.wire.src = p.wire.src
  dst : r.wire.dst = q.wire.dst
  len : c.len r.wire + j = c.len q.wire + i
  node_left (a) : a ≤ i → c.node r.wire a = c.node p.wire a
  node_right (a) : c.node r.wire (i + a) = c.node q.wire (j + a)
  link_left (a) : a < i → c.link r a = c.link p a
  link_right (a) : c.link r (i + a) = c.link q (j + a)

theorem splice {p q i j} (hp : p ∈ c.paths) (hq : q ∈ c.paths)
    (e : c.node p.wire i = c.node q.wire j) :
    ∃ r, c.Splice p i q j r := by
  obtain ⟨w, hw, src, dst, len, L, R, ij⟩ :=
    c.splice_wire (c.mem_paths.mp hp) (c.mem_paths.mp hq) e
  let r : Route := ⟨w, fun k => if polar k < i then p.alt k else q.alt k⟩
  refine ⟨r, c.mem_paths.mpr hw, src, dst, len, L, R, ?_, ?_⟩
  · intro a ha
    simp only [link, Link.mk.injEq]
    refine ⟨L _ ha.le, L _ ha, ?_, trivial⟩
    unfold Route.bit
    apply decide_eq_decide.mpr
    exact exists_congr fun k => and_congr_right fun hk => by
      have hk' : r.alt k = p.alt k := ite_eq_left (by omega)
      rw [hk']
  · intro a
    simp only [link, Link.mk.injEq]
    refine ⟨R _, R (a + 1), ?_, trivial⟩
    unfold Route.bit
    apply decide_eq_decide.mpr
    refine exists_congr fun k => ?_
    have hp := polar_lt k
    rw [show (polar k = j + a) = (polar k = i + a) from propext (by omega)]
    refine and_congr_right fun hk => ?_
    have hk' : r.alt k = q.alt k := ite_eq_right (by omega)
    rw [hk']

/-- Every directed segment is contained in a full path. -/
theorem segment (h : c.shortcuts = 0) (n : ℕ) (x : ℕ → Node) (y : ℕ → Link)
    (hx : x 0 ∈ c.nodes)
    (hy : ∀ i < n, y i ∈ c.links ∧ (y i).src = x i ∧ (y i).dst = x (i + 1)) :
    ∃ p ∈ c.paths, ∃ i, i + n < c.len p.wire ∧
      (∀ a ≤ n, c.node p.wire (i + a) = x a) ∧
      (∀ a < n, c.link p (i + a) = y a) := by
  induction n with
  | zero =>
    obtain ⟨w, hw, i, hi, e⟩ := c.mem_nodes.mp hx
    refine ⟨⟨w, default⟩, c.mem_paths.mpr hw, i, hi, ?_, fun _ ha => by omega⟩
    rintro _ ⟨⟩; exact e
  | succ n ih =>
    obtain ⟨p, hp, i, _, ex, ey⟩ := ih (fun _ ha => hy _ (Nat.lt_succ_of_lt ha))
    obtain ⟨he, src, dst⟩ := hy n (Nat.lt_succ_self n)
    obtain ⟨q, hq, j, hj, e⟩ := (c.mem_links_of_zero h).mp he
    rw [← e] at src dst
    obtain ⟨r, hr⟩ := c.splice hp hq ((ex n (by omega)).trans src.symm)
    refine ⟨r, hr.mem, i, ?_, ?_, ?_⟩
    · have := hr.len; omega
    · intro a ha
      obtain ha | rfl := Nat.lt_or_eq_of_le ha
      · exact (hr.node_left _ (by omega)).trans (ex _ (by omega))
      · exact (hr.node_right 1).trans dst
    · intro a ha
      obtain ha | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha)
      · exact (hr.link_left _ (by omega)).trans (ey _ ha)
      · exact (hr.link_right 0).trans e

/-! ### Reachability -/

/-- Reachability including equality (between valid nodes). -/
def Reaches (x y : Node) : Prop :=
  ∃ w ∈ c.wires, ∃ i j, i ≤ j ∧ j < c.len w ∧ c.node w i = x ∧ c.node w j = y

theorem reaches_node {w i j} (hw : w ∈ c.wires) (le : i ≤ j) (hj : j < c.len w) :
    c.Reaches (c.node w i) (c.node w j) := ⟨_, hw, _, _, le, hj, rfl, rfl⟩

theorem reaches_refl {x} (hx : x ∈ c.nodes) : c.Reaches x x := by
  obtain ⟨_, hw, _, hi, rfl⟩ := c.mem_nodes.mp hx
  exact c.reaches_node hw le_rfl hi

theorem reaches_link {e} (he : e ∈ c.links) : c.Reaches e.src e.dst ∧ e.src ≠ e.dst := by
  rcases c.mem_links.mp he with ⟨p, hp, i, hi, rfl⟩ | ⟨w, hw, j, hj, i, hij, _, _, rfl⟩
  · exact ⟨c.reaches_node (c.mem_paths.mp hp) (Nat.le_succ i) hi,
      fun e => (Nat.succ_ne_self i) (c.node_injective p.wire e.symm)⟩
  · exact ⟨⟨w, hw, 50 + i, 50 + j, Nat.add_le_add_left hij.le _,
      (Nat.add_lt_add_left hj 50).trans_le (c.tailStart_le w),
      c.node_body _ (hij.trans hj), c.node_body _ hj⟩,
      fun e => hij.ne (Node.body.inj e).2⟩

variable {c} {x y z : Node}

theorem Reaches.mem (h : c.Reaches x y) : x ∈ c.nodes ∧ y ∈ c.nodes := by
  obtain ⟨_, hw, _, _, le, hj, rfl, rfl⟩ := h
  exact ⟨c.node_mem hw (le.trans_lt hj), c.node_mem hw hj⟩

theorem endpoints (c : Circuit) {e} (he : e ∈ c.links) : e.src ∈ c.nodes ∧ e.dst ∈ c.nodes :=
  (c.reaches_link he).1.mem

/-- A three-point reachability chain lies on one wire. -/
theorem Reaches.three (h : c.Reaches x y) (h' : c.Reaches y z) :
    ∃ w ∈ c.wires, ∃ i j k, i ≤ j ∧ j ≤ k ∧ k < c.len w ∧
      c.node w i = x ∧ c.node w j = y ∧ c.node w k = z := by
  obtain ⟨_, hu, i, j, le, _, rfl, rfl⟩ := h
  obtain ⟨_, hv, k, l, le', hl, e, rfl⟩ := h'
  obtain ⟨w, hw, _, _, len, L, R, _⟩ := c.splice_wire hu hv e.symm
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le le'
  exact ⟨_, hw, i, j, j + a, le, by omega, by omega, L _ le, L _ le_rfl, R a⟩

theorem Reaches.trans (h : c.Reaches x y) (h' : c.Reaches y z) : c.Reaches x z := by
  obtain ⟨_, hw, _, _, _, le, le', hk, rfl, rfl, rfl⟩ := h.three h'
  exact c.reaches_node hw (le.trans le') hk

theorem Reaches.antisymm (h : c.Reaches x y) (h' : c.Reaches y x) : x = y := by
  obtain ⟨w, _, i, j, k, le, le', _, rfl, rfl, e⟩ := h.three h'
  have := c.node_injective w e
  exact congrArg (c.node w) (by omega)

theorem Reaches.bank (h : c.Reaches x y) (hc : c.Valid) : x.bank = y.bank := by
  obtain ⟨_, hw, _, _, _, _, rfl, rfl⟩ := h
  rw [hc.node_bank hw, hc.node_bank hw]

theorem Reaches.of_tail {t i} (h : c.Reaches (.tail t i) y) :
    ∃ j, i ≤ j ∧ y = .tail t j := by
  obtain ⟨w, hw, k, l, hkl, hl, e, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := c.node_eq_tail.mp e
  exact ⟨l - c.tailStart w, by omega, c.node_eq_tail.mpr ⟨rfl, by omega⟩⟩

theorem Reaches.of_tip {t} (h : c.Reaches (c.tip t) y) : c.tip t = y := by
  obtain ⟨w, hw, k, l, hkl, hl, e, rfl⟩ := h
  rw [← e]
  obtain ⟨rfl, rfl⟩ := c.node_eq_tail.mp e
  exact congrArg (c.node w) (by unfold len at hl; omega)

theorem Reaches.to_start {g : Gate} (h : c.Reaches x g.start) : x = g.start := by
  obtain ⟨w, _, _, _, _, _, rfl, e⟩ := h
  rw [← e]
  obtain ⟨_, _, rfl⟩ := c.node_eq_head.mp e
  exact congrArg (c.node w) (by omega)

/-! ### Paths and links identified by positions -/

theorem Valid.route_unique (hc : c.Valid) {p q}
    (hp : p ∈ c.paths)
    (e : ∀ i, i + 1 < c.len p.wire → c.link p i = c.link q i) :
    p = q := by
  have hw := c.mem_paths.mp hp
  have ew : p.wire = q.wire := by
    have h1 := hc.body_pos hw
    have h2 := hc.tailStart_lt hw
    have hx : c.node q.wire 50 = Node.body p.wire 0 :=
      (congrArg Link.src (e 50 (by unfold tailStart at h2; omega))).symm.trans
        (c.node_body p.wire h1)
    exact (c.node_eq_body.mp hx).1.symm
  have ea : p.alt = q.alt := by
    funext j
    rw [← Route.bit_polar, ← Route.bit_polar]
    exact congrArg Link.bit (e _ ((polar_lt j).trans_le (c.len_ge _)))
  cases p; cases q
  exact Route.mk.injEq .. |>.mpr ⟨ew, ea⟩

end Circuit

theorem Route.bit_far (p : Route) {i} (hi : 50 ≤ i) : p.bit i = false := by
  unfold bit; apply decide_eq_false
  rintro ⟨j, rfl, _⟩; have := polar_lt j; omega

/-- The link after a tail node (used away from the tip). -/
def tailLink (t : Terminal) (i : ℕ) : Link :=
  ⟨.tail t i, .tail t (i + 1), false, 0⟩

namespace Circuit

variable (c : Circuit)

theorem link_tail (p i) :
    c.link p (c.tailStart p.wire + i) = tailLink p.wire.dst i := by
  have := c.head_le p.wire
  unfold link
  rw [node_tail, Nat.add_assoc, node_tail, p.bit_far (by omega)]
  rfl

theorem link_eq_tail {e t i} (he : e ∈ c.links) (h : e.src = .tail t i) :
    e = tailLink t i := by
  rcases c.mem_links.mp he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩
  · obtain ⟨rfl, rfl⟩ := c.node_eq_tail.mp h
    exact c.link_tail ..
  · cases h

theorem Valid.tailLink_mem {c : Circuit} (hc : c.Valid)
    {t} (ht : t ∈ c.terms) {i} (hi : i + 1 < c.tailLen t) :
    tailLink t i ∈ c.links := by
  obtain ⟨w, hw, rfl⟩ := hc.fed ht
  rw [← c.link_tail (p := ⟨w, default⟩)]
  exact c.link_mem (c.mem_paths.mpr hw) (Nat.add_lt_add_left hi _)

end Circuit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
