module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Boolean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Modes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeTiming
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodePress
public import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
public import Mathlib.Tactic.DeriveCountable

/-!
# The hardware

Explicit gate and wire list and assignment of durations. See Cp and
Vg–Vi. Each printer has one state gate per track; the selector/combine
circuit implements `Aut.phi` (two probes); print decoders following
states go to the ending gates, thence write gates. Guard decoders and
transmitted boot symbols go to transfer gates, thence next year's states.

* `Label` for gates (also indexed by bank).
* `Op` for wire operations.
* `Board` parameters; `board` will be the particular choice.
* `Board.recipe`: all wires leading to a terminal.
* `Board.offset`: time of a gate in atoms from frame tick.
* `Board.layout` furnishing a `Layout` from these.

This file also chooses the annual wire programs (`Built`).
Scheduling separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile

set_option autoImplicit false
/-- Wavelength from grid data, for use before choosing the period. -/
public noncomputable def Op.wave (x : SmoothBranching.Code.Grid) (y : ℕ) :=
  (((2 ^ (x.b * y) : ℕ) : ℝ) ^ 256)⁻¹

@[expose] public section
noncomputable section
section
open scoped Ultra.UPar

open CPU

open scoped Classical

deriving instance Countable for Track

/-- A decoder for each print and each guard input to transfer.
`target` is none for print; for guard, records boot symbol and slot. -/
structure Block where
  p : Printer
  target : Option (ℕ × Fin 4)
  deriving Inhabited, Countable

inductive Label where
  | w (u : WriteId)
  | e (u : OutId)
  | s (p : Printer) (t : Track)
  | a (p : Printer) (r : Bool) (v : Aut.Triangle)
  /-- `k`: false here is combine gate; true is following power. -/
  | b (p : Printer) (r : Bool) (t : Track) (k : Bool)
  | t (p : Printer) (n : ℕ)
  | d (b : Block) (j : ℕ)
  | pow (b : Block) (j : ℕ)
  deriving Inhabited, Countable

inductive Op where
  | id
  | read (r : Bool) (i : Fin 3) (weight : ℤ)
  | keep (bit : Bool)
  | probe (r power : Bool) (k : Mode)
  | seed (k : Mode)
  | direct (j : ℕ) (k : Mode)
  | powered
  | exit (guard : Bool)
  deriving Inhabited, Countable

def Block.exit (b : Block) : Label :=
  b.target.elim (.e b.p.1) (fun x => .t b.p x.1)
def Block.slot (b : Block) : Fin 4 := b.target.elim b.p.2 Prod.snd
def Block.track (b : Block) : Track := b.target.elim .print (fun _ => .guard)

namespace Label

def kind : Label → Kind
  | .w .. => .write
  | .t .. => .transfer
  | _ => .ordinary

def state : Label → Bool
  | .s .. => true
  | _ => false

def ending : Label → Bool
  | .e .. => true
  | _ => false

def dark : Label → Bool
  | .w u => u.2.2.isSome
  | _ => false

def aperture (l : Label) (i : Fin 4) : Aperture :=
  match l with
  | .w .. => if i = 0 then .E else .F
  | .s .. => .R
  | .e .. => .F
  | .d .. => .S
  | .t .. => if i = 0 then .I else .F
  | _ => .I

lemma kind_state {l} (h : state l) : l.kind = .ordinary := by
  cases l <;> first | rfl | cases h

end Label

/-! ## Encoding -/

def code {α : Type} [Countable α] : α ↪ ℕ :=
  ⟨_, (Countable.exists_injective_nat α).choose_spec⟩

def pin (b : Bool) (l : Label) : Gate :=
  ⟨b, l.kind, code l⟩

def label (g : Gate) : Label := Function.invFun code g.num

@[simp] lemma label_pin (b l) : label (pin b l) = l :=
  Function.leftInverse_invFun code.injective l

@[simp] lemma kind_pin (b l) : (pin b l).kind = l.kind := rfl

@[simp] lemma bank_pin (b l) : (pin b l).bank = b := rfl

abbrev Atom := Label × Op

/-- Source bank given destination bank. -/
def fromBank (b : Bool) (s : Label) : Bool :=
  if s.kind = .transfer then !b else b

@[simp] lemma fromBank_fromBank (b s) : fromBank (fromBank b s) s = b := by
  unfold fromBank; split
  · exact Bool.not_not ..
  rfl

def wire (t : Terminal) (a : Atom) : Wire where
  src := pin (fromBank t.gate.bank a.1) a.1
  dst := t
  num := code a.2

def op (w : Wire) : Op := Function.invFun code w.num

@[simp] lemma src_wire (t a) :
    (wire t a).src = pin (fromBank t.gate.bank a.1) a.1 := rfl
@[simp] lemma dst_wire (t a) : (wire t a).dst = t := rfl
@[simp] lemma op_wire (t a) : op (wire t a) = a.2 :=
  Function.leftInverse_invFun code.injective _

lemma wire_injective (t) : Function.Injective (wire t) := by
  intro _ _ h
  apply Prod.ext
  · simpa using congrArg (fun w => label w.src) h
  simpa using congrArg op h

/-! ## Parameters and valid labels -/

structure Board where
  pens : Finset WriteId
  resets : ℕ
  probeOrder : ℕ
  stampM : ℕ → ℕ
  macroAtoms : ℕ
  r : ℕ
  gap : ℕ
  ampLen : ℕ
  nLogic : ℕ
  nF : ℕ
  nE : ℕ
  aut : Aut

namespace Board

variable (c : Board)

abbrev pr (p : Printer) : Prop := p.1.1 ∈ c.pens

def block (b : Block) : Prop :=
  c.pr b.p ∧ ∀ n i, b.target = some (n, i) → n ∈ c.aut.boots ∧ i ≠ 0

lemma print {p} (h : c.pr p) : c.block ⟨p, none⟩ :=
  ⟨h, fun _ _ he => by cases he⟩

lemma guard {p} (h : c.pr p) {n} (hn : n ∈ c.aut.boots)
    {i} (hi : i ≠ 0) : c.block ⟨p, some (n, i)⟩ :=
  ⟨h, fun _ _ he => by cases he; exact ⟨hn, hi⟩⟩

def has : Label → Prop
  | .w u => u ∈ c.pens
  | .e u => u.1 ∈ c.pens
  | .s p t => c.pr p ∧ t ∈ c.aut.tracks
  | .a p _ v => c.pr p ∧ v ∈ c.aut.triangles
  | .b p _ t _ => c.pr p ∧ t ∈ c.aut.tracks
  | .t p n => c.pr p ∧ n ∈ c.aut.boots
  | .d b j => c.block b ∧ j ≤ c.resets
  | .pow b j => c.block b ∧ j < c.resets

lemma block_exit {b} (h : c.block b) : c.has b.exit := by
  rcases b with ⟨p, _|⟨n, i⟩⟩
  · exact h.1
  exact ⟨h.1, (h.2 n i rfl).1⟩

lemma track_mem (b : Block) : b.track ∈ c.aut.tracks := by
  rcases b with ⟨_, _|_⟩
  · exact c.aut.print_mem
  exact c.aut.guard_mem

lemma finite_out : Set.Finite {u : OutId | u.1 ∈ c.pens} :=
  (c.pens.finite_toSet.prod (Set.finite_univ (α := Fin 4))).subset fun _ h => ⟨h, trivial⟩

lemma finite_pr : Set.Finite {p | c.pr p} :=
  (c.finite_out.prod (Set.finite_univ (α := Fin 4))).subset fun _ h => ⟨h, trivial⟩

lemma finite_block : Set.Finite {b | c.block b} := by
  have f := (c.aut.boots.finite_toSet.prod (Set.finite_univ (α := Fin 4))).image some
  refine ((c.finite_pr.prod (f.insert none)).image (Function.uncurry Block.mk)).subset ?_
  rintro ⟨p, x⟩ h
  refine ⟨(p, x), ⟨h.1, ?_⟩, rfl⟩
  rcases x with _|⟨n, i⟩
  · exact .inl rfl
  exact .inr ⟨_, ⟨(h.2 n i rfl).1, trivial⟩, rfl⟩

open Function in
lemma finite_has : Set.Finite {l | c.has l} := by
  have f := Set.finite_univ (α := Bool)
  have pr := c.finite_pr
  have b := c.finite_block
  have tr := c.aut.tracks.finite_toSet
  have g := pr.prod f
  have f₁ := (c.pens.finite_toSet.image Label.w).union (c.finite_out.image Label.e)
  have f₂ := ((pr.prod tr).image (uncurry Label.s)).union
    ((g.prod c.aut.triangles.finite_toSet).image (uncurry (uncurry Label.a)))
  have f₃ := (((g.prod tr).prod f).image (uncurry (uncurry (uncurry Label.b)))).union
    ((pr.prod c.aut.boots.finite_toSet).image (uncurry Label.t))
  have f₄ := ((b.prod (Set.finite_Iic c.resets)).image (uncurry Label.d)).union
    ((b.prod (Set.finite_Iio c.resets)).image (uncurry Label.pow))
  refine ((f₁.union f₂).union (f₃.union f₄)).subset ?_
  intro l h
  cases l with
  | w u => exact .inl (.inl (.inl ⟨_, h, rfl⟩))
  | e u => exact .inl (.inl (.inr ⟨_, h, rfl⟩))
  | s p t => exact .inl (.inr (.inl ⟨(p, t), h, rfl⟩))
  | a p r v => exact .inl (.inr (.inr ⟨((p, r), v), ⟨⟨h.1, trivial⟩, h.2⟩, rfl⟩))
  | b p r t k =>
    exact .inr (.inl (.inl ⟨(((p, r), t), k), ⟨⟨⟨h.1, trivial⟩, h.2⟩, trivial⟩, rfl⟩))
  | t p n => exact .inr (.inl (.inr ⟨(p, n), h, rfl⟩))
  | d b j => exact .inr (.inr (.inl ⟨(b, j), h, rfl⟩))
  | pow b j => exact .inr (.inr (.inr ⟨(b, j), h, rfl⟩))

/-! ## Wire list

Divided into intra-year (`home`) and handover (`land`). -/

def probed (p : Printer) (t : Track) : Finset Atom :=
  (Finset.univ.sigma fun r => Finset.univ ×ˢ probeModes c.probeOrder r).image
    fun z => (.b p z.1 t z.2.1, .probe z.1 z.2.1 z.2.2)

def seeds (b : Block) : Finset Atom :=
  (stampModes (c.stampM 0)).image fun k => (.s b.p b.track, .seed k)

def direct (b : Block) (j : ℕ) : Finset Atom :=
  (stampModes (c.stampM j * 12)).image fun k => (.d b j, .direct j k)

def exit (b : Block) : Atom := (.d b c.resets, .exit b.target.isSome)

def home (l : Label) (i : Fin 4) : Finset Atom :=
  match l with
  | .w u => {(.e (u, i), .id)}
  | .e u => {c.exit ⟨(u, i), none⟩}
  | .s p t => c.probed p t
  | .a p r v =>
    (Finset.univ ×ˢ c.aut.tracks).image fun z =>
      (.s p z.2, .read r z.1 (Aut.weight v i z.1 z.2))
  | .b p r t false =>
    c.aut.triangles.image fun v => (.a p r v, .keep (c.aut.bit (c.aut.step v) t))
  | .b p r t true => {(.b p r t false, .id)}
  | .t p n => {if i = 0 then (.s p (.tx n), .id) else c.exit ⟨p, some (n, i)⟩}
  | .d b 0 => c.seeds b
  | .d b (j+1) => insert (.pow b j, .powered) (c.direct b j)
  | .pow b j => {(.d b j, .id)}

def boot : Track → Option ℕ
  | .state n => if n ∈ c.aut.boots then some n else none
  | _ => none

def land : Label → Finset Atom
  | .s p t => (c.boot t).elim ∅ fun n => {(.t p n, .id)}
  | _ => ∅

def recipe (l : Label) (i : Fin 4) : Finset Atom := c.home l i ∪ c.land l

lemma exit_home {b} (h : c.block b) : c.home b.exit b.slot = {c.exit b} := by
  rcases b with ⟨p, _|⟨n, i⟩⟩
  · rfl
  change c.home (.t p n) i = _
  rw [home, ite_eq_right (h.2 n i rfl).2]

lemma mem_probed (p t r k) :
    (.b p r t k, .probe r k 0) ∈ c.probed p t :=
  Finset.mem_image.mpr
    ⟨⟨r, k, 0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, zero_mem_probeModes ..⟩⟩, rfl⟩

lemma home_nonempty (l i) : (c.home l i).Nonempty := by
  unfold home; split
  all_goals try exact Finset.singleton_nonempty _
  · exact ⟨_, c.mem_probed _ _ false false⟩
  · exact ((Finset.univ_nonempty).product ⟨_, c.aut.print_mem⟩).image _
  · exact Finset.Nonempty.image ⟨_, c.aut.blank_mem⟩ _
  · exact Finset.Nonempty.image ⟨_, zero_mem_stampModes _⟩ _
  · exact Finset.insert_nonempty ..

lemma outgoing {s} (hs : c.has s) (he : s.kind ≠ .write) :
    ∃ l, c.has l ∧ ∃ i o, (s, o) ∈ c.recipe l i := by
  cases s with
  | w => exact False.elim (he rfl)
  | e u =>
    exact ⟨.w u.1, hs, u.2, .id, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
  | s p t =>
    refine ⟨.a p false 0, ⟨hs.1, c.aut.blank_mem⟩, 0,
      .read false 0 (Aut.weight 0 0 0 t), Finset.mem_union_left _ ?_⟩
    rw [home]
    exact Finset.mem_image.mpr ⟨(0, t), Finset.mem_product.mpr ⟨Finset.mem_univ _, hs.2⟩, rfl⟩
  | a p r v =>
    refine ⟨.b p r .print false, ⟨hs.1, c.aut.print_mem⟩, 0,
      .keep (c.aut.bit (c.aut.step v) .print), Finset.mem_union_left _ ?_⟩
    rw [home]
    exact Finset.mem_image.mpr ⟨v, hs.2, rfl⟩
  | b p r t k =>
    exact ⟨.s p t, hs, 0, _, Finset.mem_union_left _ (c.mem_probed p t r k)⟩
  | t p n =>
    have ht := c.aut.state_mem.mpr ⟨c.aut.boot_ne hs.2, c.aut.boots_sub hs.2⟩
    refine ⟨.s p (.state n), ⟨hs.1, ht⟩, 0, .id, Finset.mem_union_right _ ?_⟩
    rw [land, boot, ite_eq_left hs.2]
    exact Finset.mem_singleton_self _
  | d b j =>
    rcases hs.2.lt_or_eq with h|h
    · exact ⟨.pow b j, ⟨hs.1, h⟩, 0, .id, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
    subst j
    refine ⟨_, c.block_exit hs.1, b.slot, (c.exit b).2, Finset.mem_union_left _ ?_⟩
    rw [c.exit_home hs.1]
    exact Finset.mem_singleton_self _
  | pow b j =>
    exact ⟨.d b (j+1), ⟨hs.1, hs.2⟩, 0, .powered,
      Finset.mem_union_left _ (Finset.mem_insert_self ..)⟩

/-! ## Duration -/

def wTime (u : WriteId) : ℤ :=
  c.macroAtoms + (u.1 : ℤ) * (6 * c.r) + 2 * c.r

def eTime (u : OutId) : ℤ :=
  c.wTime u.1 - Lane.delay c.r u.1.2 - c.gap

def endTime (b : Block) : ℤ :=
  b.target.elim (c.eTime b.p.1) (fun _ => c.macroAtoms)

def depthTime (j : ℕ) : ℤ := (j : ℤ) * (2*c.gap)
def seedTime (b : Block) : ℤ :=
  c.endTime b - c.gap - c.depthTime c.resets

def offset : Label → ℤ
  | .s .. => 0
  | .w u => c.wTime u
  | .e u => c.eTime u
  | .t .. => c.macroAtoms
  | .a .. => c.gap
  | .b _ _ _ k => if k then 3 * (c.gap : ℤ) else 2 * (c.gap : ℤ)
  | .d b j => c.seedTime b + c.depthTime j
  | .pow b j => c.seedTime b + c.depthTime j + c.gap

def recvOffset (l : Label) : ℤ :=
  if l.state then c.macroAtoms else c.offset l

def duration (s l : Label) : ℤ :=
  if s.kind = .transfer then c.macroAtoms else c.recvOffset l - c.offset s

lemma depth_succ (j) : c.depthTime (j+1) = c.depthTime j + 2*c.gap := by
  simp [depthTime, add_mul]

lemma to_w (u i) : c.duration (.e (u, i)) (.w u) = c.gap + (Lane.delay c.r u.2 : ℤ) := by
  change c.wTime u - (c.wTime u - Lane.delay c.r u.2 - c.gap) = _
  omega

structure Valid : Prop where
  pens : c.pens.Nonempty
  logic : 0 < c.nLogic ∧ 20 + c.nLogic ≤ c.ampLen
  f : 0 < c.nF ∧ 20 + c.nF ≤ c.ampLen
  e : 0 < c.nE ∧ 20 + c.nE ≤ c.ampLen
  gap : c.ampLen + 200 ≤ c.gap
  four : 4 * c.gap ≤ c.macroAtoms
  seed {b} : c.block b → (c.gap : ℤ) ≤ c.seedTime b
  r : 10 ≤ c.r

/-- Intra-year. Source is ordinary; ending iff destination writes. -/
structure Home (s l : Label) : Prop where
  src : c.has s
  kind : s.kind = .ordinary
  ending : s.ending = decide (l.kind = .write)
  gap : c.offset s + c.gap ≤ c.recvOffset l

namespace Valid

variable {c} (hc : c.Valid)

lemma amp_pos : c.Valid → 0 < c.ampLen :=
  fun h => lt_of_lt_of_le (Nat.add_pos_left (by decide) _) h.logic.2

include hc

lemma gap_pos : 0 < c.gap := by have := hc.gap; omega

omit hc in
lemma exit_spec {b} (hb : c.block b) : c.Home (c.exit b).1 b.exit := by
  have e : c.recvOffset b.exit = c.endTime b := by rcases b with ⟨_, _|_⟩ <;> rfl
  refine ⟨⟨hb, le_rfl⟩, rfl, ?_, ?_⟩
  · rcases b with ⟨_, _|_⟩ <;> rfl
  rw [e]
  change c.seedTime _ + _ + _ ≤ _
  unfold seedTime
  omega

lemma home {l} (hl : c.has l) {i a} (h : a ∈ c.home l i) : c.Home a.1 l := by
  cases l with
  | w u =>
    rw [Board.home, Finset.mem_singleton] at h; subst a
    refine ⟨hl, rfl, rfl, ?_⟩
    change c.wTime u - Lane.delay c.r u.2 - c.gap + c.gap ≤ c.wTime u
    omega
  | e u =>
    rw [Board.home, Finset.mem_singleton] at h; subst a
    exact exit_spec (c.print (p := (u, i)) hl)
  | s p t =>
    rw [Board.home, probed] at h
    obtain ⟨⟨r, k, v⟩, _, rfl⟩ := Finset.mem_image.mp h
    refine ⟨hl, rfl, rfl, ?_⟩
    change (if k then 3 * (c.gap : ℤ) else 2 * (c.gap : ℤ)) + c.gap ≤ c.macroAtoms
    have := hc.four
    split <;> omega
  | a p r v =>
    rw [Board.home] at h
    obtain ⟨⟨_, _⟩, hz, rfl⟩ := Finset.mem_image.mp h
    exact ⟨⟨hl.1, (Finset.mem_product.mp hz).2⟩, rfl, rfl, le_of_eq (zero_add _)⟩
  | b p r t k =>
    cases k
    · rw [Board.home] at h
      obtain ⟨_, hz, rfl⟩ := Finset.mem_image.mp h
      exact ⟨⟨hl.1, hz⟩, rfl, rfl, le_of_eq (two_mul _).symm⟩
    rw [Board.home, Finset.mem_singleton] at h; subst a
    refine ⟨hl, rfl, rfl, ?_⟩
    change 2 * (c.gap : ℤ) + _ ≤ 3 * (c.gap : ℤ)
    omega
  | t p n =>
    rw [Board.home, Finset.mem_singleton] at h; subst a
    split
    · refine ⟨⟨hl.1, c.aut.tx_mem_tracks.mpr hl.2⟩, rfl, rfl, ?_⟩
      change 0 + (c.gap : ℤ) ≤ c.macroAtoms
      have := hc.four; omega
    next hi => exact exit_spec (c.guard hl.1 hl.2 hi)
  | d b j =>
    cases j with
    | zero =>
      rw [Board.home, seeds] at h
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
      refine ⟨⟨hl.1.1, c.track_mem b⟩, rfl, rfl, ?_⟩
      change 0 + _ ≤ c.seedTime b + c.depthTime 0
      simpa [depthTime] using hc.seed hl.1
    | succ j =>
      rw [Board.home] at h
      rcases Finset.mem_insert.mp h with rfl | h
      · refine ⟨hl, rfl, rfl, ?_⟩
        change c.seedTime b + c.depthTime j + _ + _ ≤ _ + c.depthTime (j+1)
        rw [depth_succ]; omega
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
      refine ⟨⟨hl.1, Nat.le_of_succ_le hl.2⟩, rfl, rfl, ?_⟩
      change _ + c.depthTime j + _ ≤ _ + c.depthTime (j+1)
      rw [depth_succ]; omega
  | pow =>
    cases Finset.mem_singleton.mp h
    exact ⟨⟨hl.1, hl.2.le⟩, rfl, rfl, le_rfl⟩

end Valid

structure Land (s l : Label) : Prop where
  src : c.has s
  kind : s.kind = .transfer
  state : l.state

lemma boot_mem {t n} (h : c.boot t = some n) : n ∈ c.aut.boots := by
  unfold boot at h
  split at h
  · split at h
    · cases h; assumption
    cases h
  cases h

lemma land_spec {l} (hl : c.has l) {a} (h : a ∈ c.land l) : c.Land a.1 l := by
  unfold land at h
  split at h
  · next p t =>
      cases hb : c.boot t <;> rw [hb] at h
      · exact False.elim (Finset.notMem_empty _ h)
      cases Finset.mem_singleton.mp h
      exact ⟨⟨hl.1, c.boot_mem hb⟩, rfl, rfl⟩
  exact False.elim (Finset.notMem_empty _ h)

structure Edge (s l : Label) : Prop where
  src : c.has s
  dst : c.has l
  cases : c.Home s l ∨ c.Land s l

lemma Valid.edge {c : Board} (hc : c.Valid) {l} (hl : c.has l)
    {i a} (h : a ∈ c.recipe l i) : c.Edge a.1 l := by
  rcases Finset.mem_union.mp h with h|h
  · exact ⟨(hc.home hl h).src, hl, .inl (hc.home hl h)⟩
  exact ⟨(c.land_spec hl h).src, hl, .inr (c.land_spec hl h)⟩

lemma recipe_w (u i) : c.recipe (.w u) i = {(.e (u, i), .id)} := by
  exact Finset.union_empty _

namespace Edge
variable {c} {s l : Label} (h : c.Edge s l)
include h

lemma not_write : s.kind ≠ .write := by
  rcases h.cases with e|e <;> rw [e.kind] <;> decide

lemma home (hk : s.kind ≠ .transfer) : c.Home s l :=
  h.cases.resolve_right fun e => hk e.kind

lemma land (hk : s.kind = .transfer) : c.Land s l :=
  h.cases.resolve_left fun e => by rw [e.kind] at hk; cases hk

lemma ending : s.ending = decide (l.kind = .write) := by
  rcases h.cases with e | e
  · exact e.ending
  rw [Label.kind_state e.state]
  have := e.kind
  cases s <;> first | rfl | cases this

lemma duration_ge (hc : c.Valid) : c.gap ≤ c.duration s l := by
  unfold Board.duration
  split
  · have := hc.four; omega
  next hk => exact le_sub_iff_add_le'.mpr (h.home hk).gap

end Edge

/-! ## Graph and layout -/

def labels : Finset Label := c.finite_has.toFinset

lemma mem_labels {l} : l ∈ c.labels ↔ c.has l := c.finite_has.mem_toFinset

def gates : Finset Gate := (Finset.univ ×ˢ c.labels).image fun z => pin z.1 z.2

def atoms (t : Terminal) : Finset Atom := c.recipe (label t.gate) t.slot

def wires : Finset Wire :=
  (c.gates.biUnion fun g => Finset.univ.image (Terminal.mk g)).biUnion
    fun t => (c.atoms t).image (wire t)

def tail : Label → ℕ
  | .w u => c.ampLen + 1 + Lane.delay c.r u.2
  | _ => c.ampLen + 20

def body (s l : Label) : ℕ := (c.duration s l - 50 - c.tail l).toNat

def layout : Layout where
  shortcuts := 0
  shortcuts_eq_zero := rfl
  gates := c.gates
  wires := c.wires
  bodyLen w := c.body (label w.src) (label w.dst.gate)
  tailLen t := c.tail (label t.gate)
  aperture t := (label t.gate).aperture t.slot
  dark g := (label g).dark
  ampLen := c.ampLen
  nLogic := c.nLogic
  nF := c.nF
  nE := c.nE

lemma pin_mem (b) {l} (hl : c.has l) : pin b l ∈ c.layout.gates :=
  Finset.mem_image.mpr ⟨(b, l), Finset.mem_product.mpr
    ⟨Finset.mem_univ _, c.mem_labels.mpr hl⟩, rfl⟩

lemma label_spec {g} (hg : g ∈ c.layout.gates) :
    c.has (label g) ∧ pin g.bank (label g) = g := by
  obtain ⟨_, h, rfl⟩ := Finset.mem_image.mp hg
  rw [label_pin]
  exact ⟨c.mem_labels.mp (Finset.mem_product.mp h).2, rfl⟩

lemma kind_label {g} (hg : g ∈ c.layout.gates) : (label g).kind = g.kind :=
  congrArg Gate.kind (c.label_spec hg).2

lemma mem_wires {w} : w ∈ c.layout.wires ↔
    ∃ t ∈ c.layout.terms, ∃ a ∈ c.atoms t, wire t a = w :=
  Finset.mem_biUnion.trans (exists_congr fun _ => and_congr_right' Finset.mem_image)

lemma terminal_mem (b) {l} (hl : c.has l) (i) : ⟨pin b l, i⟩ ∈ c.layout.terms :=
  c.layout.mem_terms.mpr (c.pin_mem b hl)

lemma atoms_pin (b l i) : c.atoms ⟨pin b l, i⟩ = c.recipe l i := by
  unfold atoms; rw [label_pin]

lemma wire_mem (b) {l} (hl : c.has l) {i a} (ha : a ∈ c.recipe l i) :
    wire ⟨pin b l, i⟩ a ∈ c.layout.wires :=
  c.mem_wires.mpr ⟨_, c.terminal_mem b hl i, _, by rw [c.atoms_pin]; exact ha, rfl⟩

lemma mem_incoming {b l} (hl : c.has l) {i w} :
    w ∈ c.layout.wires ∧ w.dst = ⟨pin b l, i⟩ ↔
    ∃ a ∈ c.recipe l i, wire ⟨pin b l, i⟩ a = w := by
  constructor
  · rintro ⟨hw, he⟩
    obtain ⟨t, _, a, ha, rfl⟩ := c.mem_wires.mp hw
    rw [dst_wire] at he; subst t
    rw [c.atoms_pin] at ha
    exact ⟨a, ha, rfl⟩
  · rintro ⟨_, ha, rfl⟩
    exact ⟨c.wire_mem _ hl ha, rfl⟩

lemma wired {g} (hg : g ∈ c.layout.emitters) : ∃ w ∈ c.layout.wires, w.src = g := by
  obtain ⟨hg, he⟩ := Finset.mem_filter.mp hg
  obtain ⟨l, hl, i, o, ha⟩ := c.outgoing (c.label_spec hg).1 (by rw [c.kind_label hg]; exact he)
  refine ⟨_, c.wire_mem (fromBank g.bank (label g)) hl ha, ?_⟩
  rw [src_wire, bank_pin, fromBank_fromBank, (c.label_spec hg).2]

lemma fed {t} (ht : t ∈ c.layout.terms) : ∃ w ∈ c.layout.wires, w.dst = t := by
  obtain ⟨a, ha⟩ := c.home_nonempty (label t.gate) t.slot
  exact ⟨_, c.mem_wires.mpr ⟨_, ht, a, Finset.mem_union_left _ ha, rfl⟩, rfl⟩

lemma dst {w} (hw : w ∈ c.layout.wires) : w.dst ∈ c.layout.terms := by
  obtain ⟨_, ht, _, _, rfl⟩ := c.mem_wires.mp hw
  exact ht

lemma bank {w} (hw : w ∈ c.layout.wires) : w.src.outBank = w.dst.gate.bank := by
  obtain ⟨t, _, a, _, rfl⟩ := c.mem_wires.mp hw
  exact fromBank_fromBank t.gate.bank a.1

namespace Valid
variable {c} (hc : c.Valid)
include hc

lemma edge_wire {w} (hw : w ∈ c.layout.wires) : c.Edge (label w.src) (label w.dst.gate) := by
  obtain ⟨_, ht, _, ha, rfl⟩ := c.mem_wires.mp hw
  rw [src_wire, label_pin]
  exact hc.edge (c.label_spec (c.layout.mem_terms.mp ht)).1 ha

lemma src {w} (hw : w ∈ c.layout.wires) : w.src ∈ c.layout.emitters := by
  obtain ⟨_, ht, _, ha, rfl⟩ := c.mem_wires.mp hw
  have e := hc.edge (c.label_spec (c.layout.mem_terms.mp ht)).1 ha
  exact Finset.mem_filter.mpr ⟨c.pin_mem _ e.src, e.not_write⟩

lemma transfer {w} (hw : w ∈ c.layout.wires)
    (hk : w.src.kind = .transfer) : w.dst.gate.kind ≠ .write := by
  rw [← c.kind_label (Finset.mem_filter.mp (hc.src hw)).1] at hk
  rw [← c.kind_label (c.layout.mem_terms.mp (c.dst hw)),
    Label.kind_state ((hc.edge_wire hw).land hk).state]
  decide

lemma tail_ge (l) : c.ampLen + 10 ≤ c.tail l := by
  unfold tail; split
  · have := hc.r; unfold Lane.delay; omega
  omega

lemma duration_fit {l} (hl : c.has l) {i a} (ha : a ∈ c.recipe l i) :
    90 + (c.tail l : ℤ) ≤ c.duration a.1 l := by
  have := hc.gap
  unfold tail; split
  · next u =>
      rw [recipe_w, Finset.mem_singleton] at ha
      subst a; rw [to_w]; omega
  have := (hc.edge hl ha).duration_ge hc
  omega

lemma length {w} (hw : w ∈ c.layout.wires) :
    40 ≤ c.layout.bodyLen w ∧
      (c.layout.len w : ℤ) = c.duration (label w.src) (label w.dst.gate) := by
  have : 90 + (c.tail (label w.dst.gate) : ℤ) ≤ c.duration (label w.src) (label w.dst.gate) := by
    obtain ⟨_, ht, _, ha, rfl⟩ := c.mem_wires.mp hw
    rw [src_wire, label_pin]
    exact hc.duration_fit (c.label_spec (c.layout.mem_terms.mp ht)).1 ha
  change 40 ≤ c.body _ _ ∧ (↑(50 + c.body _ _ + c.tail _) : ℤ) = _
  unfold body
  omega

lemma len {w} (hw : w ∈ c.layout.wires) :
    (c.layout.len w : ℤ) = c.duration (label w.src) (label w.dst.gate) := (hc.length hw).2

lemma count (t) : 0 < c.layout.count t ∧ 20 + c.layout.count t ≤ c.ampLen := by
  unfold Layout.count
  split
  · exact hc.logic
  split
  · exact hc.e
  exact hc.f

theorem layout_valid : c.layout.Valid where
  src := hc.src
  dst := c.dst
  wired := c.wired
  fed := c.fed
  bank := c.bank
  transfer := hc.transfer
  body_pos hw := lt_of_lt_of_le (by decide) (hc.length hw).1
  tail_pos _ := lt_of_lt_of_le (Nat.add_pos_right _ (by decide)) (hc.tail_ge _)
  len_eq hw hw' he he' := by
    rw [← Int.ofNat_inj, hc.len hw, hc.len hw', he, he']
  logic {t} ht he := by
    have hk : (label t.gate).kind ≠ .write := by
      rw [c.kind_label (c.layout.mem_terms.mp ht)]
      exact he
    change (label t.gate).aperture t.slot ∈ _
    generalize label t.gate = l at *
    unfold Label.aperture
    split
    · exact False.elim (hk rfl)
    all_goals first | decide | split <;> decide
  write {t} ht hk := by
    rw [← c.kind_label (c.layout.mem_terms.mp ht)] at hk
    change (label t.gate).aperture t.slot = _
    generalize label t.gate = l at *
    cases l <;> first | rfl | cases hk
  write_of_dark {g} hg hd := by
    rw [← c.kind_label hg]
    change (label g).dark = true at hd
    generalize label g = l at *
    unfold Label.dark at hd
    split at hd
    · rfl
    cases hd
  amp_pos := hc.amp_pos
  body_ge hw := (hc.length hw).1
  count_pos _ := (hc.count _).1
  masks_fit _ := (hc.count _).2
  tail_ge _ := hc.tail_ge _

lemma wires : c.layout.wires.Nonempty := by
  obtain ⟨u, hu⟩ := hc.pens
  obtain ⟨w, hw, _⟩ := c.fed (c.terminal_mem false (l := .w u) hu 0)
  exact ⟨w, hw⟩

end Valid
end Board

/-! ## Writers -/

def writePin (b) (u) := pin b (.w u)

def lastWire (b : Bool) (t : OutId) : Wire :=
  wire ⟨writePin b t.1, t.2⟩ (.e t, .id)

@[simp] lemma src_lastWire (b t) : (lastWire b t).src = pin b (.e t) := rfl

namespace Board

variable (c : Board)

lemma aperture (b l i) : c.layout.aperture ⟨pin b l, i⟩ = l.aperture i := by
  change (label _).aperture i = _
  rw [label_pin]

lemma all_w {g} (hg : g ∈ c.layout.gates) (hk : g.kind = .write) :
    ∃ u ∈ c.pens, writePin g.bank u = g := by
  obtain ⟨hl, he⟩ := c.label_spec hg
  rw [← c.kind_label hg] at hk
  generalize label g = l at *
  cases l <;> cases hk
  exact ⟨_, hl, he⟩

lemma incoming_w (b) {u} (hu : u ∈ c.pens) (i) {w} :
    w ∈ c.layout.wires ∧ w.dst = ⟨writePin b u, i⟩ ↔ w = lastWire b (u, i) := by
  rw [writePin, c.mem_incoming (l := .w u) hu, c.recipe_w]
  simp only [Finset.mem_singleton, exists_eq_left]
  exact eq_comm

lemma op_w {w} (hw : w ∈ c.layout.wires) (hk : w.dst.gate.kind = .write) :
    op w = .id := by
  obtain ⟨u, hu, he⟩ := c.all_w (c.layout.mem_terms.mp (c.dst hw)) hk
  rw [(c.incoming_w _ hu w.dst.slot).mp ⟨hw, by rw [he]⟩, lastWire, op_wire]

theorem Valid.writer_valid {c : Board} (hc : c.Valid) :
    WriterValid c.layout c.pens writePin lastWire c.r c.gap where
  mem b {_} hu := c.pin_mem b hu
  kind := by intros; rfl
  bank := by intros; rfl
  inj b := by
    intro _ _ h
    exact Label.w.inj (by simpa [writePin] using congrArg label h)
  all := c.all_w
  dark b w := by
    change (label (pin b _)).dark = _
    rw [label_pin]; rfl
  dst := by intros; rfl
  src := by intros; rfl
  last := by intros; rw [src_lastWire, aperture]; rfl
  incoming := c.incoming_w
  length b {_} hu i := by
    have hw := (c.incoming_w b hu i).mpr rfl
    rw [← Int.ofNat_inj, hc.len hw.1, hw.2, src_lastWire, label_pin, writePin,
      label_pin, to_w, Nat.cast_add]
  tailLen _ {_} _ _ := by
    change c.tail (label (pin _ _)) = _
    rw [label_pin]; rfl

end Board

/-! ## Parameters -/
open Ultra Param

abbrev runLength : Hy ℕ := groups * m * (6 * r)

def stampTable (n j : ℕ) := n * 16^j

def onAut : Hy (Aut → Board) :=
  Board.mk pens cpOrder probeOrder (stampTable stampOrder) runLength r gapAtoms ampLen nLogic nF nE

def board [Press] : Hy Board := onAut Press.aut

lemma std_board [Press] [PressOK] : Std YY board := by
  have hc : Std YY onAut := by unfold onAut pens runLength; upar
  exact hc.map₂ (PressOK.std_aut.mono (by decide)) (· <| ·)

private lemma lane_delay {N R} {l} (h : l ∈ lanes N R) (r) :
    Lane.delay r l ≤ N * (6*r) + 2*r := by
  have ho : l.offset ≤ N := by
    rcases l with ⟨_, _|⟨_, _⟩⟩
    · exact Nat.zero_le _
    exact (mem_lanes_dark.mp h).1
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ho) _

private lemma board_seed [Press] :
    Ev (∀ b, board.block b → gapAtoms ≤ board.seedTime b) := by
  have hlen : Ev (3 * gapAtoms + cpOrder * (2 * gapAtoms)
      + (laneN * (6*r) + 2*r) ≤ runLength) := by unfold runLength; upar
  filter_upwards [hlen] with _ h b hb
  have hd := lane_delay (Finset.mem_product.mp hb.1).2 r
  have hend : runLength ≤ board.endTime b + gapAtoms + Lane.delay r b.p.1.1.2 := by
    rcases b with ⟨p, _|_⟩
    · change runLength ≤ board.eTime p.1 + gapAtoms + Lane.delay r p.1.1.2
      unfold Board.eTime Board.wTime
      have : 0 ≤ (p.1.1.1 : ℤ) * (6 * r) :=
        mul_nonneg (Int.natCast_nonneg _) (by omega)
      change runLength ≤ (runLength + (p.1.1.1 : ℤ) * (6 * r) + 2*r
        - Lane.delay r p.1.1.2 - gapAtoms) + gapAtoms + _
      omega
    change (runLength : ℤ) ≤ runLength + (gapAtoms : ℤ) + (Lane.delay _ _ : ℤ)
    omega
  change (gapAtoms : ℤ) ≤ _ - gapAtoms - cpOrder * (2 * (gapAtoms : ℤ))
  rw [show 2 * (gapAtoms : ℤ) = ↑(2 * gapAtoms : ℕ) by rw [Nat.cast_mul, Nat.cast_ofNat]]
  omega

lemma board_valid [Press] : Ev board.Valid := by
  have h := show Ev (
      (0 < nLogic ∧ 20 + nLogic ≤ ampLen) ∧
      (0 < nF ∧ 20 + nF ≤ ampLen) ∧
      (0 < nE ∧ 20 + nE ≤ ampLen) ∧
      ampLen + 200 ≤ gapAtoms ∧ 4 * gapAtoms ≤ runLength ∧ 10 ≤ r ∧ 0 < groups * m)
    from by unfold runLength; upar
  filter_upwards [h, board_seed] with _ h hs
  obtain ⟨l, f, e, g, m4, r10, p⟩ := h
  refine ⟨?_, l, f, e, g, m4, fun hh => hs _ hh, r10⟩
  exact ⟨(0, 0, none), Finset.mem_product.mpr ⟨Finset.mem_range.mpr p, mem_lanes_ordinary ..⟩⟩

/-! ## Detunings and coefficients

A delay `ξ = h • rate` gives the phase `exp(i q rate)`.
A dilation sends an input `f` to `f(q / (1+dil))` at leading order.
-/

namespace Op

variable (x : Grid) (y : ℕ)

def rate : Op → ℝ
  | .probe _ _ k => x.probeRate y k
  | .seed k | .direct _ k => x.stampRate y k
  | .exit _ => x.heteroRate y
  | _ => 0

def shift (o : Op) : ℝ := wave x y * rate x y o

def factor (r : Bool) (i : Fin 3) : ℝ :=
  1 + nbr i * x.width y + probeOffset r * x.spacing y

def dil : Op → ℝ
  | .read r i _ => (factor x y r i)⁻¹ - 1
  | _ => 0

lemma exclusive (o : Op) : shift x y o = 0 ∨ dil x y o = 0 := by
  unfold dil; split
  · exact .inl (mul_zero _)
  exact .inr rfl

def amp (power : Bool) : ℂ := if power then -(1/3) else 4/3

def gain (c : Board) (guard : Bool) : ℂ :=
  (if guard then x.guardGain else printGain) (4 * c.stampM c.resets)

def coeff (c : Board) : Op → ℂ
  | .id => 1
  | .read _ _ w => w
  | .keep b => if b then 1 else 0
  | .probe r pow k => amp pow * probeCoeff c.probeOrder r k
  | .seed k => stampCoeff (c.stampM 0) k
  | .direct j k => (4/3) * stampCoeff (c.stampM j * 12) k
  | .powered => -(1/3)
  | .exit g => gain x c g

end Op

@[instance_reducible] def hardware [Press] : Built where
  layout := board.layout
  shift y w := (op w).shift grid y
  dil y w := (op w).dil grid y
  coeff w := (op w).coeff grid board

@[instance_reducible] def writer : WriterMap where
  writeGate := writePin
  endingWire := lastWire

attribute [local instance] hardware writer

lemma hardwareOK [Press] [PressOK] : BuiltOK where
  std_layout := std_board.map Board.layout
  std_shift := (std_grid.mono (by decide)).map (fun x y w => (op w).shift x y)
  std_dil := (std_grid.mono (by decide)).map (fun x y w => (op w).dil x y)
  std_coeff := (std_grid.mono (by decide)).map₂ std_board (fun x c w => (op w).coeff x c)
  valid := by filter_upwards [board_valid] with _ h; exact h.layout_valid
  wires := by filter_upwards [board_valid] with _ h; exact h.wires
  ampLen := .of_forall rfl
  nLogic := .of_forall rfl
  nF := .of_forall rfl
  nE := .of_forall rfl
  no_both := .of_forall fun y w => (op w).exclusive grid y
  no_bridge := by filter_upwards [board_valid] with _ h w hw; exact h.transfer hw
  write := .of_forall fun w hw hk => by
    change (op w).coeff grid board = 1 ∧
      ∀ y, (op w).shift grid y = 0 ∧ (op w).dil grid y = 0
    rw [board.op_w hw hk]
    exact ⟨rfl, fun _ => ⟨mul_zero _, rfl⟩⟩

lemma writerOK [Press] : WriterOK where
  std_write := .const _
  std_ending := .const _
  valid := by filter_upwards [board_valid] with _ h; exact h.writer_valid

/-! ## Wire bounds -/

namespace Op
open scoped Ultra.Grow

/-- Rational coefficients of phase in wide, tile and pitch coordinates. -/
def tone : Op → ℚ × ℚ × ℚ
  | .probe _ _ k => (0, 0, 2 * k.2)
  | .seed k | .direct _ k => (k.1, 2 * k.2, 0)
  | .exit _ => (0, 1/2, 0)
  | _ => (0, 0, 0)

/-- Rational offsets in tile and pitch units. -/
def delta : Op → ℚ × ℚ
  | .read r i _ => (nbr i, if r then 1/4 else -(1/4))
  | _ => (0, 0)

def bump (o : Op) (x : Grid) (y : ℕ) : ℝ :=
  o.delta.1 * x.width y + o.delta.2 * x.spacing y

lemma rate_eq (x y o) :
    rate x y o = Real.pi *
      (o.tone.1 / x.radius y + o.tone.2.1 / x.width y + o.tone.2.2 / x.spacing y) := by
  unfold rate tone
  split <;> simp [Grid.probeRate, Grid.stampRate, Grid.heteroRate, div_mul_eq_div_div]
  rw [mul_div_assoc', ← div_eq_mul_inv]

lemma dil_eq (x y o) : dil x y o = (1 + o.bump x y)⁻¹ - 1 := by
  unfold dil bump delta
  split
  · next r _ _ => cases r <;> simp [factor, probeOffset, add_assoc]
  · simp

open Cal Ultra.Budget

lemma wave_grid [Device] [UIdx] (y) : wave grid y = cal.h y := by
  rw [Calendar.h, Calendar.H, Calendar.base_eq]
  rfl

variable [Device] [DeviceOK] {y : Hy ℕ} (hy : LateYear y)
include hy

private lemma gap (a b : Hy ℝ)
    (hs : Std YY (a-b) := by upar) (hp : Ev (0 < a-b) := by upar) :
    cal.h y ^ a ≺[level YY] cal.h y ^ b := by
  have hg := ((hy.tiny_h.of_level YY_le_TicketLvl).rpow hs hp).one_strict_level
  have he : Ev ((cal.h y)⁻¹ ^ (a-b) = (cal.h y ^ (a-b))⁻¹) :=
    .of_forall (Real.inv_rpow (cal.h_pos y).le _)
  ugrow [hg, he, show Ev (0 < cal.h y) from .of_forall (cal.h_pos y)]

private lemma order :
    grid.spacing y ≺[level YY] grid.width y ∧
    grid.width y ≺[level YY] grid.radius y := by
  ugrow [grid_spacing.all y, grid_width.all y, grid_radius.all y,
    gap hy (1-σPitch) (1-σT), gap hy (1-σT) eR]

lemma rate_bound {o : Hy Op} (hs : Std YY o) :
    rate grid y o ≲[level YY] (grid.spacing y)⁻¹ := by
  simp only [rate_eq]
  ugrow [order hy,
    (hs.map (fun o => (o.tone.1 : ℝ))).level_bound,
    (hs.map (fun o => (o.tone.2.1 : ℝ))).level_bound,
    (hs.map (fun o => (o.tone.2.2 : ℝ))).level_bound,
    show Ev (0 < grid.spacing y) from .of_forall (grid.spacing_pos _)]

lemma shift_le {o : Hy Op} (hs : Std YY o) :
    Ev (|shift grid y o| ≤ cal.h y ^ σR) := by
  simp only [shift, wave_grid]
  ugrow [rate_bound hy hs, grid_spacing.all y, gap hy σPitch σR,
    show Ev (0 < cal.h y) from .of_forall (cal.h_pos y)]

lemma bump_bound {o : Hy Op} (hs : Std YY o) :
    bump o grid y ≺[level YY] cal.h y ^ (0.8 : ℝ) := by
  unfold bump
  ugrow [(order hy).1, grid_width.all y, gap hy (1-σT) 0.8,
    (hs.map (fun o => (o.delta.1 : ℝ))).level_bound,
    (hs.map (fun o => (o.delta.2 : ℝ))).level_bound]

lemma bump_small {o : Hy Op} (hs : Std YY o) :
    bump o grid y ≺[level YY] 1 := by
  ugrow [bump_bound hy hs, gap hy 0.8 0, show Ev (0 < cal.h y) from .of_forall (cal.h_pos y)]

lemma dil_le {o : Hy Op} (hs : Std YY o) :
    Ev (|dil grid y o| ≤ cal.h y ^ (0.8 : ℝ)) := by
  simp only [dil_eq]
  have h : Ev (1 + bump o grid y ≠ 0) := by ugrow [bump_small hy hs]
  have e : Ev ((1 + bump o grid y)⁻¹ - 1 = -bump o grid y / (1 + bump o grid y)) := by
    filter_upwards [h] with _ h
    rw [← one_div, div_sub_one h, sub_add_cancel_left]
  ugrow [e, bump_small hy hs, bump_bound hy hs,
    show Ev (0 < cal.h y) from .of_forall (cal.h_pos y)]
end Op

attribute [local instance] hardwareOK

lemma wireOK [Press] [PressOK] [Cal.Device] [Cal.DeviceOK] : WireOK where
  shift_le hy := ev_forall.mpr fun _ => ev_imp.mpr fun hw =>
    Op.shift_le hy ((std_wire hw).map op)
  dil_le hy := ev_forall.mpr fun _ => ev_imp.mpr fun hw =>
    Op.dil_le hy ((std_wire hw).map op)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Code.Compile.hardware SmoothBranching.Code.Compile.writer
  SmoothBranching.Code.Compile.hardwareOK SmoothBranching.Code.Compile.writerOK SmoothBranching.Code.Compile.wireOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Compile
