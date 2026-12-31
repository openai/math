module

public import OAI.Geometry.Langlands.EF.Shrink.Placed
public import OAI.Geometry.Langlands.EF.Shrink.Links.LinkOps

/-!
# EF Shrink: rendering a new rack

We change an active network by a shape and fusion, producing new link permutations
and pin wiring. Here is infrastructure for packing the result. A small record
(`Stroke`) per node describes the change by *pointers* through an auxiliary family of
links. We will obtain these records by locality, and verify a criterion
(`Draws`) at the individual cell level. It yields valid coarse data of the
new rack, with masks handled automatically.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

open Page

/-- Pointers expressed in terms of gather slots.
`A` names the slots for old pin-inputs within the new fused site.
`travel` uses false for backward (pull direction), true for forward. -/
structure Stroke (S : Type) (d : ℕ) (A : Type) where
  live : Bool
  travel : Bool → Fin d → S × Fin d
  inheritSlot : A → Option S

structure Canvas (s : Scale) (S : Type) (d : ℕ) (A : Type) where
  gather : Links s S
  stroke : Node s → Stroke S d A

namespace Canvas

variable {s : Scale} {S A : Type} {d : ℕ}
variable (c : Canvas s S d A)

def live (n : Node s) : Bool := (c.stroke n).live

/-- Travel between cells. -/
def hop (b : Bool) (v : Cell s) (i : Fin d) : Cell s × Fin d :=
  let q := (c.stroke v.1).travel b i
  ((c.gather.src (v, q.1)).1, q.2)

def fromPin (v : Cell s) (a : A) : Option (Cell s) :=
  ((c.stroke v.1).inheritSlot a).map fun q => (c.gather.src (v, q)).1

variable {u : ℕ}

/-- Cell-level invariants sufficient to package into a `Rack`. -/
structure Valid (c : Canvas s S d A) (f : Fibration s u) : Prop where
  stroke (h v) : c.stroke (f.twist h v).1 = c.stroke v.1
  gather (h) : c.gather.Symmetric (f.twist h)
  undo (b v i) : c.hop (!b) (c.hop b v i).1 (c.hop b v i).2 = (v, i)
  lives (v i) : c.live (c.hop false v i).1.1 = c.live v.1
  inj (v v' a a' w) : c.fromPin v a = some w → c.fromPin v' a' = some w →
    v = v' ∧ a = a'

variable {Old New : Type}

/-- A drawing of:
1. old sites injected into cells;
2. new sites filling the indicated live cells, their rotation permutation identified
   with `hop` (off-live `hop` idle);
3. relocation of old sites to pin slots at new sites, read by `fromPin`. -/
structure Draws (c : Canvas s S d A)
    (loc : Old → Cell s) (here : New → Cell s)
    (rot : Equiv.Perm (New × Fin d))
    (send : Old → New) (slot : Old → A) : Prop extends Fills c.live here where
  old_inj : Function.Injective loc
  pull (v i) :
    c.hop false (here v) i = (here (rot.symm (v, i)).1, (rot.symm (v, i)).2)
  push (v i) :
    c.hop true (here v) i = (here (rot (v, i)).1, (rot (v, i)).2)
  idle (v) : v ∉ Set.range here → ∀ b i, c.hop b v i = (v, i)
  pin (v a w) : c.fromPin v a = some w ↔
    ∃ x, v = here (send x) ∧ a = slot x ∧ w = loc x

variable {c} {loc : Old → Cell s} {here : New → Cell s}
variable {rot : Equiv.Perm (New × Fin d)} {send : Old → New} {slot : Old → A}

theorem Draws.valid (hd : c.Draws loc here rot send slot) (f : Fibration s u)
    (hs : ∀ h v, c.stroke (f.twist h v).1 = c.stroke v.1)
    (hg : ∀ h, c.gather.Symmetric (f.twist h)) : c.Valid f := by
  refine ⟨hs, hg, ?_, ?_, ?_⟩
  · intro b v i
    by_cases hv : v ∈ Set.range here
    · obtain ⟨v, rfl⟩ := hv
      cases b <;> simp [hd.pull, hd.push]
    · rw [hd.idle v hv]
      exact hd.idle v hv _ _
  · intro v i
    by_cases hv : v ∈ Set.range here
    · obtain ⟨v, rfl⟩ := hv
      simp only [hd.pull, hd.live]
    · rw [hd.idle v hv]
  · intro v v' a a' w h h'
    obtain ⟨x, rfl, rfl, rfl⟩ := (hd.pin ..).mp h
    obtain ⟨y, rfl, rfl, he⟩ := (hd.pin ..).mp h'
    cases hd.old_inj he
    exact ⟨rfl, rfl⟩

variable (c)

-- Coarse link data.
def nextNode (b : Bool) (x : Node s × Fin d) : Node s × Fin d :=
  let q := (c.stroke x.1).travel b x.2
  ((c.gather.pull (x.1, q.1)).1, q.2)

def nextMask (b : Bool) (x : Node s × Fin d) : Row s :=
  c.gather.mask (x.1, ((c.stroke x.1).travel b x.2).1)

theorem hop_eq (b v i) : c.hop b v i =
    let y := c.nextNode b (v.1, i)
    ((y.1, v.2 + c.nextMask b (v.1, i)), y.2) := rfl

variable {c} {f : Fibration s u}

theorem Valid.node_inv (h : c.Valid f) (b x) :
    c.nextNode (!b) (c.nextNode b x) = x :=
  congrArg (fun y : Cell s × Fin d => (y.1.1, y.2)) (h.undo b (x.1, 0) x.2)

def links (h : c.Valid f) : Links s (Fin d) where
  pull := ⟨c.nextNode false, c.nextNode true, h.node_inv false, h.node_inv true⟩
  mask := c.nextMask false

theorem links_src (h : c.Valid f) (v i) :
    (links h).src (v, i) = c.hop false v i := rfl

theorem links_flip_pull (h : c.Valid f) (x) :
    (links h).flip.pull x = c.nextNode true x := rfl

theorem links_flip_mask (h : c.Valid f) (x) :
    (links h).flip.mask x = c.nextMask true x := by
  have ht : c.nextMask true x + c.nextMask false (c.nextNode true x) = 0 := by
    calc
      _ = 0 + c.nextMask true x + c.nextMask false (c.nextNode true x) := by rw [zero_add]
      _ = 0 := congrArg (fun y : Cell s × Fin d => y.1.2) (h.undo true (x.1, 0) x.2)
  exact (eq_neg_of_add_eq_zero_left ht).symm

-- Pin data.
variable (c) {p : ℕ} {P : Type}

def pinNode (n : Node s) (a : A) : Option (Node s) :=
  ((c.stroke n).inheritSlot a).map fun q => (c.gather.pull (n, q)).1

def pinMask (n : Node s) (a : A) : Row s :=
  match (c.stroke n).inheritSlot a with
  | some q => c.gather.mask (n, q)
  | none => 0

theorem fromPin_eq (v a) : c.fromPin v a = (c.pinNode v.1 a).map
    (fun n => (n, v.2 + c.pinMask v.1 a)) := by
  unfold fromPin pinNode pinMask
  cases (c.stroke v.1).inheritSlot a <;> rfl

theorem fromPin_pick {v a n} (h : c.pinNode v a = some n) :
    c.fromPin (v, -c.pinMask v a) a = some (n, 0) := by
  simp [fromPin_eq, h]

variable {c}

theorem Valid.pinNode_inj (h : c.Valid f) {v v' a a' n}
    (e : c.pinNode v a = some n) (e' : c.pinNode v' a' = some n) :
    v = v' ∧ a = a' :=
  let b := h.inj _ _ _ _ _ (c.fromPin_pick e) (c.fromPin_pick e')
  ⟨congrArg Prod.fst b.1, b.2⟩

def pins (h : c.Valid f) (old : Pins s p P) : Pins s p (A × P) where
  addr x := (c.pinNode x.1 x.2.1).bind fun n => old.addr (n, x.2.2)
  mask x :=
    match c.pinNode x.1 x.2.1 with
    | some n => c.pinMask x.1 x.2.1 + old.mask (n, x.2.2)
    | none => 0
  inj x y q hx hy := by
    obtain ⟨v, e, ev⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨v', e', ev'⟩ := Option.bind_eq_some_iff.mp hy
    have ⟨h1, h2⟩ := Prod.mk.inj (old.inj _ _ _ ev ev')
    cases h1
    obtain ⟨h3, h4⟩ := h.pinNode_inj e e'
    exact Prod.ext h3 (Prod.ext h4 h2)

theorem pins_read (h : c.Valid f) (old : Pins s p P)
    {v w a} (e : c.fromPin v a = some w) (z i) :
    (pins h old).read z v (a, i) = old.read z w i := by
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp ((c.fromPin_eq v a).symm.trans e)
  simp [pins, Pins.read, hn, add_assoc]

/-- New geometry. -/
def rack (h : c.Valid f) (old : Pins s p P) : Rack f p d (A × P) where
  live := c.live
  links := links h
  pins := pins h old
  lives v i := h.lives (v, 0) i
  live_twist k v := congrArg Stroke.live (h.stroke k v)
  src_twist k v i := by
    simp only [links_src, hop, h.stroke k v, h.gather k v]

theorem Draws.placed (hd : c.Draws loc here rot send slot)
    (h : c.Valid f) (old : Pins s p P) :
    Placed (rack h old) here rot.symm where
  toFills := hd.toFills
  src := hd.pull

theorem Draws.read (hd : c.Draws loc here rot send slot)
    (h : c.Valid f) (old : Pins s p P) (x z i) :
    (rack h old).pins.read z (here (send x)) (slot x, i) =
      old.read z (loc x) i :=
  pins_read h old ((hd.pin ..).mpr ⟨x, rfl, rfl, rfl⟩) ..

end Canvas
end Motion

end OAI.Geometry.Langlands.EF.Shrink
