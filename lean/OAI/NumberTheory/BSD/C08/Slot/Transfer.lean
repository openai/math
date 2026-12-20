module

public import OAI.NumberTheory.BSD.C08.Slot.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Single

/-!
# Transfer of slots: basic setup

As with `relHom`, given a link for the domain object and one for
the codomain, we relate slots. This file gives first lemmas
for both

* `AddFun.Link.relSlot` (through a monoidal functor);
* `Transport.Link.relSlot` (through monoidal transport).

Through a functor, a related target slot is always available.
Through a transport, we can produce one given an admissible family
of backing witnesses (cf. `exists_relSlot`).

In either case, slots are related iff the swaps are related arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

namespace Transport.Link

variable {ι : Type*} {C : ι → Stage} {D : Stage}
variable [∀ i, (C i).Tensor] [D.Tensor] {P : Transport C D} [P.Monoidal]
variable {X Y : ∀ i, (C i).Obj} {x y : D.Obj}

/-- Transfer of slots. -/
def relSlot (l : P.Link X x) (m : P.Link Y y)
    (p : ∀ i, Slot (X i) (Y i)) (q : Slot x y) : Prop :=
  (l.tens m).relHom (l.tens m) (fun i => (p i).swap) q.swap

variable {l : P.Link X x} {m : P.Link Y y}

@[xfer]
theorem relSlot.swap {p q} (h : l.relSlot m p q) :
    (l.tens m).relHom (l.tens m) (fun i => (p i).swap) q.swap := h

theorem relSlot.unique {p q r} (h : l.relSlot m p q) (k : l.relSlot m p r) :
    q = r :=
  Slot.swap_injective (h.swap.unique k.swap)

theorem relSlot.congr {p p' q} (h : l.relSlot m p q) (e : ∀ i, p i = p' i) :
    l.relSlot m p' q :=
  (funext e : p = p') ▸ h

theorem relSlot.congr_eq {p q p' q'} (h : l.relSlot m p q)
    (k : l.relSlot m p' q') (e : ∀ i, p i = p' i) : q = q' :=
  (h.congr e).unique k

variable {S : ∀ i, (C i).Obj} {s : D.Obj} {n : P.Link S s}

@[xfer]
theorem relSlot_of {e f} (he : (l.tens n).relIso m e f) :
    l.relSlot m (fun i => .of (e i)) (.of f) := by
  exact (l.rel_id.tens he.hom).comp <|
    (l.rel_assoc l n).hom.comp <|
    ((l.rel_braid l).hom.tens n.rel_id).comp <|
    (l.rel_assoc l n).symm.hom.comp (l.rel_id.tens he.symm.hom)

@[xfer]
theorem relSlot_iso {e f} (he : l.relIso m e f) :
    l.relSlot m (fun i => .iso (e i)) (.iso f) :=
  relSlot_of (l.rel_unitRight.trans he)

variable (l m)

@[xfer]
theorem relSlot_id : l.relSlot l (fun i => .id (X i)) (.id x) :=
  relSlot_iso l.rel_refl

@[xfer]
theorem relSlot_unit : P.unitLink.relSlot l (fun i => .unit (X i)) (.unit x) :=
  relSlot_of l.rel_unitLeft

@[xfer]
theorem relSlot_left : l.relSlot (l.tens m)
    (fun i => .left (X i) (Y i)) (.left x y) :=
  relSlot_of (l.tens m).rel_refl

@[xfer]
theorem relSlot_right : m.relSlot (l.tens m)
    (fun i => .right (X i) (Y i)) (.right x y) :=
  relSlot_of (m.rel_braid l)

theorem exists_relSlot_backed (n : P.Link S s) (p : ∀ i, Slot (X i) (Y i))
    (h : ∀ i, (p i).Backed (S i)) :
    ∃ q : Slot x y, l.relSlot m p q ∧ q.Backed s := by
  let e i := (h i).choose
  exact ⟨_, (relSlot_of ((l.tens n).rel_mapIso m e)).congr (fun i => (h i).choose_spec),
    Slot.backed_of _⟩

theorem exists_relSlot (p : ∀ i, Slot (X i) (Y i))
    (hS : P.adm S) (h : ∀ i, (p i).Backed (S i)) :
    ∃ q : Slot x y, l.relSlot m p q := by
  obtain ⟨q, hq, _⟩ := l.exists_relSlot_backed m (P.root hS) p h
  exact ⟨q, hq⟩

variable {l m}

theorem relSlot.backed {p q} (h : l.relSlot m p q)
    (n : P.Link S s) (hp : ∀ i, (p i).Backed (S i)) :
    q.Backed s := by
  obtain ⟨q', hq, hs⟩ := l.exists_relSlot_backed m n p hp
  exact hq.unique h ▸ hs

theorem relSlot.square {p q} (h : l.relSlot m p q)
    {X' Y' : ∀ i, (C i).Obj} {x' y' : D.Obj}
    {l' : P.Link X' x'} {m' : P.Link Y' y'} {p' q'}
    (k : l'.relSlot m' p' q')
    {f f' g g'} (hf : l.relHom l' f f') (hg : m.relHom m' g g')
    (hs : ∀ i, (p i).Square (p' i) (f i) (g i)) :
    q.Square q' f' g' :=
  ((hf.tens hg).comp h.swap).congr_eq (k.swap.comp (hf.tens hg)) hs

end Transport.Link

namespace AddFun.Link

variable {C D : Stage} [C.Tensor] [D.Tensor] {F : AddFun C D} [F.Monoidal]
variable {X Y : C.Obj} {x y : D.Obj} {l : F.Link X x} {m : F.Link Y y}

theorem relSlot.eq {p q} (h : l.relSlot m p q) : l.slot m p = q := h

theorem rel_slot (l : F.Link X x) (m : F.Link Y y) (p : Slot X Y) :
    l.relSlot m p (l.slot m p) := rfl

theorem relSlot.unique {p q r} (h : l.relSlot m p q) (k : l.relSlot m p r) :
    q = r :=
  h.eq.symm.trans k.eq

theorem relSlot.congr {p p' q} (h : l.relSlot m p q) (e : p = p') : l.relSlot m p' q :=
  e ▸ h

theorem relSlot.congr_eq {p q p' q'} (h : l.relSlot m p q)
    (k : l.relSlot m p' q') (e : p = p') : q = q' :=
  (h.congr e).unique k

theorem relSlot.transport {p q} (h : l.relSlot m p q) :
    l.transport.relSlot m.transport (fun _ => p) q := by
  rw [← h.eq]
  let n := (F.root p.aux).transport
  exact (Transport.Link.relSlot_of
    ((l.transport.tens n).rel_mapIso m.transport (fun _ => p.fac))).congr (fun _ => p.of_fac)

theorem of_transport_relSlot {p q}
    (h : l.transport.relSlot m.transport (fun _ => p) q) :
    l.relSlot m p q :=
  (l.rel_slot m p).transport.unique h

theorem relSlot_iff {p q} : l.relSlot m p q ↔
    (l.tens m).relHom (l.tens m) p.swap q.swap :=
  ⟨fun h => h.transport.swap, fun h => of_transport_relSlot h⟩

@[xfer]
theorem relSlot.swap {p q} (h : l.relSlot m p q) :
    (l.tens m).relHom (l.tens m) p.swap q.swap :=
  relSlot_iff.mp h

theorem relSlot.backed {p q} (h : l.relSlot m p q)
    {S : C.Obj} {s : D.Obj} (n : F.Link S s) (hp : p.Backed S) :
    q.Backed s :=
  h.transport.backed n.transport fun _ => hp

@[xfer]
theorem relSlot_of {S : C.Obj} {s : D.Obj} {n : F.Link S s}
    {e f} (he : (l.tens n).relIso m e f) :
    l.relSlot m (.of e) (.of f) :=
  of_transport_relSlot (Transport.Link.relSlot_of (n := n.transport) he)

@[xfer]
theorem relSlot_iso {e f} (he : l.relIso m e f) :
    l.relSlot m (.iso e) (.iso f) :=
  of_transport_relSlot (Transport.Link.relSlot_iso he)

theorem relSlot.square {p q} (h : l.relSlot m p q)
    {X' Y' : C.Obj} {x' y' : D.Obj}
    {l' : F.Link X' x'} {m' : F.Link Y' y'} {p' q'}
    (k : l'.relSlot m' p' q')
    {f f' g g'} (hf : l.relHom l' f f') (hg : m.relHom m' g g')
    (hs : p.Square p' f g) :
    q.Square q' f' g' :=
  h.transport.square k.transport
    (f := fun _ => f) (g := fun _ => g) hf hg fun _ => hs

variable (l m)

@[xfer]
theorem relSlot_id : l.relSlot l (.id X) (.id x) :=
  of_transport_relSlot l.transport.relSlot_id

@[xfer]
theorem relSlot_unit : F.unitLink.relSlot l (.unit X) (.unit x) :=
  of_transport_relSlot l.transport.relSlot_unit

@[xfer]
theorem relSlot_left : l.relSlot (l.tens m) (.left X Y) (.left x y) :=
  of_transport_relSlot (l.transport.relSlot_left m.transport)

@[xfer]
theorem relSlot_right : m.relSlot (l.tens m) (.right X Y) (.right x y) :=
  of_transport_relSlot (l.transport.relSlot_right m.transport)

end AddFun.Link

/-- Map of slots. Use `F.root_rel_slot` for transfer. -/
def AddFun.slot {C D : Stage} [C.Tensor] [D.Tensor] (F : AddFun C D) [F.Monoidal]
    {X Y : C.Obj} : Slot X Y → Slot (F.obj X) (F.obj Y) :=
  (F.root X).slot (F.root Y)

theorem AddFun.root_rel_slot {C D : Stage} [C.Tensor] [D.Tensor]
    (F : AddFun C D) [F.Monoidal] {X Y : C.Obj} (p : Slot X Y) :
    (F.root X).relSlot (F.root Y) p (F.slot p) :=
  (F.root X).rel_slot (F.root Y) p

end OAI.NumberTheory.ShaFiniteness.Stage
