module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.MakePair

/-!
# Combinatorics of erasing displayed pins

For a context c, erase the displayed pins, retaining display of the
same anchors, to get `c.raw`. This commutes with sum on the left
(display in right summand), and with adding other pins.

For a pin embedding e : P → Q and a complementary pin list R, a
pair installing Q factors through first installing R on all anchors,
then installing P on its smaller display (`PinSplit.Pair.factor`).
Conversely `PinSplit.Pair.afterAll` composes two installations on
the same display.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I J : Type} [Finite I] [Finite J]
  {P : Pins I} {Q : Pins J}

/-- Complementary pins. -/
theorem PinEmb.exists_complement (e : PinEmb P Q) :
    ∃ (R : Pins J) (b : PinEmb R Q), b.anc = .refl J ∧ Split e.pin b.pin := by
  classical
  exact ⟨_, Q.selectPinsEmb (offEmb e.pin), rfl, split_offEmb _⟩

def PinEmb.emptyIn (Q : Pins J) (f : I ↪ J) : PinEmb (Pins.empty I) Q :=
  ⟨f, show Empty ↪ _ from .ofIsEmpty, QMat.ext fun _ i => Empty.elim i⟩

namespace Ctx

@[instance_reducible] def erased (c : Ctx P) : Desk :=
  c.erasePins c.incl.pin

/-- Uninstall the displayed pins. -/
@[instance_reducible] def raw (c : Ctx P) : Ctx (Pins.empty I) :=
  ⟨c.erased, .emptyIn _ c.incl.anc⟩

def pairErased (c : Ctx P)
    (l : PinEmb (Pins.empty I) c.erased.P) (hl : l.anc = c.incl.anc)
    {α : P.J ↪ ℕ} (h : c.colors = α) :
    (PinSplit.all P).Pair α ⟨c.erased, l⟩ c where
  toEmb := c.erasePinsEmb _
  anc_surj := Function.surjective_id
  comm := PinEmb.ext hl (Function.Embedding.ext fun i => Empty.elim i)
  split := (split_offEmb _).symm
  colors := h.symm

def pairRaw (c : Ctx P) {α : P.J ↪ ℕ} (h : c.colors = α) :
    (PinSplit.all P).Pair α c.raw c :=
  pairErased c _ rfl h

/-- Lift a pin embedding disjoint from the displayed pins. -/
def liftErased (c : Ctx P) (e : PinEmb Q c.P) (hs : Sep e.pin c.incl.pin) :
    PinEmb Q c.erased.P where
  anc := e.anc
  pin := {
    toFun := fun i => ⟨e.pin i, by rintro ⟨j,h⟩; exact hs i j h.symm⟩
    inj' := fun _ _ h => e.pin.injective (congrArg Subtype.val h)
  }
  compat := by
    change (_ * (QMat.select _).adj) * (QMat.select _).adj = _
    rw [QMat.mul_assoc, ← QMat.adj_mul, QMat.select_mul]
    exact e.compat

def liftEmb (c : Ctx P) {a : Desk} (e : a.Emb c.toDesk) (hs : Sep e.pin c.incl.pin) :
    a.Emb c.erased :=
  ⟨c.liftErased e.toPinEmb hs, e.shade_eq, e.paint_eq⟩

end Ctx

namespace Desk
namespace Emb

variable {c d : Ctx P}
    (e : c.toDesk.Emb d.toDesk)
    (he : c.incl.trans e.toPinEmb = d.incl)

include e he

theorem pin_incl_comm (j : P.J) : e.pin (c.incl.pin j) = d.incl.pin j :=
  congrArg (fun x => x.pin j) he

theorem colors_eq : c.colors = d.colors :=
  Function.Embedding.ext fun j =>
    (e.paint_eq _).symm.trans (congrArg d.paint (e.pin_incl_comm he j))

def raw : c.erased.Emb d.erased :=
  d.liftEmb ((c.erasePinsEmb c.incl.pin).trans e) (by
    intro i j h
    exact i.2 ⟨j,e.pin.injective ((e.pin_incl_comm he j).trans h.symm)⟩)

variable {b : PinEmb Q d.P} (hs : Split e.pin b.pin)
include hs

theorem other_sep : Sep b.pin d.incl.pin := by
  intro i j
  rw [← e.pin_incl_comm he]
  exact hs.symm.disj _ _

theorem split_erased :
    Split (e.raw he).pin (d.liftErased b (e.other_sep he hs)).pin where
  disj i j h := hs.disj i.1 j (congrArg Subtype.val h)
  cover k := by
    rcases hs.cover k.1 with ⟨i,hi⟩ | ⟨i,hi⟩
    · refine .inl ⟨⟨i,?_⟩, Subtype.ext hi⟩
      rintro ⟨i,rfl⟩
      exact k.2 ⟨i,(e.pin_incl_comm he i).symm.trans hi⟩
    · exact .inr ⟨i,Subtype.ext hi⟩

end Emb

/-- Products commute with erasing the displayed pins. -/
theorem Sum.erase {a : Desk} {c d : Ctx P} (k : Sum a c.toDesk d.toDesk)
    (h : c.incl.trans k.right.toPinEmb = d.incl) :
    ∃ l : Sum a c.raw.toDesk d.raw.toDesk,
      c.raw.incl.anc.trans l.right.anc = d.raw.incl.anc :=
  have hs := k.right.other_sep (b := k.left.toPinEmb) h k.pin.symm
  ⟨⟨d.liftEmb k.left hs, k.right.raw h, k.anc,
    (k.right.split_erased h k.pin.symm).symm⟩, congrArg PinEmb.anc h⟩

/-- Adding pins commutes with erasing the displayed pins. -/
theorem Adds.erase {c d : Ctx P} {f : J ↪ c.I} {α : Q.J ↪ ℕ}
    (k : c.toDesk.Adds d.toDesk f Q α)
    (h : c.incl.trans k.toPinEmb = d.incl) :
    ∃ l : c.raw.toDesk.Adds d.raw.toDesk f Q α,
      c.raw.incl.anc.trans l.anc = d.raw.incl.anc :=
  ⟨⟨k.raw h, k.anc_surj, d.liftErased k.new (k.other_sep h k.split),
    k.new_anc, k.paint_new, k.split_erased h k.split⟩, congrArg PinEmb.anc h⟩

end Desk

namespace PinSplit.Pair

variable {γ : Q.J ↪ ℕ} {c : Ctx (Pins.empty J)} {d : Ctx Q}
    (j : (all Q).Pair γ c d)

include j in
theorem colors_all : d.colors = γ := j.colors.symm

include j in
/-- Factor an installation through complementary pins, then the given pins
(on their smaller anchor display). -/
theorem factor (e : PinEmb P Q) {R : Pins J} (b : PinEmb R Q)
    (ha : b.anc = .refl J) (hs : Split e.pin b.pin) :
    ∃ (m : Ctx (Pins.empty J))
      (k : c.toDesk.Adds m.toDesk c.incl.anc R (b.pin.trans γ)),
      c.incl.anc.trans k.anc = m.incl.anc ∧
      Nonempty ((all P).Pair (e.pin.trans γ)
        (m.restrict (.emptyIn _ e.anc)) (d.restrict e)) := by
  have := j.colors_all
  subst γ
  let a := d.restrict e
  let m : Ctx (Pins.empty J) := ⟨a.erased, .emptyIn _ d.incl.anc⟩
  have ho : Sep j.pin a.incl.pin := fun i l => j.split.disj i (e.pin l)
  let f := b.trans d.incl
  have hn : Sep f.pin a.incl.pin :=
    fun i l => d.incl.pin.injective.ne (hs.symm.disj i l)
  refine ⟨m,
    ⟨a.liftEmb j.toEmb ho, j.anc_surj, a.liftErased f hn,
      ?_, fun _ => rfl, ⟨?_,?_⟩⟩,
    j.incl_anc, ⟨a.pairErased _ rfl rfl⟩⟩
  · change b.anc.trans d.incl.anc = c.incl.anc.trans j.anc
    rw [ha, j.incl_anc]
    rfl
  · exact fun i l h => j.split.disj i (b.pin l) (congrArg Subtype.val h)
  · intro l
    rcases j.split.cover l.1 with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact .inl ⟨i,Subtype.ext hi⟩
    rcases hs.cover i with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact False.elim (l.2 ⟨i,hi⟩)
    · exact .inr ⟨i,Subtype.ext hi⟩

/-- Compose an all-installer with a subsequent installer. -/
def afterAll {L R : Pins J} {t : PinSplit Q R L} {α : R.J ↪ ℕ}
    {m : Ctx L} (k : t.Pair α d m) (j : (all Q).Pair γ c d)
    {β : L.J ↪ ℕ} (h : m.colors = β) :
    (all L).Pair β c m where
  toEmb := j.toEmb.trans k.toEmb
  anc_surj := k.anc_surj.comp j.anc_surj
  comm := by
    refine PinEmb.ext ?_ (Function.Embedding.ext fun i => Empty.elim i)
    change (c.incl.anc.trans j.anc).trans k.anc = m.incl.anc
    rw [j.incl_anc, k.incl_anc]
  split := by
    constructor
    · intro i l
      change k.pin (j.pin i) ≠ m.incl.pin l
      induction l using t.pin.eliminate with
      | left l =>
        rw [← k.pin_incl]
        exact k.pin.injective.ne (j.split.disj i l)
      | right l => exact k.split.disj _ _
    · intro l
      rcases k.split.cover l with ⟨l,rfl⟩ | ⟨l,rfl⟩
      · rcases j.split.cover l with ⟨l,rfl⟩ | ⟨l,rfl⟩
        · exact .inl ⟨l,rfl⟩
        · exact .inr ⟨t.left.pin l,(k.pin_incl l).symm⟩
      · exact .inr ⟨t.right.pin l,rfl⟩
  colors := h.symm

end PinSplit.Pair
end OAI.NumberTheory.BSD.RADCOM.C10
