module

public import OAI.NumberTheory.EllipticRank.Gems.Shape
public import OAI.NumberTheory.RankCircuits.Flow.Test

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

universe u v

/-- An unordered list on a finite small index type. -/
structure SlotList (W : Type u) where
  I : Type
  [fintype : Fintype I]
  slot : I → W

attribute [instance] SlotList.fintype
variable {W : Type u} {W' : Type v}

namespace SlotList

@[implicit_reducible] def ofFamily {I : Type} [Fintype I] (s : I → W) : SlotList W := { I := I, slot := s }
@[implicit_reducible] def map (f : W → W') (l : SlotList W) := ofFamily fun i => f (l.slot i)
@[implicit_reducible] def single (w : W) := ofFamily fun _ : Unit => w
@[implicit_reducible] def prod (l l' : SlotList W) := ofFamily (Sum.elim l.slot l'.slot)
@[implicit_reducible] def pi {ι : Type} [Fintype ι] (l : ι → SlotList W) :=
  ofFamily fun s : Σ i, (l i).I => (l s.1).slot s.2
abbrev Val (l : SlotList W) (α : W → Type) := ∀ i, α (l.slot i)

end SlotList

/-- A list with joint symbol carrier. -/
structure Ctx (α : W → Type) extends SlotList W where
  Ω : Type
  symbols : Ω ≃ ∀ i, α (slot i)

variable {α : W → Type} {β : W' → Type}

@[implicit_reducible] def SlotList.ctx (l : SlotList W) (α : W → Type) : Ctx α :=
  ⟨l, l.Val α, .refl _⟩

/-- The places and probe types. `none` is the cold mode. -/
structure Clock where
  V : Type
  [fintype : Fintype V]
  wt : V → ℝ
  hot : V → Ports

/-- As in OAI.NumberTheory.RankCircuits.DeskTheory.plain in the seed. -/
abbrev Clock.dry : Ports where
  Label := PEmpty
  Val := fun _ => Unit

@[reducible] def Clock.ports (K : Clock) : Option K.V → Ports
  | none => Clock.dry
  | some v => K.hot v

attribute [instance] Clock.fintype

namespace Ctx

def sym (c : Ctx α) (i : c.I) (x : c.Ω) : α (c.slot i) := c.symbols x i

/-- Read all symbols at their respective starts. -/
def reveals (c : Ctx α) {P : Ports} (s : c.I → ℝ) : Test P c.Ω :=
  ∑ i, Test.exact (s i) (c.sym i)

instance (c : Ctx α) [∀ w, Finite (α w)] : Finite c.Ω := .of_equiv _ c.symbols.symm
instance (c : Ctx α) [∀ w, Nonempty (α w)] : Nonempty c.Ω := c.symbols.nonempty_congr.mpr inferInstance

@[implicit_reducible] def ofFamily (α : W → Type) {I : Type} [Fintype I] (f : I → W) : Ctx α where
  I := I
  slot := f
  Ω := ∀ i, α (f i)
  symbols := .refl _

@[implicit_reducible] def single (α : W → Type) (s : W) : Ctx α where
  I := Unit
  slot := fun _ => s
  Ω := α s
  symbols := {
    toFun x _ := x
    invFun y := y ()
    left_inv _ := rfl
    right_inv _ := rfl
  }

@[implicit_reducible] def prod (c c' : Ctx α) : Ctx α where
  I := c.I ⊕ c'.I
  slot := Sum.elim c.slot c'.slot
  Ω := c.Ω × c'.Ω
  symbols := (c.symbols.prodCongr c'.symbols).trans
    (Equiv.sumPiEquivProdPi (fun i => α (Sum.elim c.slot c'.slot i))).symm

@[implicit_reducible] def pi {J : Type} [Fintype J] (d : J → Ctx α) : Ctx α where
  I := Σ j, (d j).I
  slot := fun i => (d i.1).slot i.2
  Ω := ∀ j, (d j).Ω
  symbols := (Equiv.piCongrRight fun j => (d j).symbols).trans
    (Equiv.piCurry (fun j i => α ((d j).slot i))).symm

@[simp] theorem single_sym (s : W) (i : Unit) (x) : (single α s).sym i x = x := rfl
@[simp] theorem ofFamily_sym {I : Type} [Fintype I] (f : I → W) (i) (x) :
    (ofFamily α f).sym i x = x i := rfl
@[simp] theorem prod_sym_inl (c c' : Ctx α) (i) (x) :
    (c.prod c').sym (.inl i) x = c.sym i x.1 := rfl
@[simp] theorem prod_sym_inr (c c' : Ctx α) (i) (x) :
    (c.prod c').sym (.inr i) x = c'.sym i x.2 := rfl
@[simp] theorem pi_sym {J : Type} [Fintype J] (d : J → Ctx α) (s) (x) :
    (pi d).sym s x = (d s.1).sym s.2 (x s.1) := rfl

end Ctx

/-- Context, mode (`none` for cold), starts, test. For pricing, the test is on
top of the reveals at starts. -/
structure Query (α : W → Type) (K : Clock) where
  c : Ctx α
  v : Option K.V
  s : c.I → ℝ
  t : Test (K.ports v) c.Ω

/-- Pressure table on unrestricted queries. No assumptions about behavior. -/
abbrev Db (α : W → Type) (K : Clock) := Query α K → ℝ

namespace Db

variable {K : Clock}

/-- Price of one exact read at depth one; starts zero; cold. -/
def ent (p : Db α K) (c : Ctx α) {A : Type} (f : c.Ω → A) : ℝ :=
  p ⟨c, none, 0, Test.exact 1 f⟩

def rate (p : Db α K) (s : W) : ℝ := p.ent (.single α s) id

end Db

/-- A symbol-renaming map. Useful to inject primitives into the
tokenized catalog or transport the latter to positions. -/
structure Rename (α : W → Type) (β : W' → Type) where
  slot : W → W'
  alphabet : ∀ s, α s ≃ β (slot s)

@[implicit_reducible] def Rename.ctx (r : Rename α β) (c : Ctx α) : Ctx β where
  I := c.I
  slot := fun i => r.slot (c.slot i)
  Ω := c.Ω
  symbols := c.symbols.trans (Equiv.piCongrRight fun i => r.alphabet (c.slot i))

abbrev Rename.query (r : Rename α β) {K : Clock} (q : Query α K) : Query β K :=
  ⟨r.ctx q.c, q.v, q.s, q.t⟩

set_option linter.checkUnivs false in
/-- The opaque symbol repertoires. Keys carry cell-colored linear structure;
auxiliary sources need not. -/
structure Catalog (g : Grid) where
  Key : Type u
  shape : Key → Shape g
  Aux : Type v
  auxSym : Aux → Type
  [finite (a) : Finite (auxSym a)]
  [nonempty (a) : Nonempty (auxSym a)]

attribute [instance] Catalog.finite Catalog.nonempty

variable {g : Grid}

namespace Catalog

inductive Slot (C : Catalog g)
  | key (k : C.Key)
  | aux (a : C.Aux)

@[reducible]
def Sym (C : Catalog g) : C.Slot → Type
  | .key k => (C.shape k).Label
  | .aux a => C.auxSym a

instance (C : Catalog g) (s : C.Slot) : Finite (C.Sym s) := by
  cases s <;> unfold Sym <;> infer_instance

instance (C : Catalog g) (s : C.Slot) : Nonempty (C.Sym s) := by
  cases s <;> unfold Sym <;> infer_instance

end Catalog

namespace SlotList

variable (C : Catalog g) (l : SlotList C.Key)

/-- Bundle a lot of keys into one shape. -/
abbrev bundle : Shape g := Shape.pi (fun i => C.shape (l.slot i))

@[simp] theorem vol_bundle :
    (l.bundle C).vol = ∑ i, (C.shape (l.slot i)).vol := by
  rw [bundle, Shape.vol_pi, finsum_eq_sum_of_fintype]

/-- Lot of keys, as a context. -/
@[implicit_reducible] def lot : Ctx C.Sym where
  toSlotList := l.map Catalog.Slot.key
  Ω := (l.bundle C).Label
  symbols := {
    toFun x i r := x r i
    invFun x r i := x i r
    left_inv _ := rfl
    right_inv _ := rfl
  }

@[simp] theorem lot_sym (x : (l.bundle C).Label) (i : l.I) (r) :
    (l.lot C).sym i x r = x r i := rfl

end SlotList
end OAI.NumberTheory.EllipticRank.Gems
