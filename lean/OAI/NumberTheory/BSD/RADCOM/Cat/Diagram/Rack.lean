module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs

/-!
# Racks

Our abelian categories of quiver diagrams satisfying specified properties
(e.g. restriction families) will be a special case of the following
interface `Rack`. The presentation includes a literal bijection of objects
with diagrams satisfying the properties. Furthermore, evaluations at
vertices strictly preserve chosen sums and subobjects/quotients. This
allows one to use all the sheet-map API, in particular PP constructions,
and project equations strictly into individual vertices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} {N : Net}

def tableOf {D : Sheet} (pt : N.V → D.Map C)
    (edge : ∀ e, (pt (N.src e)).Trans (pt (N.tgt e)))
    (X : D.Ob) : C.Table N where
  obj i := (pt i).ob X
  arr e := (edge e).app X

variable [C.Ab]

/-- A wide subcategory of diagrams. -/
structure Rack (P : C.Table N → Prop) where
  cat : Sheet
  [ab : cat.Ab]
  pt : N.V → cat.Map C
  edge (e : N.E) : (pt (N.src e)).Trans (pt (N.tgt e))
  total (i) : (pt i).Total
  [pp : ∀ i, (pt i).PP]
  add (i) : (pt i).StrictAdd
  sub (i) : (pt i).StrictSub
  quot (i) : (pt i).StrictQuot
  bij : Function.Injective (tableOf pt edge)
  range (T) : (∃ X, tableOf pt edge X = T) ↔ P T
  faithful {f g : cat.Arr} :
    f.Par g → (∀ i, (pt i).arr f = (pt i).arr g) → f = g
  full {X Y f} :
    (tableOf pt edge X).IsHom (tableOf pt edge Y) f →
      ∃ g, (g :ₒ X ⟶ Y) ∧ ∀ i, (pt i).arr g = f i

attribute [instance] Rack.ab Rack.total Rack.pp Rack.add Rack.sub Rack.quot

namespace Rack
variable {P : C.Table N → Prop} (R : Rack P)

def table (X : R.cat.Ob) : C.Table N :=
  tableOf R.pt R.edge X

@[simp] lemma obj_table (X : R.cat.Ob) (i) :
    (R.table X).obj i = (R.pt i).ob X := rfl

@[simp] lemma arr_table (X : R.cat.Ob) (e) :
    (R.table X).arr e = (R.edge e).app X := rfl

lemma valid (X : R.cat.Ob) : (R.table X).Valid :=
  fun e => (R.edge e).on X

lemma property (X : R.cat.Ob) : P (R.table X) := (R.range _).mp ⟨X, rfl⟩

lemma table_injective : Function.Injective R.table := R.bij

lemma ext_ob {X Y : R.cat.Ob}
    (hp : ∀ i, (R.pt i).ob X = (R.pt i).ob Y)
    (he : ∀ e, (R.edge e).app X = (R.edge e).app Y) : X = Y :=
  R.table_injective (Table.ext (funext hp) (funext he))

lemma exists_ob {T} (h : P T) : ∃ X, R.table X = T := (R.range _).mpr h

def liftOb (T : C.Table N) : R.cat.Ob := by
  classical
  exact if h : P T then (R.exists_ob h).choose else 0

lemma table_liftOb {T : C.Table N} (h : P T) : R.table (R.liftOb T) = T := by
  rw [liftOb, dite_eq_left h]
  exact (R.exists_ob h).choose_spec

@[simp] lemma liftOb_table (X : R.cat.Ob) : R.liftOb (R.table X) = X :=
  R.table_injective (R.table_liftOb (R.property X))

def raw (f : R.cat.Arr) (i : N.V) : C.Arr :=
  (R.pt i).arr f

@[simp] lemma raw_apply (f : R.cat.Arr) (i) :
    R.raw f i = (R.pt i).arr f := rfl

lemma isHom_raw (f : R.cat.Arr) :
    (R.table f.src).IsHom (R.table f.tgt) (R.raw f) where
  on i := ⟨(R.pt i).src_arr f, (R.pt i).tgt_arr f⟩
  comm e := (R.edge e).natural' f
    (Map.Total.all _) (Map.Total.all _)

lemma isHom_raw_of_on {X Y : R.cat.Ob} {f : R.cat.Arr} (h : f :ₒ X ⟶ Y) :
    (R.table X).IsHom (R.table Y) (R.raw f) := by
  rw [← h.src, ← h.tgt]
  exact R.isHom_raw f

lemma exists_arr {X Y : R.cat.Ob} {f : N.V → C.Arr}
    (h : (R.table X).IsHom (R.table Y) f) :
    ∃ g, (g :ₒ X ⟶ Y) ∧ R.raw g = f :=
  (R.full h).imp fun _ ⟨h₁, h₂⟩ => ⟨h₁, funext h₂⟩

def liftArr (X Y : R.cat.Ob) (f : N.V → C.Arr) : R.cat.Arr := by
  classical
  exact if h : (R.table X).IsHom (R.table Y) f then
    (R.exists_arr h).choose else X.zero Y

lemma on_liftArr (X Y : R.cat.Ob) (f : N.V → C.Arr) :
    R.liftArr X Y f :ₒ X ⟶ Y := by
  unfold liftArr
  split
  · rename_i h
    exact (R.exists_arr h).choose_spec.left
  · exact ⟨rfl, rfl⟩

@[simp] lemma src_liftArr (X Y : R.cat.Ob) (f : N.V → C.Arr) :
    (R.liftArr X Y f).src = X := (R.on_liftArr ..).src

@[simp] lemma tgt_liftArr (X Y : R.cat.Ob) (f : N.V → C.Arr) :
    (R.liftArr X Y f).tgt = Y := (R.on_liftArr ..).tgt

lemma raw_liftArr {X Y : R.cat.Ob} {f : N.V → C.Arr}
    (h : (R.table X).IsHom (R.table Y) f) :
    R.raw (R.liftArr X Y f) = f := by
  rw [liftArr, dite_eq_left h]
  exact (R.exists_arr h).choose_spec.right

lemma arr_liftArr {X Y : R.cat.Ob} {f : N.V → C.Arr}
    (h : (R.table X).IsHom (R.table Y) f) (i) :
    (R.pt i).arr (R.liftArr X Y f) = f i :=
  congrFun (R.raw_liftArr h) i

lemma liftArr_raw {X Y : R.cat.Ob} {f : R.cat.Arr} (h : f :ₒ X ⟶ Y) :
    R.liftArr X Y (R.raw f) = f := by
  rw [← h.src, ← h.tgt]
  exact R.faithful (R.on_liftArr ..) (R.arr_liftArr (R.isHom_raw f))

end Rack

end OAI.NumberTheory.BSD.RADCOM.Sheet
