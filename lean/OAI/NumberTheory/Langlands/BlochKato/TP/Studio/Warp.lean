module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vertical
public import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain

/-!
# Towers of fabrics and their complexes in towers

A warp has a fabric at each precision, with vertical maps down.
Therefore slots, sections and their incidence maps all promote to
towers. Flatness on w implies flatness on regular finite slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function DC Tower LiftChain

structure Warp (R D : Type) [Ring R] [PartialOrder D] where
  F : ℕ → Fabric R D
  down : ∀ {m n}, m ≤ n → ((F n).A ⟶d (F m).A)
  goes : ∀ {m n} (h : m ≤ n), (F n).Goes (F m) (down h)
  down_self : ∀ n (x : (F n).A), (down le_rfl).f x = x
  down_down : ∀ {l m n} (h : l ≤ m) (k : m ≤ n) x,
    (down h).f ((down k).f x) = (down (h.trans k)).f x

namespace Warp

variable {R D : Type} [Ring R] [PartialOrder D] (X : Warp R D)

@[instance_reducible]
def A : LiftChain R where
  X n := (X.F n).A
  down := X.down
  down_self := X.down_self
  down_down := X.down_down

@[instance_reducible]
def w (d : D) : LiftChain R where
  X n := ((X.F n).w d).cx
  down h := (X.goes h).atW d
  down_self n x := Subtype.ext (X.down_self n x.1)
  down_down h k x := Subtype.ext (X.down_down h k x.1)

def Flat (p : ℕ) : Prop := ∀ d, (X.w d).Flat p

def wincl (d : D) : X.w d ⟶l X.A where
  f n := ((X.F n).w d).incl
  down_f _ _ := rfl

def wle {d e} (h : d ≤ e) : X.w d ⟶l X.w e where
  f n := DC.Sub.inclusion ((X.F n).mono h)
  down_f _ _ := rfl

def Wsub (d : D) : X.A.all.Sub where
  space n := (X.F n).W d
  down_mem h _ hx := ⟨X.goes h d hx.1, ((X.down h).cycles 0 ⟨_,hx.2⟩).property⟩

abbrev W (d : D) : Tower R := (X.Wsub d).obj

def Wle {d e} (h : d ≤ e) : X.W d ⟶t X.W e where
  f n := Submodule.inclusion ((X.F n).W_mono h)
  down_f _ _ := rfl

def Wcycles (d : D) : X.W d ⟶t (X.w d).cycles 0 where
  f n := ((X.F n).Wcycles d).toLinearMap
  down_f _ _ := rfl

lemma Wcycles_bijective (d : D) (n) : Bijective ((X.Wcycles d).f n) :=
  ((X.F n).Wcycles d).bijective

variable [AddCommGroup D]

@[instance_reducible]
def slot (K : Set D) (d : D) : LiftChain R where
  X n := (X.F n).slot K d
  down h := (X.goes h).map K d
  down_self n x := by
    obtain ⟨x,rfl⟩ := (X.F n).rf_surj K d x
    rw [Fabric.Goes.map_rf]
    exact congrArg _ ((X.w d).down_self n x)
  down_down h k x := by
    obtain ⟨x,rfl⟩ := (X.F _).rf_surj K d x
    rw [Fabric.Goes.map_rf, Fabric.Goes.map_rf, Fabric.Goes.map_rf]
    exact congrArg _ ((X.w d).down_down h k x)

abbrev sections (K : Set D) (d : D) := (X.slot K d).cycles 0

def rf (K : Set D) (d : D) : X.w d ⟶l X.slot K d where
  f n := (X.F n).rf K d
  down_f _ _ := rfl

def castW (K : Set D) (d : D) : X.W d ⟶t X.sections K d :=
  ((X.rf K d).cycles 0).comp (X.Wcycles d)

variable {K L : Set D} {d e : D}

def «to» (h : ∀ n, (X.F n).To K d L e) : X.slot K d ⟶l X.slot L e where
  f n := (h n).map
  down_f a x := (X.goes a).map_to _ _ x

def res (h : K ⊆ L) (d) : X.slot K d ⟶l X.slot L d where
  f n := (X.F n).res h d
  down_f a x := (X.goes a).map_res _ _ x

def cut (K c d) : X.slot K d ⟶l X.slot (insert c K) d :=
  X.res (Set.subset_insert ..) d

variable [IsOrderedAddMonoid D]

def up (K) (h : d ≤ e) : X.slot K d ⟶l X.slot K e where
  f n := (X.F n).up K h
  down_f a x := (X.goes a).map_up _ _ x

variable {X} {p : ℕ}

lemma flat_slot_insert {c : D} (hc : ∀ n, (X.F n).Monic K c)
    (h : ∀ d, (X.slot K d).Flat p) (d) :
    (X.slot (insert c K) d).Flat p :=
  flat_right (X.up K (sub_le_self d (hc 0).nonneg)).all (X.cut K c d).all
    (fun n => (hc n).ses d) (h _) (h _)

lemma Flat.slot (h : X.Flat p) (fin : K.Finite) (reg : ∀ n, (X.F n).Reg K) (d : D) :
    (X.slot K d).Flat p := by
  induction K, fin using Set.Finite.induction_on generalizing d with
  | empty =>
    exact flat_of_bijective (X.rf ∅ d).all (fun n => (X.F n).rf_empty_bij d) (h d)
  | @insert c K hc _ ih =>
    exact flat_slot_insert (fun n => (reg n).monic hc)
      (ih (fun n => (reg n).subset (Set.subset_insert ..))) d

omit [AddCommGroup D] [IsOrderedAddMonoid D] in
lemma Flat.W_budget (h : X.Flat p) (d) : (X.W d).Budget p :=
  budget_of_bijective' _ (X.Wcycles_bijective d) ((h d).cycles_budget 0)

omit [AddCommGroup D] [IsOrderedAddMonoid D] in
lemma Flat.W_flat (h : X.Flat p) (hv : ((X.F 1).w d).cx.Van 1) : (X.W d).Flat p :=
  flat_of_bijective' _ (X.Wcycles_bijective d) ((h d).cycles_flat 0 hv)

end Warp
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
