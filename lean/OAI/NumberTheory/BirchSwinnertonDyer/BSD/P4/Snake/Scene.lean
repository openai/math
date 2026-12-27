module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.Data.Finset.Sort


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

/-- All pairs, including inactive edges. -/
abbrev Edge (ι : Type*) := ι × ι

/-- Edges with distinct tails. When cuts are supported on increasing
edges these are forests up to inactive edges. -/
def Forest {ι : Type*} (F : List (Edge ι)) : Prop :=
  (F.map Prod.fst).Nodup

/-- External forest for steps with tails in `K`. -/
structure Outside {ι : Type*} (K : Finset ι) (F : List (Edge ι)) : Prop where
  forest : Forest F
  avoids : ∀ e ∈ F, e.1 ∉ K

variable {ι : Type*} {K L : Finset ι} {F G R : List (Edge ι)} {e x y z : Edge ι}

@[simp] lemma forest_nil : Forest ([] : List (Edge ι)) := List.nodup_nil

@[simp] lemma forest_cons :
    Forest (e :: F) ↔ (∀ f ∈ F, f.1 ≠ e.1) ∧ Forest F := by
  simp only [Forest, List.map_cons, List.nodup_cons, List.mem_map, not_exists,
    not_and, ne_eq]

@[simp] lemma Outside.nil : Outside K [] := ⟨forest_nil, by simp⟩

@[simp] lemma outside_singleton : Outside K [e] ↔ e.1 ∉ K := by
  refine ⟨fun h => h.avoids _ (by simp), fun h => ⟨by simp, ?_⟩⟩
  simpa

lemma Outside.mono (h : Outside L F) (s : K ⊆ L) : Outside K F :=
  ⟨h.forest, fun e he hk => h.avoids e he (s hk)⟩

lemma Outside.append (h : Outside K F) (g : Forest G) (t : ∀ e ∈ G, e.1 ∈ K) :
    Forest (G ++ F) := by
  rw [Forest, List.map_append, List.nodup_append]
  refine ⟨g, h.forest, ?_⟩
  intro a ha b hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
  exact fun heq => h.avoids f hf (heq ▸ t e he)

/-- Star ending in `j`. -/
def arms [LinearOrder ι] (K : Finset ι) (j : ι) : List (Edge ι) :=
  K.sort.map fun i => (i, j)

section
variable [LinearOrder ι] {j : ι}

@[simp] lemma mem_arms :
    e ∈ arms K j ↔ e.1 ∈ K ∧ e.2 = j := by
  cases e; simp [arms, eq_comm]

lemma forest_arms (K : Finset ι) (j : ι) : Forest (arms K j) := by
  simp [Forest, arms, Function.comp_def]

lemma Outside.arms_append (h : Outside K F) (j : ι) :
    Forest (arms K j ++ F) :=
  h.append (forest_arms _ _) fun _ he => (mem_arms.mp he).1

end

/-- Scene of cuts indexed by edges. The guard rule `guard x y z` means
that imposing edges `x` and `y` makes edge `z` redundant. -/
structure Scene (ι T : Type*) [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] where
  cut : Edge ι → Cut T
  slice : Edge ι → ℕ → Cut T
  full (e : Edge ι) {n : ℕ} (h : 0 < n) : n • slice e n = cut e
  guard : Edge ι → Edge ι → Edge ι → Prop

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] (S : Scene ι T)

namespace Scene

def cuts (F : List (Edge ι)) := F.map S.cut

/-- Total star divisor. -/
def div [LinearOrder ι] (K : Finset ι) (j : ι) : Cut T :=
  (S.cuts (arms K j)).sum

/-- Edge entailed by `F`. -/
inductive Entails (F : List (Edge ι)) : Edge ι → Prop
  | mem {e : Edge ι} : e ∈ F → Entails F e
  | guard {x y z : Edge ι} : S.guard x y z → Entails F x → Entails F y → Entails F z

/-- `G` is already imposed after `F`. -/
def Covers (F G : List (Edge ι)) : Prop := ∀ e ∈ G, S.Entails F e

namespace Covers
variable {S}

lemma subset (h : G ⊆ F) : S.Covers F G := fun _ he => .mem (h he)

@[simp] lemma refl : S.Covers F F := subset fun _ => id

@[simp] lemma nil : S.Covers F [] := subset (List.nil_subset _)

lemma entail (h : S.Covers F G) (g : S.Entails G e) : S.Entails F e := by
  induction g with
  | mem he => exact h _ he
  | guard hg _ _ ix iy => exact .guard hg ix iy

lemma trans (h : S.Covers F G) (g : S.Covers G R) : S.Covers F R :=
  fun _ he => h.entail (g _ he)

lemma mem (h : e ∈ F) : S.Covers F [e] :=
  subset (by intro f hf; obtain rfl := List.mem_singleton.mp hf; exact h)

lemma head : S.Covers (e :: F) [e] := mem (List.mem_cons_self ..)

lemma tail : S.Covers (e :: F) F := subset fun _ he => List.mem_cons_of_mem _ he

lemma ent (h : S.Covers F [e]) : S.Entails F e :=
  h _ (List.mem_singleton_self _)

lemma cons (h : S.Covers F [e]) (g : S.Covers F G) : S.Covers F (e :: G) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hg
  · exact h.ent
  · exact g _ hg

lemma guard (g : S.guard x y z) (hx : S.Covers F [x]) (hy : S.Covers F [y]) :
    S.Covers F [z] := by
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  exact .guard g hx.ent hy.ent

end Covers

end Scene

/-- Twist of a diagram. -/
def tw (X : T ⥤ C) (d : T) : T ⥤ C :=
  Sat.translate d ⋙ X

/-- Twisted map. -/
def twMap {X Y : T ⥤ C} (f : X ⟶ Y) (d : T) : tw X d ⟶ tw Y d :=
  Functor.whiskerLeft (Sat.translate d) f

/-- Multiplication from a down twist. -/
def inMul (X : T ⥤ C) (p : Cut T) : tw X (-(p : T)) ⟶ X where
  app t := X.map (homOfLE <| add_le_of_nonpos_right (neg_nonpos.mpr p.2))
  naturality _ _ f := by
    dsimp [tw]
    erw [← X.map_comp, ← X.map_comp]
    rfl

/-- Multiplication into an up twist. -/
def outMul (X : T ⥤ C) (p : Cut T) : X ⟶ tw X p where
  app t := X.map (homOfLE <| le_add_of_nonneg_right p.2)
  naturality _ _ f := by
    dsimp [tw]
    erw [← X.map_comp, ← X.map_comp]
    rfl

/-- Primitive regularity assumptions on a cell. -/
structure CellCond (X : T ⥤ C) : Prop where
  regular {F : List (Edge ι)} : Forest F → QSlot.Regular X (S.cuts F)
  margin {x y z : Edge ι} (g : S.guard x y z) {n : ℕ} (hn : 0 < n) :
    QSlot.Killed (QSlot X [S.slice x n, S.slice y n]) (S.slice z (3*n))

/-- Bundle property. -/
inductive Good : (T ⥤ C) → Prop
  | zero {X} (h : IsZero X) : Good X
  | cell {X} (h : CellCond S X) : Good X
  | ext {X Y Z} {i : X ⟶ Y} {p : Y ⟶ Z} (s : IsSES i p)
      (x : Good X) (z : Good Z) : Good Y
  | twist {X} (x : Good X) (d : T) : Good (tw X d)

/-- A diagram with the bundle property. -/
structure Bundle (C : Type*) [Category* C] [Abelian C] where
  obj : T ⥤ C
  good : Good S obj

variable {S}

namespace Bundle

instance : Zero (Bundle S C) := ⟨⟨0, .zero (isZero_zero _)⟩⟩

lemma zero_obj : (0 : Bundle S C).obj = 0 := rfl

def twist (X : Bundle S C) (d : T) : Bundle S C :=
  ⟨tw X.obj d, .twist X.good d⟩

/-- Simultaneous restriction (ordinary slot). -/
def slot (X : Bundle S C) (F : List (Edge ι)) : T ⥤ C :=
  QSlot X.obj (S.cuts F)

lemma slot_nil (X : Bundle S C) : X.slot [] = X.obj := rfl

/-- Projection. -/
def π (X : Bundle S C) (F : List (Edge ι)) : X.obj ⟶ X.slot F :=
  QSlot.π X.obj (S.cuts F)

instance (X : Bundle S C) (F : List (Edge ι)) : Epi (X.π F) :=
  QSlot.epi_π X.obj _

end Bundle

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
