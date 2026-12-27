module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Pair
public import Mathlib.Data.Finset.Max

/-!
# Positive and negative tuple systems

Systems `PosSys S C K`, `NegSys S C K`, optional cap (a last vertex),
and solutions (`Sol`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι : Type*} [LinearOrder ι]

/-- Adjoining the last vertex. -/
structure Snoc (K L : Finset ι) (j : ι) : Prop where
  eq : L = insert j K
  lt {i} : i ∈ K → i < j

namespace Snoc

variable {K L K' : Finset ι} {i j j' : ι}

lemma sub (h : Snoc K L j) : K ⊆ L := h.eq ▸ Finset.subset_insert _ _

lemma mem (h : Snoc K L j) : j ∈ L := h.eq ▸ Finset.mem_insert_self ..

lemma not_mem (h : Snoc K L j) : j ∉ K := fun hj => lt_irrefl j (h.lt hj)

lemma cases (h : Snoc K L j) (hi : i ∈ L) : i ∈ K ∨ i = j := by
  rw [h.eq] at hi
  exact (Finset.mem_insert.mp hi).symm

lemma le (h : Snoc K L j) (hi : i ∈ L) : i ≤ j :=
  (h.cases hi).elim (fun hk => (h.lt hk).le) le_of_eq

lemma erase (h : Snoc K L j) : L.erase j = K := by
  rw [h.eq, Finset.erase_insert h.not_mem]

lemma unique (h : Snoc K L j) (h' : Snoc K' L j') : K = K' ∧ j = j' := by
  obtain rfl := le_antisymm (h'.le h.mem) (h.le h'.mem)
  rw [← h.erase, ← h'.erase]
  exact ⟨rfl, rfl⟩

lemma card_lt (h : Snoc K L j) : K.card < L.card := by
  rw [h.eq, Finset.card_insert_of_notMem h.not_mem]
  exact Nat.lt_succ_self _

lemma exists_of_ne (h : L ≠ ∅) : ∃ K j, Snoc K L j := by
  let j := L.max' (Finset.nonempty_iff_ne_empty.mpr h)
  exact ⟨L.erase j, j, (Finset.insert_erase (Finset.max'_mem ..)).symm, fun hi =>
    lt_of_le_of_ne (Finset.le_max' L _ (Finset.mem_of_mem_erase hi)) (Finset.mem_erase.mp hi).1⟩

@[elab_as_elim]
lemma induction {P : Finset ι → Prop} (L : Finset ι) (empty : P ∅)
    (step : ∀ K L j, Snoc K L j → P K → P L) : P L := by
  induction L using (measure (fun L : Finset ι => L.card)).wf.induction with
  | h L ih =>
    by_cases hl : L = ∅
    · exact hl ▸ empty
    · obtain ⟨K, j, s⟩ := exists_of_ne hl
      exact step K L j s (ih K s.card_lt)

end Snoc

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Triangular list. -/
def Scene.Tri (S : Scene ι T) (K : Finset ι) :=
  ∀ ⦃i j k⦄, i ∈ K → j ∈ K → k ∈ K → i < j → j < k →
    S.guard (i, k) (j, k) (i, j)

lemma Scene.Tri.sub {S : Scene ι T} {K L} (t : S.Tri K) (s : L ⊆ K) : S.Tri L :=
  fun _ _ _ hi hj hk => t (s hi) (s hj) (s hk)

/-- Positive system on `K`. -/
structure PosSys (S : Scene ι T) (C : Type*) [Category* C] [Abelian C] (K : Finset ι) where
  v {i} (hi : i ∈ K) : Bundle S C
  t {i j} (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) : On [(i, j)] (v hi) (v hj)
  guard : S.Tri K
  tri {i j k} (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K) (ij : i < j) (jk : j < k)
    (F) (a : S.Covers F [(i, j)]) (b : S.Covers F [(j, k)]) (c : S.Covers F [(i, k)]) :
    (t hi hj ij).ar F a ≫ (t hj hk jk).ar F b = (t hi hk (ij.trans jk)).ar F c

attribute [reassoc] PosSys.tri

/-- Negative system on `K`. -/
structure NegSys (S : Scene ι T) (C : Type*) [Category* C] [Abelian C] (K : Finset ι) where
  v {i} (hi : i ∈ K) : Bundle S C
  t {i j} (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) : On [(i, j)] (v hj) (v hi)
  guard : S.Tri K
  tri {i j k} (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K) (ij : i < j) (jk : j < k)
    (F) (a : S.Covers F [(i, j)]) (b : S.Covers F [(j, k)]) (c : S.Covers F [(i, k)]) :
    (t hj hk jk).ar F b ≫ (t hi hj ij).ar F a = (t hi hk (ij.trans jk)).ar F c

attribute [reassoc] NegSys.tri

variable {C : Type*} [Category* C] [Abelian C] {S : Scene ι T} {K L : Finset ι} {j : ι}

namespace PosSys

/-- Subsystem. -/
abbrev sub (X : PosSys S C K) (s : L ⊆ K) : PosSys S C L where
  v hi := X.v (s hi)
  t hi hj := X.t (s hi) (s hj)
  guard := X.guard.sub s
  tri hi hj hk := X.tri (s hi) (s hj) (s hk)

/-- Extension to a top vertex `j`, with fiber `V`. -/
structure Cap (X : PosSys S C K) (j : ι) (V : Bundle S C) where
  t {i} (hi : i ∈ K) : On [(i, j)] (X.v hi) V
  guard {i k} (hi : i ∈ K) (hk : k ∈ K) (lt : i < k) :
    S.guard (i, j) (k, j) (i, k)
  tri {i k} (hi : i ∈ K) (hk : k ∈ K) (lt : i < k)
    (F) (a : S.Covers F [(i, k)]) (b : S.Covers F [(k, j)]) (c : S.Covers F [(i, j)]) :
    (X.t hi hk lt).ar F a ≫ (t hk).ar F b = (t hi).ar F c

attribute [reassoc] Cap.tri

abbrev cap (X : PosSys S C L) (w : Snoc K L j) : (X.sub w.sub).Cap j (X.v w.mem) where
  t hi := X.t _ _ (w.lt hi)
  guard hi hk lt := X.guard (w.sub hi) (w.sub hk) w.mem lt (w.lt hk)
  tri hi hk lt := X.tri (w.sub hi) (w.sub hk) w.mem lt (w.lt hk)

/-- Leg condition for a proposed lift on `F`. -/
def Fits (X : PosSys S C K) {Y : Bundle S C} {F}
    (a : ∀ ⦃i⦄ (hi : i ∈ K), On F Y (X.v hi)) :=
  ∀ ⦃i k⦄ (hi : i ∈ K) (hk : k ∈ K) (lt : i < k) G (g : S.Covers G F) (e : S.Covers G [(i,k)]),
    (a hi).ar G g ≫ (X.t hi hk lt).ar G e = (a hk).ar G g

structure Sol (X : PosSys S C K) where
  bundle : Bundle S C
  leg {i} (hi : i ∈ K) : On [] bundle (X.v hi)
  law {i k} (hi : i ∈ K) (hk : k ∈ K) (lt : i < k) (F) (e : S.Covers F [(i,k)]) :
    (leg hi).ar F .nil ≫ (X.t hi hk lt).ar F e = (leg hk).ar F .nil
  ext {Y : Bundle S C} {F} (out : Outside K F) {f g : Y.slot F ⟶ bundle.slot F}
    (h : ∀ ⦃i⦄ (hi : i ∈ K), f ≫ (leg hi).ar F .nil = g ≫ (leg hi).ar F .nil) :
    f = g
  exists_lift {Y : Bundle S C} {F} (out : Outside K F)
    (a : ∀ ⦃i⦄ (hi : i ∈ K), On F Y (X.v hi)) (h : X.Fits a) :
    ∃ f : On F Y bundle, ∀ ⦃i⦄ (hi : i ∈ K), f.post (leg hi) = a hi

attribute [reassoc] Sol.law

abbrev Cap.prescribe {X : PosSys S C K} {V : Bundle S C} (c : X.Cap j V) (s : X.Sol) :
    PReq K j s.bundle V where
  arm hi := (c.t hi).pre (s.leg hi)
  agree hi hk lt F ei ek := by
    have e := Scene.Covers.guard (c.guard hi hk lt) ei ek
    simp only [On.pre_ar]
    rw [← s.law hi hk lt F e, Category.assoc, c.tri _ _ lt _ e ek ei]

def Step {X : PosSys S C L} (w : Snoc K L j) (s : (X.sub w.sub).Sol) (r : X.Sol) : Prop :=
  ∃ short : On [] r.bundle s.bundle,
    (∀ ⦃i⦄ (hi : i ∈ K), short.post (s.leg hi) = r.leg (w.sub hi)) ∧
    Nonempty (PShape (S.div K j) short.hom (r.leg w.mem).hom)

structure Table (S : Scene ι T) (C : Type*) [Category* C] [Abelian C] where
  sol {K : Finset ι} (X : PosSys S C K) : X.Sol
  step {K L : Finset ι} {j : ι} (X : PosSys S C L) (w : Snoc K L j) :
    Step w (sol (X.sub w.sub)) (sol X)

end PosSys

namespace NegSys

/-- Subsystem. -/
abbrev sub (X : NegSys S C K) (s : L ⊆ K) : NegSys S C L where
  v hi := X.v (s hi)
  t hi hj := X.t (s hi) (s hj)
  guard := X.guard.sub s
  tri hi hj hk := X.tri (s hi) (s hj) (s hk)

/-- Extension to a top vertex `j`, with fiber `V`. -/
structure Cap (X : NegSys S C K) (j : ι) (V : Bundle S C) where
  t {i} (hi : i ∈ K) : On [(i, j)] V (X.v hi)
  guard {i k} (hi : i ∈ K) (hk : k ∈ K) (lt : i < k) :
    S.guard (i, j) (k, j) (i, k)
  tri {i k} (hi : i ∈ K) (hk : k ∈ K) (lt : i < k)
    (F) (a : S.Covers F [(i, k)]) (b : S.Covers F [(k, j)]) (c : S.Covers F [(i, j)]) :
    (t hk).ar F b ≫ (X.t hi hk lt).ar F a = (t hi).ar F c

attribute [reassoc] Cap.tri

abbrev cap (X : NegSys S C L) (w : Snoc K L j) : (X.sub w.sub).Cap j (X.v w.mem) where
  t hi := X.t _ _ (w.lt hi)
  guard hi hk lt := X.guard (w.sub hi) (w.sub hk) w.mem lt (w.lt hk)
  tri hi hk lt := X.tri (w.sub hi) (w.sub hk) w.mem lt (w.lt hk)

/-- Leg condition for a proposed desc on `F`. -/
def Fits (X : NegSys S C K) {Y : Bundle S C} {F}
    (a : ∀ ⦃i⦄ (hi : i ∈ K), On F (X.v hi) Y) :=
  ∀ ⦃i k⦄ (hi : i ∈ K) (hk : k ∈ K) (lt : i < k) G (g : S.Covers G F) (e : S.Covers G [(i,k)]),
    (X.t hi hk lt).ar G e ≫ (a hi).ar G g = (a hk).ar G g

structure Sol (X : NegSys S C K) where
  bundle : Bundle S C
  leg {i} (hi : i ∈ K) : On [] (X.v hi) bundle
  law {i k} (hi : i ∈ K) (hk : k ∈ K) (lt : i < k) (F) (e : S.Covers F [(i,k)]) :
    (X.t hi hk lt).ar F e ≫ (leg hi).ar F .nil = (leg hk).ar F .nil
  ext {Y : Bundle S C} {F} (out : Outside K F) {f g : bundle.slot F ⟶ Y.slot F}
    (h : ∀ ⦃i⦄ (hi : i ∈ K), (leg hi).ar F .nil ≫ f = (leg hi).ar F .nil ≫ g) :
    f = g
  exists_desc {Y : Bundle S C} {F} (out : Outside K F)
    (a : ∀ ⦃i⦄ (hi : i ∈ K), On F (X.v hi) Y) (h : X.Fits a) :
    ∃ f : On F bundle Y, ∀ ⦃i⦄ (hi : i ∈ K), f.pre (leg hi) = a hi

attribute [reassoc] Sol.law

abbrev Cap.prescribe {X : NegSys S C K} {V : Bundle S C} (c : X.Cap j V) (s : X.Sol) :
    NReq K j s.bundle V where
  arm hi := (c.t hi).post (s.leg hi)
  agree hi hk lt F ei ek := by
    have e := Scene.Covers.guard (c.guard hi hk lt) ei ek
    simp only [On.post_ar]
    rw [← s.law hi hk lt F e, ← Category.assoc, c.tri _ _ lt _ e ek ei]

def Step {X : NegSys S C L} (w : Snoc K L j) (s : (X.sub w.sub).Sol) (r : X.Sol) : Prop :=
  ∃ short : On [] s.bundle r.bundle,
    (∀ ⦃i⦄ (hi : i ∈ K), short.pre (s.leg hi) = r.leg (w.sub hi)) ∧
    Nonempty (NShape (S.div K j) short.hom (r.leg w.mem).hom)

structure Table (S : Scene ι T) (C : Type*) [Category* C] [Abelian C] where
  sol {K : Finset ι} (X : NegSys S C K) : X.Sol
  step {K L : Finset ι} {j : ι} (X : NegSys S C L) (w : Snoc K L j) :
    Step w (sol (X.sub w.sub)) (sol X)

end NegSys

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
