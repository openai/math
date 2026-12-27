module

public import OAI.NumberTheory.BirchSwinnertonDyer.NProd

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoxSector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankDefs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P5
open P3.Stars P4 P4.Slice.Test
open Depth Depth.RankCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

class SharpRank (C : Type*) [Category* C] [Preadditive C] [RankCat C] [Price C] : Prop where
  shrink {X Y : C} (f : X ⟶ Y) : CanShrink f (rk f)

namespace Rack
variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]
variable {β : ℝ}

section
variable {r : Rack} {M : Type} {W : M → Window}

namespace Test

structure Critical (a b : Test r) (β : ℝ) : Prop extends a.Sprout b where
  mass : ∀ j ∈ b.face, j ∉ a.face → (b.wind j).mass = β

structure Broad (a b : Test r) (β : ℝ) : Prop extends a.Sprout b where
  mass : ∀ j ∈ b.face, j ∉ a.face → β ≤ (b.wind j).mass

variable {a b : Test r} {j : ℝ}

lemma Critical.broad (h : a.Critical b β) : a.Broad b β :=
  ⟨h.toSprout, fun i hi ni => (h.mass i hi ni).ge⟩

lemma critical_of_graft (h : a.Graft b j) (e : (b.wind j).mass = β) :
    a.Critical b β :=
  ⟨sprout_of_graft h, fun _ hi ni => by
    rwa [(Finset.mem_insert.mp (h.face ▸ hi)).resolve_right ni]⟩

lemma broad_of_graft (h : a.Graft b j) (e : β ≤ (b.wind j).mass) :
    a.Broad b β :=
  ⟨sprout_of_graft h, fun _ hi ni => by
    rwa [(Finset.mem_insert.mp (h.face ▸ hi)).resolve_right ni]⟩

end Test

structure CubeRack (β : ℝ) (X : Pond r.domain W C) : Prop where
  pos : 0 < β
  laws : X.Laws
  split : X.Split
  critical {a b : Test r} (h : a.Critical b β) : IsIso (X.arr h.le)
  leafMass {a b : Test r} {j} (h : a.Graft b j) {s} (hs : IsSector a.face s) :
    rk (X.cut b s) = rk (X.cut a s) * ((b.wind j).mass / β)

namespace CubeRack
variable {X : Pond r.domain W C} {a b : Test r}

/-- Use critical inverse. -/
def undo (x : CubeRack β X) (h : a.Critical b β) : X.obj b ⟶ X.obj a :=
  have := x.critical h
  inv (X.arr h.le)

@[reassoc (attr := simp)]
lemma undo_arr (x : CubeRack β X) (h : a.Critical b β) :
    x.undo h ≫ X.arr h.le = 𝟙 _ :=
  have := x.critical h
  IsIso.inv_hom_id _

@[reassoc (attr := simp)]
lemma arr_undo (x : CubeRack β X) (h : a.Critical b β) :
    X.arr h.le ≫ x.undo h = 𝟙 _ :=
  have := x.critical h
  IsIso.hom_inv_id _

end CubeRack

/-! ### Additional removals (for parallel layers) -/

/-- A controlled mass gap; think of t as roughly T. -/
def Bubbles (β t : ℝ) (w : Window) : Prop :=
  β * (1 + (pace t)⁻¹ ^ 2) ≤ w.mass

lemma Bubbles.gap {w : Window} {t : ℝ} (h : Bubbles β t w) (pos : 0 < β) :
    β < w.mass := by
  have p := pace_pos t
  exact (lt_mul_of_one_lt_right pos (lt_add_of_pos_right _ (by positivity : 0 < (pace t)⁻¹ ^ 2))).trans_le h

@[ext] structure Spring (β : ℝ) where
  w : Window
  gap : β < w.mass

namespace Spring

/-- Ticket for direct removal. -/
def atRoot (v : Spring β) (r : Rack) (j : ℝ) : Ticket (Spring β) := ⟨j,v,r.center,.all⟩

lemma ok (v : Spring β) {a : Test r} {j} (l : a.Leaf j) (le : v.w ≤ a.wind j) :
    (v.atRoot r j).Ok Spring.w a :=
  ⟨l,a.root_mem,(Test.leaf_iff.mp l).2.symm,fun _ => le,fun h => (h rfl).elim⟩

end Spring

/-- An extension to spring labels. -/
structure Aquifer (β : ℝ) (X : Pond r.domain W C) where
  cube : CubeRack β X
  gap (m) : β < (W m).mass
  remove (v : Spring β) {a b : Test r} {j i} :
    a.Cover b j i v.w → (X.obj b ⟶ X.obj a)
  extends_old (m) {a b : Test r} {j i} (h : a.Cover b j i (W m)) :
    remove ⟨W m,gap m⟩ h = X.remove m h
  law : Pond.Laws (W := Spring.w (β := β)) ⟨X.toSlice,remove⟩

variable {X : Pond r.domain W C}

namespace Aquifer

variable (q : Aquifer β X)

abbrev pond : Pond r.domain (Spring.w (β:=β)) C := ⟨X.toSlice,q.remove⟩

lemma laws : q.pond.Laws := q.law

lemma larger : CubeRack β q.pond :=
  ⟨q.cube.pos,q.laws,q.cube.split,q.cube.critical,q.cube.leafMass⟩

end Aquifer

variable {J : Type}

structure Harvest (a : Test r) (j : J → ℝ) : Prop where
  leaf (i) : a.Leaf (j i)
  inj : Function.Injective j

/-- Full-window direct removals on a set of leaves. -/
structure Jets (t : ℝ) (a : Test r) (j : J → ℝ)
    (v : J → Spring β) : Prop extends Harvest a j where
  eq (i) : (v i).w = a.wind (j i)
  bubbles (i) : Bubbles β t (v i).w

variable {t : ℝ} {a : Test r} {j : J → ℝ} {v : J → Spring β}

lemma Jets.ok (z : Jets t a j v) (i) :
    ((v i).atRoot r (j i)).Ok Spring.w a :=
  Spring.ok _ (z.leaf i) (z.eq i).le

def Aquifer.flush (q : Aquifer β X) [Fintype J] (z : Jets t a j v) : End (X.obj a) :=
  nprod (M := End (X.obj a)) Finset.univ fun i => Ticket.reset q.pond (z.ok i)

end

variable {I J : Type} {u : I → ℝ}
variable {r : I → Rack} {M : I → Type} {W : ∀ i, M i → Window}
variable {a b : ∀ i, Test (r i)}

section
variable [Price C]

structure Quick (u : I → ℝ) (β : ℝ) (X : ∀ i, Pond (r i).domain (W i) C) : Prop where
  cube (i) : CubeRack β (X i)
  rank_id {a : ∀ i, Test (r i)} (ha : Fit u a) :
    ExpLin u (fun i => rk (𝟙 ((X i).obj (a i))))
  subQ_arr {a b : ∀ i, Test (r i)} (ha : Fit u a) (hb : Fit u b) (h : ∀ i, a i ≤ b i) :
    SubQ u (fun i => (X i).arr (h i))
  subQ_undo {a b : ∀ i, Test (r i)} (ha : Fit u a) (hb : Fit u b)
      (h : ∀ i, (a i).Critical (b i) β) :
    SubQ u (fun i => (cube i).undo (h i))
  subQ_lift {a b : ∀ i, Test (r i)} (ha : Fit u a) (hb : Fit u b)
      (h : ∀ i, (a i).Shrink (b i)) :
    ∃ f, SubQ u f ∧ ∀ i, f i ≫ (X i).arr (h i).le = 𝟙 _
  subQ_box {a : ∀ i, Test (r i)} (ha : Fit u a)
      {c : I → ℝ} {s : I → Set (ℝ → ℝ)} (hs : ∀ i, BoxSector (a i).face (c i) (s i)) :
    SubQ u (fun i => (X i).cut (a i) (s i))
  cheap_sparse {a b : ∀ i, Test (r i)} (ha : Fit u a) (hb : Fit u b)
      (h : ∀ i, (a i).Sparse (b i)) :
    Cheap u (fun i => (X i).arr (h i).le)
  cheap_lift {a b : ∀ i, Test (r i)} (ha : Fit u a) (hb : Fit u b)
      (h : ∀ i, (a i).Shrink (b i)) (hs : ∀ i, (a i).Sparse (b i)) :
    ∃ f, Cheap u f ∧ ∀ i, f i ≫ (X i).arr (h i).le = 𝟙 _
  cheap_remove {a b : ∀ i, Test (r i)} (ha : Fit u a) (hb : Fit u b)
      (m : ∀ i, M i) {j k : I → ℝ} (h : ∀ i, (a i).Cover (b i) (j i) (k i) (W i (m i))) :
    Cheap u (fun i => (X i).remove (m i) (h i))
  cheap_interval {a : ∀ i, Test (r i)} (ha : Fit u a) {j k : I → ℝ}
      (hj : ∀ i, j i ∈ (a i).face) (hk : ∀ i, k i ∈ (a i).face)
      {s : I → Set ℝ} (hs : ∀ i, (s i).OrdConnected) :
    Cheap u (fun i => (X i).cut (a i) {t | t (j i) - t (k i) ∈ s i})
  cheap_undo {a b : ∀ i, Test (r i)} (ha : Fit u a) (hb : Fit u b)
      (h : ∀ i, (a i).Critical (b i) β) (hs : ∀ i, (a i).Sparse (b i)) :
    Cheap u (fun i => (cube i).undo (h i))

variable {X : ∀ i, Pond (r i).domain (W i) C}

/-- Subquadratic price for direct layers, in the reset formulation. -/
def Irrigated (u : I → ℝ) (q : ∀ i, Aquifer β (X i)) : Prop :=
  ∀ {J : I → Type} [∀ i, Fintype (J i)]
    {a : ∀ i, Test (r i)} {j : ∀ i, J i → ℝ} {v : ∀ i, J i → Spring β},
    Fit u a → (z : ∀ i, Jets (u i) (a i) (j i) (v i)) →
      SubQ u (fun i => (q i).flush (z i))

/-- Uniformly quick, with direct layers. -/
structure Rapid (u : I → ℝ) (β : ℝ) (X : ∀ i, Pond (r i).domain (W i) C) where
  aq (i) : Aquifer β (X i)
  quick {J : Type} (f : J → I) : Quick (u ∘ f) β (fun j => X (f j))
  irrigated {J : Type} (f : J → I) : Irrigated (u ∘ f) (fun j => aq (f j))

abbrev Rapid.comp (h : Rapid u β X) (f : J → I) :
    Rapid (u ∘ f) β (fun j => X (f j)) :=
  ⟨fun j => h.aq (f j),fun g => h.quick (f ∘ g),fun g => h.irrigated (f ∘ g)⟩

lemma Rapid.here (h : Rapid u β X) : Quick u β X := h.quick id

lemma Rapid.direct (h : Rapid u β X) : Irrigated u h.aq := h.irrigated id

end

/-! ### Near-critical removals -/

namespace Ticket
section
variable {r : Rack} {M : Type}

/-- One bin, with a narrowing window on the removed leaf,
and a new gate for witnessing coverage there. -/
structure Bin where
  interval : Set ℝ
  w : Window
  gate : Gate

structure Bins where
  n : ℕ
  bin : Fin n → Bin

def regate (t : Ticket M) (g : Gate) : Ticket M := {t with gate := g}

structure Bin.Good (b : Bin) (β u : ℝ) (t : Ticket M) (W : M → Window)
    (a : Test r) : Prop where
  ord : b.interval.OrdConnected
  old : b.interval ⊆ t.gate.interval
  new : b.interval ⊆ b.gate.interval
  bubbles : Bubbles β u b.w
  le : b.w ≤ a.wind t.j
  ok : (t.regate b.gate).Ok W (a.small t.j b.w le)

structure Bins.Good (s : Bins) (β u : ℝ) (t : Ticket M) (W : M → Window)
    (a : Test r) : Prop where
  good (k) : (s.bin k).Good β u t W a
  disjoint : Pairwise (fun k l => Disjoint (s.bin k).interval (s.bin l).interval)
  cover : ∀ x ∈ a.times, x ∈ t.region r → ∃ k, time r t.i x ∈ (s.bin k).interval

def Bins.Children (parent child : Bins) : Prop :=
  ∀ k, ∃ l, (child.bin k).interval ⊆ (parent.bin l).interval ∧
    (child.bin k).w ≤ (parent.bin l).w

end

end Ticket
end Rack
end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
