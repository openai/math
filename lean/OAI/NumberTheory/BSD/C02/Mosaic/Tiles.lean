module

public import OAI.NumberTheory.BSD.C02.Mosaic.Chart
public import OAI.NumberTheory.BSD.C02.Mosaic.Assign

/-!
# Mixed points on shapes

The mixed lattice for a shape is a product over the grades represented:
one row lattice per row of a maximal chart. We describe how points can
be assembled along any chart, using heterogeneous stacking. The linear
semantics allow a simple characterization by membership.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open Atom Shape

/-- A system of array lattices with linear semantics. -/
structure Tiles (F : Frame) where
  row : Atom F → Stack.{1}
  [cat (a) : (row a).HasCat]
  [lat (a I) : Lattice (row a I)]
  ctrl {a b} {I : Slots} (u : I → Move a b) : row a I → row b I
  A : Assign F
  code (a) : (row a).Code (A.V a)
  code_ctrl {a b} {I : Slots} (u : I → Move a b) (x : row a I) (w) :
    w ∈ (code b).enc (ctrl u x) ↔ (fun i => (A.mv (u i)).symm (w i)) ∈ (code a).enc x
  code_inf {a I} (x y : row a I) :
    (code a).enc (x ⊓ y) = (code a).enc x ⊓ (code a).enc y
  code_sup {a I} (x y : row a I) :
    (code a).enc (x ⊔ y) = (code a).enc x ⊔ (code a).enc y

namespace Tiles
attribute [instance] cat lat

variable {F : Frame} (T : Tiles F) {x y : Shape F}


abbrev View (C : Chart x) := ∀ i, T.row (C.atom i) (C.J i)

/-- Mixed point. -/
@[ext] structure Pt (x : Shape F) where
  view : T.View (Chart.base x)

def toBase (x : Shape F) : T.Pt x ≃ T.View (Chart.base x) :=
  ⟨Pt.view, Pt.mk, fun _ => rfl, fun _ => rfl⟩

instance : Lattice (T.Pt x) := (T.toBase x).lattice

variable {T} in
theorem Pt.le_def (u v : T.Pt x) : u ≤ v ↔ u.view ≤ v.view := Iff.rfl

variable {a b : Atom F} {I J : Slots}

@[simp] theorem code_le (x y : T.row a I) :
    (T.code a).enc x ≤ (T.code a).enc y ↔ x ≤ y := by
  rw [← inf_eq_left, ← T.code_inf, ((T.code a).inj I).eq_iff, inf_eq_left]

def space (C : Chart x) (u : T.View C) : T.A.Sub x :=
  T.A.blocks C.cover (fun i => (T.code _).enc (u i))

theorem mem_space (C : Chart x) (u : T.View C) (w) :
    w ∈ T.space C u ↔ ∀ i, T.A.run (C.e i).pr w ∈ (T.code _).enc (u i) :=
  T.A.mem_blocks ..

@[simp] theorem space_le (C : Chart x) (u v : T.View C) :
    T.space C u ≤ T.space C v ↔ u ≤ v := by
  rw [space, space, Assign.blocks_le]
  exact forall_congr' fun i => T.code_le ..

theorem space_inf (C : Chart x) (u v : T.View C) :
    T.space C (u ⊓ v) = T.space C u ⊓ T.space C v := by
  simp only [space, Pi.inf_apply, T.code_inf, Assign.blocks_inf]

theorem space_sup (C : Chart x) (u v : T.View C) :
    T.space C (u ⊔ v) = T.space C u ⊔ T.space C v := by
  simp only [space, Pi.sup_apply, T.code_sup, Assign.blocks_sup]

def enc (p : T.Pt x) : T.A.Sub x :=
  T.space (Chart.base x) p.view

@[simp] theorem enc_le (p q : T.Pt x) : T.enc p ≤ T.enc q ↔ p ≤ q :=
  T.space_le ..

@[simp] theorem enc_eq (p q : T.Pt x) : T.enc p = T.enc q ↔ p = q := by
  rw [le_antisymm_iff, T.enc_le, T.enc_le, ← le_antisymm_iff]

theorem enc_injective : Function.Injective (T.enc (x:=x)) :=
  fun _ _ h => (T.enc_eq ..).mp h

@[simp] theorem enc_inf (p q : T.Pt x) :
    T.enc (p ⊓ q) = T.enc p ⊓ T.enc q := T.space_inf ..

@[simp] theorem enc_sup (p q : T.Pt x) :
    T.enc (p ⊔ q) = T.enc p ⊔ T.enc q := T.space_sup ..

variable {C D : Chart x}

/-- Group a finer chart to get rows for a coarser one. -/
def group (G : C.Group D) (u : T.View C) : T.View D :=
  fun i => (T.row (D.atom i)).cat (G.sub i)
    (fun j => T.ctrl (G.piece i j).mv (u (G.pick i j)))

theorem mem_group (G : C.Group D) (u : T.View C) (i w) :
    w ∈ (T.code _).enc (T.group G u i) ↔
    ∀ j, T.A.run (G.piece i j).pr w ∈ (T.code _).enc (u (G.pick i j)) := by
  rw [group, Stack.Code.cat]
  refine forall_congr' fun j => ?_
  rw [T.code_ctrl]
  rw [show T.A.run (G.piece i j).pr w = _ from funext (T.A.run_pr _ _)]
  rfl

theorem space_group (G : C.Group D) (u : T.View C) :
    T.space D (T.group G u) = T.space C u := by
  ext w
  simp only [T.mem_space, T.mem_group, ← Assign.run_seq, ← Inc.pr_trans, G.square]
  constructor
  · intro h k
    obtain ⟨i,j,rfl⟩ := G.all k
    exact h i j
  · exact fun h i j => h _

/-- Assemble a point from any chart. -/
def join (C : Chart x) (u : T.View C) : T.Pt x :=
  ⟨T.group C.group u⟩

theorem enc_join (C : Chart x) (u : T.View C) :
    T.enc (T.join C u) = T.space C u := T.space_group _ _

theorem mem_join (C : Chart x) (u : T.View C) (w) :
    w ∈ T.enc (T.join C u) ↔ ∀ i, T.A.run (C.e i).pr w ∈ (T.code _).enc (u i) := by
  rw [T.enc_join, T.mem_space]

@[simp] theorem join_group (G : C.Group D) (u : T.View C) :
    T.join D (T.group G u) = T.join C u := by
  apply T.enc_injective
  rw [T.enc_join, T.enc_join, T.space_group]

@[simp] theorem join_base (u : T.View (Chart.base x)) :
    T.join (Chart.base x) u = ⟨u⟩ :=
  T.enc_injective (T.enc_join ..)

@[simp] theorem join_le (C : Chart x) (u v : T.View C) :
    T.join C u ≤ T.join C v ↔ u ≤ v := by
  rw [← T.enc_le, T.enc_join, T.enc_join, T.space_le]

theorem join_injective (C : Chart x) : Function.Injective (T.join C) := by
  intro u v h
  rwa [le_antisymm_iff, ← T.join_le, ← T.join_le, ← le_antisymm_iff]

theorem join_inf (C : Chart x) (u v : T.View C) :
    T.join C (u ⊓ v) = T.join C u ⊓ T.join C v := by
  apply T.enc_injective
  rw [T.enc_join, T.enc_inf, T.enc_join, T.enc_join, T.space_inf]

theorem join_sup (C : Chart x) (u v : T.View C) :
    T.join C (u ⊔ v) = T.join C u ⊔ T.join C v := by
  apply T.enc_injective
  rw [T.enc_join, T.enc_sup, T.enc_join, T.enc_join, T.space_sup]

theorem join_surjective (h : C.Maximal) : Function.Surjective (T.join C) := by
  obtain ⟨G⟩ := (Chart.base x).exists_group h
  rintro ⟨u⟩
  exact ⟨T.group G u, by rw [T.join_group,T.join_base]⟩

def fromMax (h : C.Maximal) : T.View C ≃o T.Pt x where
  toEquiv := Equiv.ofBijective (T.join C) ⟨T.join_injective C,T.join_surjective h⟩
  map_rel_iff' := T.join_le C _ _

theorem fromMax_apply (h : C.Maximal) (u : T.View C) :
    T.fromMax h u = T.join C u := rfl

/-! ## Incidences -/

def move {e : Inc x y} (he : e.Onto) (p : T.Pt x) : T.Pt y :=
  T.join ((Chart.base x).transport he) p.view

theorem mem_move {e : Inc x y} (he : e.Onto) (p : T.Pt x) (w) :
    w ∈ T.enc (T.move he p) ↔ T.A.run e.pr w ∈ T.enc p := by
  rw [move, T.mem_join, enc, T.mem_space]
  simp only [Chart.transport, Inc.pr_trans, Assign.run_seq]

theorem enc_move {e : Inc x y} (he : e.Onto) (p : T.Pt x) :
    T.enc (T.move he p) = (T.enc p).map (T.A.run e.hom) := by
  ext w
  rw [T.mem_move]
  constructor
  · exact fun h => ⟨_,h,T.A.run_pr_hom he w⟩
  · rintro ⟨t,h,rfl⟩
    simpa

theorem move_join {e : Inc x y} (he : e.Onto) (C : Chart x) (u : T.View C) :
    T.move he (T.join C u) = T.join (C.transport he) u := by
  apply T.enc_injective
  ext w
  rw [T.mem_move,T.mem_join,T.mem_join]
  simp only [Chart.transport, Inc.pr_trans, Assign.run_seq]

@[simp] theorem move_id (p : T.Pt x) : T.move (.id x) p = p := by
  apply T.enc_injective
  ext w
  simp [mem_move]

theorem move_trans {z : Shape F} {e : Inc x y} {f : Inc y z}
    (he : e.Onto) (hf : f.Onto) (p : T.Pt x) :
    T.move (he.trans hf) p = T.move hf (T.move he p) := by
  apply T.enc_injective
  ext
  simp [mem_move,Assign.run_seq]

theorem move_congr {e f : Inc x y} (he : e.Onto) (hf : f.Onto) (h : e = f) (p : T.Pt x) :
    T.move he p = T.move hf p := by cases h; rfl

@[simp] theorem move_inv {e : Inc x y} (he : e.Onto) (p : T.Pt x) :
    T.move he.inv (T.move he p) = p := by
  rw [← T.move_trans, T.move_congr _ (.id x) (Inc.trans_inv he), move_id]

@[simp] theorem inv_move {e : Inc x y} (he : e.Onto) (p : T.Pt y) :
    T.move he (T.move he.inv p) = p := by
  rw [← T.move_trans, T.move_congr _ (.id y) (Inc.inv_trans he), move_id]

theorem move_mono {e : Inc x y} (he : e.Onto) : Monotone (T.move he) := by
  intro p q h
  rw [← T.enc_le, T.enc_move, T.enc_move]
  exact Submodule.map_mono ((T.enc_le ..).mpr h)

def moveIso {e : Inc x y} (he : e.Onto) : T.Pt x ≃o T.Pt y where
  toFun := T.move he
  invFun := T.move he.inv
  left_inv := T.move_inv he
  right_inv := T.inv_move he
  map_rel_iff' := ⟨fun h => by simpa using T.move_mono he.inv h, fun h => T.move_mono he h⟩

/-- Moving a single row along a monomial change of coordinates. -/
def reindex {e : Inc (array I a) (array J b)} (he : e.Onto)
    (x : T.row a I) : T.row b J :=
  (T.row b).perm (Equiv.ofBijective e.idx ⟨e.idx.injective,he⟩) (T.ctrl e.mv x)

theorem mem_reindex {e : Inc (array I a) (array J b)} (he : e.Onto)
    (x : T.row a I) (w) :
    w ∈ (T.code _).enc (T.reindex he x) ↔ T.A.run e.pr w ∈ (T.code _).enc x := by
  rw [reindex, Stack.Code.perm, T.code_ctrl]
  rw [show T.A.run e.pr w = _ from funext (T.A.run_pr e w)]
  rfl

/-- Recognize a monomial comparison after expanding both sides as charts. -/
theorem match_move {e : Inc x y} (he : e.Onto) {C : Chart x} {D : Chart y}
    (u : T.View C) (v : T.View D) (f : C.R → D.R) (surj : Function.Surjective f)
    (r : ∀ i, Inc (C.row i) (D.row (f i))) (ho : ∀ i, (r i).Onto)
    (sq : ∀ i, (C.e i).trans e = (r i).trans (D.e (f i)))
    (eq : ∀ i, v (f i) = T.reindex (ho i) (u i)) :
    T.move he (T.join C u) = T.join D v := by
  apply T.enc_injective
  ext w
  rw [T.mem_move,T.mem_join,T.mem_join,surj.forall]
  refine forall_congr' fun i => ?_
  rw [eq, T.mem_reindex, ← Assign.run_seq, ← Inc.pr_trans, sq,
    Inc.pr_trans, Assign.run_seq]

/-- A row as a mixed point, on the corresponding array shape. -/
def single (x : T.row a I) : T.Pt (array I a) :=
  T.join (.single I a) (fun _ => x)

@[simp] theorem enc_single (x : T.row a I) :
    T.enc (T.single x) = (T.code a).enc x := by
  ext w
  rw [single,T.mem_join]
  simp only [Chart.single, Inc.pr_id, Assign.run_id]
  exact ⟨fun h => h (),fun h _ => h⟩

theorem move_single {e : Inc (array I a) (array J b)} (he : e.Onto) (x : T.row a I) :
    T.move he (T.single x) = T.single (T.reindex he x) := by
  apply T.enc_injective
  ext w
  rw [T.mem_move, T.enc_single, T.enc_single, T.mem_reindex]

@[simp] theorem single_le (x y : T.row a I) :
    T.single x ≤ T.single y ↔ x ≤ y := by
  rw [← T.enc_le,T.enc_single,T.enc_single,T.code_le]

theorem single_injective : Function.Injective (T.single (a:=a) (I:=I)) := by
  intro x y
  rw [le_antisymm_iff,T.single_le,T.single_le,← le_antisymm_iff]
  exact id

theorem single_surjective : Function.Surjective (T.single (a:=a) (I:=I)) := by
  intro p
  obtain ⟨u,rfl⟩ := T.join_surjective (Chart.single_maximal I a) p
  exact ⟨u (),rfl⟩

def singleIso (a : Atom F) (I : Slots) : T.row a I ≃o T.Pt (array I a) where
  toEquiv := Equiv.ofBijective T.single ⟨T.single_injective,T.single_surjective⟩
  map_rel_iff' := T.single_le _ _

theorem singleIso_apply (x : T.row a I) : T.singleIso a I x = T.single x := rfl

/-! ## Binary sums -/

abbrev sumView {C : Chart x} {D : Chart y} (u : T.View C) (v : T.View D) :
    T.View (C.sum D) := Sum.rec u v

theorem space_sum {C : Chart x} {D : Chart y} (u : T.View C) (v : T.View D) :
    T.space (C.sum D) (T.sumView u v) = T.A.prod (T.space C u) (T.space D v) := by
  ext w
  rw [T.mem_space,Assign.mem_prod,T.mem_space,T.mem_space]
  erw [Sum.forall]
  simp only [Assign.fst,Assign.snd, ← Assign.run_seq, ← Inc.pr_trans]
  rfl

def pair (p : T.Pt x) (q : T.Pt y) : T.Pt (x.sum y) :=
  T.join _ (T.sumView p.view q.view)

@[simp] theorem enc_pair (p : T.Pt x) (q : T.Pt y) :
    T.enc (T.pair p q) = T.A.prod (T.enc p) (T.enc q) := by
  rw [pair, T.enc_join,T.space_sum]
  rfl

theorem pair_join (C : Chart x) (D : Chart y) (u : T.View C) (v : T.View D) :
    T.pair (T.join C u) (T.join D v) = T.join (C.sum D) (T.sumView u v) := by
  apply T.enc_injective
  rw [T.enc_pair,T.enc_join,T.enc_join,T.enc_join,T.space_sum]

@[simp] theorem pair_le (p p' : T.Pt x) (q q' : T.Pt y) :
    T.pair p q ≤ T.pair p' q' ↔ p ≤ p' ∧ q ≤ q' := by
  rw [← T.enc_le,T.enc_pair,T.enc_pair,Assign.prod_le,T.enc_le,T.enc_le]

theorem pair_inf (p p' : T.Pt x) (q q' : T.Pt y) :
    T.pair (p ⊓ p') (q ⊓ q') = T.pair p q ⊓ T.pair p' q' := by
  rw [pair,pair,pair,← T.join_inf]
  congr 1
  funext i
  cases i <;> rfl

theorem pair_sup (p p' : T.Pt x) (q q' : T.Pt y) :
    T.pair (p ⊔ p') (q ⊔ q') = T.pair p q ⊔ T.pair p' q' := by
  rw [pair,pair,pair,← T.join_sup]
  congr 1
  funext i
  cases i <;> rfl

/-! ## Endpoints -/

class Bounds (T : Tiles F) where
  [bounds (a : Atom F) (I : Slots) : BoundedOrder (T.row a I)]
  bot (a : Atom F) (I : Slots) : (T.code a).enc (K:=I) ⊥ = ⊥
  top (a : Atom F) (I : Slots) : (T.code a).enc (K:=I) ⊤ = ⊤

attribute [implicit_reducible] Bounds.bounds
attribute [instance] Bounds.bounds

section

variable [T.Bounds]

instance : BoundedOrder (T.Pt x) where
  bot := ⟨⊥⟩
  bot_le _ := (Pt.le_def ..).mpr bot_le
  top := ⟨⊤⟩
  le_top _ := (Pt.le_def ..).mpr le_top

theorem space_bot (C : Chart x) : T.space C ⊥ = ⊥ := by
  simp only [space, Pi.bot_apply, Bounds.bot, Assign.blocks_bot]
theorem space_top (C : Chart x) : T.space C ⊤ = ⊤ := by
  simp only [space, Pi.top_apply, Bounds.top, Assign.blocks_top]

@[simp] theorem enc_bot : T.enc (x:=x) ⊥ = ⊥ := T.space_bot _
@[simp] theorem enc_top : T.enc (x:=x) ⊤ = ⊤ := T.space_top _

@[simp] theorem join_bot (C : Chart x) : T.join C ⊥ = ⊥ := by
  apply T.enc_injective
  rw [T.enc_join,T.space_bot,T.enc_bot]
@[simp] theorem single_bot : T.single (a:=a) (I:=I) ⊥ = ⊥ :=
  (T.singleIso ..).map_bot
@[simp] theorem move_bot {e : Inc x y} (he : e.Onto) : T.move he ⊥ = ⊥ :=
  (T.moveIso he).map_bot
@[simp] theorem pair_bot : T.pair (x:=x) (y:=y) ⊥ ⊥ = ⊥ := by
  unfold pair
  refine Eq.trans ?_ (T.join_bot ((Chart.base x).sum (Chart.base y)))
  congr 1
  funext i
  cases i <;> rfl

@[simp] theorem join_top (C : Chart x) : T.join C ⊤ = ⊤ := by
  apply T.enc_injective
  rw [T.enc_join,T.space_top,T.enc_top]
@[simp] theorem single_top : T.single (a:=a) (I:=I) ⊤ = ⊤ :=
  (T.singleIso ..).map_top
@[simp] theorem move_top {e : Inc x y} (he : e.Onto) : T.move he ⊤ = ⊤ :=
  (T.moveIso he).map_top
@[simp] theorem pair_top : T.pair (x:=x) (y:=y) ⊤ ⊤ = ⊤ := by
  unfold pair
  refine Eq.trans ?_ (T.join_top ((Chart.base x).sum (Chart.base y)))
  congr 1
  funext i
  cases i <;> rfl

end

end Tiles
end OAI.NumberTheory.BSD.C02.Mosaic
