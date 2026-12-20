module

public import OAI.NumberTheory.BSD.C02.Mosaic.Tiles

/-!
# Sum and tensor on mixed lattices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open Atom Shape

variable {F : Frame} {x y z w : Shape F}

namespace Shape.Inc


def lr (e : Inc x z) (f : Inc y z) (h : ∀ i j, e.idx i ≠ f.idx j) :
    Inc (x.sum y) z where
  idx := ⟨Sum.elim e.idx f.idx, by
    rintro (i|i) (j|j) p
    · exact congrArg Sum.inl (e.idx.injective p)
    · exact (h _ _ p).elim
    · exact (h _ _ p.symm).elim
    · exact congrArg Sum.inr (f.idx.injective p)⟩
  mv := Sum.rec e.mv f.mv

@[simp] theorem inl_lr (e : Inc x z) (f : Inc y z) (h) :
    (inl x y).trans (lr e f h) = e :=
  congr (fun _ => rfl) fun _ => Move.refl_trans _
@[simp] theorem inr_lr (e : Inc x z) (f : Inc y z) (h) :
    (inr x y).trans (lr e f h) = f :=
  congr (fun _ => rfl) fun _ => Move.refl_trans _

def sum (e : Inc x z) (f : Inc y w) : Inc (x.sum y) (z.sum w) :=
  lr (e.trans (inl ..)) (f.trans (inr ..)) (fun _ _ h => by cases h)

theorem Onto.sum {e : Inc x z} {f : Inc y w} (he : e.Onto) (hf : f.Onto) :
    (e.sum f).Onto := by
  rintro (i|j)
  · obtain ⟨i,rfl⟩ := he i; exact ⟨.inl i,rfl⟩
  · obtain ⟨j,rfl⟩ := hf j; exact ⟨.inr j,rfl⟩

@[simp] theorem inl_sum (e : Inc x z) (f : Inc y w) :
    (inl x y).trans (e.sum f) = e.trans (inl z w) := inl_lr ..
@[simp] theorem inr_sum (e : Inc x z) (f : Inc y w) :
    (inr x y).trans (e.sum f) = f.trans (inr z w) := inr_lr ..

def sumSwap (x y : Shape F) : Inc (x.sum y) (y.sum x) :=
  lr (inr y x) (inl y x) (fun _ _ h => by cases h)

theorem Onto.sumSwap (x y : Shape F) : (sumSwap x y).Onto := by
  rintro (i|j)
  · exact ⟨.inr i,rfl⟩
  · exact ⟨.inl j,rfl⟩

@[simp] theorem inl_sumSwap (x y : Shape F) :
    (inl x y).trans (sumSwap x y) = inr y x := inl_lr ..
@[simp] theorem inr_sumSwap (x y : Shape F) :
    (inr x y).trans (sumSwap x y) = inl y x := inr_lr ..

def sumAssoc (x y z : Shape F) : Inc ((x.sum y).sum z) (x.sum (y.sum z)) :=
  lr (lr (inl _ _) ((inl _ _).trans (inr _ _)) (fun _ _ h => by cases h))
    ((inr y z).trans (inr _ _)) (by rintro (i|j) k h <;> cases h)

theorem Onto.sumAssoc (x y z : Shape F) : (sumAssoc x y z).Onto := by
  rintro (i|j|k)
  · exact ⟨.inl (.inl i),rfl⟩
  · exact ⟨.inl (.inr j),rfl⟩
  · exact ⟨.inr k,rfl⟩

@[simp] theorem inl_inl_sumAssoc (x y z : Shape F) :
    (inl x y).trans ((inl _ z).trans (sumAssoc x y z)) = inl _ _ := by simp [sumAssoc]
@[simp] theorem inr_inl_sumAssoc (x y z : Shape F) :
    (inr x y).trans ((inl _ z).trans (sumAssoc x y z)) = (inl y z).trans (inr _ _) := by simp [sumAssoc]
@[simp] theorem inr_sumAssoc (x y z : Shape F) :
    (inr _ z).trans (sumAssoc x y z) = (inr y z).trans (inr _ _) := inr_lr ..

/-- Inverse distributivity: sum factor on the left. -/
def sumBox (x y z : Shape F) : Inc ((x.box z).sum (y.box z)) ((x.sum y).box z) :=
  lr ((inl x y).box (id z)) ((inr x y).box (id z)) (fun _ _ h => by cases h)

theorem Onto.sumBox (x y z : Shape F) : (sumBox x y z).Onto := by
  rintro ⟨i|j,k⟩
  · exact ⟨.inl (i,k),rfl⟩
  · exact ⟨.inr (j,k),rfl⟩

@[simp] theorem inl_sumBox (x y z : Shape F) :
    (inl _ _).trans (sumBox x y z) = (inl x y).box (id z) := inl_lr ..
@[simp] theorem inr_sumBox (x y z : Shape F) :
    (inr _ _).trans (sumBox x y z) = (inr x y).box (id z) := inr_lr ..

/-- Inverse distributivity: sum factor on the right. -/
def boxSum (x y z : Shape F) : Inc ((x.box y).sum (x.box z)) (x.box (y.sum z)) :=
  lr ((id x).box (inl y z)) ((id x).box (inr y z)) (fun _ _ h => by cases congrArg Prod.snd h)

theorem Onto.boxSum (x y z : Shape F) : (boxSum x y z).Onto := by
  rintro ⟨i,j|k⟩
  · exact ⟨.inl (i,j),rfl⟩
  · exact ⟨.inr (i,k),rfl⟩

@[simp] theorem inl_boxSum (x y z : Shape F) :
    (inl _ _).trans (boxSum x y z) = (id x).box (inl y z) := inl_lr ..
@[simp] theorem inr_boxSum (x y z : Shape F) :
    (inr _ _).trans (boxSum x y z) = (id x).box (inr y z) := inr_lr ..

theorem Onto.braid (x y : Shape F) : (braid x y).Onto := braid_surj x y
theorem Onto.assoc (x y z : Shape F) : (assoc x y z).Onto := assoc_surj x y z
theorem Onto.rightUnit (x : Shape F) : (rightUnit x).Onto := rightUnit_surj x
theorem Onto.leftUnit (x : Shape F) : (leftUnit x).Onto := leftUnit_surj x

end Shape.Inc

namespace Tiles

variable (T : Tiles F)

theorem mem_move_pair {e : Inc (x.sum y) z} (he : e.Onto)
    (p : T.Pt x) (q : T.Pt y) (w) :
    w ∈ T.enc (T.move he (T.pair p q)) ↔
    T.A.run ((Inc.inl ..).trans e).pr w ∈ T.enc p ∧
    T.A.run ((Inc.inr ..).trans e).pr w ∈ T.enc q := by
  rw [T.mem_move,T.enc_pair,Assign.mem_prod]
  simp [Assign.fst,Assign.snd,Assign.run_seq]

theorem move_sum {e : Inc x z} {f : Inc y w} (he : e.Onto) (hf : f.Onto)
    (p : T.Pt x) (q : T.Pt y) :
    T.move (he.sum hf) (T.pair p q) = T.pair (T.move he p) (T.move hf q) := by
  apply T.enc_injective
  ext
  rw [T.mem_move_pair, T.enc_pair, Assign.mem_prod, T.mem_move,T.mem_move]
  simp [Assign.fst, Assign.snd, Assign.run_seq]

theorem move_sumSwap (p : T.Pt x) (q : T.Pt y) :
    T.move (.sumSwap x y) (T.pair p q) = T.pair q p := by
  apply T.enc_injective
  ext
  rw [T.mem_move_pair,T.enc_pair,Assign.mem_prod,and_comm,
    Inc.inl_sumSwap,Inc.inr_sumSwap]
  rfl

theorem move_sumAssoc (p : T.Pt x) (q : T.Pt y) (r : T.Pt z) :
    T.move (.sumAssoc x y z) (T.pair (T.pair p q) r) = T.pair p (T.pair q r) := by
  apply T.enc_injective
  ext
  rw [T.mem_move_pair,T.enc_pair,Assign.mem_prod,T.enc_pair,T.enc_pair,
    Assign.mem_prod,Assign.mem_prod]
  simp only [Assign.fst,Assign.snd, ← Assign.run_seq, ← Inc.pr_trans,
    Inc.inl_inl_sumAssoc, Inc.inr_inl_sumAssoc, Inc.inr_sumAssoc, and_assoc]

/-- Tensor datum on array lattices, stated with one-sided compatibility
to minimize obligations. The value at the unit is supplied at row level
(i.e. including a dummy singleton slot). -/
class Tensor (T : Tiles F) where
  op {a b I J} : T.row a I → T.row b J → T.row (a.mul b) (I.prod J)
  star : T.row (Atom.unit F) (.of Unit)
  perm {a b I J} {K : Slots} (x : T.row a I) (y : T.row b J) (e : I ≃ K) :
    op ((T.row a).perm e x) y =
      ((T.row (a.mul b)).stretch J).perm e (op x y)
  block {a b I J} {K : Slots} (x : K → T.row a I) (y : T.row b J) :
    op ((T.row a).block x) y =
      ((T.row (a.mul b)).stretch J).block (fun k => op (x k) y)
  ctrl {a b c I J} (x : T.row a I) (y : T.row b J) (u : I → Move a c) :
    op (T.ctrl u x) y = T.ctrl (I:=I.prod J) (fun i => (u i.1).par (.refl b)) (op x y)
  braid {a b I J} (x : T.row a I) (y : T.row b J) :
    T.reindex (.braid (array I a) (array J b)) (op x y) = op y x
  assoc {a b c I J K} (x : T.row a I) (y : T.row b J) (z : T.row c K) :
    T.reindex (.assoc (array I a) (array J b) (array K c)) (op (op x y) z)
      = op x (op y z)
  unit {a I} (x : T.row a I) :
    T.reindex (.rightUnit (array I a)) (op x star) = x

variable [T.Tensor] {C C' : Chart x} {D D' : Chart y}
open Tensor (op star)

def product {C : Chart x} {D : Chart y} (u : T.View C) (v : T.View D) : T.View (C.box D) :=
  fun i => op (u i.1) (v i.2)

def box (p : T.Pt x) (q : T.Pt y) : T.Pt (x.box y) :=
  T.join _ (T.product p.view q.view)

def unit : T.Pt (Shape.unit F) := T.single star

theorem op_cat {I : Slots} {J : I → Slots} {K L : Slots} {a b : Atom F}
    (p : Partition J K) (u : ∀ i, T.row a (J i)) (v : T.row b L) :
    op ((T.row a).cat p u) v = (T.row (a.mul b)).cat (p.prod L) (fun i => op (u i) v) :=
  let f : (T.row a).Hom ((T.row (a.mul b)).stretch L) := {
    app := fun _ x => op x v
    perm := fun e x => Tensor.perm x v e
    block := fun x => Tensor.block x v
  }
  f.cat_stretch (T.code _) p u

theorem product_group (G : C.Group C') (u : T.View C) (v : T.View D) :
    T.product (T.group G u) v =
      T.group (G.boxRight D) (T.product u v) := by
  funext i
  simp only [product,group,op_cat,Tensor.ctrl]
  rfl

theorem product_braid (u : T.View C) (v : T.View D) :
    T.move (.braid x y) (T.join (C.box D) (T.product u v)) =
      T.join (D.box C) (T.product v u) := by
  refine T.match_move _ _ _ (fun i => (i.2,i.1)) (fun i => ⟨(i.2,i.1),rfl⟩)
    (fun i => .braid (C.row i.1) (D.row i.2)) (fun _ => .braid _ _) ?_
    (fun i => (Tensor.braid (u i.1) (v i.2)).symm)
  intro i
  apply Inc.hom_injective
  simp only [Chart.box,Inc.hom_trans,Inc.hom_box]
  exact Inc.braid_nat _ _

theorem move_braid (p : T.Pt x) (q : T.Pt y) :
    T.move (.braid x y) (T.box p q) = T.box q p :=
  T.product_braid ..

private theorem box_one_join (u : T.View C) (q : T.Pt y) :
    T.box (T.join C u) q = T.join _ (T.product u q.view) := by
  change T.join _ (T.product (T.group C.group u) q.view) = _
  rw [T.product_group,T.join_group]

theorem box_join (u : T.View C) (v : T.View D) :
    T.box (T.join C u) (T.join D v) = T.join (C.box D) (T.product u v) := by
  rw [T.box_one_join]
  change T.join _ (T.product u (T.group D.group v)) = _
  rw [← T.product_braid, T.product_group, T.join_group, T.product_braid]

theorem move_assoc (p : T.Pt x) (q : T.Pt y) (r : T.Pt z) :
    T.move (.assoc x y z) (T.box (T.box p q) r) =
      T.box p (T.box q r) := by
  obtain ⟨u,rfl⟩ := T.join_surjective (Chart.base_maximal _) p
  obtain ⟨v,rfl⟩ := T.join_surjective (Chart.base_maximal _) q
  obtain ⟨s,rfl⟩ := T.join_surjective (Chart.base_maximal _) r
  rw [T.box_join,T.box_join,T.box_join,T.box_join]
  refine T.match_move _ _ _ (fun i => (i.1.1,i.1.2,i.2)) (fun i => ⟨((i.1,i.2.1),i.2.2),rfl⟩)
    (fun i => .assoc ((Chart.base x).row i.1.1) ((Chart.base y).row i.1.2) ((Chart.base z).row i.2))
    (fun _ => .assoc _ _ _) ?_
    (fun i => (Tensor.assoc (u i.1.1) (v i.1.2) (s i.2)).symm)
  intro i
  apply Inc.hom_injective
  simp only [Chart.box,Inc.hom_trans,Inc.hom_box]
  exact Inc.assoc_nat _ _ _

theorem move_rightUnit (p : T.Pt x) : T.move (.rightUnit x) (T.box p T.unit) = p := by
  obtain ⟨u,rfl⟩ := T.join_surjective (Chart.base_maximal _) p
  rw [unit,single,T.box_join]
  refine T.match_move _ _ _ (fun i => i.1) (fun i => ⟨(i,()),rfl⟩)
    (fun i => .rightUnit ((Chart.base x).row i.1)) (fun _ => .rightUnit _) ?_
    (fun i => (Tensor.unit (u i.1)).symm)
  intro i
  apply Inc.hom_injective
  simp only [Chart.box,Chart.single,Inc.hom_trans,Inc.hom_box,Inc.hom_id]
  exact Inc.right_natural _

theorem move_leftUnit (p : T.Pt x) : T.move (.leftUnit x) (T.box T.unit p) = p := by
  rw [show T.move (.leftUnit x) _ = _ from T.move_trans (.braid _ _) (.rightUnit x) _,
    T.move_braid,T.move_rightUnit]

theorem move_box {e : Inc x z} {f : Inc y w} (he : e.Onto) (hf : f.Onto)
    (p : T.Pt x) (q : T.Pt y) :
    T.move (he.box hf) (T.box p q) = T.box (T.move he p) (T.move hf q) := by
  -- assemble after moving both charts
  change T.move (he.box hf) (T.join _ (T.product p.view q.view)) =
    T.box (T.join _ _) (T.join _ _)
  rw [T.box_join]
  apply T.enc_injective
  ext
  simp only [T.mem_move, T.mem_join, Chart.box, Chart.transport, ← Assign.run_seq,
    ← Inc.pr_trans, Inc.box_trans]
  rfl

theorem box_single {a b : Atom F} {I J : Slots}
    (p : T.row a I) (q : T.row b J) :
    T.box (T.single p) (T.single q) = T.single (op p q) := by
  rw [single,single,T.box_join]
  apply T.enc_injective
  ext
  rw [T.mem_join,T.enc_single]
  simp only [product, Chart.box,Chart.single,Inc.box_id,Inc.pr_id,Assign.run_id]
  exact ⟨fun h => h ((),()),fun h _ => h⟩

theorem move_sumBox (p : T.Pt x) (q : T.Pt y) (r : T.Pt z) :
    T.move (.sumBox x y z) (T.pair (T.box p r) (T.box q r)) =
      T.box (T.pair p q) r := by
  apply T.enc_injective
  ext
  rw [T.mem_move_pair, Inc.inl_sumBox, Inc.inr_sumBox,
    box, T.mem_join, box, T.mem_join, pair, T.box_one_join, T.mem_join]
  simp only [← Assign.run_seq, ← Inc.pr_trans, Chart.box, ← Inc.box_trans, Inc.trans_id]
  exact ⟨by
    rintro ⟨h,k⟩ ⟨i|j,s⟩
    · exact h (i,s)
    · exact k (j,s), fun h =>
    ⟨fun i => h (.inl i.1,i.2),fun i => h (.inr i.1,i.2)⟩⟩

theorem move_boxSum (p : T.Pt x) (q : T.Pt y) (r : T.Pt z) :
    T.move (.boxSum x y z) (T.pair (T.box p q) (T.box p r)) =
      T.box p (T.pair q r) := by
  obtain ⟨u,rfl⟩ := T.join_surjective (Chart.base_maximal _) p
  apply T.enc_injective
  ext
  rw [T.mem_move_pair, Inc.inl_boxSum, Inc.inr_boxSum,
    T.box_one_join, T.mem_join, T.box_one_join, T.mem_join, pair, T.box_join, T.mem_join]
  simp only [← Assign.run_seq, ← Inc.pr_trans, Chart.box, ← Inc.box_trans, Inc.trans_id]
  exact ⟨by
    rintro ⟨h,k⟩ ⟨s,i|j⟩
    · exact h (s,i)
    · exact k (s,j), fun h =>
    ⟨fun i => h (i.1,.inl i.2),fun i => h (i.1,.inr i.2)⟩⟩

end Tiles
end OAI.NumberTheory.BSD.C02.Mosaic
