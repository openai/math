module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Monogram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Wicker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Skinny

/-!
# Rectangle gauges with spectators

All spectator slots stay in the displays; we need five axes besides.
Thus the shelf readings, subdivision, spacing and their price estimates hold at
the rectangle itself. This is before any precision truncation.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 _root_.CategoryTheory CategoryTheory BSD.Bound Log

variable {I J : Type} {C : Context} {u : I → ℝ}

open Counter Ribbon

structure Linen (C : Context) (u : I → ℝ) (Y : I → Ribbon) : Prop
    extends Ribbon.Skinny C u Y where
  spot (i) : (Y i).star.face = {(Y i).star.root}
  nominal (i) : (Y i).base (Y i).star.root = C.R.ref

variable {Y : I → Ribbon}

lemma undress_eq (y : Skinny C u Y) : undress Y = Y :=
  funext fun i => by rw [undress,← y.scalar i,tag_self]

lemma undress_skinny (y : Skinny C u Y) : Skinny C u (undress Y) :=
  (undress_eq y).symm ▸ y

private lemma Linen.tip (y : Linen C u Y) :
    ∃ X s D, Ribbon.Ctrl C u X ∧ (∀ i, Capture.Solo C (X i)) ∧
      (∀ i, Arcade C (X i) (s i)) ∧ Decor C u s D X Y := by
  choose f h using fun i =>
    show ∃ f : Fin 5 ↪ ℝ, ∀ j, f j ∈ C.model.axes \ (Y i).axes C from
      let g := (C.model.infinite_axes.sdiff (y.valid i).finite).natEmbedding _
      ⟨(Fin.valEmbedding.trans g).trans (Function.Embedding.subtype _),fun j => (g j.val).property⟩
  let s i := insert (Y i).star.root (Set.range (f i))
  have b : BoundedCard s := ⟨6, fun i =>
    (Set.encard_insert_le ..).trans (by
      rw [← Set.image_univ]
      refine (add_le_add (Set.encard_image_le ..) le_rfl).trans ?_
      norm_num [Set.encard_univ, ENat.card_eq_coe_fintype_card])⟩
  obtain ⟨D,t⟩ := y.toSkinny.carve b (fun i => by simp [y.spot,s])
  have root i : (Y i).star.root ∈ (Y i).axes C := .inl (by simp [y.spot])
  have arc i : Arcade C (trunk C Y s i) (s i) :=
    have sub : s i ⊆ C.model.axes :=
      Set.insert_subset ((y.valid i).subset (root i))
        (Set.range_subset_iff.mpr fun j => (h i j).1)
    ⟨Set.mem_insert ..,⟨f i,fun j =>
      ⟨.inr ⟨j,rfl⟩,fun e => (h i j).2 (e ▸ root i)⟩⟩,sub⟩
  refine ⟨_,_,_,t.trunk_skinny.ctrl,
    fun i => ⟨⟨y.spot i,fun z => ?_⟩,(t.more i).src⟩, arc,
    t.more,t.axes_trunk,fun i => ⟨b.finite i,(arc i).subset⟩,t.disjoint,t.slim.specs⟩
  by_cases e : z ∈ s i
  · rw [trunk,base_crop_mem _ _ e]
    rcases e with rfl|⟨j,rfl⟩
    · exact y.nominal i
    · exact not_ne_iff.mp fun bad => (h i j).2 (.inr bad)
  · exact base_crop_notMem _ _ e

section
variable [IsEmpty I] {s : I → Set ℝ} {M N : RawSeq C I} {f : RawArrow M N}

private lemma null_stamp : Stamp u s f :=
  ⟨fun i => isEmptyElim i, Deal.zero.congr (fun i => isEmptyElim i)⟩

private lemma null_fare {x : Meter u s M} {y : Meter u s N} : x.Fare y f :=
  null_stamp

private def noMeter : Meter u s M :=
  .raw (fun i => isEmptyElim i) ((ExpLin.const u 0).congr (fun i => isEmptyElim i))

private def noCabinet {hx : ∀ i, (Y i).Valid C} {P : Primary} {K : ℝ} : Cabinet C P hx u K s where
  plinth _ := noMeter
  bar _ _ _ _ _ := noMeter
  tr _ _ _ _ _ _ _ _ _ _ _ := null_fare
  ret _ _ _ _ _ _ _ _ _ := ⟨fun _ => 0,null_fare,fun i => isEmptyElim i⟩
  read _ _ _ _ _ := null_fare
  seat _ _ _ _ _ := ⟨fun _ => 0,null_fare,fun i => isEmptyElim i⟩
  detect _ _ _ _ _ := ⟨fun _ => 0,null_fare,fun i => isEmptyElim i⟩
  color _ _ _ := null_stamp
  detector _ _ _ _ := ⟨fun _ _ => 0,fun _ => null_stamp,fun i => isEmptyElim i⟩

end


lemma Linen.desk (y : Linen C u Y) (K : ℝ) :
    Nonempty (Desk C (undress Y) u K (fun _ => C.model.axes)) :=
  let ⟨_,_,_,x,f,e,w⟩ := y.tip
  let ⟨d⟩ := desk_solo x f (fun i => (e i).root) K
  let r := undress_skinny y.toSkinny
  ⟨w.plain.desk r.ctrl d (fun mp _ _ mk ml => r.size mp mk ml)⟩

lemma Linen.cabinet (y : Linen C u Y) {P : Primary} {K} (a : Workshop C P K) :
    Nonempty (Cabinet C P y.valid u K (fun _ => C.model.axes)) := by
  cases isEmpty_or_nonempty I
  · exact ⟨noCabinet⟩
  obtain ⟨_,_,_,x,f,e,w⟩ := y.tip
  obtain ⟨d⟩ := a.makes x f e
  exact ⟨w.cabinet (y.ctrl.prim P (.const ..)) d
    (fun mk ml => (undress_skinny y.toSkinny).size (small _) mk ml)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
