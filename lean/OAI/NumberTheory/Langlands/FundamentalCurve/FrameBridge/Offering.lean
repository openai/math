module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Gate
public import OAI.NumberTheory.Langlands.ED.Mix.MixEvents
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Casting
import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Measure
import OAI.NumberTheory.Langlands.ED.Diagram.Rank
import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Degree
import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Price
import OAI.NumberTheory.Langlands.LabelTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Offers and joint-event accounting

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Topology


structure Tile (κ Y Z H : Type) [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace H] where
  L : κ → Set Y
  R : κ → Set Z
  G : κ → Set H
  ml : ∀ k, MeasurableSet (L k)
  mr : ∀ k, MeasurableSet (R k)
  mg : ∀ k, MeasurableSet (G k)
  disj : Pairwise (Function.onFun Disjoint (fun k => (L k ×ˢ R k) ×ˢ G k))
  cover : (⋃ k, (L k ×ˢ R k) ×ˢ G k) = Set.univ

section
variable {κ Y Z H : Type} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace H]

def Tile.box (t : Tile κ Y Z H) (k : κ) := (t.L k ×ˢ t.R k) ×ˢ t.G k

theorem Tile.meas (t : Tile κ Y Z H) (k : κ) : MeasurableSet (t.box k) :=
  ((t.ml k).prod (t.mr k)).prod (t.mg k)
end

variable [Division] {d : Type} [Fintype d] {e : Type} [Fintype e]
variable {S : Arith}
variable {s : Scalar S}
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  [StandardBorelSpace H]
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) H} {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {κ : Type} [Fintype κ]
variable {t : Tile κ Y Z H}

set_option backward.isDefEq.respectTransparency.types false in
structure Offer (A : FramedList Q d Y) (B : FramedList Q e Z) where
  X : Diagram (d ⊕ e) S.B
  split : TensorSplit A.full B.full X

variable {A : FramedList Q d Y} {B : FramedList Q e Z}

namespace Offer
variable (o : Offer A B) (r : Label (Q ⊗ₒ Q) H) (t : Tile κ Y Z H)

def table := (A.weave B r).iso (baseSplit o.split).symm


def frame : Mix.Frame d B.full Q κ where
  A := A.A
  C := o.X
  split := o.split
  p k := project A.m (t.L k)
  q k := rightEnd r B (t.R k) (t.G k)
  E k := o.X.proj (o.table r) (t.box k)

variable {r t o}

/-- Total joint rank (un-normalized). -/
def unit (A : FramedList Q d Y) (B : FramedList Q e Z) :=
  brank (A.full 0 ⊗ₒ B.full 0)

structure Accounts (s : Scalar S) (r : Label (Q ⊗ₒ Q) H) (t : Tile κ Y Z H)
    (o : Offer A B) : Prop where
  valid : (o.frame r t).Valid s
  mass (k) : (o.frame r t).mass k = unit A B * (A.weave B r).law.real (t.box k)
  degree (k) (x : d ⊕ e → GaussRat) :
    let y := GaussRat.toComplex ∘ x
    (o.frame r t).degree k (-twice x) =
      (o.frame r t).degree k 0 -
        2 * unit A B * (A.crossPrice s B r y y (t.box k)).re


section
omit [Group H] [MeasurableMul₂ H] [MeasurableInv H] [StandardBorelSpace H]
  [StandardBorelSpace Y] [StandardBorelSpace Z] [Fintype κ]

omit [Division] in
private theorem split_image {C : Ac} [Abel C] {X Y : C} (i : Mor X Y) (p : Mor Y X)
    (h : i ≫ₐ p = aid _) : Nonempty (IsoA (p ≫ₐ i).range.obj X) := by
  have hi : i.Monic := Mor.Monic.of_seq (g := p) (by rw [h]; exact (IsoA.refl _).hom_monic)
  have hp : p.Epic := Mor.Epic.of_seq (f := i) (by rw [h]; exact (IsoA.refl _).hom_epic)
  exact ⟨(p ≫ₐ i).range.incl_monic.iso hi (by simp [hp.range_seq])⟩

private theorem image (k) (W) :
    Nonempty (IsoA ((o.frame r t).image k W) (o.X.slice (o.table r) (t.box k) W)) := by
  let y := o.X.part (o.table r) (t.box k)
  have e : S.obj.map (y.p W ≫ₐ y.i W) = S.obj.map (y.p W) ≫ₐ S.obj.map (y.i W) :=
    S.obj.map_seq ..
  have hi := split_image (S.obj.map (y.i W)) (S.obj.map (y.p W)) (by rw [← S.obj.map_seq,y.id, S.obj.map_aid])
  rw [← e] at hi
  obtain ⟨i⟩ := hi
  exact ⟨⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩⟩


private theorem degree (k) (W) :
    (o.frame r t).degree k W = bdeg (o.X.slice (o.table r) (t.box k) W) :=
  bdeg_iso (image k W).some

private theorem center_aux (k) (U : Width (d ⊕ e))
    (eU : U = (0 : Width d).sum (0 : Width e)) :
    let i := o.split.isoAt (Set.mem_univ _) (Set.mem_univ _) eU
    (o.frame r t).center k = i.inv ≫ₐ o.X.proj (o.table r) (t.box k) U ≫ₐ i.hom := by
  subst U
  simp only [Splitting.isoAt]
  simp
  rfl

private theorem unit_eq :
    brank (o.X 0) = unit A B := brank_iso (baseSplit o.split)


theorem base_zero [Full S] (ha : Bundle.Neutral (A.full 0))
    (hb : Bundle.Neutral (B.full 0)) (k) :
    (o.frame r t).degree k 0 = 0 := by
  have h := ((ha.tensor hb).of_iso (S.obj.iso (baseSplit o.split))).obj
  exact (h.range h (S.obj.map ((o.frame r t).E k 0))).deg

end

variable [Division.Laws] [PencilExtension.{0}] [FrameAPI]
variable [Full S]

omit [Division.Laws] in
private theorem accounts (ha : GoodFrame s r A) (hb : GoodFrame s r B)
    (hx : s.Horizontal o.X) :
    Accounts s r t o := by
  have pair := (ha.pair hb).split hx o.split
  have pm : o.X.Paints (o.table r) := pair.paints
  have f := hx.family ha.scalar
  have pj k := pm.projects (t.meas k)
  have rank k W :
      brank ((o.frame r t).image k W) = (o.table r).measure.real (t.box k) :=
    (brank_iso (image k W).some).trans (pm.slice_rank f (t.meas k) W)
  have center k : (o.frame r t).center k = project (A.weave B r) (t.box k) :=
    (center_aux k 0 (by simp)).trans (ha.proj hb hx o.split (t.meas k))
  have ends k := ha.ends hb (t.ml k) (t.mr k) (t.mg k)
  refine ⟨{
    horizontal := ha.horizontal
    joint := hx
    left k := (ha.integral.isProject (t.ml k)).idem
    right k := hb.right_idem (t.mr k) (t.mg k)
    idem k := (pj k).idem
    lr k := (ends k).1.trans (center k).symm
    rl k := (ends k).2.trans (center k).symm
    natural k := (pj k).nat
    rank k W := (rank k W).trans (rank k 0).symm
    sum_mass := ?_
    sum_degree := ?_
  },?_,?_⟩
  · simp only [Mix.Frame.mass,rank]
    rw [← measureReal_iUnion_fintype (f := t.box) (μ := (o.table r).measure)
      t.disj t.meas (fun _ => measure_ne_top _ _), show (⋃ k, t.box k) = _ from t.cover]
    rw [Meter.measureReal_apply _ .univ]
    erw [Meter.cell_univ, Sb.rk_top, Sb.rk_bot]
    rw [sub_zero]
    rfl
  · intro W
    simp only [degree]
    have l := (hasSum_fintype _).unique (pm.hasSum_degree f W t.meas t.disj)
    rw [l, show (⋃ k, t.box k) = _ from t.cover,pm.degree_univ f]
    rfl
  · intro k
    rw [Mix.Frame.mass,rank]
    erw [Diagram.measure_eq (A := o.X) (o.table r)]
    rw [unit_eq,table,Meter.iso_law,mul_comm]
  · intro k x
    dsimp only
    rw [degree,degree,pair.price _ _ _ (t.meas k)]
    have e := pm.price_step f (t.meas k) x (-2) 0
    rw [zero_add,neg_smul,← twice,unit_eq] at e
    push_cast at e
    unfold table at e ⊢
    linarith only [e]

theorem exists_offer (ha : GoodFrame s r A) (hb : GoodFrame s r B)
    (t : Tile κ Y Z H) : ∃ o : Offer A B, Accounts s r t o := by
  obtain ⟨X,hx,⟨i⟩⟩ := ha.exists_split hb
  exact ⟨⟨X,i⟩, accounts ha hb hx⟩

end Offer
end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
