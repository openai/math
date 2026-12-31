module

public import OAI.NumberTheory.Langlands.AG.GD.Pane
public import OAI.NumberTheory.Langlands.AG.QC.BShort
import OAI.NumberTheory.Langlands.AG.BShortOps

/-! # Short exact sequences at opposite sides of a pane -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} {A B : CommAlgCat.{0} k}
  {ι : Type} [Fintype ι]

namespace QC

variable (X) (p q : ι → Prop) [DecidablePred p] [DecidablePred q]

def columnProj : column X ι ⟶ column X (Subtype p) :=
  Hom.mk' (fun _ => ⟨⟨fun v i => v i, fun _ _ => rfl⟩, fun _ _ => rfl⟩) (fun _ _ _ => rfl)

def columnIncl : column X (Subtype p) ⟶ column X ι :=
  Hom.mk' (fun {_} _ => {
    toFun v i := if h : p i then v ⟨i,h⟩ else 0
    map_add' _ _ := by funext i; split <;> simp_all
    map_smul' _ _ := by funext i; split <;> simp_all
  }) (by
    intro A B _ _ φ _ v
    funext i
    change (if h : p i then φ.hom (v ⟨i,h⟩) else 0) =
      φ.hom (if h : p i then v ⟨i,h⟩ else 0)
    split
    · rfl
    · exact (map_zero φ.hom).symm)

lemma column_bshort (e : ∀ i, p i ↔ ¬ q i) :
    BShort (columnIncl X p) (columnProj X q) := by
  refine ⟨(hasRank_column ..).isBundle, (hasRank_column ..).isBundle,
    (hasRank_column ..).isBundle, ?_⟩
  intro A x
  apply sePair_module_iff.mpr
  let i (v : Subtype p → A) (j : ι) := if h : p j then v ⟨j,h⟩ else 0
  let r (v : ι → A) (j : Subtype q) := v j.val
  change Function.Injective i ∧ Function.Exact i r ∧ Function.Surjective r
  refine ⟨?_, fun y => ?_, ?_⟩
  · intro v w h
    funext j
    simpa [i,j.prop] using congrFun h j
  · constructor
    · intro h
      refine ⟨fun j => y j, funext fun j => ?_⟩
      unfold i; split
      · rfl
      · rename_i hj
        rw [e,not_not] at hj
        exact (congrFun h ⟨j,hj⟩).symm
    · rintro ⟨v, rfl⟩
      funext j
      exact dite_eq_right (by simp [e,j.prop])
  · intro v
    exact ⟨fun j => if h : q j then v ⟨j,h⟩ else 0, funext fun j => dite_eq_left j.prop⟩

end QC

namespace GD

variable [DecidableEq ι] {p : ι → Prop} [DecidablePred p]

namespace Coin

variable (c : G.Coin ι) (d : G.Coin (Subtype p))

def proj (h : ∀ {A : CommAlgCat.{0} k} (g : G.arr A),
      d.mat g = (c.mat g).submatrix Subtype.val Subtype.val)
    (h0 : ∀ {A : CommAlgCat.{0} k} (g : G.arr A) i, p i → ∀ j, ¬p j → c.mat g i j = 0) :
    c.eqc ⟶ d.eqc where
  hom := QC.columnProj X p
  app_act {A _ _ g} _ v := by
    funext i
    change ∑ j, c.mat g i.val j * v j = (d.mat g).mulVec (fun j => v j) i
    rw [h, ← Fintype.sum_subtype_add_sum_subtype p]
    refine (congrArg (_ + ·) (Finset.sum_eq_zero ?_)).trans (add_zero _)
    intro j _; rw [h0 _ _ i.prop _ j.prop, zero_mul]

def incl (h : ∀ {A : CommAlgCat.{0} k} (g : G.arr A),
      d.mat g = (c.mat g).submatrix Subtype.val Subtype.val)
    (h0 : ∀ {A : CommAlgCat.{0} k} (g : G.arr A) i, ¬p i → ∀ j, p j → c.mat g i j = 0) :
    d.eqc ⟶ c.eqc where
  hom := QC.columnIncl X p
  app_act {A _ _ g} _ v := by
    funext i
    change (if hi : p i then (d.mat g).mulVec v ⟨i,hi⟩ else 0) =
      ∑ j, c.mat g i j * (if hj : p j then v ⟨j,hj⟩ else 0)
    split
    · rw [h, ← Fintype.sum_subtype_add_sum_subtype p]
      unfold Matrix.mulVec dotProduct
      conv_lhs => rw [← add_zero (∑ _ : Subtype p, _)]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.prop]; rfl
      · exact (Finset.sum_eq_zero fun j _ => by rw [dite_eq_right j.prop, mul_zero]).symm
    · rename_i hi
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      split
      · rw [h0 _ _ hi _ ‹_›, zero_mul]
      · rw [mul_zero]

end Coin

namespace Pane

variable (P : G.Pane p)

def lowSrc : P.low.eqc ⟶ P.src.eqc :=
  Coin.incl _ _ (fun _ => rfl) (fun g i h => P.src_zero g i (not_not.mp h))

def srcHigh : P.src.eqc ⟶ P.high.eqc :=
  Coin.proj _ _ (fun _ => rfl) P.src_zero

def highDst : P.high.eqc ⟶ P.dst.eqc :=
  Coin.incl _ _ P.high_mat_dst P.dst_zero

def dstLow : P.dst.eqc ⟶ P.low.eqc :=
  Coin.proj _ _ P.low_mat_dst (fun g i h j hj => P.dst_zero g i h j (not_not.mp hj))

lemma src_bshort : QC.BShort P.lowSrc.hom P.srcHigh.hom :=
  QC.column_bshort X _ _ (fun _ => Iff.rfl)

lemma dst_bshort : QC.BShort P.highDst.hom P.dstLow.hom :=
  QC.column_bshort X _ _ (fun _ => not_not.symm)

end Pane
end GD
end OAI.NumberTheory.Langlands.AG
