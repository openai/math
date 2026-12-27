module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.HighTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Construction.Construction

/-!
# Building a calculating field

On a high tail stable under ray increments, the bicartesian square
conditions suffice for a realization by a chart sheaf with cohomology
concentrated on the tail.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

section
variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {p q : T → Prop} {r : RayData I W T} {R S : ChDiagram T C}
variable {V V' : Subtype p ⥤ C}

lemma KSlot.pair_ge_iff {x y : Cut T} {a b c d : T}
    (hab : a + x.val = b) (hac : a + y.val = c) (hbd : b + y.val = d)
    (f : a ⟶ b) (g : a ⟶ c) (u : b ⟶ d) (v : c ⟶ d)
    (ha : InZero (R.obj a)) (hb : InZero (R.obj b)) (hc : InZero (R.obj c)) (hd : InZero (R.obj d)) :
    ((KSlot R [x,y]).obj d).IsGE 0 ↔
      IsPullback ((H0 R).map f) ((H0 R).map g) ((H0 R).map u) ((H0 R).map v) := by
  exact Square.pair_ge_iff hab hac hbd f g u v ha hb hc hd

lemma KSlot.pair_acyclic_iff {x y : Cut T} {a b c d : T}
    (hab : a + x.val = b) (hac : a + y.val = c) (hbd : b + y.val = d)
    (f : a ⟶ b) (g : a ⟶ c) (u : b ⟶ d) (v : c ⟶ d)
    (ha : InZero (R.obj a)) (hb : InZero (R.obj b)) (hc : InZero (R.obj c)) (hd : InZero (R.obj d)) :
    ((KSlot R [x,y]).obj d).Acyclic ↔
      IsPullback ((H0 R).map f) ((H0 R).map g) ((H0 R).map u) ((H0 R).map v) ∧
      IsPushout ((H0 R).map f) ((H0 R).map g) ((H0 R).map u) ((H0 R).map v) := by
  exact Square.pair_acyclic_iff hab hac hbd f g u v ha hb hc hd


namespace Outputs

variable {x y : Cut T}

lemma biSquares (h : Outputs V R) (ha : SlotAcyclic R [x,y]) : BiSquares V x y := by
  refine BiSquares.of_iso ?_ h.iso.some
  intro a b c d hab hac hbd f g u v
  let t := includePred p
  exact (KSlot.pair_acyclic_iff hab hac hbd (t.map f) (t.map g) (t.map u) (t.map v)
    (h.conc _ a.2) (h.conc _ b.2) (h.conc _ c.2) (h.conc _ d.2)).mp (ha d.1)

lemma squares {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {p : T → Prop} {r : RayData I W T} {R : ChDiagram T C} {V : Subtype p ⥤ C}
    (h : Outputs V R) (hr : r.Recovers R) : r.Squares V :=
  fun i l k => h.biSquares (hr i l k)

lemma acyclic (h : Outputs V R) (hs : BiSquares V x y) {d : T}
    (hc : Corners [x,y] d p) : ((KSlot R [x,y]).obj d).Acyclic := by
  simp only [Corners.cons, Corners.nil] at hc
  let a : Subtype p := ⟨d - x.val - y.val,hc.2.2⟩
  let b : Subtype p := ⟨d - y.val,hc.1.2⟩
  let c : Subtype p := ⟨d - x.val,hc.2.1⟩
  let e : Subtype p := ⟨d,hc.1.1⟩
  have hab : a.val + x.val = b.val := by dsimp [a,b]; abel
  have hac : a.val + y.val = c.val := sub_add_cancel ..
  have hbe : b.val + y.val = e.val := sub_add_cancel ..
  let f : a ⟶ b := homOfLE (show a.val ≤ b.val by rw [← hab]; exact le_add_of_nonneg_right x.2)
  let g : a ⟶ c := homOfLE (show a.val ≤ c.val from sub_le_self _ y.2)
  let u : b ⟶ e := homOfLE (show b.val ≤ e.val from sub_le_self _ y.2)
  let v : c ⟶ e := homOfLE (show c.val ≤ e.val from sub_le_self _ x.2)
  let t := includePred p
  exact (KSlot.pair_acyclic_iff hab hac hbe (t.map f) (t.map g) (t.map u) (t.map v)
    (h.conc _ a.2) (h.conc _ b.2) (h.conc _ c.2) (h.conc _ e.2)).mpr
    (hs.of_iso h.iso.some.symm hab hac hbe f g u v)

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]

lemma slotAcyclic (h : Outputs V R) (hs : BiSquares V x y) (hr : r.Recovers R)
    (hp : ∀ᶠ d in r.high, p d) : SlotAcyclic R [x,y] :=
  hr.slotAcyclic ((RayData.corners_high [x,y] hp).mono (fun _ => h.acyclic hs))

end Outputs

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]

namespace RayData

lemma Squares.exists_outputs [LinearOrder I] (h : r.Squares V) (hp : r.Tail p) :
    ∃ X : Sh I T C, r.IsSheaf X ∧ Outputs V (RΓ X) := by
  exact Construction.exists_outputs h hp

lemma Squares.exists_recovers (h : r.Squares V) (hp : r.Tail p) :
    ∃ R, r.Recovers R ∧ Outputs V R := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨X,hX,ho⟩ := h.exists_outputs hp
  exact ⟨_,hX.toIsWeak.recovers,ho⟩

end RayData
end


variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {lo hi : I → W} {G : Rules (Twist I P S)} {R R' : ChDiagram (Twist I P S) C}
variable {V V' : WideTwist P S hi ⥤ C}

theorem Calculates.crSquares (h : Calculates V R) : CRSquares V :=
  fun i _ _ ha => h.biSquares (h.cr i ha)

theorem IsFrame.crSquares (h : IsFrame lo hi G R) [IsOrderedAddMonoid W] :
    CRSquares (H0wide hi R) :=
  h.calculates.crSquares

variable [Finite I] [SeamSite S] [IsOrderedAddMonoid W] [IsDirectedOrder W]

theorem CRSquares.calculates {A : Atlas P} (h : CRSquares V) (ho : Outputs V R)
    (hr : (A.rays I S).Recovers R) : Calculates V R :=
  ⟨ho,fun i _ _ ha => ho.slotAcyclic (h i ha) hr (A.wideWith_high hi)⟩

variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]

theorem CRSquares.exists_sheaf [LinearOrder I] (h : CRSquares V) (A : Atlas P) :
    ∃ X, (A.rays I S).IsSheaf X ∧ Calculates V (RΓ X) := by
  obtain ⟨X,hX,ho⟩ := (h.squares A).exists_outputs (A.tail hi)
  exact ⟨X,hX,h.calculates ho hX.toIsWeak.recovers⟩

theorem CRSquares.exists_calculates [Nonempty (Atlas P)] (h : CRSquares V) :
    ∃ R, Calculates V R := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let A := Classical.arbitrary (Atlas P)
  obtain ⟨X,_,ho⟩ := h.exists_sheaf A
  exact ⟨_,ho⟩

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
