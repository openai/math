module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameRecover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Pullbacks.RKE
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThroughTest

/-!
# Realizations of a projective frame

* Construction of the canonical extension as a chart sheaf.
* Realization along arbitrary additive functors.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {B B' : Type*} [Category* B] [Category* B'] [Preadditive B] [Preadditive B']

section

variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {p q : T → Prop} {r : RayData I W T} {R S : ChDiagram T C}
variable {V V' : Subtype p ⥤ C}
variable [IsOrderedAddMonoid W] [IsDirectedOrder W]

lemma BiSquares.realize {x y : Cut T} {X : Subtype p ⥤ B}
    (h : BiSquares (X ⋙ reps B) x y) (F : B ⥤ C) [F.Additive] :
    BiSquares (X ⋙ F) x y := by
  obtain ⟨H,G,_,_,_,_,_,_,_,⟨e⟩⟩ := throughTest F
  exact BiSquares.of_post H ((h.post G).of_iso (Functor.isoWhiskerLeft X e))

namespace RayData

lemma Squares.realize {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {p : T → Prop} {r : RayData I W T} [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {X : Subtype p ⥤ B} (h : r.Squares (X ⋙ reps B))
    (F : B ⥤ C) [F.Additive] : r.Squares (X ⋙ F) :=
  fun i x y => (h i x y).realize F


variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]

lemma Extends.unique {X Y : Sh I T C} (h : r.Extends p V X) (k : r.Extends p V Y)
    (hp : ∀ᶠ d in r.high, p d) : Nonempty (X ≅ Y) :=
  ⟨h.1.liftIso k.1 (k.1.toIsWeak.pullbacks.descIso hp h.1.toIsWeak.pullbacks
    (h.2.some ≪≫ k.2.some.symm))⟩

lemma Squares.extendible (h : r.Squares V) (hp : r.Tail p) : r.Extendible p V := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨X,hX,ho⟩ := h.exists_outputs hp
  exact ⟨X,hX,⟨ho.Γiso⟩⟩

variable [LinearOrder I]

lemma Extends.outputs {X : Sh I T C} (hX : r.Extends p V X) (h : r.Squares V) (hp : r.Tail p) :
    Outputs V (RΓ X) := by
  obtain ⟨Y,hY,ho⟩ := h.exists_outputs hp
  obtain ⟨e⟩ := hX.unique ⟨hY,⟨ho.Γiso⟩⟩ hp.high
  exact ho.rel (.iso ((globalComplex T I).mapIso e.symm))

lemma Squares.outputs_extension (h : r.Squares V) (hp : r.Tail p) :
    Outputs V (RΓ (r.extension p V)) :=
  ((h.extendible hp).extends_extension).outputs h hp

end RayData


variable {X : Subtype p ⥤ B}

omit [IsOrderedAddMonoid W] [IsDirectedOrder W] in
lemma Outputs.isPMat [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {X : Subtype p ⥤ B} [LinearOrder I] {Y : Sh I T (Obj B)}
    (h : Outputs (X ⋙ reps B) (RΓ Y)) (hp : ∀ᶠ d in r.high, p d) (hY : r.IsSheaf Y) :
    IsPMat r Y :=
  ⟨hY,h.high hp,hp.mono (fun d hd => ⟨X.obj ⟨d,hd⟩,⟨(h.Γiso.app ⟨d,hd⟩).symm⟩⟩)⟩

lemma RayData.Squares.pmat_extension [LinearOrder I]
    (h : r.Squares (X ⋙ reps B)) (hp : r.Tail p) :
    IsPMat r (r.extension p (X ⋙ reps B)) :=
  (h.outputs_extension hp).isPMat hp.high (h.extendible hp).isSheaf_extension

lemma Outputs.sends_realize {U : ChDiagram T (Obj B)} (h : Outputs (X ⋙ reps B) U)
    (F : B ⥤ C) [F.Additive] (k : Outputs (X ⋙ F) R)
    (hp : ∀ᶠ d in r.high, p d) (hu : r.Recovers U) (hr : r.Recovers R) :
    Sends U R := by
  obtain ⟨H,G,_,_,_,_,_,_,_,⟨e⟩⟩ := throughTest F
  have t := ((h.post G).of_iso (Functor.isoWhiskerLeft X e)).sends
    (k.post H) hp (hu.post G) (hr.post H)
  exact ((Sends.post G U).trans t).trans (.of_post H R)

end



variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {lo hi : I → W} {G : Rules (Twist I P S)} {R R' : ChDiagram (Twist I P S) C}
variable {V V' : WideTwist P S hi ⥤ C}
variable {X : WideTwist P S hi ⥤ B} {U : ChDiagram (Twist I P S) (Obj B)}

lemma CRSquares.realize (h : CRSquares (X ⋙ reps B)) (F : B ⥤ C) [F.Additive] :
    CRSquares (X ⋙ F) :=
  fun i _ _ ha => (h i ha).realize F

variable [IsOrderedAddMonoid W]

omit [IsOrderedAddMonoid W] in
lemma Calculates.isProjectiveFrame (h : Calculates (X ⋙ reps B) U)
    (hu : IsFrame lo hi G U) : IsProjectiveFrame lo hi G X :=
  ⟨U,hu,h.iso⟩

lemma IsProjectiveFrame.exists_calculates (h : IsProjectiveFrame lo hi G X) :
    ∃ U, IsFrame lo hi G U ∧ Calculates (X ⋙ reps B) U := by
  obtain ⟨U,hU,⟨e⟩⟩ := h
  exact ⟨U,hU,hU.calculates.of_iso e⟩

lemma IsProjectiveFrame.crSquares (h : IsProjectiveFrame lo hi G X) :
    CRSquares (X ⋙ reps B) :=
  let ⟨_,_,h⟩ := h.exists_calculates
  h.crSquares

variable [Finite I] [SeamSite S] [IsDirectedOrder W]

namespace CRSquares
variable (h : CRSquares (X ⋙ reps B)) (A : Atlas P)
include h

lemma extendible :
    (A.rays I S).Extendible (Twist.WideWith hi) (X ⋙ reps B) :=
  (h.squares A).extendible (A.tail hi)

lemma isSheaf_matrix : (A.rays I S).IsSheaf (A.matrix hi X) :=
  (h.extendible A).isSheaf_extension

variable [LinearOrder I]

lemma isPMat_matrix : IsPMat (A.rays I S) (A.matrix hi X) :=
  (h.squares A).pmat_extension (A.tail hi)

lemma calculates_matrix : Calculates (X ⋙ reps B) (RΓ (A.matrix hi X)) :=
  h.calculates ((h.squares A).outputs_extension (A.tail hi))
    (h.isSheaf_matrix A).toIsWeak.recovers

end CRSquares

variable [Nonempty (Atlas P)]

lemma Calculates.sends_realize (h : Calculates (X ⋙ reps B) U)
    (F : B ⥤ C) [F.Additive] (k : Calculates (X ⋙ F) R) :
    Sends U R :=
  let A := Classical.arbitrary (Atlas P)
  h.toOutputs.sends_realize F k.toOutputs (A.wideWith_high hi) (h.cr.recovers A) (k.cr.recovers A)

namespace IsProjectiveFrame

variable (h : IsProjectiveFrame lo hi G X)
include h

lemma frame (k : Calculates (X ⋙ reps B) U) : IsFrame lo hi G U :=
  let ⟨_,hU,hk⟩ := h.exists_calculates
  hk.frame k hU

lemma frame_realize (F : B ⥤ C) [F.Additive] (k : Calculates (X ⋙ F) R) :
    IsFrame lo hi G R :=
  let ⟨_,hU,hk⟩ := h.exists_calculates
  (hk.sends_realize F k).frame hU


lemma realize [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
    (F : B ⥤ C) [F.Additive] :
    ∃ R, IsFrame lo hi G R ∧ Calculates (X ⋙ F) R :=
  let ⟨_,k⟩ := (h.crSquares.realize F).exists_calculates
  ⟨_,h.frame_realize F k,k⟩

lemma map (F : B ⥤ B') [F.Additive] : IsProjectiveFrame lo hi G (X ⋙ F) := by
  obtain ⟨U,hU,k⟩ := h.realize (F ⋙ reps B')
  exact k.isProjectiveFrame hU

omit [Nonempty (Atlas P)] in
lemma matrix_isFrame [LinearOrder I] (A : Atlas P) :
    IsFrame lo hi G (RΓ (A.matrix hi X)) :=
  have : Nonempty (Atlas P) := ⟨A⟩
  h.frame (h.crSquares.calculates_matrix A)

end IsProjectiveFrame
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
