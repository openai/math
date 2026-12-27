module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Hall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Split.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Identity

/-!
# Completing the exterior circuit

The Maneuver systems and exteriority package (`Hall.Circuit`). If the
associativity comparison works on primitive cells (`Balanced`), then
it holds on the middle triple word.
-/
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake
open scoped Cut ZeroObject

noncomputable section

namespace BSD.P4.Maneuver

universe u v k l r s w

variable {ι : Type*} {T : Type w} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [LinearOrder ι]

lemma Split.Expo.square_id {A B C D : Type*} [Category* A] [Abelian A]
    [Category* B] [Abelian B] [Category* C] [Abelian C] [Category* D] [Abelian D]
    {p : Split T A B C D} {X Y Z} (e : p.Expo X Y Z) :
    e.Square e (𝟙 _) (𝟙 _) (𝟙 _) := by intro; simp

namespace Room

variable (A : Room.{u,v,k,l,r,s}) {S : Scene ι T}

abbrev basic (X : Bundle S A.Ch) := A.see.obj (X.obj.obj 0)
abbrev basicMap {X Y : Bundle S A.Ch} (f : On [] X Y) : A.basic X ⟶ A.basic Y :=
  A.see.map (f.hom.app 0)

end Room

namespace Hall

variable (h : Hall.{u,v,k,l,r,s} T) (S : Scene ι T) (L N I : Finset ι)

/-- Systems of a triple arrangement with exteriority.
Lists L = left (block C), N = negative middle (block A), I = right (block B).
-/
structure Circuit where
  left : PosSys S h.C.Ch L
  neg : NegSys S h.A.Ch N
  right : PosSys S h.B.Ch I
  u : Bundle S h.D.Ch
  w : Bundle S h.E.Ch
  d : NGrid S h.D.Ch N I
  e : PGrid S h.E.Ch L N
  co : Coeval d (PosSys.const u d.guardOut)
  ev : Eval e (NegSys.const w e.guardOut)
  z : Triple S h.J.Ch L N I
  ba : h.ba.split.GridX right neg d.swap
  ac : h.ac.split.flip.GridX left neg e
  up : h.up.split.UpX co left z
  dn : h.dn.split.DownX right ev z

variable {h S L N I}

namespace Circuit

variable (p : h.Circuit S L N I) {i a c : ι}

/-- Primitive cell. -/
abbrev primitive (hi : i ∈ I) (ha : a ∈ N) (hc : c ∈ L) : h.Piece where
  B := (p.right.v hi).obj
  A := (p.neg.v ha).obj
  C := (p.left.v hc).obj
  D := ((p.d.row hi).v ha).obj
  E := ((p.e.row ha).v hc).obj
  J := (((p.z.row hi).row ha).v hc).obj
  ba := p.ba.v hi ha
  ac := (p.ac.v hc ha).flip
  up := ((p.up.cell hi ha).v hc).flip
  dn := p.dn.v hi ha hc
  lb := p.ba.calmPos hi
  la := p.ba.calmNeg ha
  lc := p.ac.calmPos hc

/-- Primitive coherence witness (on the trail). -/
def Balanced : Prop :=
  ∃ t : h.Trail, t.Q.Rigid S I ∧ t.Q.Rigid S N ∧ t.Q.Rigid S L ∧
    ∀ ⦃i a c⦄ (hi : i ∈ I) (ha : a ∈ N) (hc : c ∈ L) (x : T),
      ((p.primitive hi ha hc).patch (t.meet x)).Coherent

/-- After taking the left tuple. -/
abbrev inner (hi : i ∈ I) (ha : a ∈ N) : h.Piece where
  B := (p.right.v hi).obj
  A := (p.neg.v ha).obj
  C := p.left.tuple.obj
  D := ((p.d.row hi).v ha).obj
  E := (p.e.row ha).tuple.obj
  J := ((p.z.row hi).row ha).tuple.obj
  ba := p.ba.v hi ha
  ac := (p.ac.row ha).tuple.flip
  up := (p.up.cell hi ha).tuple.flip
  dn := (p.dn.cell hi ha).tuple.flip
  lb := p.ba.calmPos hi
  la := p.ba.calmNeg ha
  lc := p.ac.calmPos.tuple

/-- After taking the negative tuple. -/
abbrev second (hi : i ∈ I) : h.Piece where
  B := (p.right.v hi).obj
  A := p.neg.tuple.obj
  C := p.left.tuple.obj
  D := (p.d.row hi).tuple.obj
  E := p.e.base.tuple.obj
  J := (p.z.middle.row hi).tuple.obj
  ba := (p.ba.col hi).tuple.flip
  ac := p.ac.minus.tuple
  up := (p.up.row hi).tuple
  dn := (p.dn.row hi).tuple.flip
  lb := p.ba.calmPos hi
  la := p.ba.calmNeg.tuple
  lc := p.ac.calmPos.tuple

/-- The middle word. -/
abbrev middle : h.Piece where
  B := p.right.tuple.obj
  A := p.neg.tuple.obj
  C := p.left.tuple.obj
  D := p.d.base.tuple.obj
  E := p.e.base.tuple.obj
  J := p.z.middle.base.tuple.obj
  ba := p.ba.plus.tuple
  ac := p.ac.minus.tuple
  up := p.up.base.tuple
  dn := p.dn.base.tuple
  lb := p.ba.calmPos.tuple
  la := p.ba.calmNeg.tuple
  lc := p.ac.calmPos.tuple

variable (t : h.Trail)

lemma peel_left (hi : i ∈ I) (ha : a ∈ N) (rL : t.Q.Rigid S L)
    (base : ∀ ⦃c⦄ (hc : c ∈ L), (p.primitive hi ha hc).discrepancy t = 𝟙 _) :
    (p.inner hi ha).discrepancy t = 𝟙 _ := by
  apply ((p.z.row hi).row ha).pull_ext rL
  intro c hc
  rw [Category.id_comp]
  refine ((p.inner hi ha).commutes (p.primitive hi ha hc) t
    (𝟙 _) (𝟙 _) (p.left.leg hc).hom (𝟙 _) ((p.e.row ha).leg hc).hom _
    (p.ba.v hi ha).square_id ((p.ac.row ha).leg hc).flip
    ((p.up.cell hi ha).leg hc).flip ((p.dn.cell hi ha).leg hc).flip).trans ?_
  rw [base hc, Category.comp_id]

lemma peel_neg (hi : i ∈ I) (rN : t.Q.Rigid S N)
    (base : ∀ ⦃a⦄ (ha : a ∈ N), (p.inner hi ha).discrepancy t = 𝟙 _) :
    (p.second hi).discrepancy t = 𝟙 _ := by
  apply (p.z.middle.row hi).pull_ext rN (.pull rN _)
  intro a ha
  rw [Category.comp_id]
  refine ((p.inner hi ha).commutes (p.second hi) t
    (𝟙 _) (p.neg.leg ha).hom (𝟙 _) ((p.d.row hi).leg ha).hom (p.e.base.leg ha).hom _
    ((p.ba.col hi).leg ha).flip (p.ac.minus.leg ha)
    ((p.up.row hi).leg ha) ((p.dn.row hi).leg ha).flip).symm.trans ?_
  rw [base ha, Category.id_comp]

lemma peel_right (rI : t.Q.Rigid S I)
    (base : ∀ ⦃i⦄ (hi : i ∈ I), (p.second hi).discrepancy t = 𝟙 _) :
    p.middle.discrepancy t = 𝟙 _ := by
  apply p.z.middle.base.pull_ext rI
  intro i hi
  rw [Category.id_comp]
  refine (p.middle.commutes (p.second hi) t
    (p.right.leg hi).hom (𝟙 _) (𝟙 _) (p.d.base.leg hi).hom (𝟙 _) _
    (p.ba.plus.leg hi) p.middle.ac.square_id
    (p.up.base.leg hi) (p.dn.base.leg hi)).trans ?_
  rw [base hi, Category.comp_id]

lemma coherent (H : p.Balanced) : (p.middle.patch 0).Coherent := by
  obtain ⟨t, rI, rN, rL, k⟩ := H
  apply p.middle.clean_zero t
  exact p.peel_right t rI (fun _ hi => p.peel_neg t hi rN (fun _ ha =>
    p.peel_left t hi ha rL (fun _ hc => (Piece.clean _ t).mpr (k hi ha hc))))

/-- Span relation after forget. -/
lemma related (v : p.z.Vanish 0) :
    Related (h.J.basicMap p.z.jointLeft) (h.J.basicMap p.z.jointRight)
      (h.J.basicMap p.z.d) (h.J.basicMap p.z.beta) (h.J.basicMap p.z.alpha)
      (h.J.basicMap p.z.e) :=
  fun x y => p.z.relation v (h.J.see ⋙ locD)
    (fun f _ => inferInstanceAs (IsIso (locD.map (h.J.see.map f)))) x y

abbrev stampBA : h.ba.F.boxAll.obj (h.B.basic p.right.tuple) (h.A.basic p.neg.tuple) ≅
    h.D.basic p.d.base.tuple :=
  h.ba.stamp p.ba.plus.tuple .zero

abbrev stampAC : h.ac.F.boxAll.obj (h.A.basic p.neg.tuple) (h.C.basic p.left.tuple) ≅
    h.E.basic p.e.base.tuple :=
  h.ac.stamp p.ac.minus.tuple .zero

abbrev stampL : h.up.F.boxAll.obj (h.D.basic p.u) (h.C.basic p.left.tuple) ≅
    h.J.basic p.z.left.tuple :=
  h.up.stamp p.up.vac.tuple.flip .zero

abbrev stampR : h.dn.F.boxAll.obj (h.B.basic p.right.tuple) (h.E.basic p.w) ≅
    h.J.basic p.z.right.tuple :=
  h.dn.stamp p.dn.vac.tuple .zero

variable {B : h.B.View} {A : h.A.View} {C : h.C.View} {U : h.D.View} {W : h.E.View} {Y : h.J.View}
  [CochainLower B] [CochainLower A] [CochainLower C]
  [CochainUpper Y] [∀ i, Projective (Y.X i)]


/-- Given model/tuple maps for each room, representatives of the two
pair spans and sound endpoint maps, we have the homotopy identity. -/
theorem glue (v : p.z.Vanish 0) (H : p.Balanced)
    {b : B ⟶ h.B.basic p.right.tuple} {a : A ⟶ h.A.basic p.neg.tuple}
    {c : C ⟶ h.C.basic p.left.tuple} {y : Y ⟶ h.J.basic p.z.joint.tuple}
    {u : U ⟶ h.D.basic p.u} {w : W ⟶ h.E.basic p.w}
    {f : U ⟶ h.ba.F.boxAll.obj B A} {g : h.ac.F.boxAll.obj A C ⟶ W}
    {r : Y ⟶ h.up.F.boxAll.obj U C} {s : Y ⟶ h.dn.F.boxAll.obj B W}
    (hf : UpSound (h.D.basicMap p.co.fwd) (h.D.basicMap p.co.back)
      u (h.ba.F.boxAll.map b a ≫ p.stampBA.hom) f)
    (hg : DownSound (h.E.basicMap p.ev.back) (h.E.basicMap p.ev.fwd)
      (h.ac.F.boxAll.map a c ≫ p.stampAC.hom) w g)
    (hr : Endpoint y (h.J.basicMap p.z.jointLeft) (h.up.F.boxAll.map u c ≫ p.stampL.hom) r)
    (hs : Endpoint y (h.J.basicMap p.z.jointRight) (h.dn.F.boxAll.map b w ≫ p.stampR.hom) s) :
    Nonempty (Homotopy (r ≫ snake h.rot f g) s) := by
  have : CochainLower (h.B.basic p.right.tuple) := h.B.lower (p.middle.lb 0)
  have : CochainLower (h.A.basic p.neg.tuple) := h.A.lower (p.middle.la 0)
  have : CochainLower (h.C.basic p.left.tuple) := h.C.lower (p.middle.lc 0)
  refine Related.glue_snake h.rot (p.related v)
    (iM := (h.up.stamp p.up.base.tuple .zero).hom)
    (iS := (h.up.stamp p.up.pair.tuple .zero).hom)
    (jM := (h.dn.stamp p.dn.base.tuple .zero).hom)
    (jT := (h.dn.stamp p.dn.pair.tuple .zero).hom)
    ?_ ?_ ?_ ?_ ?_ hf hg hr hs
  · exact (h.up.forward.raw_leg p.up.fwd .zero).symm
  · exact (h.up.forward.raw_leg p.up.back .zero).symm
  · exact (h.dn.forward.raw_leg₂ p.dn.back .zero).symm
  · exact (h.dn.forward.raw_leg₂ p.dn.fwd .zero).symm
  · exact p.coherent H

end Circuit
end Hall
end BSD.P4.Maneuver

end
end OAI.NumberTheory.BirchSwinnertonDyer
