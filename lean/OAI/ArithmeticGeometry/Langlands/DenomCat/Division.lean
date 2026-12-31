module

public import OAI.ArithmeticGeometry.Langlands.DenomCat.DC.Tensor
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Dividing in the denominator category -/

/-! ## Spectator solutions persist under tensor functors -/

open OAI.CategoryTheory.Langlands OAI.NumberTheory.Langlands

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.DenomCat

open scoped Ac

variable {C D E : Ac} [Tensor C] [Tensor D] [Tensor E]

private lemma braid (F : TFun C D) (X Y Z : C) :
    (F.mul X Y).hom ▷ₐ F Z ≫ₐ (F.mul ..).hom ≫ₐ F.map (sw ..) =
      sw .. ≫ₐ (F.mul X Z).hom ▷ₐ F Y ≫ₐ (F.mul ..).hom := by
  simp only [sw, tSwapRight_hom, AF.map_seq, Mor.seq_assoc]
  rw [← raₐ% F.mul_nat_right]
  rw [← raₐ% wr_seq, F.braid, wr_seq, Mor.seq_assoc, raₐ% F.assoc, F.braid, raₐ% tBraid_nat]

variable {P u : C}

/-- D writes P as d ⊗ u so that s acts by swapping the two u's. -/
def Solves (F : TFun C D) (s : Mor (P ⊗ₒ u) (P ⊗ₒ u)) (d : D) : Prop :=
  ∃ e : IsoA (d ⊗ₒ F u) (F P),
    e.hom ▷ₐ F u ≫ₐ (F.mul ..).hom ≫ₐ F.map s =
      sw .. ≫ₐ e.hom ▷ₐ F u ≫ₐ (F.mul ..).hom

variable {F : TFun C D} {s : Mor (P ⊗ₒ u) (P ⊗ₒ u)} {d : D}

lemma Solves.post (h : Solves F s d) (G : TFun D E) :
    Solves (F.seq G) s (G d) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(G.mul ..).trans (G.iso e), ?_⟩
  simp only [TFun.seq, STFun.seq, AF.seq, IsoA.trans, AF.iso, wr_seq, Mor.seq_assoc]
  simp only [raₐ% G.mul_nat_right, ← G.map_seq]
  rw [he, G.map_seq, raₐ% braid]

lemma Solves.iso (h : Solves F s d) {G : TFun C D} (t : TI F G) :
    Solves G s d := by
  obtain ⟨e, he⟩ := h
  let a := (tLeft d).iso (t.app u)
  let e' := a.symm.trans (e.trans (t.app P))
  have e_nat : d ◁ₐ (t.app u).hom ≫ₐ e'.hom = e.hom ≫ₐ (t.app P).hom :=
    a.hom_inv_seq _
  refine ⟨e', ?_⟩
  suffices
      (d ◁ₐ (t.app u).hom) ⊗ₐ (t.app u).hom ≫ₐ
        e'.hom ▷ₐ G u ≫ₐ (G.mul ..).hom ≫ₐ G.map s =
      (d ◁ₐ (t.app u).hom) ⊗ₐ (t.app u).hom ≫ₐ sw .. ≫ₐ
        e'.hom ▷ₐ G u ≫ₐ (G.mul ..).hom from
    (a.tensor (t.app u)).hom_isIso.cancel_left.mp this
  have w : (d ◁ₐ (t.app u).hom) ⊗ₐ (t.app u).hom ≫ₐ e'.hom ▷ₐ G u =
      e.hom ▷ₐ F u ≫ₐ (t.app P).hom ⊗ₐ (t.app u).hom := by
    rw [tMap_seq_tMap, e_nat, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]
  unfold sw
  rw [raₐ% tSwapRight_nat, raₐ% w, raₐ% w, ← raₐ% t.mul, ← t.mul, ← t.natural, raₐ% he]

end OAI.ArithmeticGeometry.Langlands.DenomCat

end

/-!
## Solution by adjoining denominator objects

Suppose s is a swap on P u. Choose d = P with denominator u, with
padding to use only the admitted denominators. Now d u is supposed
to be P. To check this we compare it first with the model of P
using the same denominator. This just takes an intertwiner
of the two exchanges. For this we can use s itself (the formula
expressing that it intertwines reduces to braid with involutivity).

This supplies the desired isomorphism. The final check, that it
realizes s, is again braid.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.DenomCat.DC
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : Admits C}
variable {P u v : C}

def model (P : C) {u} (hu : r.good u) : DC r where
  num := P ⊗ₒ u
  den := u
  ok := hu
  swap := sw ..
  valid := {
    tri := by simp only [Tri, sw, tSwapRight_hom]; strings
    inv := tSwapRight_invol ..
  }

set_option backward.isDefEq.respectTransparency.types false in
lemma withdraw (P : C) {u} (hu : r.good u) :
    ∃ e : IsoA (model P hu) (bare r P),
      e.hom.crossing = (tRUnit (P ⊗ₒ u)).hom := by
  refine ⟨⟨⟨(tRUnit (P ⊗ₒ u)).hom, ?_, ?_⟩, ⟨(tRUnit (P ⊗ₒ u)).inv, ?_, ?_⟩,
    Arrow.eq ?_, Arrow.eq ?_⟩, rfl⟩
  all_goals
    simp only [Tri, model, bare, Obj.base, sw, tSwapRight_hom, cross_id]
    strings

lemma spell (X : DC r) (j : IsoA X.num (P ⊗ₒ X.den))
    (sq : j.hom ▷ₐ X.den ≫ₐ sw .. = X.swap ≫ₐ j.hom ▷ₐ X.den) :
    ∃ e : IsoA X (bare r P),
      e.hom.crossing = (tRUnit X.num).hom ≫ₐ j.hom := by
  obtain ⟨a, pa⟩ := Picture.iso (A := X) (B := model P X.ok) (i := .refl X.den) j sq
  obtain ⟨b, pb⟩ := withdraw P X.ok
  refine ⟨a.trans b, ?_⟩
  rw [IsoA.trans_hom, pa.first, pb]
  strings!

variable {s : Mor (P ⊗ₒ u) (P ⊗ₒ u)} (hs : Swap s) (hv : r.good (u ⊗ₒ v))

/-- The formal quotient with exchange s, using enough denominator. -/
def d (hs : Swap s) (hv : r.good (u ⊗ₒ v)) : DC r where
  num := P ⊗ₒ v
  den := u ⊗ₒ v
  ok := hv
  swap := beside s (tBraid v v).hom
  valid := hs.pair (swapTwin v)

local notation "X" => d hs hv ⊗ₒ bare r u

def j : IsoA (X).num (P ⊗ₒ (X).den) :=
  (tSwapRight P v u).trans <|
    (hs.iso.iso.tensor (.refl v)).trans <|
      (tAssoc P u v).trans <|
        (.tensor (.refl P) (tRUnit _).symm)

lemma j_hom : (j hs hv).hom =
    sw .. ≫ₐ s ▷ₐ v ≫ₐ (tAssoc ..).hom ≫ₐ P ◁ₐ (tRUnit _).inv := rfl

lemma square :
    (j hs hv).hom ▷ₐ (X).den ≫ₐ sw .. = (X).swap ≫ₐ (j hs hv).hom ▷ₐ (X).den := by
  have a : s ▷ₐ u ≫ₐ sw .. = sw .. ≫ₐ s ▷ₐ u ≫ₐ sw .. ≫ₐ s ▷ₐ u := by
    rw [← raₐ% (show _ = _ from hs.tri), ← wr_seq, hs.inv, tMap_aid, Mor.seq_aid]
  rw [j_hom, swap_mul]
  let pack := (tAssoc P u v).hom ≫ₐ P ◁ₐ (tRUnit _).inv
  refine Eq.trans ?_ ((congrArg
    (fun m => sw P v u ⊗ₐ (tRUnit (u ⊗ₒ v)).hom ≫ₐ
      (tInterchange ..).hom ≫ₐ m ⊗ₐ (tBraid v v).hom ≫ₐ (tInterchange ..).inv ≫ₐ
      pack ⊗ₐ (tRUnit _).inv) a).trans ?_)
  · simp only [pack, sw, tSwapRight_hom, tInterchange]
    strings!
  · simp only [pack, sw, tSwapRight_hom, d, bare, Obj.base, beside, tInterchange]
    strings!

lemma picSw (A B K : DC r) :
    Picture (tSwapRight A.den B.den K.den) (sw A B K) (sw A.num B.num K.num) :=
  ((picture_braid A B).tensor (Picture.id K)).seq
    ((picture_assoc B A K).seq (picture_braid B (A ⊗ₒ K)))

include hs hv

/-- Realize s. Only u v need be an admitted denominator. -/
public theorem division :
    ∃ D, Solves (embed r) s D := by
  obtain ⟨e, he⟩ := spell X (j hs hv) (square hs hv)
  refine ⟨d hs hv, e, ?_⟩
  change e.hom ▷ₐ bare r u ≫ₐ (join ..).hom ≫ₐ plain r s =
    sw .. ≫ₐ e.hom ▷ₐ bare r u ≫ₐ (join ..).hom
  apply ext
  erw [← Mor.seq_assoc, (plain_pic ..).second, (join_pic ..).second,
    (picSw ..).first, (join_pic ..).second, cross_mul, he, j_hom, cross_id]
  have h (A B C' : C) : (tSwapRight A B C').inv = sw A C' B :=
    (tSwapRight ..).hom_isIso.cancel_left.mp
      ((tSwapRight ..).hom_inv.trans (tSwapRight_invol A B C').symm)
  rw [h]
  -- Crossings after the substitutions: domain (up to units) P v u u;
  -- range P u u v (numerator P u, denominator u v). Both are obtained
  -- from the braid diagrams on P u u by carrying along v.
  refine Eq.trans ?_ ((congrArg
    (fun m => (tRUnit (((P ⊗ₒ v) ⊗ₒ u) ⊗ₒ u)).hom ≫ₐ
      sw .. ▷ₐ u ≫ₐ sw .. ≫ₐ
      m ▷ₐ v ≫ₐ
      (tAssoc ..).hom ≫ₐ (P ⊗ₒ u) ◁ₐ ((tRUnit _).inv ≫ₐ (tRUnit _).inv))
    hs.tri).trans ?_)
  all_goals
    simp only [bare, Obj.base, beside, sw, tSwapRight_hom, tInterchange]
    strings!

end OAI.ArithmeticGeometry.Langlands.DenomCat.DC
