module

public import OAI.NumberTheory.Langlands.ED.Landing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post
public import OAI.NumberTheory.Langlands.ED.PairPencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.AF.AFAdd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Socket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.LiftOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-! # Landing for direct sums -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith
open scoped Ac
open bip

variable {I : Type} {U : UFrame I}
variable {R S L : Arith} {p : Passage U (fun _ => R) S} {j : I → AddMap L R}

section

variable {A B C : I → L.Bundle} {X Y Z : S.Bundle}

private def Pl
    (a : Bridge p (Post.bundles j A) X)
    (b : Bridge p (Post.bundles j B) Y)
    (r : RelSeq A B) (f : Mor X.obj Y.obj) : Prop :=
  a.Lifts b (Post.rel j r) f

variable [LiftRules p]
variable {a : Bridge p (Post.bundles j A) X}
variable {b : Bridge p (Post.bundles j B) Y}
variable {c : Bridge p (Post.bundles j C) Z}

private lemma Pl.seq {r f s g} (h : Pl a b r f) (k : Pl b c s g) :
    Pl a c (fun i => r i ≫ᵣ s i) (f ≫ₐ g) := by
  unfold Pl at *
  exact (h.seq k).congr (.of_forall fun i => ((j i).exactG.relMap_seq ..).symm)

private lemma Pl.add {r f s g} (h : Pl a b r f) (k : Pl a b s g) :
    Pl a b (fun i => r i + s i) (f + g) := by
  unfold Pl at *
  exact (h.add k).congr (.of_forall fun i => ((j i).exactG.relMap_add ..).symm)

private lemma pl (u : ∀ i, Mor (A i).obj (B i).obj)
    {f} (e : a.mor b (fun i => (j i).c.map (u i)) = f) :
    Pl a b (fun i => ((A i).map (B i) (u i)).asRel) f := by
  subst f
  refine (a.lifts_mor b _).congr (.of_forall fun i => ?_)
  rw [Post.rel,AF.relMap_asRel]
  exact congrArg Mor.asRel ((j i).bundle_map ..)

end

variable [Division] {d : Type} [Fintype d]

/-- Use a block-matrix relation for the arrows. -/
def RelDiagram.direct (X Y : RelDiagram d L) : RelDiagram d L where
  obj W := (X W).bip (Y W)
  rel {W V} f :=
    let Z U := (X U).bip (Y U)
    (((Z W).map (X W) fst).asRel ≫ᵣ X.rel f ≫ᵣ ((X V).map (Z V) inl).asRel) +
    (((Z W).map (Y W) snd).asRel ≫ᵣ Y.rel f ≫ᵣ ((Y V).map (Z V) inr).asRel)

lemma Lands.direct_post [LiftRules p] {X Y : I → RelDiagram d L} {A B : Diagram d S.B}
    (x : Lands p (fun i => (X i).post (j i)) A)
    (y : Lands p (fun i => (Y i).post (j i)) B) :
    Lands p (fun i => ((X i).direct (Y i)).post (j i)) (A.direct B) := by
  obtain ⟨a,h⟩ := x.some
  obtain ⟨b,k⟩ := y.some
  refine ⟨(⟨fun W => Bridge.socketPair j (a W) (b W),?_⟩)⟩
  intro W V f
  have i : Pl (j := j) (a W) (a V) (fun u => (X u).rel f) (A.map f) := h f
  have k' : Pl (j := j) (b W) (b V) (fun u => (Y u).rel f) (B.map f) := k f
  have c := ((pl _ (Bridge.socketPair_fst j (a W) (b W))).seq
    (i.seq (pl _ (Bridge.socketPair_inl j (a V) (b V))))).add
    ((pl _ (Bridge.socketPair_snd j (a W) (b W))).seq
    (k'.seq (pl _ (Bridge.socketPair_inr j (a V) (b V)))))
  dsimp only [Diagram.direct]
  rw [bip.map_eq_desc]
  exact c

end OAI.NumberTheory.Langlands.ED
