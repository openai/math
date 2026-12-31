module

public import OAI.NumberTheory.Langlands.AG.GD.Token
public import OAI.NumberTheory.Langlands.AG.GD.CanNet
public import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.GD.Composition

/-!
# Pair classifier

A cospan between two tokens determines an affine point of their pair space,
the space of arrows with source and target coming from these tokens.
This describes morphisms of cospans: given a factorization between the
assigned points one gets a factorization of cospans.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Fluid.Cover Space

namespace GD
variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {A B C D : CommAlgCat.{0} k} {x : X A} {y : X B} {z : X C}

/-- Pair classifier -/
def pairSpace (G : GD X) (x : X A) (y : X B) : Space k :=
  pb (pb.snd (ofPoint x) G.src ≫ G.tgt) (ofPoint y)

namespace Pair

def left : G.pairSpace x y ⟶ Spec A := pb.fst _ _ ≫ pb.fst _ _
def right : G.pairSpace x y ⟶ Spec B := pb.snd _ _
def arrow : G.pairSpace x y ⟶ G.arr := pb.fst _ _ ≫ pb.snd _ _

lemma arrow_edge (p : G.pairSpace x y C) :
    G.Edge (arrow.app p) (X.map (left.app p) x) (X.map (right.app p) y) :=
  ⟨p.val.1.property.symm, p.property⟩

lemma ext {p q : G.pairSpace x y C}
    (l : left.app p = left.app q) (r : right.app p = right.app q)
    (a : arrow.app p = arrow.app q) : p = q :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext l a)) r)

section
variable (a : G.token.hom x z) (b : G.token.hom y z)

def assign : G.pairSpace x y C :=
  let m := (label_edge a).comp (label_edge b).inv
  ⟨(⟨(⌊a⌋ₐ, _), m.src.symm⟩, ⌊b⌋ₐ), m.tgt⟩

@[simp] lemma left_assign : left.app (assign a b) = ⌊a⌋ₐ := rfl
@[simp] lemma right_assign : right.app (assign a b) = ⌊b⌋ₐ := rfl

lemma factor : G.comp (arrow.app (assign a b)) (label b)
    ((arrow_edge (assign a b)).link (label_edge b)) = label a := by
  have e := G.assoc (label a) (G.inv.app (label b)) (label b) (by simp) (by simp)
  simp only [G.inv_comp, G.comp_id] at e
  exact e

set_option backward.isDefEq.respectTransparency.types false in
lemma post {w : X D} (f : G.token.hom z w) :
    (G.pairSpace x y).map ⌊f⌋ₐ (assign a b) = assign (a ≫ₐ f) (b ≫ₐ f) := by
  refine ext (by simp) (by simp) ?_
  rw [arrow.naturality]
  have e := congrArg (G.arr.map ⌊f⌋ₐ) (factor a b)
  rw [G.map_comp] at e
  have r : label (a ≫ₐ f) = G.comp
      (G.arr.map ⌊f⌋ₐ (arrow.app (assign a b))) (label (b ≫ₐ f))
      (by simp [(arrow_edge _).tgt]) := by
    refine (label_comp a f).trans ?_
    refine (G.comp_congr (h' := by simp [e]) e.symm rfl).trans ?_
    exact G.assoc ..
  exact G.cancel_right ((factor (a ≫ₐ f) (b ≫ₐ f)).trans r).symm

lemma lift {w : X D} (a' : G.token.hom x w) (b' : G.token.hom y w) (φ : C ⟶ D)
    (e : (G.pairSpace x y).map φ (assign a b) = assign a' b') :
    ∃ f, ⌊f⌋ₐ = φ ∧ a ≫ₐ f = a' ∧ b ≫ₐ f = b' := by
  obtain ⟨f, rfl, rfl⟩ := (all_cart b).lift φ b' (congrArg right.app e)
  rw [post] at e
  refine ⟨f, rfl, token_ext (congrArg left.app e) ?_, rfl⟩
  exact (factor ..).symm.trans ((G.comp_congr (congrArg arrow.app e) rfl).trans (factor a' _))

end

lemma flat_left (g : G.CanNet) (hy : Flat (ofPoint y)) :
    Flat (left : G.pairSpace x y ⟶ _) :=
  (hy.pb_fst _).comp (g.src.pb_fst _)

lemma flat_right (g : G.CanNet) (hx : Flat (ofPoint x)) :
    Flat (right : G.pairSpace x y ⟶ _) := by
  have i : G.inv ≫ G.inv = 𝟙 _ := hom_ext fun _ a => G.inv_twice a
  have : IsIso G.inv := ⟨G.inv, i, i⟩
  have t : Flat G.tgt := by
    rw [← show G.inv ≫ G.src = G.tgt from hom_ext fun _ a => G.src_inv a]
    exact ((OpenImm.of_isIso _).locally _).comp g.src
  exact ((hx.pb_snd _).comp t).pb_snd _

lemma scheme (g : G.CanNet) (hy : Flat (ofPoint y)) : IsScheme (G.pairSpace x y) :=
  (flat_left g hy).representable.scheme

lemma qcqs (g : G.GoodNet) (hy : Flat (ofPoint y)) : QcqsScheme (G.pairSpace x y) := by
  have s : QcqsMap G.src := ⟨g.src.representable, g.qc_src, g.qs_src⟩
  have t := qcqsMap (ofPoint y ≫ toPt X)
  have u : QcqsMap (ofPoint y) :=
    ⟨hy.representable, .of_comp t.qc g.qs, .of_comp t.qs⟩
  exact ((u.pb_fst _).comp (s.pb_fst _)).scheme

lemma flat_eval {p : X A} (hp : Flat (ofPoint p))
    {f : X ⟶ Spec B} (hf : Flat f) : FF (f.app p) := by
  have t := hp.comp hf
  rw [ofPoint_comp] at t
  exact Locally.spec (show Flat (Spec.map (f.app p)) from t)

lemma flat_map {φ : A ⟶ B} (hx : Flat (ofPoint x)) (hf : FF φ) :
    Flat (ofPoint (X.map φ x)) := by
  rw [ofPoint_map]
  exact Locally.comp (locally_spec.mpr hf) hx

lemma flat_legs (g : G.CanNet) (hx : Flat (ofPoint x)) (hy : Flat (ofPoint y))
    {a : G.token.hom x z} {b : G.token.hom y z}
    (hp : Flat (ofPoint (assign a b))) : FF ⌊a⌋ₐ ∧ FF ⌊b⌋ₐ :=
  ⟨flat_eval hp (flat_left g hy), flat_eval hp (flat_right g hx)⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma realize (g : G.CanNet) (hx : Flat (ofPoint x)) (hy : Flat (ofPoint y))
    {p : G.pairSpace x y C} (hp : Flat (ofPoint p)) :
    ∃ (z : X C) (a : G.token.hom x z) (b : G.token.hom y z),
      Flat (ofPoint z) ∧ assign a b = p := by
  let a : G.token.hom x (X.map (right.app p) y) := ⟨_, ⟨_, arrow_edge p⟩⟩
  let b := G.jump (x := y) (right.app p) rfl
  refine ⟨_, a, b, flat_map hy (flat_eval hp (flat_right g hx)), ext rfl rfl ?_⟩
  change _ = label a
  simpa only [b, label_jump, G.comp_id] using factor a b

end Pair
end GD
end OAI.NumberTheory.Langlands.AG
