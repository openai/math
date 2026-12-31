module

public import OAI.NumberTheory.Langlands.Fock.GridTransfer

/-! Lifting braidings and associators on generators to cells. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory DG
open Touch.PureTest
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {E : Ac.{0}} {A : DGCat.{0}} {j : E ⥤ A.Obj}

/-- Change coordinates when already charted at both ends. -/
theorem Plots.adjust {x y : E} {f : Mor x y} {p q p' q' u v a b} {X Y : A.Obj}
    (h : Plots j p q f u)
    (l : Plots j p p' (aid x) a) (r : Plots j q q' (aid y) b)
    (s : Chart j x X p') (t : Chart j y Y q') (k : Cord.Links v X Y)
    (sq : a ≫ₛ v = u ≫ₛ b) : Plots j p' q' f v :=
  h.along l r (k.src.trans (s.links.tgt.symm.trans l.right.links.tgt))
    (k.tgt.trans (t.links.tgt.symm.trans r.right.links.tgt)) sq

variable [Stable A]

namespace Token.Detects

variable (d : Detects j)
include d

theorem bridge {K : DG.Shape} (T : Touch K) (pure : T.PureTest) (X Y : Diag K A)
    {x y : T.Idx → E} (α : ∀ i, IsoA (x i) (y i)) {p q : T.Idx → Cord A}
    (l : ∀ i, Chart j (x i) (X.ob (T.v i)) (p i))
    (r : ∀ i, Chart j (y i) (Y.ob (T.v i)) (q i))
    (nat : ∀ {i k} (f : T.step i k), ∃ (a : Mor (x i) (x k)) (b : Mor (y i) (y k)),
      Plots j (p i) (p k) a (T.go X f) ∧ Plots j (q i) (q k) b (T.go Y f) ∧
        a ≫ₐ (α k).hom = (α i).hom ≫ₐ b) :
    ∃ e : Cord (K ⤇ A), e.Links X Y ∧
      ∀ i, Plots j (p i) (q i) (α i).hom (e.tip (T.v i)) := by
  choose u k h using fun i => (l i).lift (r i) (α i).hom_isIso
  have g : T.Tight X Y := pure (fun i t =>
    (d.noNeg _ _).of_iso (l i).links.iso (r t).links.iso)
  obtain ⟨e,e₁,e₂⟩ := g.rigid.link u k (fun {i t} f => by
    obtain ⟨_,_,a,b,c⟩ := nat f
    exact (a.seq (h t)).ext ((h i).seq b) c)
  exact ⟨e,e₁,fun i => by rw [e₂]; exact h i⟩

theorem br {m n} (P : Weft j m) (Q : Weft j n)
    (β : ∀ x y, IsoA (m x y) (n y x))
    (nat : ∀ {x x' y y'} (f : Mor x x') (g : Mor y y'),
      m.map f g ≫ₐ (β x' y').hom = (β x y).hom ≫ₐ n.map g f) :
    ∃ b, BrMatches P Q β b := by
  let T := Touch.ofFunctor j
  obtain ⟨b,k,h⟩ := d.bridge (T.tensor T) (tensor d.pure d.pure)
    P.prod Q.prod.flipBia
    (fun i => β i.1 i.2)
    (fun i => P.mul (chart_plain j i.1) (chart_plain j i.2))
    (fun i => Q.mul (chart_plain j i.2) (chart_plain j i.1))
    (by
      rintro _ _ ⟨f,g⟩
      let t := (seedArrow j f).trip.tensor (seedArrow j g).trip
      refine ⟨_,_,?_,?_,nat f g⟩
      · change Plots _ _ _ _ (t.run _)
        unfold t; rewrite [Bia.run]
        exact P.map (plots_plain ..) (plots_plain ..)
      · change Plots _ _ _ _ (t.run _)
        unfold t; rewrite [Bia.run_flipBia]
        exact Q.map (plots_plain ..) (plots_plain ..))
  have v : BrCell P.prod Q.prod b := k
  refine ⟨b,v,?_⟩
  intro X Y x y p q a c
  exact (h (x,y)).adjust
    (P.map_id a.arrow c.arrow)
    (Q.map_id c.arrow a.arrow)
    (P.mul a c) (Q.mul c a) (v.link X Y) (v.square a.links c.links)

theorem ass {m n r s} (P : Weft j m) (Q : Weft j n) (R : Weft j r) (S : Weft j s)
    (α : ∀ x y z, IsoA (n (m x y) z) (s x (r y z)))
    (nat : ∀ {x x' y y' z z'} (f : Mor x x') (g : Mor y y') (h : Mor z z'),
      n.map (m.map f g) h ≫ₐ (α x' y' z').hom =
      (α x y z).hom ≫ₐ s.map f (r.map g h)) :
    ∃ a, AssMatches P Q R S α a := by
  let T := Touch.ofFunctor j
  obtain ⟨a,k,h⟩ := d.bridge ((T.tensor T).tensor T) (tensor (tensor d.pure d.pure) d.pure)
    (P.prod.lhs Q.prod) (R.prod.rhs S.prod)
    (fun i => α i.1.1 i.1.2 i.2)
    (fun i => Q.mul (P.mul (chart_plain j i.1.1) (chart_plain j i.1.2)) (chart_plain j i.2))
    (fun i => S.mul (chart_plain j i.1.1) (R.mul (chart_plain j i.1.2) (chart_plain j i.2)))
    (by
      rintro _ _ ⟨⟨f,g⟩,k⟩
      let t := ((seedArrow j f).trip.tensor (seedArrow j g).trip).tensor (seedArrow j k).trip
      refine ⟨_,_,?_,?_,nat f g k⟩
      · change Plots _ _ _ _ (t.run _)
        unfold t; rewrite [Bia.run_lhs]
        exact Q.map (P.map (plots_plain ..) (plots_plain ..)) (plots_plain ..)
      · change Plots _ _ _ _ (t.run _)
        unfold t; rewrite [Bia.run_rhs]
        exact S.map (plots_plain ..) (R.map (plots_plain ..) (plots_plain ..)))
  have v : AssCell P.prod Q.prod R.prod S.prod a := k
  refine ⟨a,v,?_⟩
  intro X Y Z x y z p q r l m n
  exact (h ((x,y),z)).adjust
    (Q.map_id (P.map_id l.arrow m.arrow) n.arrow)
    (S.map_id l.arrow (R.map_id m.arrow n.arrow))
    (Q.mul (P.mul l m) n) (S.mul l (R.mul m n)) (v.link X Y Z)
    (v.square l.links m.links n.links)

open Ornaments

theorem ornaments {ι : Type} {μ : GrMul (fun _ : Finset ι => E)} (P : Wefts j μ)
    {S : GrSym μ} (c : S.Coherent) : ∃ o, Matches P o S := by
  let b {i k l} (p : PCut i k l) := d.br (P p) (P p.flip) (S.braid p) (c.braid_nat p)
  let a {i k l u v w} (p : PCut i k u) (q : PCut u l w)
      (r : PCut k l v) (s : PCut i v w) :=
    d.ass (P p) (P q) (P r) (P s) (S.assoc p q r s) (c.assoc_nat p q r s)
  let o : Ornaments (products P) := {
    braiding p := (b p).choose
    associator p q r s := (a p q r s).choose
    br p := (b p).choose_spec.valid
    ass p q r s := (a p q r s).choose_spec.valid
  }
  exact ⟨o, fun p => (b p).choose_spec, fun p q r s => (a p q r s).choose_spec⟩

end Token.Detects
end OAI.NumberTheory.Langlands.Fock
