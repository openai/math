module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TintPeel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TintCells
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mix.Filter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain

/-!
# Peeled transfer (implementation)
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
  {B : Type*} {T : B → C} {k : ℤ}

namespace Cell

variable {ι κ μ : Type*} [Preorder ι] [Preorder κ] [Preorder μ]
  {c : Cell ι} {d : Cell κ} {e : Cell μ}
  [c.HasCochain C] [d.HasCochain C] [e.HasCochain C]
  {X Y Z : κ ⥤ C} {x : Tint T X} {y : Tint T Y} {z : Tint T Z}
  {f : X ⟶ Y} {g : Y ⟶ Z}

private lemma Change.null {l r : ℤ} (E : Change c d r) (h : d.Null k x y f) (le : l + r ≤ k) :
    c.Null l (x.pull E.functor) (y.pull E.functor) (E.pullMap f) := by
  refine Contracts.of_factor (Contracts.shift h r le)
    (E.cochainIso X).hom (E.cochainIso Y).inv ?_ ?_ ?_
  · intro n
    change Color.Good _ ((d.palette x).app (n+r)) (E.termHom X _ _)
    rw [d.good_iff_π]
    intro j
    obtain ⟨i,rfl⟩ := E.e.surjective j
    rw [E.termHom_π X rfl]
    exact (c.good_π (x.pull E.functor) _ i).zsmul _

  · intro n
    change Color.Good ((d.palette y).app (n+r)) _ (E.termInv Y _ _)
    erw [c.good_iff_π]
    intro i
    erw [E.termInv_π Y rfl]
    exact (d.good_π y _ (E.e i)).zsmul _
  · erw [← E.cochainIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

namespace Embedding

variable (a : Embedding c d) (x : Tint T X)

private lemma good_resTerm (n) :
    Color.Good ((d.palette x).app n)
      ((c.palette (x.pull a.functor)).app n) (a.resTerm X n) := by
  rw [c.good_iff_π]
  intro i
  erw [a.resTerm_π]
  exact d.good_π x n (a i)

private lemma good_inclTerm (n) :
    Color.Good ((c.palette (x.pull a.functor)).app n)
      ((d.palette x).app n) (a.inclTerm X n) := by
  rw [d.good_iff_π]
  intro j
  by_cases h : j ∈ Set.range a
  · obtain ⟨i,rfl⟩ := h
    erw [a.inclTerm_π]
    exact c.good_π (x.pull a.functor) n i
  · erw [a.inclTerm_π_zero _ _ _ h]
    exact Color.Good.zero

end Embedding

private lemma Decomp.peels {a : Embedding c d} {b : Embedding e d} (h : Decomp a b)
    (hf : Tint.Good x y f)
    (hn : e.Null (k+1) (x.pull b.functor) (y.pull b.functor) (b.pullMap f)) :
    Peels k (d.palette x) (c.palette (x.pull a.functor)) (d.palette y)
      (a.res X h.lower) (a.res Y h.lower)
      (d.cochainMap f) (c.cochainMap (a.pullMap f)) :=
  Peels.of_contracts (i := b.incl X h.upper) (i' := b.incl Y h.upper)
    (b.resTerm X) (a.inclTerm X) (b.inclTerm_resTerm X) (a.inclTerm_resTerm X)
    (b.resTerm_inclTerm_add a X h.isCompl.symm)
    (b.good_resTerm x) (a.good_inclTerm x)
    (d.valid_palette x) (d.valid_palette y)
    (.ofHom (d.good_cochainMap hf)) (.ofHom (b.good_inclTerm y))
    hn (b.incl_naturality _ f).symm (a.res_naturality _ f) (h.incl_res Y)

namespace FaceMap

open Functor

private def Fills (a : FaceMap c d) (k : ℤ) (x : Tint T X) (y : Tint T Y) (f : X ⟶ Y) :=
  Peels k (d.palette x) (c.palette (x.pull a.functor)) (d.palette y)
    (a.res X) (a.res Y) (d.cochainMap f) (c.cochainMap (whiskerLeft a.functor f))

private lemma fills_bij (a : FaceMap c d) (h : Function.Bijective a)
    (hf : Tint.Good x y f) : a.Fills k x y f := by
  have := a.isIso_res h X
  exact Peels.of_inv (.ofHom (d.good_cochainMap hf))
    (.ofHom (a.good_inv_res x h.surjective)) (a.res_naturality f)

private lemma fills_trans (b : FaceMap e c) (a : FaceMap c d)
    (hf : Tint.Good x y f)
    (h : b.Fills k (x.pull a.functor) (y.pull a.functor) (whiskerLeft a.functor f))
    (h' : a.Fills k y z g) :
    (b.trans a).Fills k x z (f ≫ g) := by
  have e1 : d.cochainMap (f ≫ g) = d.cochainMap f ≫ d.cochainMap g :=
    d.cochainFunctor.map_comp _ _
  have e2 : e.cochainMap (whiskerLeft (b.trans a).functor (f ≫ g)) =
      e.cochainMap (whiskerLeft (b.trans a).functor f) ≫
      e.cochainMap (whiskerLeft (b.trans a).functor g) :=
    e.cochainFunctor.map_comp (whiskerLeft _ f) (whiskerLeft _ g)
  rw [Fills, res_trans, res_trans, e1, e2]
  exact Peels.comp h h'
    (.ofHom (a.good_res x)) (.ofHom (d.good_cochainMap hf))
    (a.res_naturality f) (b.res_naturality (whiskerLeft a.functor g))

end FaceMap
end Cell

namespace Mix

open Functor

variable {I : Type*} [LinearOrder I] {J K : Finset I} [HasFiniteBiproducts C]

public theorem transfer_impl (r k : ℤ) {N : ℕ} (hN : N = Nat.card (Faces K))
    (X : ℕ → Mix J K ⥤ C) (x : ∀ i, Tint T (X i))

    (v : ∀ i, X i ⟶ X (i+1)) (w : ∀ i, X 0 ⟶ X i)
    (w0 : w 0 = 𝟙 _) (wsucc : ∀ i < N, w (i+1) = w i ≫ v i)
    (good : ∀ i < N, Tint.Good (x i) (x (i+1)) (v i))
    (row : ∀ i < N, ∀ A : Faces K,
      (cubeFr (J \ A.1)).Null (k + 1 - r - A.1.card)
        ((x i).pull (rowFunctor J A))
        ((x (i+1)).pull (rowFunctor J A))
        (Functor.whiskerLeft (rowFunctor J A) (v i))) :
    Peels k
      (((cell J K).offset r).palette (x 0))
      (((simplex J).offset r).palette ((x 0).pull ((sourceMap J K).offset r).functor))
      (((cell J K).offset r).palette (x N))
      (((sourceMap J K).offset r).res (X 0))
      (((sourceMap J K).offset r).res (X N))
      (((cell J K).offset r).cochainMap (w N))
      (((simplex J).offset r).cochainMap
        (Functor.whiskerLeft ((sourceMap J K).offset r).functor (w N))) := by
  have gw (i) (hi : i ≤ N) : Tint.Good (x 0) (x i) (w i) := by
    induction i with
    | zero => rw [w0]; exact Tint.Good.id
    | succ i ih =>
      rw [wsucc i hi]
      exact (ih (by omega)).comp (good i hi)

  let q (d : Down K) := (d.face J).offset r
  let s (d : Down K) := (d.fromSource J).offset r
  let t (d : Down K) i := (x i).pull (q d).functor

  have aux (d : Down K) : ∀ n, d.size = n → n ≤ N →
      (s d).Fills k (t d 0) (t d n) (whiskerLeft (q d).functor (w n)) := by
    induction d using Down.induction with
    | bot =>
      intro n _ hn
      exact (s ⊥).fills_bij (Down.bij_bot J) ((gw n hn).pull _)
    | step d c A ha he card ih =>
      intro n en hn
      let i := c.size
      obtain rfl : i + 1 = n := card.trans en
      have hi : i < N := hn
      have h : c.rows ⊆ d.rows := he ▸ Set.sdiff_subset
      let a := (Down.embedFace J h).offset r
      rw [wsucc i hi, whiskerLeft_comp]
      refine (s c).fills_trans a ((gw i hi.le).pull (q d).functor) (ih i rfl hi.le) ?_

      have hn := (rowChange J A r).null (l := k+1) (row i hi A) (by omega)
      have hp := (Down.decomp J r ha h he).peels (k := k)
        ((good i hi).pull (q d).functor) hn
      exact hp

  change ((s ⊤).trans (q ⊤)).Fills k (x 0) (x N) (w N)
  rw [← Category.comp_id (w N)]
  exact (s ⊤).fills_trans (q ⊤) (gw _ le_rfl)
    (aux ⊤ N (Down.size_top.trans hN.symm) le_rfl)
    ((q ⊤).fills_bij (Down.bij_top J) Tint.Good.id)

end Mix
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
