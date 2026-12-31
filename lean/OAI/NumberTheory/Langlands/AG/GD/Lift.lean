module

public import OAI.NumberTheory.Langlands.AG.GD.Token
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.Fluid.Pad

/-!
# Lifting tokens along cartesian groupoid maps

An affine-object pullback gives a left-adjoint lift of a token.
We also record compatibility of the lift of an arrow when factoring
through a second stage (for use in towers).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Space

namespace GD

open Langlands

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
  {f : X ⟶ Y} {u : G.Map H f} {A B C D : CommAlgCat.{0} k}

lemma Map.map_inv_app (u : G.Map H f) (a : G.arr A) :
    u.arr.app (G.inv.app a) = H.inv.app (u.arr.app a) := by
  have h := (u.comp (G.inv.app a) a (by simp)).symm
  refine H.cancel_right (h.trans (Eq.trans ?_ (H.inv_comp _ (by simp)).symm))
  simp

lemma Map.Cart.tgt_sq (h : u.Cart) : IsPullback u.arr G.tgt H.tgt f := by
  refine isPullback_of_app (hom_ext fun _ a => u.tgt a) ?_ ?_
  · intro A a b p q
    have e : G.inv.app a = G.inv.app b := h.sq.app_ext (by simp [u.map_inv_app, p]) (by simpa)
    simpa only [G.inv_twice] using congrArg G.inv.app e
  · intro A b x e
    obtain ⟨a, m, rfl⟩ := h.sq.exists_app (H.inv.app b) x (by simpa)
    exact ⟨G.inv.app a, by rw [u.map_inv_app, m, H.inv_twice], G.tgt_inv _⟩

lemma label_comp_jump {x : X A} {y : X B} {z : X C}
    (a : G.token.hom x y) (φ : B ⟶ C) (e : X.map φ y = z) :
    label (a ≫ₐ G.jump φ e) = G.arr.map φ (label a) := by simp [label_comp]

lemma Map.label_token (u : G.Map H f) {x : X A} {y : X B} (a : G.token.hom x y) :
    label (u.token.map a) = u.arr.app (label a) := rfl

abbrev BaseToken (f : X ⟶ Y) (y : Y A) (φ : A ⟶ B) (x : X B) :=
  IsPullback (Spec.map φ) (ofPoint x) (ofPoint y) f

namespace BaseToken
variable {y : Y A} {φ : A ⟶ B} {x : X B}
  (p : BaseToken f y φ x)

lemma comm (p : BaseToken f y φ x) : Y.map φ y = f.app x := by simpa using p.w_app (𝟙 B)

include p

lemma ext (h : u.Cart) {z : X C} {a b : G.token.hom x z}
    (s : φ ≫ ⌊a⌋ₐ = φ ≫ ⌊b⌋ₐ) (e : u.arr.app (label a) = u.arr.app (label b)) : a = b := by
  have l := h.tgt_sq.app_ext e (by simp)
  exact token_ext (p.app_ext s (by simpa using congrArg G.src.app l)) l

def lift (p : BaseToken f y φ x) (h : u.Cart) : u.token.Lift y where
  R := B
  y := x
  leg := H.jump φ p.comm
  bij {C} z := by
    constructor
    · intro a b e
      have l := congrArg label e
      erw [label_jump_comp, label_jump_comp] at l
      exact p.ext h (congrArg H.token.base e) l
    · intro b
      obtain ⟨l, hl, hz⟩ := h.tgt_sq.exists_app (label b) z (tgt_label b)
      obtain ⟨ψ, m, n⟩ := p.exists_app ⌊b⌋ₐ (G.src.app l) (by erw [← u.src, hl, src_label]; rfl)
      let a : G.token.hom x z := ⟨ψ, ⟨l, n.symm, hz⟩⟩
      exact ⟨a, token_ext m ((label_jump_comp φ p.comm _).trans hl)⟩

variable {y' : Y C} {ψ : C ⟶ D} {x' : X D}
  (q : BaseToken f y' ψ x') (h : u.Cart)

/-- Spell out result type for use with comparison jumps. -/
def map (b : H.token.hom y y') : G.token.hom x x' :=
  (p.lift h).map (q.lift h) b

lemma map_base (b : H.token.hom y y') :
    φ ≫ ⌊p.map q h b⌋ₐ = ⌊b⌋ₐ ≫ ψ :=
  congrArg H.token.base ((p.lift h).leg_map (q.lift h) b)

lemma map_label (b : H.token.hom y y') :
    u.arr.app (label (p.map q h b)) = H.arr.map ψ (label b) := by
  have e : H.jump φ p.comm ≫ₐ u.token.map (p.map q h b) = b ≫ₐ H.jump ψ q.comm :=
    (p.lift h).leg_map (q.lift h) b
  have l := congrArg label e
  erw [label_jump_comp, label_comp_jump] at l
  exact l

lemma map_naturality (b : H.token.hom y y')
    {g : Z ⟶ Y} {v : I.Map H g} (h' : v.Cart) {a : Z ⟶ X}
    (w : I.Map G a) (n : w.arr ≫ u.arr = v.arr)
    {B' D' : CommAlgCat.{0} k} {z : Z B'} {z' : Z D'} {φ' : A ⟶ B'} {ψ' : C ⟶ D'}
    (P : BaseToken g y φ' z) (Q : BaseToken g y' ψ' z')
    (α : B ⟶ B') (β : D ⟶ D')
    (e : X.map α x = a.app z) (e' : X.map β x' = a.app z')
    (b₁ : φ ≫ α = φ') (b₂ : ψ ≫ β = ψ') :
    G.jump α e ≫ₐ w.token.map (P.map Q h' b) = p.map q h b ≫ₐ G.jump β e' := by
  apply p.ext h
  · change φ ≫ α ≫ ⌊P.map Q h' b⌋ₐ = φ ≫ ⌊p.map q h b⌋ₐ ≫ β
    rw [← Category.assoc,
      b₁, map_base, ← Category.assoc φ, map_base, Category.assoc, b₂]
  · erw [label_jump_comp, label_comp_jump, w.label_token, ← comp_app, n, map_label,
      u.arr.naturality, map_label, ← H.arr.map_comp, b₂]

end BaseToken
end GD
end OAI.NumberTheory.Langlands.AG
