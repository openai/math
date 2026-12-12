import OAI.CategoryTheory.HorizontalBar.UniversalBar

/-!
Two successive bar constructions give a bisimplicial diagram with compatible cuts for a triple of
bimodules.
-/

namespace OAI.CategoryTheory.HorizontalBar

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open scoped Whiskering DG.Ho

variable {A B C D : BarAlgebra}

universe u v

/-- A diagram of grafts. -/
structure BarFamily {I : Type u} [Category.{v} I]
    (M : I ⥤ Bimodule A B) (N : I ⥤ Bimodule B.rev C)
    (Y : I ⥤ SimplexOp ⥤ Bimodule A C) where
  presentation (d : I) : BarPresentation (M.obj d) (N.obj d) (Y.obj d)
  preservesCuts {d d' : I} (f : d ⟶ d') {n : ℕ}
      (l r i j : ℕ) (h : i+j=n) :
    ((Y.map f).app (simplex n)).app l r ≫ (presentation d').cut l r i j h =
      (presentation d).cut l r i j h ≫ ((M.map f).app l i ⊗ₘ (N.map f).app j r)

namespace BarPresentation

-- Check the string diagrams after projecting at each second-direction cut.
section

variable {E : Type*} [Category E] [MonoidalCategory E] [SymmetricCategory E]

private lemma tensor_match {V A U U' D N N' P P' : E}
    {x : V ⟶ U' ⊗ P} {y : V ⟶ U ⊗ P'} {f : U ⟶ A ⊗ N} {f' : U' ⟶ A ⊗ N'}
    {d : U' ⟶ U ⊗ D} {c : N' ⟶ N ⊗ D} {b : P' ⟶ P ⊗ D}
    (hf : d ≫ f ▷ₘ _ = f' ≫ _ ◁ₘ c ≫ (α_ _ _ _).inv)
    (hx : x ≫ d ▷ₘ _ ≫ (α_ _ _ _).hom = y ≫ _ ◁ₘ (b ≫ (β_ _ _).hom)) :
    (x ≫ f' ▷ₘ _ ≫ (α_ _ _ _).hom) ≫ _ ◁ₘ (c ▷ₘ _ ≫ (α_ _ _ _).hom) =
      (y ≫ f ▷ₘ _ ≫ (α_ _ _ _).hom) ≫ _ ◁ₘ (_ ◁ₘ (b ≫ (β_ _ _).hom)) := by
  monoidal_diagram [←hf, hx]

private lemma match_projected {X Y M M' T T' N N' P Z Z' : E}
    {u : X ⟶ M' ⊗ Z} {v : X ⟶ M ⊗ Z'} {w : X ⟶ Y ⊗ P}
    {a : M' ⟶ M ⊗ T} {b : Z' ⟶ Z ⊗ T'} {c : N' ⟶ N ⊗ T'}
    {g : Y ⟶ M' ⊗ N} {g' : Y ⟶ M ⊗ N'}
    {z : Z ⟶ N ⊗ P} {z' : Z' ⟶ N' ⊗ P}
    (hu : u ≫ _ ◁ₘ z = w ≫ g ▷ₘ _ ≫ (α_ _ _ _).hom)
    (hv : v ≫ _ ◁ₘ z' = w ≫ g' ▷ₘ _ ≫ (α_ _ _ _).hom)
    (hb : b ≫ z ▷ₘ _ = z' ≫ c ▷ₘ _ ≫
      (α_ _ _ _).hom ≫ _ ◁ₘ (β_ _ _).hom ≫ (α_ _ _ _).inv)
    (h : T = T')
    (hg : HEq (g ≫ a ▷ₘ _ ≫ (α_ _ _ _).hom) (g' ≫ _ ◁ₘ (c ≫ (β_ _ _).hom))) :
    HEq ((u ≫ a ▷ₘ _ ≫ (α_ _ _ _).hom) ≫ _ ◁ₘ _ ◁ₘ z)
      ((v ≫ _ ◁ₘ (b ≫ (β_ _ _).hom)) ≫ _ ◁ₘ _ ◁ₘ z) := by
  subst T'
  apply heq_of_eq
  monoidal_diagram [hb, hu, hv, eq_of_heq hg]

private lemma move_projected {X X' Y Y' M M' N N' P Z Z' : E}
    {u : X ⟶ M ⊗ Z} {u' : X' ⟶ M' ⊗ Z'}
    {w : X ⟶ Y ⊗ P} {w' : X' ⟶ Y' ⊗ P}
    {g : Y ⟶ M ⊗ N} {g' : Y' ⟶ M' ⊗ N'}
    {z : Z ⟶ N ⊗ P} {z' : Z' ⟶ N' ⊗ P}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : M ⟶ M'} {d : N ⟶ N'} {e : Z ⟶ Z'} {f : P ⟶ P}
    (hu : u ≫ _ ◁ₘ z = w ≫ g ▷ₘ _ ≫ (α_ _ _ _).hom)
    (hu' : u' ≫ _ ◁ₘ z' = w' ≫ g' ▷ₘ _ ≫ (α_ _ _ _).hom)
    (he : e ≫ z' = z ≫ d ▷ₘ _)
    (ha : a ≫ w' = w ≫ (b ⊗ₘ f)) (hf : f = 𝟙 P)
    (hb : b ≫ g' = g ≫ (c ⊗ₘ d)) :
    (a ≫ u') ≫ _ ◁ₘ z' = (u ≫ (c ⊗ₘ e)) ≫ _ ◁ₘ z' := by
  monoidal_diagram [he, hu, hu', ha, hf, hb]

private lemma actL_projected {X X' Y Y' M M' N P Z : E}
    {u : X ⟶ M ⊗ Z} {u' : X' ⟶ M' ⊗ Z}
    {w : X ⟶ Y ⊗ P} {w' : X' ⟶ Y' ⊗ P}
    {g : Y ⟶ M ⊗ N} {g' : Y' ⟶ M' ⊗ N}
    {z : Z ⟶ N ⊗ P}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : M ⟶ M'}
    (hu : u ≫ _ ◁ₘ z = w ≫ g ▷ₘ _ ≫ (α_ _ _ _).hom)
    (hu' : u' ≫ _ ◁ₘ z = w' ≫ g' ▷ₘ _ ≫ (α_ _ _ _).hom)
    (ha : a ≫ w' = w ≫ b ▷ₘ _) (hb : b ≫ g' = g ≫ c ▷ₘ _) :
    (a ≫ u') ≫ _ ◁ₘ z = (u ≫ c ▷ₘ _) ≫ _ ◁ₘ z := by
  monoidal_diagram [hu, hu', ha, hb]

private lemma actR_projected {X X' Y M N P P' Z Z' : E}
    {u : X ⟶ M ⊗ Z} {u' : X' ⟶ M ⊗ Z'}
    {w : X ⟶ Y ⊗ P} {w' : X' ⟶ Y ⊗ P'}
    {g : Y ⟶ M ⊗ N}
    {z : Z ⟶ N ⊗ P} {z' : Z' ⟶ N ⊗ P'}
    {a : X ⟶ X'} {b : Z ⟶ Z'} {c : P ⟶ P'}
    (hu : u ≫ _ ◁ₘ z = w ≫ g ▷ₘ _ ≫ (α_ _ _ _).hom)
    (hu' : u' ≫ _ ◁ₘ z' = w' ≫ g ▷ₘ _ ≫ (α_ _ _ _).hom)
    (ha : a ≫ w' = w ≫ _ ◁ₘ c) (hb : b ≫ z' = z ≫ _ ◁ₘ c) :
    (a ≫ u') ≫ _ ◁ₘ z' = (u ≫ _ ◁ₘ b) ≫ _ ◁ₘ z' := by
  monoidal_diagram [hb, hu, hu', ha]

private lemma splitL_projected {X X' Y Y' M M' N P Z T : E}
    {u : X ⟶ M ⊗ Z} {u' : X' ⟶ M' ⊗ Z}
    {w : X ⟶ Y ⊗ P} {w' : X' ⟶ Y' ⊗ P}
    {g : Y ⟶ M ⊗ N} {g' : Y' ⟶ M' ⊗ N}
    {z : Z ⟶ N ⊗ P}
    {a : X ⟶ X' ⊗ T} {b : Y ⟶ Y' ⊗ T} {c : M ⟶ M' ⊗ T}
    (hu : u ≫ _ ◁ₘ z = w ≫ g ▷ₘ _ ≫ (α_ _ _ _).hom)
    (hu' : u' ≫ _ ◁ₘ z = w' ≫ g' ▷ₘ _ ≫ (α_ _ _ _).hom)
    (ha : a ≫ w' ▷ₘ _ = w ≫ b ▷ₘ _ ≫
      (α_ _ _ _).hom ≫ _ ◁ₘ (β_ _ _).hom ≫ (α_ _ _ _).inv)
    (hb : b ≫ g' ▷ₘ _ = g ≫ c ▷ₘ _ ≫
      (α_ _ _ _).hom ≫ _ ◁ₘ (β_ _ _).hom ≫ (α_ _ _ _).inv) :
    (a ≫ u' ▷ₘ _) ≫ (_ ◁ₘ z) ▷ₘ _ =
      (u ≫ c ▷ₘ _ ≫ (α_ _ _ _).hom ≫ _ ◁ₘ (β_ _ _).hom ≫ (α_ _ _ _).inv) ≫
        (_ ◁ₘ z) ▷ₘ _ := by
  monoidal_diagram [hu, hu', ha, hb]

private lemma splitR_projected {X X' Y M N P P' Z Z' T : E}
    {u : X ⟶ M ⊗ Z} {u' : X' ⟶ M ⊗ Z'}
    {w : X ⟶ Y ⊗ P} {w' : X' ⟶ Y ⊗ P'}
    {g : Y ⟶ M ⊗ N}
    {z : Z ⟶ N ⊗ P} {z' : Z' ⟶ N ⊗ P'}
    {a : X ⟶ X' ⊗ T} {b : Z ⟶ Z' ⊗ T} {c : P ⟶ P' ⊗ T}
    (hu : u ≫ _ ◁ₘ z = w ≫ g ▷ₘ _ ≫ (α_ _ _ _).hom)
    (hu' : u' ≫ _ ◁ₘ z' = w' ≫ g ▷ₘ _ ≫ (α_ _ _ _).hom)
    (ha : a ≫ w' ▷ₘ _ = w ≫ _ ◁ₘ c ≫ (α_ _ _ _).inv)
    (hb : b ≫ z' ▷ₘ _ = z ≫ _ ◁ₘ c ≫ (α_ _ _ _).inv) :
    (a ≫ u' ▷ₘ _) ≫ (_ ◁ₘ z') ▷ₘ _ =
      (u ≫ _ ◁ₘ b ≫ (α_ _ _ _).inv) ≫ (_ ◁ₘ z') ▷ₘ _ := by
  monoidal_diagram [hb, hu, hu', ha]

private lemma joint_move_projected {X X' Y Y' M N N' P P' Z Z' : E}
    {u : X ⟶ M ⊗ Z} {u' : X' ⟶ M ⊗ Z'}
    {w : X ⟶ Y ⊗ P} {w' : X' ⟶ Y' ⊗ P'}
    {g : Y ⟶ M ⊗ N} {g' : Y' ⟶ M ⊗ N'}
    {z : Z ⟶ N ⊗ P} {z' : Z' ⟶ N' ⊗ P'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {d : N ⟶ N'} {e : Z ⟶ Z'} {f : P ⟶ P'}
    (hu : u ≫ _ ◁ₘ z = w ≫ g ▷ₘ _ ≫ (α_ _ _ _).hom)
    (hu' : u' ≫ _ ◁ₘ z' = w' ≫ g' ▷ₘ _ ≫ (α_ _ _ _).hom)
    (he : e ≫ z' = z ≫ (d ⊗ₘ f))
    (ha : a ≫ w' = w ≫ (b ⊗ₘ f))
    (hb : b ≫ g' = g ≫ _ ◁ₘ d) :
    (a ≫ u') ≫ _ ◁ₘ z' = (u ≫ (𝟙 _ ⊗ₘ e)) ≫ _ ◁ₘ z' := by
  monoidal_diagram [he, hu, hu', ha, hb]

end

variable [HasUniversalBars]
variable {M : Bimodule A B} {N : Bimodule B.rev C} {Y : SimplexCategoryᵒᵖ ⥤ Bimodule A C}
  (g : BarPresentation M N Y) (P : Bimodule C.rev D)
variable {m n : ℕ}

namespace Inflate

lemma exists_joint (n l r i j) (h : i+j=m) :
    ∃ f : ((bar (Y.obj (simplex m)) P).obj (simplex n)).obj l r ⟶
        M.obj l i ⊗ ((bar N P).obj (simplex n)).obj j r,
      ∀ k t e,
        f ≫ _ ◁ₘ (bar.barPresentation N P).cut j r k t e =
          (bar.barPresentation (Y.obj (simplex m)) P).cut l r k t e ≫
            g.cut l k i j h ▷ₘ _ ≫ (α_ _ _ _).hom := by
  apply (bar.universal N P (tensorLeft (M.obj l i)) n j r _
    (fun k t e => (bar.barPresentation (Y.obj (simplex m)) P).cut l r k t e ≫
      g.cut l k i j h ▷ₘ _ ≫ (α_ _ _ _).hom) ?_).exists
  intro k d t a b ha hb p q
  change _ ≫ (M.obj l i) ◁ₘ _ = _ ≫ (M.obj l i) ◁ₘ _
  exact tensor_match (g.splitR l k d i j ha h)
    ((bar.barPresentation (Y.obj (simplex m)) P).match_cut l r k d t a b ha hb p q)

def joint (n l r i j) (h : i+j=m) :
    ((bar (Y.obj (simplex m)) P).obj (simplex n)).obj l r ⟶
        M.obj l i ⊗ ((bar N P).obj (simplex n)).obj j r :=
  (exists_joint g P n l r i j h).choose

lemma joint_cut (l r i j) (h : i+j=m) (k t) (e : k+t=n) :
    joint g P n l r i j h ≫ _ ◁ₘ (bar.barPresentation N P).cut j r k t e =
      (bar.barPresentation (Y.obj (simplex m)) P).cut l r k t e ≫
        g.cut l k i j h ▷ₘ _ ≫ (α_ _ _ _).hom :=
  (exists_joint g P n l r i j h).choose_spec k t e

private lemma extLL (R S : BigradedDG.Morita.DGAlgebra) {n l r : ℕ} {Z : BigradedDG.Morita.DGAlgebra}
    {f f' : Z ⟶ R ⊗ (S ⊗ ((bar N P).obj (simplex n)).obj l r)}
    (h : ∀ i j t, f ≫ R ◁ₘ S ◁ₘ (bar.barPresentation N P).cut l r i j t =
      f' ≫ R ◁ₘ S ◁ₘ (bar.barPresentation N P).cut l r i j t) : f = f' :=
  (bar.universal N P).extF (tensorLeft S ⋙ tensorLeft R) h

end Inflate

open Inflate

def insertsUnit (n : ℕ) :
    BarPresentation M ((bar N P).obj (simplex n))
      ((Y ⋙ bar.left P A).flip.obj (simplex n)) where
  cut := joint g P n
  weakEq l r i j h := by
    apply (((bar.barPresentation N P).weakEq j r n 0 rfl).whiskerLeft _).left.mp
    rw [joint_cut]
    exact ((bar.barPresentation _ P).weakEq _ _ _ _ _).comp
      (((g.weakEq _ _ _ _ _).whiskerRight _).comp (.iso _))
  match_cut l r i d j a b ha hb p q := by
    apply extLL (N := N) P (M.obj l i) (B.obj d)
    intro k t e
    have hs := match_projected (T := B.obj d) (T' := B.rev.obj d)
      (joint_cut g P l r a j p k t e) (joint_cut g P l r i b q k t e)
      ((bar.barPresentation N P).splitL j d r k t hb e) rfl
      (heq_of_eq (g.match_cut l k i d j a b ha hb p q))
    exact eq_of_heq hs
  move := by
    intro l r m m' i j i' j' f u v s
    change (((bar.diagramMapOver (Y.map f.toHom) (𝟙 P)).app (simplex n)).app l r) ≫ _ = _
    apply (bar.universal N P).extL
    intro k t e
    exact move_projected (joint_cut g P l r i j s.src k t e)
      (joint_cut g P l r i' j' s.tgt k t e) ((bar.barPresentation N P).actL v r k t e)
      ((bar.preservesCuts (Y.map f.toHom) (𝟙 P)).cut l r k t e) (Bimodule.id_app P t r) (g.move l k s)
  actL := by
    intro l l' m f r i j h
    apply (bar.universal N P).extL
    intro k t e
    exact actL_projected (joint_cut g P l r i j h k t e) (joint_cut g P l' r i j h k t e)
      ((bar.barPresentation (Y.obj (simplex m)) P).actL f r k t e) (g.actL f k i j h)
  actR := by
    intro r r' m f l i j h
    apply (bar.universal N P).extL
    intro k t e
    exact actR_projected (joint_cut g P l r i j h k t e) (joint_cut g P l r' i j h k t e)
      ((bar.barPresentation (Y.obj (simplex m)) P).actR f l k t e) ((bar.barPresentation N P).actR f j k t e)
  splitL := by
    intro m l l₁ l₂ r i j hl h
    apply (bar.universal N P).extRL
    intro k t e
    exact splitL_projected (joint_cut g P l r i j h k t e) (joint_cut g P l₁ r i j h k t e)
      ((bar.barPresentation (Y.obj (simplex m)) P).splitL l₁ l₂ r k t hl e) (g.splitL l₁ l₂ k i j hl h)
  splitR := by
    intro m r l r₁ r₂ i j hr h
    apply (bar.universal N P).extRL
    intro k t e
    exact splitR_projected (joint_cut g P l r i j h k t e) (joint_cut g P l r₁ i j h k t e)
      ((bar.barPresentation (Y.obj (simplex m)) P).splitR l r₁ r₂ k t hr e)
      ((bar.barPresentation N P).splitR j r₁ r₂ k t hr e)

lemma Inflate.joint_move (n n' m : ℕ) (f : SimplexMap n n')
    (l r i j) (h : i+j=m) :
    ((bar (Y.obj (simplex m)) P).map f.toHom).app l r ≫ joint g P n' l r i j h =
      joint g P n l r i j h ≫ (𝟙 _ ⊗ₘ ((bar N P).map f.toHom).app j r) := by
  apply (bar.universal N P).extL
  intro k t e
  obtain ⟨a,b,u,v,s⟩ := f.twins e
  exact joint_move_projected (joint_cut g P l r i j h a b s.src)
    (joint_cut g P l r i j h k t e) ((bar.barPresentation N P).move j r s)
    ((bar.barPresentation (Y.obj (simplex m)) P).move l r s) (g.actR u l i j h)

/-- Second direction, grafting M with `bar`(N,P). -/
def inflate :
    BarFamily ((Functor.const SimplexOp).obj M) (bar N P)
      (Y ⋙ bar.left P A).flip where
  presentation n := insertsUnit g P n.unop.len
  preservesCuts := by
    intro n n' f m l r i j h
    rw [← SimplexMap.toHom_of f]
    exact joint_move g P _ _ m _ _ _ _ _ _

end BarPresentation

/-- First direction. -/
def bar.barFamily [HasUniversalBars] {I : Type u} [Category.{v} I]
    (Y : I ⥤ Bimodule A C) (P : Bimodule C.rev D) :
    BarFamily Y ((Functor.const I).obj P) (Y ⋙ left P A) where
  presentation i := barPresentation (Y.obj i) P
  preservesCuts f _ l r i j h := (preservesCuts (Y.map f) (𝟙 P)).cut l r i j h

def reversal : SimplexOp ⥤ SimplexOp := SimplexCategory.rev.op

lemma reversal_toHom {m n} (f : SimplexMap m n) : reversal.map f.toHom = f.rev.toHom :=
  f.toHom_rev.symm

namespace BarPresentation

variable {M : Bimodule A B} {N : Bimodule B.rev C} {Y : SimplexCategoryᵒᵖ ⥤ Bimodule A C}
  (g : BarPresentation M N Y)

section

variable {E : Type*} [Category E] [MonoidalCategory E] [SymmetricCategory E]

private lemma reverse_match {X M M' T N N' : E}
    {u : X ⟶ M' ⊗ N} {v : X ⟶ M ⊗ N'}
    {a : M' ⟶ M ⊗ T} {b : N' ⟶ N ⊗ T}
    (h : u ≫ a ▷ₘ _ ≫ (α_ _ _ _).hom = v ≫ _ ◁ₘ (b ≫ (β_ _ _).hom)) :
    (v ≫ (β_ _ _).hom) ≫ b ▷ₘ _ ≫ (α_ _ _ _).hom =
      (u ≫ (β_ _ _).hom) ≫ _ ◁ₘ (a ≫ (β_ _ _).hom) := by
  monoidal_diagram R => [h]

private lemma reverse_move {X X' M M' N N' : E}
    {u : X ⟶ M ⊗ N} {v : X' ⟶ M' ⊗ N'}
    {a : X ⟶ X'} {b : M ⟶ M'} {c : N ⟶ N'}
    (h : a ≫ v = u ≫ (b ⊗ₘ c)) :
    a ≫ v ≫ (β_ _ _).hom = (u ≫ (β_ _ _).hom) ≫ (c ⊗ₘ b) := by
  monoidal_diagram [h]

private lemma reverse_actL {X X' M N N' : E}
    {u : X ⟶ M ⊗ N} {v : X' ⟶ M ⊗ N'}
    {a : X ⟶ X'} {b : N ⟶ N'}
    (h : a ≫ v = u ≫ _ ◁ₘ b) :
    a ≫ v ≫ (β_ _ _).hom = (u ≫ (β_ _ _).hom) ≫ b ▷ₘ _ := by
  monoidal_diagram [h]

private lemma reverse_actR {X X' M M' N : E}
    {u : X ⟶ M ⊗ N} {v : X' ⟶ M' ⊗ N}
    {a : X ⟶ X'} {b : M ⟶ M'}
    (h : a ≫ v = u ≫ b ▷ₘ _) :
    a ≫ v ≫ (β_ _ _).hom = (u ≫ (β_ _ _).hom) ≫ _ ◁ₘ b := by
  monoidal_diagram [h]

private lemma reverse_splitL {X X' M T N N' : E}
    {u : X ⟶ M ⊗ N} {v : X' ⟶ M ⊗ N'}
    {a : X ⟶ X' ⊗ T} {b : N ⟶ N' ⊗ T}
    (h : a ≫ v ▷ₘ _ = u ≫ _ ◁ₘ b ≫ (α_ _ _ _).inv) :
    a ≫ (v ≫ (β_ _ _).hom) ▷ₘ _ =
      (u ≫ (β_ _ _).hom) ≫ b ▷ₘ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ₘ (β_ _ _).hom ≫ (α_ _ _ _).inv := by
  monoidal_diagram [h]

private lemma reverse_splitR {X X' M M' T N : E}
    {u : X ⟶ M ⊗ N} {v : X' ⟶ M' ⊗ N}
    {a : X ⟶ X' ⊗ T} {b : M ⟶ M' ⊗ T}
    (h : a ≫ v ▷ₘ _ = u ≫ b ▷ₘ _ ≫
      (α_ _ _ _).hom ≫ _ ◁ₘ (β_ _ _).hom ≫ (α_ _ _ _).inv) :
    a ≫ (v ≫ (β_ _ _).hom) ▷ₘ _ =
      (u ≫ (β_ _ _).hom) ≫ _ ◁ₘ b ≫ (α_ _ _ _).inv := by
  monoidal_diagram [h]

end

def reverse :
    BarPresentation N.swap M.swap (reversal ⋙ Y ⋙ Bimodule.swapFunctor A C) where
  cut l r i j h := g.cut r l j i ((Nat.add_comm ..).trans h) ≫ (β_ _ _).hom
  weakEq _ _ _ _ _ := (g.weakEq _ _ _ _ _).comp (.iso _)
  match_cut l r i t j a b ha hb p q :=
    reverse_match (g.match_cut r l j t i b a hb ha
      ((Nat.add_comm ..).trans q) ((Nat.add_comm ..).trans p))
  move := by
    intro l r n m i j i' j' f p q s
    change (Y.map (reversal.map f.toHom)).app r l ≫ _ = _
    rw [reversal_toHom]
    exact reverse_move (g.move r l (SimplexMap.Twins.flip s))
  actL f r i j h :=
    reverse_actL (g.actR f r j i ((Nat.add_comm ..).trans h))
  actR f l i j h :=
    reverse_actR (g.actL f l j i ((Nat.add_comm ..).trans h))
  splitL l l' r i j p h :=
    reverse_splitL (g.splitR r l l' j i p ((Nat.add_comm ..).trans h))
  splitR l r r' i j p h :=
    reverse_splitR (g.splitL r r' l j i p ((Nat.add_comm ..).trans h))

end BarPresentation

end

end OAI.CategoryTheory.HorizontalBar
