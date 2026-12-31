module

public import OAI.NumberTheory.Langlands.DG.GermTransfer
public import OAI.NumberTheory.Langlands.DG.Diag.PiDiag
public import OAI.NumberTheory.Langlands.DG.ShapeCat
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Assembly of cocones in a germ target

Given a compatible system of diagrams `dᵢ` (source shapes increasing with i),
and a lift of each `dᵢ` through a strict functor `s.C i → D`, get a compatible
system of lifts to the germ dg category. No compatibility hypothesis on the
chosen lifts. The result about the shape colimit can then use the bar construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.GermFamily

open Filter CategoryTheory

-- Small convenience notation.
abbrev forward {C D : DGCat.{0}} {K : Shape} (f : Strict C D) :
    Diag K C → Diag K D := (f.post K).obj
abbrev along {D : DGCat.{0}} {K L : Shape} (r : K ⟶ L) :
    Diag L D → Diag K D := (r.pull D).obj

theorem forward_along {C D : DGCat.{0}} {K L : Shape} (r : K ⟶ L) (f : Strict C D)
    (x : Diag L C) : forward f (along r x) = along r (forward f x) :=
  congrArg (fun t => t.obj x) (f.post_pull r)

theorem forward_comp {C D E : DGCat.{0}} {K : Shape} (f : Strict C D) (g : Strict D E)
    (x : Diag K C) : forward (g.comp f) x = forward g (forward f x) :=
  congrArg (fun t => t.obj x) (Strict.comp_post f g K)

theorem along_comp {K L M : Shape} (r : K ⟶ L) (t : L ⟶ M)
    {D : DGCat.{0}} (x : Diag M D) :
    along (r ≫ t) x = along r (along t x) :=
  congrArg (fun u => u.obj x) (Shape.Hom.comp_pull r t D)

variable (s : GermFamily)

theorem forward_eq {K : Shape} (x y : Diag K s.P)
    (h : ∀ᶠ i in s.l, forward (s.p i) x = forward (s.p i) y) :
    forward s.q x = forward s.q y := by
  have obj (a) : s.q.obj (x.ob a) = s.q.obj (y.ob a) :=
    s.q_obj_eq.mpr (h.mono fun _ e => congrArg (fun d => d.ob a) e)
  refine Diag.ext (funext obj) fun z => ?_
  unfold forward
  rw [Strict.post_on,Strict.post_on]
  refine (s.q_heq (obj _) (obj _) _ _).mpr (h.mono fun i e => ?_)
  rw [← Strict.post_on,← Strict.post_on]
  change (forward (s.p i) x).on z ≍ (forward (s.p i) y).on z
  rw [e]

-- Directed chains.
variable [Preorder s.I] (K : s.I ⥤ Shape) {D : DGCat.{0}}
variable [∀ i j, Nonempty (Diag (K.obj i) (s.C j))]
variable (x : ∀ i, Diag (K.obj i) (s.C i))

open Classical in
def raw (i) : Diag (K.obj i) s.P :=
  Diag.pi fun j => if e : i ≤ j then along (K.map (homOfLE e)) (x j) else Classical.choice inferInstance

def assembled (i) : Diag (K.obj i) s.cat := forward s.q (s.raw K x i)

theorem proj_raw {i j} (e : i ≤ j) :
    forward (s.p j) (s.raw K x i) = along (K.map (homOfLE e)) (x j) :=
  (Diag.proj_pi ..).trans (dite_eq_left e)

theorem along_assembled (tails : ∀ i, ∀ᶠ j in s.l, i ≤ j) {i j} (e : i ⟶ j) :
    along (K.map e) (s.assembled K x j) = s.assembled K x i := by
  rw [assembled,assembled, ← forward_along]
  refine s.forward_eq _ _ ((tails j).mono fun k hj => ?_)
  rw [forward_along,proj_raw _ _ _ hj,proj_raw _ _ _ ((leOfHom e).trans hj),
    ← along_comp,← K.map_comp]
  rfl

theorem forward_assembled (tails : ∀ i, ∀ᶠ j in s.l, i ≤ j)
    (f : ∀ i, Strict (s.C i) D)
    (d : ∀ i, Diag (K.obj i) D)
    (hd : ∀ ⦃i j⦄ (e : i ⟶ j), along (K.map e) (d j) = d i)
    (h : ∀ i, forward (f i) (x i) = d i) (i) :
    forward (s.act f) (s.assembled K x i) = forward (s.diagonal D) (d i) := by
  rw [assembled,diagonal, ← forward_comp,act_q,forward_comp,forward_comp]
  refine (s.cst D).forward_eq _ _ ((tails i).mono fun j e => ?_)
  rw [← forward_comp,← forward_comp]
  have a : ((s.cst D).p j).comp (s.actPi f) = (f j).comp (s.p j) := rfl
  have b : ((s.cst D).p j).comp (s.diagPi D) = .id D := rfl
  rw [a,b,forward_comp,proj_raw _ _ _ e,forward_along,h,hd]
  exact congrArg (fun g => g.obj (d i)) (Strict.id_post D _).symm

end OAI.NumberTheory.Langlands.DG.GermFamily
