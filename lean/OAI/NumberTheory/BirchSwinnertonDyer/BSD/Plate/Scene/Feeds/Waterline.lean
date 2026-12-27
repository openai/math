module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Orientation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Water
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Voucher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Double
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Drops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered

/-!
# Push and the double cover presentation

At each step in the tower, one has a double cover of the
previous stage times a line. We give two compatibilities of
the push with this presentation:

* invariance under pull by the mirror involution,
* on classes from the product: twice the vertical integral,
  times the previous push.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped BSD.Common.Analytic

namespace BSD.Plate.Scene.Feeds
open Sing

section

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    {A : Scene X} {B : Scene E} {t : ℕ} {e : E} {f : X → E}

private lemma pour_inv (h : A.Feeds B t e f)
    {g : X → X} (hol : A.Hol A g) (inv : Function.Involutive g)
    (w : ∀ x, f (g x) = f x)
    {M : Type} [AddCommGroup M] (x : Betti X M) :
    h.pour M (bPull hol.continuous M x) = h.pour M x := by
  have := A.metrizableSpace
  have sq : g ∘ g = id := funext inv
  have prop := isProperMap_of_comp_of_t2 hol.continuous hol.continuous
    (sq.symm ▸ isProperMap_id)
  have deg : A.DegreeWitness A g 1 := by
    intro a
    refine ⟨a,mem_connectedComponent,?_⟩
    have fiber : g ⁻¹' {a} = {g a} := by
      ext y
      change g y = a ↔ y = g a
      constructor
      · rintro rfl; exact (inv _).symm
      · rintro rfl; exact inv _
    rw [fiber]
    refine ⟨Set.finite_singleton _, Set.ncard_singleton _, fun y _ => ?_⟩
    exact Stage.LocalIso.bijective (g := g)
      ⟨⟨sq.eventuallyEq, sq.eventuallyEq⟩, hol.smooth _, hol.smooth _⟩
  rw [h.pour_bPull h prop hol deg w, one_smul]

variable {L Y : Type} [TopologicalSpace L] [CompactSpace L] [TopologicalSpace Y]
    {T : Scene L} {C : Scene Y} {f' : Y → E}

private lemma pour_cover (h : A.Feeds B t e f) (h' : C.Feeds B (t+1) e f')
    (dim : ∀ l, T.cdim l = 1)
    {q : Y → X} {g : Y → L} (hq : C.Hol A q) (hg : C.Hol T g)
    (prop : IsProperMap q)
    (deg : C.DegreeWitness (A.prod T) (fun y => (q y, g y)) 2)
    (w : ∀ y, f (q y) = f' y)
    {R : Type} [CommRing R] {b : Betti L R} (db : (Betti L R).Deg 2 b) :
    ∀ x : Betti X R,
      h'.pour R (bCup _ R (bPull hq.continuous R x) (bPull hg.continuous R b)) =
        ((2 : ℕ) • T.orientation.classic R b) • h.pour R x := by
  have := (A.prod T).metrizableSpace
  have hol := hq.prodMk hg
  have proper := isProperMap_of_comp_of_t2 hol.continuous continuous_fst prop
  intro x
  have z := (h.pre_fst dim).pour_bPull h' proper hol deg w
    (bCup _ R (bPull continuous_fst R x) (bPull continuous_snd R b))
  rw [bPull_bCup, bPull_bPull, bPull_bPull, h.pour_fst_snd dim x (show
    (Betti L R).Deg (2*((1 : ℕ) : ℤ)) b by simpa using db)] at z
  rw [smul_assoc]
  exact z

end

open P6.Esis.Garden

variable {r : ℚ →+* ℂ} {D : ℕ} [Tall D] {E : QP ℚ} {e : E.space.pt r}
  {f : vine D 0 ⟶ E}

/-- Invariance under last-coordinate involution. -/
public theorem pour_mirror
    (h : ((vine D 0).scene r).Feeds (E.scene r) 0 e (f.pt r))
    (t : ℕ) {M : Type} [AddCommGroup M] (x : (vine D (t+1)).B r M) :
    (h.pre_foot (t+1)).pour M ((mirror D t).B r M x) =
      (h.pre_foot (t+1)).pour M x := by
  refine pour_inv (h.pre_foot (t+1)) ((mirror D t).hol_pt r) ?_ ?_ x
  · intro z
    change (mirror D t ≫ mirror D t).pt r z = _
    rw [mirror_squared]
    rfl
  · intro z
    change (mirror D t ≫ foot D (t+1) ≫ f).pt r z = _
    rw [← pr_foot, Category.assoc, ← Category.assoc, mirror_pr]

/-- Push on classes from the product with the projective line. -/
public theorem pour_pr_line
    (h : ((vine D 0).scene r).Feeds (E.scene r) 0 e (f.pt r))
    (t : ℕ) {R : Type} [CommRing R]
    [CompactSpace ((QP.ps ℚ Bool).space.pt r)]
    {b : (QP.ps ℚ Bool).B r R} (db : ((QP.ps ℚ Bool).B r R).Deg 2 b) :
    ∀ x : (vine D t).B r R,
      (h.pre_foot (t+1)).pour R (bCup _ R ((pr D t).B r R x) ((line D t).B r R b)) =
        ((2 : ℕ) • ((QP.ps ℚ Bool).scene r).orientation.classic R b) • (h.pre_foot t).pour R x := by
  refine pour_cover (h.pre_foot t) (h.pre_foot (t+1)) ?_
    ((pr D t).hol_pt r) ((line D t).hol_pt r)
    (proper_pr D t r) (degree_line D t r) ?_ db
  · intro l
    rw [(QP.ps_dim ℚ Bool).cdim]
    simp
  · intro y
    change ((pr D t ≫ foot D t) ≫ f).pt r y = _
    rw [pr_foot]

end BSD.Plate.Scene.Feeds

end OAI.NumberTheory.BirchSwinnertonDyer
