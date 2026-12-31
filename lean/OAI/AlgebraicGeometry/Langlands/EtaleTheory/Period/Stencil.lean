module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Coat

/-! Specialization of a layer to Zariski-derived plans over a possibly smaller base. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory Coeff

variable {T X Y : Spc} {A B C D : Coeff T} {u : X ⟶ T} {v : Y ⟶ T} {M N : Ab}

/-- Zariski-derived at u. -/
abbrev inkpot (A : Coeff T) (u : X ⟶ T) := (A.pull u).derived zariski

abbrev ladle (u : X ⟶ T) (f : A.Hom B) : (inkpot A u).Hom (inkpot B u) :=
  (f.pull u).derived zariski

structure Stencil (u : X ⟶ T) (j : A.Hom B) (M : Ab) where
  pen : (cache X M).Hom (B.pull u)
  hit : (((B.pull u).unit zariski).comp pen).Local properSite

namespace Stencil

variable {i : A.Hom B} {j : C.Hom D}
variable (a : Stencil u i M) (b : Stencil v j N)

def coat : Coat (inkpot A u) M := ⟨_,ladle u i,_, a.hit⟩

lemma mult (m : A.Pair A A) (n : B.Pair B B) (p : M →+ M →+ M)
    (h : m.Comm n i i i) (k : (knit X p).Comm (n.pull u) a.pen a.pen a.pen) :
    a.coat.Multiplicative ((m.pull u).derived zariski) p := by
  refine ⟨(n.pull u).derived zariski, (h.pull u).derived _, ?_⟩
  intro U u' i j l e x y
  refine Eq.trans ?_ ((n.pull u).derived_unit zariski u' e
    ((a.pen.app u').f i x) ((a.pen.app u').f j y))
  exact congrArg _ (k u' e x y)

end Stencil

lemma ladle_id (u : X ⟶ T) (A : Coeff T) : ladle u A.id = (inkpot A u).id :=
  Hom.ext (funext fun _ => funext fun v => id_R (A := A.pull (v ≫ u)) _)

lemma ladle_comp (u : X ⟶ T) (g : B.Hom C) (f : A.Hom B) :
    ladle u (g.comp f) = (ladle u g).comp (ladle u f) :=
  Hom.ext (funext fun _ => funext fun v =>
    Hom.comp_R _ (g.pull (v ≫ u)) (f.pull (v ≫ u)))

def pour (g : Y ⟶ X) (h : g ≫ u = v) (f : A.Hom C) :
    ((inkpot A u).pull g).Hom (inkpot C v) := by
  subst v; exact ladle (g ≫ u) f

lemma pour_id (u : X ⟶ T) : pour (𝟙 X) (u:=u) rfl A.id = (inkpot A u).id :=
  ladle_id u A

lemma Stencil.square {i : A.Hom B} {j : C.Hom D}
    (a : Stencil u i M) (b : Stencil v j N)
    (g : Y ⟶ X) (h : g ≫ u = v) (w : M →+ N)
    (f : A.Hom C) (k : B.Hom D) (e : k.comp i = j.comp f)
    (d : ∀ x, (k.app v).f 0 ((B.res g h).f 0 (item a.pen x)) = item b.pen (w x)) :
    a.coat.Square b.coat g (pour g h f) w := by
  subst v
  let v := g ≫ u
  refine ⟨ladle v k,
    (ladle_comp v k i).symm.trans (by rw [e,ladle_comp]; rfl), fun x => ?_⟩
  refine ((k.pull v).R_unit zariski 0 ((a.pen.app g).f 0 x)).trans ?_
  replace d := d x
  erw [← at_item a.pen g, d]
  rfl

variable {P Q : Spc} {x : P ⟶ X} {y : Q ⟶ Y}

lemma ink_res {z : Q ⟶ X} (f : Q ⟶ P) (e : f ≫ x = z) :
    (inkpot A u).res f e =
      (A.derived zariski).res f (show f ≫ x ≫ u = z ≫ u by rw [← Category.assoc,e]) := by
  subst z
  rfl

lemma pour_app (g : Y ⟶ X) (h : g ≫ u = v) (k : A.Hom C)
    (f : Q ⟶ P) (e : f ≫ x = y ≫ g) (d : f ≫ x ≫ u = y ≫ v) (i z) :
    ((pour g h k).app y).H i (((inkpot A u).res f e).H i z) =
      (k.pull (y ≫ v)).HH zariski i (((A.derived zariski).res f d).H i z) := by
  subst v
  rw [ink_res]
  rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
