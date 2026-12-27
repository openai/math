module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Panorama
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ExactColimits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.TailMap

/-!
# Passage through exact limits and colimits

Vanishing passes pointwise through limit and colimit systems. On
panoramas we can start directly with the pointwise systems; the
nontrivial input is the exactness for the shape.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open SharedCat Rect Category

variable {J C D : Type*} [Category* J] [Category* C] [Category* D]

section
/-- Explicit system satisfies the limit property. -/
structure ExhibitsLimit {x : C} (X : J → C) (t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j))
    (p : ∀ i, x ⟶ X i) : Prop where
  id (i) : t (𝟙 i) = 𝟙 _
  comp {i j k} (a : i ⟶ j) (b : j ⟶ k) : t (a ≫ b) = t a ≫ t b
  nat {i j} (a : i ⟶ j) : 𝟙 _ ≫ p j = p i ≫ t a
  limit : Nonempty (IsLimit (F := ⟨X, t, id, comp⟩) ⟨x, ⟨p, @nat⟩⟩)

lemma ExhibitsLimit.of {F : J ⥤ C} {s : Cone F} (h : IsLimit s) :
    ExhibitsLimit F.obj (@F.map) s.π.app :=
  ⟨F.map_id, F.map_comp, fun a => s.π.naturality a, ⟨h⟩⟩

lemma ExhibitsLimit.post {x : C} {X : J → C}
    {t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j)} {p : ∀ i, x ⟶ X i}
    (h : ExhibitsLimit X t p) (F : C ⥤ D) [PreservesLimitsOfShape J F] :
    ExhibitsLimit (fun i => F.obj (X i)) (fun a => F.map (t a)) (fun i => F.map (p i)) :=
  .of (isLimitOfPreserves F h.limit.some)

lemma ExhibitsLimit.of_app {K : Type*} [Category* K] {x : K ⥤ C}
    {X : J → (K ⥤ C)} {t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j)} {p : ∀ i, x ⟶ X i}
    (h : ∀ k, ExhibitsLimit (fun i => (X i).obj k)
      (fun a => (t a).app k) (fun i => (p i).app k)) :
    ExhibitsLimit X t p where
  id i := NatTrans.ext (funext fun k => (h k).id i)
  comp a b := NatTrans.ext (funext fun k => (h k).comp a b)
  nat a := NatTrans.ext (funext fun k => (h k).nat a)
  limit := ⟨evaluationJointlyReflectsLimits _ fun k => (h k).limit.some⟩

variable {n d : ℕ} {k : ℤ} [Abelian C]

lemma Van.of_limit {x : Track n C}
    (X : J → Track n C) (t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j))
    (p : ∀ i, x ⟶ X i)
    (h : ∀ q, ExhibitsLimit (fun i => (X i).obj q)
      (fun a => (t a).app q) (fun i => (p i).app q))
    (hX : ∀ i, Van d (X i)) :
    Van d x where
  back r := iso_via_lim (h _).limit.some (h _).limit.some
    ⟨fun i => (X i).map (.back r), fun _ _ a => ((t a).naturality _).symm⟩
    (fun i => (hX i).back r) (fun i => (p i).naturality _)
  zero a e := (h _).limit.some.hom_ext fun i =>
    ((Back.across_nat _ (hX i).back (p i) a).trans
      (by rw [(hX i).zero a e, comp_zero, zero_comp]))

attribute [local instance] Abelian.hasFiniteBiproducts
open _root_.HomologicalComplex HomologicalComplex

attribute [local instance] HomologyLimit.preserves_of_exact

lemma Snow.of_limit [HasLimitsOfShape J C] [HasExactLimitsOfShape J C]
    {K : Ridge n} {x : Pan K C} (X : J → Pan K C)
    (t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j))
    (p : ∀ i, x ⟶ X i)
    (h : ∀ q s, ExhibitsLimit (fun i => ((X i).node q).obj s)
      (fun a => (t a).app s) (fun i => (p i).app s))
    (hX : ∀ i, Snow d k (X i)) :
    Snow d k x := by
  intro l hl
  refine Van.of_limit (fun i => H (X i).route l)
    (fun a => onH (t a).route l) (fun i => onH (p i).route l) ?_ (fun i => hX i l hl)
  intro q
  have g : ExhibitsLimit (fun i => (X i).node q) (fun a => (t a).side q)
      (fun i => (p i).side q) :=
    .of_app (h q)
  exact (g.post (K.cell q).cochainFunctor).post (homologyFunctor C _ l)

end

section
/-- Explicit system satisfies the colimit property. -/
structure ExhibitsColimit {x : C} (X : J → C) (t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j))
    (p : ∀ i, X i ⟶ x) : Prop where
  id (i) : t (𝟙 i) = 𝟙 _
  comp {i j k} (a : i ⟶ j) (b : j ⟶ k) : t (a ≫ b) = t a ≫ t b
  nat {i j} (a : i ⟶ j) : t a ≫ p j = p i ≫ 𝟙 _
  colimit : Nonempty (IsColimit (F := ⟨X, t, id, comp⟩) ⟨x, ⟨p, @nat⟩⟩)

lemma ExhibitsColimit.of {F : J ⥤ C} {s : Cocone F} (h : IsColimit s) :
    ExhibitsColimit F.obj (@F.map) s.ι.app :=
  ⟨F.map_id, F.map_comp, fun a => s.ι.naturality a, ⟨h⟩⟩

lemma ExhibitsColimit.post {x : C} {X : J → C}
    {t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j)} {p : ∀ i, X i ⟶ x}
    (h : ExhibitsColimit X t p) (F : C ⥤ D) [PreservesColimitsOfShape J F] :
    ExhibitsColimit (fun i => F.obj (X i)) (fun a => F.map (t a)) (fun i => F.map (p i)) :=
  .of (isColimitOfPreserves F h.colimit.some)

lemma ExhibitsColimit.of_app {K : Type*} [Category* K] {x : K ⥤ C}
    {X : J → (K ⥤ C)} {t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j)} {p : ∀ i, X i ⟶ x}
    (h : ∀ k, ExhibitsColimit (fun i => (X i).obj k)
      (fun a => (t a).app k) (fun i => (p i).app k)) :
    ExhibitsColimit X t p where
  id i := NatTrans.ext (funext fun k => (h k).id i)
  comp a b := NatTrans.ext (funext fun k => (h k).comp a b)
  nat a := NatTrans.ext (funext fun k => (h k).nat a)
  colimit := ⟨evaluationJointlyReflectsColimits _ fun k => (h k).colimit.some⟩

variable {n d : ℕ} {k : ℤ} [Abelian C]

lemma Van.of_colimit {x : Track n C}
    (X : J → Track n C) (t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j))
    (p : ∀ i, X i ⟶ x)
    (h : ∀ q, ExhibitsColimit (fun i => (X i).obj q)
      (fun a => (t a).app q) (fun i => (p i).app q))
    (hX : ∀ i, Van d (X i)) :
    Van d x where
  back r := iso_via_colim (h _).colimit.some (h _).colimit.some
    ⟨fun i => (X i).map (.back r), fun _ _ a => ((t a).naturality _).symm⟩
    (fun i => (hX i).back r) (fun i => ((p i).naturality _).symm)
  zero a e := (h _).colimit.some.hom_ext fun i =>
    (((hX i).back.across_nat _ (p i) a).symm.trans
      (by rw [(hX i).zero a e, zero_comp, comp_zero]))

attribute [local instance] Abelian.hasFiniteBiproducts
open _root_.HomologicalComplex HomologicalComplex

lemma Snow.of_colimit [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
    {K : Ridge n} {x : Pan K C} (X : J → Pan K C)
    (t : ∀ {i j}, (i ⟶ j) → (X i ⟶ X j))
    (p : ∀ i, X i ⟶ x)
    (h : ∀ q s, ExhibitsColimit (fun i => ((X i).node q).obj s)
      (fun a => (t a).app s) (fun i => (p i).app s))
    (hX : ∀ i, Snow d k (X i)) :
    Snow d k x := by
  intro l hl
  refine Van.of_colimit (fun i => H (X i).route l)
    (fun a => onH (t a).route l) (fun i => onH (p i).route l) ?_ (fun i => hX i l hl)
  intro q
  have g : ExhibitsColimit (fun i => (X i).node q) (fun a => (t a).side q)
      (fun i => (p i).side q) :=
    .of_app (h q)
  exact (g.post (K.cell q).cochainFunctor).post (homologyFunctor C _ l)

end
section
variable {I : Type} [Finite I] {n d : ℕ} {k : ℤ} [Abelian C]

omit [Finite I] [Abelian C] in
lemma ExhibitsLimit.of_fan {x : C} {X : I → C}
    {t : ∀ {i j : Discrete I}, (i ⟶ j) → (X i.as ⟶ X j.as)}
    {p : ∀ i, x ⟶ X i}
    (h : IsLimit (Fan.mk _ p)) (r : ∀ i, t (𝟙 i) = 𝟙 _) :
    ExhibitsLimit (fun i : Discrete I => X i.as) t (fun i => p i.as) := by
  have : @t = @(Discrete.functor X).map := by
    funext i j f
    obtain rfl : i = j := congrArg Discrete.mk (Discrete.eq_of_hom f)
    rw [show f = 𝟙 _ from Subsingleton.elim .., r, (Discrete.functor X).map_id]
    rfl
  subst t
  exact .of h

omit [Finite I] in
lemma Van.of_fan {x : Track n C}
    (X : I → Track n C) (p : ∀ i, x ⟶ X i)
    (h : ∀ q, Nonempty (IsLimit (Fan.mk _ (fun i => (p i).app q))))
    (hX : ∀ i, Van d (X i)) :
    Van d x :=
  .of_limit (fun i : Discrete I => X i.as) (fun a => (Discrete.functor X).map a)
    (fun i => p i.as)
    (fun q => ExhibitsLimit.of_fan (h q).some (fun i => by
      rw [(Discrete.functor X).map_id]
      rfl)) (fun i => hX i.as)

attribute [local instance] Abelian.hasFiniteBiproducts

lemma Snow.of_fan {K : Ridge n} {x : Pan K C}
    (X : I → Pan K C) (p : ∀ i, x ⟶ X i)
    (h : ∀ {q} (s : K.Look q),
      Nonempty (IsLimit (Fan.mk _ (fun i => (p i).app s))))
    (hX : ∀ i, Snow d k (X i)) :
    Snow d k x :=
  have : HasExactLimitsOfShape (Discrete I) C :=
    ⟨preservesFiniteColimits_of_natIso HasBiproductsOfShape.colimIsoLim⟩
  .of_limit (fun i : Discrete I => X i.as) (fun a => (Discrete.functor X).map a)
    (fun i => p i.as)
    (fun _ s => ExhibitsLimit.of_fan (h s).some (fun i => by
      rw [(Discrete.functor X).map_id]
      rfl)) (fun i => hX i.as)

omit [Abelian C] in
private lemma pair_limit {X : WalkingPair → C} {x : C} (p : ∀ i, x ⟶ X i)
    (h : Nonempty (IsLimit (BinaryFan.mk (p .left) (p .right)))) :
    Nonempty (IsLimit (Fan.mk _ p)) := by
  let q (s : Fan X) := BinaryFan.mk (s.proj .left) (s.proj .right)
  refine ⟨Fan.IsLimit.mk _ (fun s => h.some.lift (q s)) ?_ ?_⟩
  · rintro s (_|_)
    · exact h.some.fac (q s) ⟨.left⟩
    · exact h.some.fac (q s) ⟨.right⟩
  · intro s m hm
    refine h.some.uniq (q s) m ?_
    rintro ⟨_|_⟩
    · exact hm .left
    · exact hm .right

lemma Snow.of_pair {K : Ridge n} {x A B : Pan K C}
    (a : Snow d k A) (b : Snow d k B) (f : x ⟶ A) (g : x ⟶ B)
    (h : ∀ {q} (s : K.Look q),
      Nonempty (IsLimit (BinaryFan.mk (f.app s) (g.app s)))) :
    Snow d k x := by
  let X : WalkingPair → Pan K C
    | .left => A
    | .right => B
  let p : ∀ i, x ⟶ X i
    | .left => f
    | .right => g
  refine Snow.of_fan X p (fun s => pair_limit _ (h s)) ?_
  rintro (_|_)
  · exact a
  · exact b

end
end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
