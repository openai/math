module
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Lift
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicSupport
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Review
import OAI.NumberTheory.Langlands.AG.Finite

/-!
Equivalence of trace equations for finite pushforward.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

section
variable {S : Site} {X Y Z : Spc} {ℓ : ℕ}
  {A : Adic ℓ S X} {B : Adic ℓ S Y} {a : A.Hom A} {b : B.Hom B}
  {f : X ⟶ Y} {u : (B.pull f).Hom A}


lemma assoc {E F G H : Adic ℓ S X} (u : G.Hom H) (v : F.Hom G) (w : E.Hom F) :
    (u.comp v).comp w = u.comp (v.comp w) := rfl

lemma Clock.global_comp [Fact ℓ.Prime] (c : Clock S Z) (g : Y ⟶ Z)
    (h : B.AcyclicAdjoint f u) (hu : u.comp (b.pull f) = a.comp u) :
    c.globalTrace g B b = c.globalTrace (f ≫ g) A a := by
  have t (i) : c.trace _ (b.image g i) = c.trace _ (a.image (f ≫ g) i) := by
    refine c.trace_eq (u := B.composeImage f u g i) ?_
      (Tower.Hom.Bijective.Q fun n => h.composeImage g i n c.p)
    let t : (B.image g i).Hom ((B.pull f).image (f ≫ g) i) :=
      B.base g (𝟙 Z) f (f ≫ g) rfl i
    have e : t.comp (b.image g i) = ((b.pull f).image _ i).comp t :=
      b.base g (𝟙 Z) f (f ≫ g) rfl i
    rw [show B.composeImage f u g i = (u.image _ i).comp t from rfl,
      assoc, e, ← assoc, ← Adic.Hom.comp_image, hu,
      Adic.Hom.comp_image, assoc]
  simp only [globalTrace,t]

def Lift.lifts (p : S.Pt Y) (f : X ⟶ Y) : Lift p f ≃ p.Lifts f :=
  Equiv.ofBijective _ (p.bijective_fromLift f)

lemma Lift.proj_review (A : Adic ℓ S X) (f : X ⟶ Y)
    (p : S.Pt Y) (x : Lift p f) (n) (t) :
    (x.proj (A.review f)).app n t =
      (A.obj n).reviews f p t (Lift.lifts p f x) := by
  induction p,x using Lift.induction
  rw [Lift.proj_base]
  rfl

end

variable {X Y Z : Spc} {ℓ : ℕ} {f : X ⟶ Y}

lemma finite_lift (h : FiniteMap f) (p : etale.Pt Y) : Finite (Lift p f) :=
  haveI := p.finite_Lifts h
  Finite.of_equiv _ (Lift.lifts p f).symm

variable [IsScheme Y] [IntegralBC]

lemma displays_review (h : FiniteMap f) (A : Adic ℓ etale X) :
    Displays f (A.review f) where
  finite := finite_lift h
  reports p n := by
    simp only [Lift.proj_review]
    exact Function.Bijective.comp (Equiv.piCongrLeft' _ (Lift.lifts p f).symm).bijective
      (IntegralBC.reviews_finite h (A.obj n) p)

namespace Clock
variable [Fact ℓ.Prime]

theorem equation_finite_push (c : Clock etale Z) (g : Y ⟶ Z) (h : FiniteMap f)
    [Finite (c.Fixed g)] [IsIso c.turn.σ]
    (A : Adic ℓ etale X) (a : A.Hom A)
    (fg : ∀ p, ((A.image f 0).pt p).FG) :
    c.Equation g _ (a.image f 0) ↔ c.Equation (f ≫ g) A a := by
  have ha : (A.image f 0).AcyclicAdjoint f (A.review f) :=
    fun n => IntegralBC.acyclic h.integralMap (A.obj n)
  rw [equation, equation, c.global_comp g ha (a.review f),
    c.local_comp g fg (displays_review h A) (a.review f)]

theorem equation_finite (d : Clock etale Y) [IsIso d.turn.σ]
    (h : FiniteMap f) (A : Adic ℓ etale X) (a : A.Hom A)
    (fg : ((A.image f 0).pt d.p).FG) :
    d.Equation f A a := by
  have hz (i) : d.trace _ (a.image f (i+1)) = 0 := by
    apply d.trace_zero
    rw [Tower.Q_zero_iff]
    intro x
    have hx : x = 0 := Tower.lim.ext' fun n =>
      (IntegralBC.higher h.integralMap (A.obj n) i d.p).allEq _ _
    rw [hx,map_zero]
  rw [equation, globalTrace,hz 0,hz 1,add_zero,sub_zero]
  exact d.trace_local fg (displays_review h A) (a.review f)

end Clock
end OAI.AlgebraicGeometry.Langlands.TrCurve
