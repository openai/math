module
import OAI.NumberTheory.Langlands.AG.Finite
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Finite

/-!
Equations for extension by zero.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory CategoryTheory

variable {S : Site} {X Y Z : Spc} {ℓ : ℕ}
  {A : Adic ℓ S X} {B : Adic ℓ S Y} {a : A.Hom A} {b : B.Hom B}
  {f : X ⟶ Y} {u : (B.pull f).Hom A}


lemma lift_subsingleton (h : S.Embedded f) (p : S.Pt Y) : Subsingleton (Lift p f) :=
  haveI : Subsingleton (p.Lifts f) :=
    ⟨fun x y => Subtype.ext (h.inj (x.property.trans y.property.symm))⟩
  (Lift.lifts p f).injective.subsingleton

lemma displays_extension (h : S.Embedded f) (s : B.Supported f) (hu : u.Bijective) :
    Displays f u where
  finite p := by have := lift_subsingleton h p; infer_instance
  reports p n := by
    by_cases hp : p.Hit f
    · obtain ⟨q,rfl⟩ := hp
      let x := Lift.base q f
      have bij : Function.Bijective ((x.proj u).app n) := by
        rw [show x = _ from rfl, Lift.proj_base]
        exact hu n q
      constructor
      · exact fun _ _ e => bij.1 (congrFun e x)
      · intro t
        obtain ⟨a,e⟩ := bij.2 (t x)
        exact ⟨a,funext fun i => by rw [(lift_subsingleton h _).allEq i x]; exact e⟩
    · refine ⟨fun _ _ _ => (s n p hp).allEq _ _, fun _ => ⟨0, funext fun i => ?_⟩⟩
      exact (hp ⟨_,(Lift.lifts p f i).property⟩).elim

lemma cancel_bijective {C D E : Adic ℓ S X} {w : D.Hom E} (h : w.Bijective)
    {x y : C.Hom D} (e : w.comp x = w.comp y) : x = y := by
  have := congrArg h.symm.comp e
  rw [← assoc, ← assoc, h.symm_comp] at this
  exact this

lemma lift_extension (h : S.Embedded f)
    {B' : Adic ℓ S Y} (s : B.Supported f) (s' : B'.Supported f)
    {u' : (B'.pull f).Hom A}
    (hu : u.Bijective) (hu' : u'.Bijective) :
    ∃ v : B.Hom B', v.Bijective ∧ u'.comp (v.pull f) = u := by
  obtain ⟨v,hv⟩ := h.full_adic s s' (hu'.symm.comp u)
  refine ⟨v, s.bijective s' ?_, ?_⟩
  · rw [hv]
    exact hu'.bijective_symm.comp hu
  · rw [hv, ← assoc, hu'.comp_symm]
    rfl

namespace Clock
variable [Fact ℓ.Prime] (c : Clock S Z) (g : Y ⟶ Z) (h : S.Embedded f)

def OpenEquation (h : S.Embedded f) (A : Adic ℓ S X) (a : A.Hom A) : Prop :=
  c.Equation g _ (a.extend h)

lemma open_equation [IsIso c.turn.σ] [Finite (c.Fixed g)]
    (fg : ∀ p, ((A.extend h).pt p).FG) :
    c.OpenEquation g h A a ↔
      c.globalTrace g _ (a.extend h) = c.localTrace (f ≫ g) A a := by
  rw [OpenEquation, equation, c.local_comp g fg
    (displays_extension h (A.supported_extend h) (A.bijective_unextend h)) (a.unextend h)]

lemma equation_extension (s : B.Supported f) (hu : u.Bijective)
    (e : u.comp (b.pull f) = a.comp u) :
    c.Equation g B b ↔ c.OpenEquation g h A a := by
  obtain ⟨v,bv,hv⟩ := lift_extension h s (A.supported_extend h) hu (A.bijective_unextend h)
  refine c.equation_iso g ?_ bv
  apply s.ext
  apply cancel_bijective (A.bijective_unextend h)
  rw [Adic.Hom.pull_comp, ← assoc, hv, e, Adic.Hom.pull_comp, ← assoc, a.unextend, assoc, hv]

lemma cut_equation (chart : S.Chart f) (B : Adic ℓ S Y) (b : B.Hom B) :
    c.Equation g _ (b.cut chart) ↔ c.OpenEquation g h _ (b.pull f) :=
  c.equation_extension g h (B.supported_cut chart) (B.pull_uncut chart)
    (congrArg (·.pull f) (b.uncut chart))

lemma finite_embedded [Finite (c.Fixed g)] (h : S.Embedded f) :
    Finite (c.Fixed (f ≫ g)) :=
  c.finite_fixedComp g fun p => haveI := lift_subsingleton h p; inferInstance

end Clock

namespace Clock
open NumberTheory.Langlands.AG.Space
variable (c : Clock S Z) (g : Y ⟶ Z)

/-- Base-changing a map to a clock point. -/
def side (f : X ⟶ Y) : pb (f ≫ g) c.p.x ⟶ pb g c.p.x :=
  pb.lift (pb.fst _ _ ≫ f) (pb.snd _ _) (pb.condition ..)

lemma side_pb (f : X ⟶ Y) :
    IsPullback (pb.fst _ _) (c.side g f) f (pb.fst _ _) :=
  .of_bot (pb.isPullback ..) rfl (pb.isPullback g c.p.x)

lemma twist_extend (h : S.Embedded f) (hs : S.Embedded (c.side g f))
    {A' : Adic ℓ S X} (t : c.Twist (f ≫ g) A a A') :
    Nonempty (c.Twist g (A.extend h) (a.extend h) (A'.extend h)) := by
  let i := c.side g f
  let p := pb.fst (f ≫ g) c.p.x
  let q := pb.fst g c.p.x
  let α := a.pull p
  let β := (a.extend h).pull q
  let R (A : Adic ℓ S X) := (A.extend h).pull q
  let r (A : Adic ℓ S X) : ((R A).pull i).Hom (A.pull p) := (A.unextend h).pull p
  have rb (A) : (r A).Bijective := (A.bijective_unextend h).pull p
  have s (A) : (R A).Supported i := (A.supported_extend h).base (c.side_pb g f)
  have e : (r A).comp (β.pull i) = α.comp (r A) :=
    congrArg (·.pull p) (a.unextend h)
  obtain ⟨v,bv,hv⟩ := lift_extension hs (s A) (s A') (t.bij.comp (rb A)) (rb A')
  refine ⟨⟨v,bv,?_⟩⟩
  let w : (R A).Hom (R A') := v.pull (c.spin g)
  apply (s A).ext
  apply cancel_bijective (rb A')
  change (r A').comp ((v.pull i).comp (β.pull i)) = (r A').comp (w.pull i)
  rw [← assoc, hv, assoc, e, ← assoc, t.inter]
  exact congrArg (·.pull (c.spin _)) hv.symm

lemma twist_open [Fact ℓ.Prime] (h : S.Embedded f) (hs : S.Embedded (c.side g f))
    {A' : Adic ℓ S X} (t : c.Twist (f ≫ g) A a A')
    (bc : c.FiberOK g (A.extend h)) (bc' : c.FiberOK g (A'.extend h)) :
    c.OpenEquation g h A a ↔ c.OpenEquation g h A' A'.id := by
  obtain ⟨t⟩ := c.twist_extend g h hs t
  rw [OpenEquation, OpenEquation, t.equation_eq bc bc', Adic.id_extend]


lemma trivial_eq [Fact ℓ.Prime] {B' : Adic ℓ S Y} (e : B.Iso B') :
    c.Equation g B B.id ↔ c.Equation g B' B'.id := by
  obtain ⟨v,bv⟩ := e
  exact c.equation_iso g rfl bv

lemma trivial_extend [Fact ℓ.Prime] (h : S.Embedded f) :
    c.OpenEquation g h A A.id ↔ c.Equation g (A.extend h) (A.extend h).id := by
  rw [OpenEquation, Adic.id_extend]

lemma trivial_extension [Fact ℓ.Prime] (h : S.Embedded f) (e : B.Extension f A) :
    c.Equation g B B.id ↔ c.OpenEquation g h A A.id := by
  obtain ⟨v,bv⟩ := e.iso
  exact c.equation_extension g h e.support bv rfl

end Clock
end OAI.AlgebraicGeometry.Langlands.TrCurve

namespace OAI.AlgebraicGeometry.Langlands.TrCurve.Clock
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y X' Y' Z : Spc} {ℓ : ℕ}
  {u : Y' ⟶ Y} {v : X' ⟶ X} {f : X ⟶ Y} {f' : X' ⟶ Y'}
  [IntegralBC] [IsScheme Y]

lemma finite_push_extension (sq : IsPullback v f' f u) (h : FiniteMap f)
    (ch : etale.Chart u) {A : Adic ℓ etale X} {A' : Adic ℓ etale X'}
    (e : A.Extension v A') :
    (A.image f 0).Extension u (A'.image f' 0) where
  iso := Adic.Iso.trans ⟨_, A.base_of_chart f u v f' sq ch 0⟩ (e.iso.image f' 0)
  support := by
    intro n p hp
    constructor
    intro x y
    refine IntegralBC.detect h.integralMap (A.obj n) fun q hq => ?_
    have : ¬ q.Hit v := by
      rintro ⟨r,rfl⟩
      refine hp ⟨r.map f', ?_⟩
      exact (congrArg r.map sq.w.symm).trans hq
    exact (e.support n q this).allEq _ _

lemma open_finite_push [Fact ℓ.Prime] (c : Clock etale Z) (g : Y ⟶ Z)
    [Finite (c.Fixed g)] [IsIso c.turn.σ]
    (hu : etale.Embedded u) (hv : etale.Embedded v)
    (sq : IsPullback v f' f u) (h : FiniteMap f) (ch : etale.Chart u)
    (A' : Adic ℓ etale X') (B' : Adic ℓ etale Y')
    (iso : B'.Iso (A'.image f' 0))
    (fg : ∀ p, (((A'.extend hv).image f 0).pt p).FG) :
    c.OpenEquation g hu B' B'.id ↔
      c.OpenEquation (f ≫ g) hv A' A'.id := by
  have e := finite_push_extension sq h ch (A'.extension hv)
  have e' : ((A'.extend hv).image f 0).Extension u B' :=
    ⟨e.support,e.iso.trans iso.symm⟩
  rw [← c.trivial_extension g hu e', c.trivial_extend (f ≫ g),
    ← equation_finite_push c g h _ _ fg, Adic.id_image]

end OAI.AlgebraicGeometry.Langlands.TrCurve.Clock
