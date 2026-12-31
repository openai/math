module
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Clock.Equation

/-!
Local trace transport via a product decomposition indexed by lifts.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory CategoryTheory

variable {S : Site} {X Y Z : Spc} {ℓ : ℕ}
  {A : Adic ℓ S X} {B : Adic ℓ S Y} {a : A.Hom A} {b : B.Hom B}
  {f : X ⟶ Y} {u : (B.pull f).Hom A}

def Lift (p : S.Pt Y) (f : X ⟶ Y) := {x // x ≫ f = p.x}

namespace Lift
variable {p : S.Pt Y}

def pt (x : Lift p f) : S.Pt X := ⟨_, x.val⟩

def eta (x : Lift p f) : p.Step (x.pt.map f) := ⟨𝟙 _, x.property.symm⟩

def proj (x : Lift p f) (u : (B.pull f).Hom A) :
    (B.pt p).Hom (A.pt x.pt) := (u.pt x.pt).comp (B.pass x.eta)

def base (p : S.Pt X) (f : X ⟶ Y) : Lift (p.map f) f := ⟨p.x,rfl⟩

@[simp] lemma proj_base (u : (B.pull f).Hom A) (p : S.Pt X) :
    (base p f).proj u = u.pt p := by
  erw [proj, show (base p f).eta = .refl _ from rfl, Adic.pass_refl]
  rfl

@[elab_as_elim] theorem induction {P : ∀ p : S.Pt Y, Lift p f → Prop}
    (h : ∀ p, P _ (base p f)) (p : S.Pt Y) (x : Lift p f) : P p x := by
  rcases p with ⟨i,y⟩
  change {x : S.space i ⟶ X // x ≫ f = y} at x
  rcases x with ⟨x,hx⟩
  change _ = y at hx
  subst y
  exact h ⟨i,x⟩

lemma action (d : Clock S Y) (x y : Lift d.p f) (h : d.turn.σ ≫ x.val = y.val)
    (hu : u.comp (b.pull f) = a.comp u) :
    (y.proj u).comp (d.action B b) =
      ((a.pt y.pt).comp (A.pass (show x.pt.Step y.pt from ⟨_, h⟩))).comp (x.proj u) := by
  let s : x.pt.Step y.pt := ⟨_, h⟩
  erw [Clock.action,proj, Clock.tow_assoc, ← Clock.tow_assoc (B.pass _), b.pass,
    Clock.tow_assoc (b.pt _), ← Clock.tow_assoc, ← B.pass_trans,
    show d.turn.trans y.eta = x.eta.trans (s.map f) from rfl,
    B.pass_trans, Adic.pass_map]
  have e : (u.pt y.pt).comp (b.pt (y.pt.map f)) = (a.pt _).comp (u.pt _) :=
    congrArg (fun m => Adic.Hom.pt m y.pt) hu
  erw [e, Clock.tow_assoc, ← Clock.tow_assoc (u.pt _), ← u.pass]
  rfl

end Lift

/-- Pointwise reportednes: finite lifts; a map on the source presents target
stalks as products. -/
structure Displays (f : X ⟶ Y) (u : (B.pull f).Hom A) : Prop where
  finite (p : S.Pt Y) : Finite (Lift p f)
  reports (p : S.Pt Y) (n) :
    Function.Bijective (fun t (x : Lift p f) => (x.proj u).app n t)

namespace Clock

def still (d : Clock S Y) (x : Lift d.p f) : Prop := d.turn.σ ≫ x.val = x.val

def above (d : Clock S Y) (f : X ⟶ Y) := {x : Lift d.p f // d.still x}

def atop (d : Clock S Y) (x : d.above f) : Clock S X where
  p := x.val.pt
  turn := ⟨_, x.property⟩

variable [Fact ℓ.Prime]

lemma trace_above (d : Clock S Y) [IsIso d.turn.σ] (fg : (B.pt d.p).FG)
    (h : Displays f u) (hu : u.comp (b.pull f) = a.comp u) :
    d.trace B b = ∑ᶠ x : d.above f, (d.atop x).trace A a := by
  have := fg.Q
  have := h.finite d.p
  refine trace_pi (fun x : Lift d.p f => (x.proj u).Q) (Tower.pi_Q _ (h.reports _))
    d.still (fun x => ((d.atop x).action A a).Q) ?_ ?_
  · exact fun x => link_Q (Lift.action d _ _ x.property hu)
  · intro y hy
    let x : Lift d.p f :=
      ⟨inv d.turn.σ ≫ y.val, by
        rw [Category.assoc, y.property]; nth_rw 1 [← d.turn.w]
        rw [IsIso.inv_hom_id_assoc]⟩
    have e : d.turn.σ ≫ x.val = y.val := IsIso.hom_inv_id_assoc ..
    refine ⟨x, fun hxy => hy (hxy ▸ ?_), fun t ht => ?_⟩
    · unfold still
      rw [e,hxy]
    rw [← LinearMap.comp_apply, ← Tower.Hom.comp_Q, Lift.action d _ _ e hu,
      Tower.Hom.comp_Q, LinearMap.comp_apply, ht, map_zero]

/-- If targeting a space with the clock itself, this is the local trace. -/
lemma trace_local (d : Clock S Y) [IsIso d.turn.σ] (fg : (B.pt d.p).FG)
    (h : Displays f u) (hu : u.comp (b.pull f) = a.comp u) :
    d.trace B b = d.localTrace f A a := by
  rw [trace_above d fg h hu]
  let e : d.above f ≃ d.Fixed f :=
    ⟨fun x => ⟨_, x.val.property, x.property⟩, fun x => ⟨⟨_,x.property.1⟩,x.property.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  unfold localTrace
  rw [← finsum_comp_equiv e (f := fun x => (d.atFixed x).trace A a)]
  rfl

variable (c : Clock S Z) (g : Y ⟶ Z)

def fixedComp (f : X ⟶ Y) :
    (Σ y : c.Fixed g, (c.atFixed y).Fixed f) ≃ c.Fixed (f ≫ g) where
  toFun s := ⟨s.2.val,
    (congrArg (· ≫ g) s.2.property.1).trans s.1.property.1, s.2.property.2⟩
  invFun x := ⟨⟨x.val ≫ f, x.property.1, congrArg (· ≫ f) x.property.2⟩,
    ⟨x.val,rfl,x.property.2⟩⟩
  left_inv := by
    rintro ⟨⟨y,hy⟩,x⟩
    change {x : S.space c.p.probe ⟶ X // x ≫ f = y ∧ c.turn.σ ≫ x = x} at x
    rcases x with ⟨x, hx, ex⟩
    subst y
    rfl
  right_inv _ := rfl

lemma finite_fixed (d : Clock S Y) (finite : Finite (Lift d.p f)) : Finite (d.Fixed f) :=
  let v : d.Fixed f → Lift d.p f := fun x => ⟨_,x.property.1⟩
  Finite.of_injective v (fun _ _ e => Subtype.ext (congrArg (fun x : Lift d.p f => x.val) e))

lemma finite_fixedComp [Finite (c.Fixed g)] (finite : ∀ p : S.Pt Y, Finite (Lift p f)) :
    Finite (c.Fixed (f ≫ g)) :=
  letI := fun y : c.Fixed g => (c.atFixed y).finite_fixed (finite _)
  Finite.of_equiv _ (c.fixedComp g f)

lemma local_comp [Finite (c.Fixed g)] [IsIso c.turn.σ]
    (fg : ∀ p, (B.pt p).FG) (h : Displays f u)
    (hu : u.comp (b.pull f) = a.comp u) :
    c.localTrace g B b = c.localTrace (f ≫ g) A a := by
  have t (y : c.Fixed g) : (c.atFixed y).trace B b = (c.atFixed y).localTrace f A a :=
    haveI : IsIso (c.atFixed y).turn.σ := inferInstanceAs (IsIso c.turn.σ)
    trace_local _ (fg _) h hu
  let := Fintype.ofFinite (c.Fixed g)
  have := fun y : c.Fixed g => (c.atFixed y).finite_fixed (h.finite _)
  let := fun y : c.Fixed g => Fintype.ofFinite ((c.atFixed y).Fixed f)
  rw [localTrace, localTrace,
    ← finsum_comp_equiv (c.fixedComp g f) (f := fun x => (c.atFixed x).trace A a)]
  simp only [t, localTrace, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  rfl

end Clock
end OAI.AlgebraicGeometry.Langlands.TrCurve
