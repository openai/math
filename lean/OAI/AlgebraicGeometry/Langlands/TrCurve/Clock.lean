module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pass
public import Mathlib.LinearAlgebra.Trace

/-!
A clock is a point with an endomorphism. We write a putative trace formula
for a push to a space with a clock, intended for curves with constructible
ℓ-adic coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG.Space

/-- A probe and a possibly nontrivial step from itself to itself. -/
structure Clock (S : Site) (Y : Spc) where
  p : S.Pt Y
  turn : p.Step p

namespace Clock
variable {S : Site} {Y X Z : Spc} (c : Clock S Y)

/-- Geometric points over the clock, fixed by the clock's turn. -/
def Fixed (f : X ⟶ Y) :=
  {x : S.space c.p.probe ⟶ X // x ≫ f = c.p.x ∧ c.turn.σ ≫ x = x}

def atFixed {f : X ⟶ Y} (x : c.Fixed f) : Clock S X where
  p := ⟨_, x.val⟩
  turn := ⟨_, x.property.2⟩

variable {ℓ : ℕ}

/-- The action on coefficients, composed with a given endomorphism. -/
def action (A : Adic ℓ S Y) (a : A.Hom A) : (A.pt c.p).Hom (A.pt c.p) :=
  (a.pt c.p).comp (A.pass c.turn)

def trace [Fact ℓ.Prime] (A : Adic ℓ S Y) (a : A.Hom A) : ℚ_[ℓ] :=
  LinearMap.trace _ _ (c.action A a).Q

/-- The trace equation of a proper curve with adic coefficients. -/
def Equation [Fact ℓ.Prime] (f : X ⟶ Y) (A : Adic ℓ S X) (a : A.Hom A) : Prop :=
  c.trace _ (a.image f 0) - c.trace _ (a.image f 1) + c.trace _ (a.image f 2) =
    ∑ᶠ x : c.Fixed f, (c.atFixed x).trace A a

/-- The turn on the fiber. Strictly commutes with projection to X. -/
def spin (f : X ⟶ Y) : pb f c.p.x ⟶ pb f c.p.x :=
  pb.lift (pb.fst _ _) (pb.snd _ _ ≫ c.turn.σ)
    (by rw [pb.condition, Category.assoc, c.turn.w])

theorem spin_fst (f : X ⟶ Y) : c.spin f ≫ pb.fst _ _ = pb.fst _ _ := rfl
theorem spin_snd (f : X ⟶ Y) : c.spin f ≫ pb.snd _ _ = pb.snd _ _ ≫ c.turn.σ := rfl

/-- The action on cohomology of the fiber. -/
def fiberAction (f : X ⟶ Y) (A : Adic ℓ S X) (a : A.Hom A) (i : ℕ) :
    ((A.pull (pb.fst f c.p.x)).H i).Hom ((A.pull (pb.fst f c.p.x)).H i) :=
  ((a.pull _).H i).comp ((A.pull _).pullH (c.spin f) i)

theorem fiber_pass (f : X ⟶ Y) (A : Adic ℓ S X) (i : ℕ) :
    (A.fiber f c.p i).comp ((A.image f i).pass c.turn) =
      ((A.pull (pb.fst f c.p.x)).pullH (c.spin f) i).comp (A.fiber f c.p i) := by
  have h := A.fiberTo_pass f c.turn _ _ (pb.condition ..) _ _ (pb.condition ..)
    (c.spin f) rfl rfl i
  erw [Adic.fiberTo_fst, show A.move (c.spin_fst f) = Adic.id _ from rfl, Adic.id_H] at h
  exact h

theorem tow_assoc {T U V W : Tower ℓ} (f : V.Hom W) (g : U.Hom V) (h : T.Hom U) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

theorem fiber_action (f : X ⟶ Y) (A : Adic ℓ S X) (a : A.Hom A) (i : ℕ) :
    (A.fiber f c.p i).comp (c.action _ (a.image f i)) =
      (c.fiberAction f A a i).comp (A.fiber f c.p i) := by
  rw [action, ← tow_assoc, Adic.Hom.fiber, tow_assoc, fiber_pass]
  rfl

/-- `B` is `A` twisted by `a`, in the sense of an isomorphism in the
geometric fiber intertwining the twisted turn with the turn. -/
structure Twist (f : X ⟶ Y) (A : Adic ℓ S X) (a : A.Hom A) (B : Adic ℓ S X) where
  t : (A.pull (pb.fst f c.p.x)).Hom (B.pull (pb.fst f c.p.x))
  bij : t.Bijective
  inter : t.comp (a.pull _) = t.pull (c.spin f)

variable {c} {f : X ⟶ Y} {A B : Adic ℓ S X} {a : A.Hom A}

theorem Twist.fiber (h : c.Twist f A a B) (i : ℕ) :
    (h.t.H i).comp (c.fiberAction f A a i) =
      (c.fiberAction f B B.id i).comp (h.t.H i) := by
  erw [fiberAction, ← tow_assoc, ← Adic.Hom.comp_H, h.inter, ← Adic.Hom.pullH]
  erw [fiberAction, show B.id.pull _ = Adic.id _ from rfl, Adic.id_H]
  rfl

def Fixed.pt (x : c.Fixed f) : S.Pt (pb f c.p.x) :=
  ⟨_, pb.lift x.val (𝟙 _) x.property.1⟩

def Fixed.step (x : c.Fixed f) : x.pt.Step (x.pt.map (c.spin f)) where
  σ := c.turn.σ
  w := by
    apply pb.hom_ext
    · exact x.property.2
    · rfl

theorem Twist.fixed (h : c.Twist f A a B) (x : c.Fixed f) :
    (h.t.pt x.pt).comp ((c.atFixed x).action A a) =
      ((c.atFixed x).action B B.id).comp (h.t.pt x.pt) := by
  have e : (c.atFixed x).turn = x.step.map (pb.fst _ _) := rfl
  erw [action, action, e, Adic.pass_map, Adic.pass_map, ← tow_assoc]
  have ei : (h.t.pt x.pt).comp (a.pt (c.atFixed x).p) = h.t.pt (x.pt.map (c.spin f)) :=
    congrArg (fun t => Adic.Hom.pt t x.pt) h.inter
  erw [ei, ← Adic.Hom.pass]
  rfl

end Clock
end OAI.AlgebraicGeometry.Langlands.TrCurve
