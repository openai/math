module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.BranchJoint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Marker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Stripe

/-!
# Lacing stripes between knots

Weight on the knot's objects; marker for a given tester branch. API ruling
knot behavior for a fixed cap and stripe.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG LatticeModifications Peak Filter Topology

/-- Read a stripe at a knot. -/
abbrev Stripe.read (s : Stripe) (F : Knot) : F.C.Obj → Weight :=
  s.mark F.price F.pay

/-- Charging marker from a tester branch. -/
def Stripe.marker (s : Stripe) {ι σ : Type} {S : Test ι} {L : Lab σ}
    (b : Branch S L) (z : σ → ℂ)
    (f : ∀ M : Metal, M.Good → S.Feasible M.C) : Marker S.T.bar where
  val M g X := s.read (b.spot z M (f M g)) ((b.showRep M (f M g)).obj X)

/-- Stripe pricing laws. -/
class StripeLaw : Prop where
  fare (s : Stripe) {F G : Knot} {k r : ℝ}
    (g : G.Good k) {a : F.C ⟶ G.C} (p : F.Offers G a r)
    {X Y} (i : a.obj X ≅ Y) : s.read G Y = r • s.read F X
  stitch (s : Stripe) {F G : Knot} {k : ℝ}
    {X Y} (e : Knot.Match k F X G Y) : s.read F X = s.read G Y
  joint (s : Stripe) {I : Type} {U : UFrame I} [U.CI] {k : ℝ}
    {F : I → Knot} (g : ∀ᶠ i in U.f, (F i).Good k) {G : Knot}
    {x y} (j : Knot.Joint U k F x G y) :
    Tendsto (fun i => s.read (F i) (x i)) U.f (𝓝 (s.read G y))
  ok (s : Stripe) {ι σ : Type} {S : Test ι} {L : Lab σ}
    {b : Branch S L} {z : σ → ℂ} {k : ℝ} (nn : 0 ≤ k) (t : b.Tied z k) (f) :
    (s.marker b z f).OK k (s.c k)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
