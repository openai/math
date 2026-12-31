module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Badge.Portrait
public import OAI.NumberTheory.Langlands.UltraFunctional

/-!
# Price portals

Returns of payments across a move into a bounded ultraproduct. Captures
the price-relevant part of a wedge journey from incoming station to mesh
station; also used in a single sample of a horizontal rocket journey.

Scans assert uniform ticket transport, the sampled analogue of `Picture.Pass`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open CategoryTheory.Langlands

open _root_.CategoryTheory DG Filter Topology

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type}

structure Portal (U : UFrame I) (C : DGCat.{0}) (D : I → DGCat.{0})
    [∀ i, Stable (D i)] where
  L : BUP U D
  f : C ⟶ L.cat

namespace Portal

variable {U : UFrame I} {C : DGCat.{0}} {D : I → DGCat.{0}} [∀ i, Stable (D i)]
    (p : Portal U C D)

/-- Return charges along this portal, accounting at scale r. -/
def collect (r : ℝ) (w : ∀ i, (D i).Obj → ℂ) : C.Obj → ℂ :=
  p.f.collect r (p.L.functional w)

/-- The portal relates the given object, up to choice of BUP representatives. -/
def Relates (x : C.Obj) (y : ∀ i, (D i).Obj) : Prop :=
  ∃ Y : p.L.pre.Obj, Nonempty (p.L.ob Y ≅ p.f.obj x) ∧
    ∀ᶠ i in U.f, Nonempty (Y.1 i ≅ y i)

/-- Prices match. -/
structure Fits [Stable C] (P : Price C.triCat) (Q : ∀ i, Price (D i).triCat) (r : ℝ) :
    Prop where
  matchesNow : p.L.MatchesNow Q
  shows : p.f.Shows P (p.L.nowPrice Q matchesNow.priced) r

end Portal

variable {G : Graph} {H : I → Graph} {U : UFrame I} {J : Type*}

namespace Picture

/-- Sample tickets uniformly along a family of portals. -/
def Scan (X : J → Picture G) (Y : J → ∀ i, Picture (H i))
    (p : ∀ j, Portal U (X j).C (fun i => (Y j i).C)) : Prop :=
  ∀ a, ∃ b : ∀ i, Form.Ticket (H i),
    ∀ j, (p j).Relates ((X j).see a) (fun i => (Y j i).see (b i))

end Picture

namespace Badge

/-- Charges and price paid along a portal. -/
structure Paid (X : Badge G) (Y : ∀ i, Badge (H i))
    (p : Portal U X.C (fun i => (Y i).C)) (r : ℝ) :
    Prop extends Portal.Fits p X.price (fun i => (Y i).price) r where
  pay : p.collect r (fun i => (Y i).pay) = X.pay

/-- Transfer ticket prices uniformly along the sample. -/
def PaysSomewhere (U : UFrame I) (X : J → Badge G) (Y : J → ∀ i, Badge (H i)) (r : ℝ) :
    Prop :=
  ∀ a, ∃ b : ∀ i, Form.Ticket (H i),
    ∀ j s, Tendsto (fun i => (Y j i).value (b i) s) U.f (𝓝 (r • (X j).value a s))

end Badge
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
