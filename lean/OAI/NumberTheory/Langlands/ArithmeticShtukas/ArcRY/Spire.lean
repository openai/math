module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.BerthProof
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Clearance

/-!
# From coastal purchase of demo bids to Era bid transport
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace ArcRY

open Supply Tender Filter

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {g : Config F}
    {p : Nat.Primes} (l : g.setup.Scope p)
    {s : Stage g.d.N} {y : s.Packet}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (X : Spark g) (r : Passage p y U V)
    {B : Backdrop} {m : Place.Actual B p} (t : Timbral m)

variable {G : WireSys B.N}

/-- Pointwise bay rendering of old predicates. -/
abbrev Exhibit (G : WireSys B.N) (m : Place.Actual B p) (S : Type) :=
  (S → ℤ) → Cyc.Pt p → ∀ {Z}, G.pred Z → m.outpost.sys.pred Z

variable {t}
    (f : Exhibit G m s.Packet) (σ : r.Launchers l X t G)

namespace Passage

def Presents : Prop :=
  ∀ C j {Z} (x : G.pred Z),
    ((σ C j).sp x).val = t.loftAt ((r.rise l X C).host j) (fun i => f (r.k j) i.2 x)

end Passage

/-- Coastal transport, the horizontal oracle. A single inlet test. -/
def Illuminates (y : s.Packet) (P : fixedPurse g.setup G I) : Prop :=
  ∀ {I' : Type} {U : UFrame I} {V : UFrame I'} (b : U.Branch V)
    {k : I' → s.Packet → ℤ} {z : I' → Cyc.Pt p}, Nub.SoundOver b y k z →
    ∀ A e, Rate U X.face A e → ∀ x, Pass P U A e x →
      Pass (actual m.outpost (fun j => g.coast l y (k j) (z j) X.colors))
        V A (e ∘ b.base) (fun j => f (k j) (z j) (x (b.base j)))

namespace Passage

variable {l X r f σ}

omit [VelocityKit] in
private lemma equal (x : Host l (fun _ => g.slot l)) {Z}
    (a b : (t.sys x).pred Z) (e : a.val = b.val) :
    a = b :=
  (t.here x).openW.injective e

omit [VelocityKit] in
lemma Presents.recolors (h : r.Presents l X f σ) :
    r.Recolors l X σ := by
  intro v C D e j Z x
  refine equal ((r.rise l X D).host j) _ _ ?_
  exact (t.rehouse_loft v ((r.rise l X C).host j) e ((σ C j).sp x) (h C j x)).trans (h D j x).symm

variable {P : fixedPurse g.setup G I}

lemma Presents.embark (h : r.Presents l X f σ) (hr : r.Weaves)
    (hx : ∀ a ∈ X.face, g.d.Range g.clock (Real.log p) (X.colors a))
    (amber : t.Amber l (fun _ => g.slot l))
    (ill : Illuminates l X f y P)
    (C : Cabin) :
    Embark (σ C) r.leg.base X.face P (t.purse (r.rise l X C).host) U V := by
  intro A e rate x paid
  let post := ill (r.loftLeg g l X.colors (fun _ => C)) (hr.loft_sound ..) A e rate x paid
  have rate' : Rate V X.face A (e ∘ r.leg.base) :=
    ⟨⟨rate.face,rate.flight.reindex r.leg.reindex⟩,rate.single⟩
  exact amber.clearance (hr.corner g l X.colors hx).balmy rate' (r.loft_stays ..)
    (.of_forall (fun j => h C j (x _))) post

lemma Presents.sends (h : r.Presents l X f σ)
    (hx : ∀ a ∈ X.face, g.d.Range g.clock (Real.log p) (X.colors a))
    (amber : t.Amber l (fun _ => g.slot l))
    (ill : Illuminates l X f y P) :
    r.Sends l X σ P := by
  intro D hw
  exact Presents.embark (r:=r.inward D) (σ:=σ) h hw hx amber ill

end Passage
end ArcRY
end OAI.NumberTheory.Langlands.ArithmeticShtukas
