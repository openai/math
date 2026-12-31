module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Strand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Trip
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.ShadeEcho

/-! # A strand gives sampling windows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.Filter _root_.CategoryTheory

variable {I J D ι T : Type} {K : I → Type} {M : Machine J}
variable [AddCommGroup D] [SmallCategory T]

abbrev fullLeg (P : Playbill M D ι) (a : Abacus M D T) (g : Allow M D) :
    Leg P P.seeds T :=
  ⟨.id _, a, g⟩

variable {U : UFrame I} {σ : ∀ i, K i → J}

variable (c : Clippings U M σ) (h : Heading D ι)
  (P : Playbill M D ι) (Q : ∀ i, Playbill (M.retake (σ i)) D ι)
  (a : Abacus M D T)
  (f : Allow M D) (g : ∀ i, Allow (M.retake (σ i)) D)

abbrev whole := fullLeg (c.frontBill h P) a f
abbrev short (i : I) := fullLeg (c.rowBill h Q i) (a.retake (σ i)) (g i)

structure Tapestry : Prop where
  valid : c.Valid
  flat : (whole c h P a f).Safe
  rows : ∀ᶠ i in U.f, (short c h Q a g i).Safe
  stable : ∀ x d, h.live x d → ∀ᶠ u in nhds 0,
    c.flat.st.F.supports u → 0 ≤ u → h.live (x + u) d

variable {c h P Q a f g}

namespace Tapestry

variable (d : Tapestry c h P Q a f g)
include d

set_option backward.isDefEq.lazyProjDelta false

lemma lit (v t) (l : (c.front P h a).live v t) :
    ∀ᶠ i in U.f, (c.shade i (a.retake (σ i)) h (Q i).reader).live v t :=
  d.valid.lit _ h a d.stable _ v t l

lemma holds (v t) (l : (c.front P h a).live v t) :
    Holds U σ (whole c h P a f).desk (fun i => (short c h Q a g i).desk)
      (c.raw P h a v t) (fun i => (c.foil i (a.retake (σ i)) v t).tag.width) where
  flat := d.flat.ready ((c.forget _).obj v) _ l
  rows := by
    filter_upwards [d.rows, (d.valid.total h.eff).ok v, d.lit v t l] with i b k e
    exact b.ready ((c.lift _ i).obj v k) t e

variable [Serre.Available.{0}]
variable (s : Strand U σ (whole c h P a f).desk (fun i => (short c h Q a g i).desk))

def coils : Heart.Coils U s.E (c.front P h a)
    (fun i => c.shade i (a.retake (σ i)) h (Q i).reader) where
  clasp u := s.clasp (d.holds _ _ u.live)
  rel := by
    intro u z e
    cases e with
    | @map x t r y z m =>
      have k := s.rel (d.holds x _ y) (d.holds x _ z)
        (d.flat.nav ((c.forget _).obj x) m y z)
      apply k
      filter_upwards [d.rows, (d.valid.total h.eff).ok x, d.lit x _ y, d.lit x _ z]
        with i b h₁ y' z'
      exact b.nav ((c.lift _ i).obj x h₁) m y' z'
    | @stroke x x' t y z m =>
      have k := s.rel (d.holds x _ y) (d.holds x' _ z)
        (d.flat.stroke ((c.forget _).map m) _ y z) (by
          have h' := d.valid.total h.eff
          filter_upwards [d.rows, h'.ok x, h'.ok x', h'.has m, d.lit x _ y, d.lit x' _ z]
            with i b h₁ h₂ h₃ y' z'
          have w := b.stroke ((c.lift _ i).map m h₃ h₁ h₂) _ y' z'
          cases m <;> exact w)
      cases m <;> exact k

def panes : c.Panes h P Q s.E a (fun i => a.retake (σ i)) :=
  c.panes _ _ _ _ _ _ d.valid d.lit (d.coils s)

end Tapestry
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
