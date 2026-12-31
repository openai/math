module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Settlement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.TinyDish

/-! # Node restriction: the Loeb measure, tight limits, aggregate and disintegration -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS Node Raw
open scoped Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}


/-- One dish per stage-temperature pair, for one place. -/
structure Recipe (P : Raw I C) (i : I) where
  dish (r : Tick) : Dish (P.S i r.2)
  ref (r : Tick) (A) : (dish r).cooks.has (A := A) (fun ω => (ticket r ω).ref A)

namespace Recipe

variable (p : Recipe P i)

abbrev small (j : P.Ix i) : j.src.Subsys :=
  (p.dish (j.m, j.n)).small j.ω

abbrev σ : MeasurableSpace (P.Sample i) := mist P.V fun r => (p.dish r).σ
/-- The same germs, with restricted σ-algebra. -/
def Sample (_p : Recipe P i) := P.Sample i
instance : MeasurableSpace p.Sample := p.σ

abbrev law : Measure p.Sample :=
  tinyLaw P.V (fun r => (p.dish r).σ) (P.μ' i)

instance : IsProbabilityMeasure p.law :=
  ⟨(trim_measurableSet_eq (μ := P.ν i) (mist_le P.V (fun r => (p.dish r).σ)) .univ).trans
    measure_univ⟩

/-- Arrays from the chosen raw families, eventually in tick. -/
def Cooked {a : P.Table} (x : P.Data i a) : Prop :=
  ∀ᶠ r in P.V.f, (p.dish r).cooks.has (A := a r.2) (fun ω => x (ticket r ω))

variable (D : Console R i)

/-- Inputs in the aggregate that must belong to the restricted system. -/
def pick {A : Row L.cat} (z : D.T A) : Prop :=
  ∃ (a : P.Table) (ha : R.Rep a A) (x : P.Data i a), p.Cooked x ∧ D.Link ha x z

/-- This is the restricted aggregate we use (as an LMS via `.system`). -/
def letter : D.T.Subsys := D.T.span (p.pick D)

end Recipe

variable {D : Console R i} (H : D.Playback) (p : Recipe P i)

set_option backward.isDefEq.respectTransparency.types false in
/-- A smaller system compatible on sites and all receptions.
`slice`: the site at each sample is exactly the tight limit of
the rebased smaller raw systems; `d`: restricted disintegration.
-/
structure Portion where
  slice : Slice H.receiver p.small
  d : Disintegration (p.letter D).system p.law slice.site
  pure (e) : (slice.site e).Pure
  on_rx {a A} {ha : R.Rep a A} {x u z} (hc : p.Cooked x) (hr : H.receiver.Rx ha x u)
      (hl : D.Link ha x z) :
    ∃ z', ∃ u' : ∀ e : p.Sample, slice.site e A,
      (p.letter D).incl z' = z ∧ (∀ e, slice.inc e (u' e) = u e) ∧ d.Rel z' u'
  sound {A} {z : (p.letter D).system A} {u} (h : d.Rel z u) :
    D.d.Rel ((p.letter D).incl z) (fun e => slice.inc e (u e))

variable {H p} (v : Portion H p)

/-- The point and the family representing it belong to the restricted
system at the respective levels, still matching in its disintegration. -/
def Portion.Retains {A : Row L.cat} (z : D.T A) (u : ∀ e, D.site e A) : Prop :=
  ∃ z', ∃ u' : ∀ e : p.Sample, v.slice.site e A,
    (p.letter D).incl z' = z ∧ (∀ e, v.slice.inc e (u' e) = u e) ∧ v.d.Rel z' u'

theorem Portion.retain {a A} {ha : R.Rep a A} {x u z}
    (hr : H.receiver.Rx ha x u) (hl : D.Link ha x z) (hc : p.Cooked x) : v.Retains z u :=
  v.on_rx hc hr hl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
