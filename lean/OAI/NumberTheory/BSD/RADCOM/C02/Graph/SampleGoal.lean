module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Has
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Place
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Paid
public import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Universal
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Goal
public import OAI.NumberTheory.BSD.RADCOM.C02.Zoom

/-!
# Sample graphs via printers

Given printers for worlds with scalar charges corresponding to the
named finite places and scales, if the grammar accepts all paid spin
lanes, the universal signal palette provides global matrix graphs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open CT C02 Tape Stamp

open scoped OAI.NumberTheory.RankCircuits

variable {F : NF} {A : Finset Nat.Primes}
    {w : ℕ → Local F A → World Coord}

/-- Scalar charges and eligibility for graphs. -/
structure Accepts (R : Rhythm (localWeight F A)) (G : Grammar w)
    (M : WeightPlan) (σ : ∀ i v, F →+* (w i v).K) : Prop where
  u (i v) : (w i v).setup.u = ui
  cost (i v c) (x : F) (h : x ≠ 0) :
    ((w i v).setup.C c).scalar (σ i v x) =
      ↑(Real.log ‖v.val.2 x‖ / (c.t * unit M (R.rate i) c.n))
  paid (L : frame) (f : ℝ) (g : Spin L F) :
    g.Paid M f → G.OK L f (fun i v => g.act (σ i v))

class SampleGoal : Prop where
  get {F : NF} {A} {R : Rhythm (localWeight F A)}
      {τ : Type} {D : Decor τ} {w} (B : Band R w D) (G : Grammar w)
      [∀ a, (B a).Works]
      (test : ∀ a, ∃ (s : Spec _) (r : Ribbon s D), (B a).Tested r)
      {M : WeightPlan} {σ} (accept : Accepts R G M σ) :
    HasSample F (fun v : Local F A => fun x => ‖v.val.2 x‖)
      (fun a : R.Beat => a.v) (R.zoom (B.room G))

end OAI.NumberTheory.BSD.RADCOM.Graph
