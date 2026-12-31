module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.Sale

/-!
# Sold badges

Badge about a sealed scene; it reads via sales matching the pane.
This file is payment plumbing: horizontally the badge uses issued-pay
on the scene section, vertically it uses a witnessed sale to a tester
plus the positive arrays.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
open _root_.CategoryTheory DG LatticeModifications Peak Lab

set_option backward.isDefEq.lazyProjDelta false

variable {σ : Type} {L : Lab σ} {z : σ → ℂ}

def badge (S : Scene L) (m : Seal.Mode) (z : σ → ℂ)
    (q : (S.sec m).C.Obj → ℂ) : Badge S.seed where
  C := (S.sec m).C
  price := (S.sec m).P.price z
  pay := q
  gen := S.gen m

namespace Pane

variable {A : Ac.{0}} {S : Scene L} {m : Seal.Mode} {k : ℝ} (P : Pane S.seed A L z k)
  {q : (S.sec m).C.Obj → ℂ} {v : Sight A}

/-- Vertical reading via a sale at the mint price and with witnessed live data.

`q` is the amount already issued; checking that q is this pane tester-sale's
payment only requires Tender. -/
theorem reads [BookLaw] [SealLaw]
    (t : Mint v.H) {r} (g : t.Good r)
    {x} (w : P.Witness v t x) (e : P.tester.Feasible t.metal.C)
    (hz : z ∈ L.tube) (a : S.Ready)
    (sale : S.SoldAt m (P.tester.venue t.metal.price e) P.b.route x r)
    (lic : (P.tester.venue t.metal.price e).License L P.b.route)
    (paid : S.Tender m (P.tester.venue t.metal.price e) P.b.route x
      (P.b.pay t.metal e) q) :
    P.Reads v (badge S m z q) := by
  obtain ⟨F, f⟩ := sale
  have u := (P.tied.good _ g.metal.complete e).capped.charge
  have pay := paid.payout.via a (lic.seats _) u f
  refine ⟨t, r, g, x, w, e, F, ⟨f.shows hz, fun X => ?_⟩, f.gen⟩
  rw [← Complex.real_smul]
  exact (F.collect_eq_iff_forall _ _ (f.shows hz).pos.ne').mp pay X

end Pane
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
