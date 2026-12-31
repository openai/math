module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Build.Cert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Row
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI

/-!
# The calibrated core

The AF sample, fold readout and stability interface used to build the spacetime
subject to later news. Compare the reflecting AF row/offer contract; here the
chamber certificate does not assert smoothness through selected generators. It
does include the finite-jet repaired passage, smoothness on the open pre side
and the past and null profiles through the graph. We use lower-semicontinuous
stability as in `Offer.Valid`, not a global selection of passage.

Tip and the signal tests are common to both the causal and law applications. Additional
certificates for the law including the emitters are kept separate.

A row of precision `k` has cores of precision `k+50000`, as in `Row.Valid`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

@[expose] public section

namespace BlackHoleFormation.CoreOut
open SmoothBranching

open Filter Set SmoothBranching.ADS SmoothBranching.ADS.Star SmoothBranching.World SmoothBranching.World.Panel
open scoped Topology ContDiff Matrix.Norms.Elementwise

open SmoothBranching.World.Signal in
/-- Signal network tests on a core; we use them as in `World.Chatter` but
don't ask for pings to an entire horizon strip. -/
structure Radio (gi ge : V 4 → Mat 4 4) (T : ℝ) : Prop where
  pos : 0 < T
  release : Release gi (Ici 0) T
  flash : Flash ge univ T 0.137 0.183
  itube : TubeI gi (Ici 0)
  etube : TubeE ge univ

/-- Chamber panel and auxiliary and repaired graph profiles on a clean fold. -/
structure Cert (r : ℕ) (c : Core) : Prop extends Clean r c where
  fills : ∃ (s : Trim) (top : Data),
    Fills c.lam ((r : ℕ∞ω) + 1) c.gi c.repaired s c.d top ∧
    c.fold = foldData c.d c.gi top ∧ Build.Wide c s
  null_ge : c.h.Null c.ge (Iic 0)
  reg_ge : ∀ p : V 4, p 0 ≤ 0 →
    ContDiffAt ℝ 3 c.ge p ∧ ∀ᶠ q in 𝓝 p, Sliced (c.ge q)
  brief : c.h.BriefPast c.ge (Iic 0)
  agrees : ∀ ⦃p⦄, p ∈ eCoords → c.h.gap p ≤ 0 → c.repaired p = c.ge p
  smooth : ∀ ⦃p⦄, p ∈ eCoords → c.h.gap p < 0 →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c.repaired q
  tip : Tip.Engine c.gi
  chatter : Radio c.gi c.ge c.T

scoped instance kit : CoreKit where
  good := Cert

scoped instance kitClean : @CoreClean kit :=
  ⟨fun h => Cert.toClean h⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Row.Valid.cert {row : Row} {k : ℕ}
    (h : row.Valid k) {c : Core} (hc : row.reply c) : Cert (k + 50000) c :=
  h.good hc

end BlackHoleFormation.CoreOut

end

end OAI.MathematicalPhysics.VacuumCollapse
