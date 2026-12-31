module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeWhirl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

/-!
# Station packet columns

Reflecting proof. At solutions the symmetry Ward identities remove the columns
(cf. ADS imech, iprice) by a rigidity calculation. This file gives the column API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom] [Loft]

/-- Phase tests control pure phase columns. With time and torque tests as
well, rigidity for all columns. -/
class ColumnLaw : Prop where
  phase {ext r x p} :
    Sh.Safe ext r x → x.t = 0 → x.k = 0 →
    (∀ i j, Price p (phaseTap (x.lam i) (x.cols i) (x.X i) j)) →
    Price (p - c 49) x.cols

  rigid {r x} :
    Sh.Coast r x →
    ∀ {u : Site → K}, Price hullSize u →
    (∀ i j, phaseTap (x.lam i) (x.cols i) (x.X i) j = 0) →
    (∀ i, budPair (x.lam i) (x.cols i) (Sheaf.rTime (u i) (x.X i)) = 0) →
    (∀ i, budPair (x.lam i) (x.cols i) (Sheaf.rTurn axisZ (x.X i)) = 0) →
    x.t = 0 ∧ x.k = 0 ∧ x.ph = 0

namespace Sh

theorem cols_zero_of (x : Sh) (ht : x.t = 0) (hk : x.k = 0) (hp : x.ph = 0) :
    x.cols = 0 := by
  funext i
  simp [cols, ht, hk, hp]

theorem add_cols (x y : Sh) : (x + y).cols = x.cols + y.cols := by
  funext i
  simp only [cols, add_t, add_k, add_ph, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

theorem smul_cols (a : K) (x : Sh) : (a • x).cols = a • x.cols := by
  funext i
  simp only [cols, smul_t, smul_k, smul_ph, Pi.smul_apply, smul_add, Finset.smul_sum,
    smul_assoc]

theorem arc_cols {x : K → Sh} (hx : Arc x) : Arc (fun z => (x z).cols) := by
  intro i
  refine Arc.gadd (Arc.gadd ?_ ?_) (Arc.gsum fun j _ => ?_)
  · exact Arc.gsmul (eye_t.arc hx i) (.const _)
  · exact Arc.gsmul (eye_k.arc hx i) (.const _)
  · exact Arc.gsmul (eye_ph.arc hx i j) (.const _)

def phPart (x : Sh) (i : Site) : Sheaf :=
  ∑ j, x.ph i j • Loft.phCol i j

theorem cols_eq (x : Sh) (i) :
    x.cols i = x.t i • Loft.timeCol i + x.k i • Loft.tiltCol i + x.phPart i := rfl

variable [LoftLaws] {p : ℝ} {x : Sh} {i : Site}

theorem price_phPart (hp : ∀ j, (Loft.tray i).flag j ≠ 0 → Price p (x.ph i j)) :
    Price (p-c 40) (x.phPart i) := by
  refine Price.sum fun j _ => ?_
  by_cases h : (Loft.tray i).flag j = 0
  · rw [LoftLaws.vacant _ _ h, smul_zero]
    exact .zero
  exact (hp j h).smul (LoftLaws.ph_col i j)

theorem price_cols_at (ht : Price p (x.t i)) (hk : Price p (x.k i))
    (hp : Price p (x.ph i)) :
    Price (p-c 40) (x.cols i) :=
  ((ht.smul (LoftLaws.time_col i)).add (hk.smul (LoftLaws.tilt_col i))).add
    (price_phPart (fun j _ => hp j))

theorem price_cols (hx : Price p x) : Price (p-c 40) x.cols :=
  fun i => price_cols_at (eye_t.price hx i) (eye_k.price hx i) (eye_ph.price hx i)

theorem cols_layout : Loft.o.cols = 0 := cols_zero_of _ LoftLaws.t LoftLaws.k LoftLaws.ph

variable [FitTheory] {ext : Bool} {r : ℝ}

omit [LoftLaws] in
private theorem hang (hr : r ∈ acres) {b}
    (hb : Bank.Fits Loft.tray false baseTier b)
    {k : Site → K} (hk : Lifts k) :
    Bank.Fits Loft.tray ext r (fun i => k i • b i) :=
  ((Bank.fitsAlgebra.scale hb (hk.comp (.fst .id) (fun _ _ => trivial))).mono hr.1).extend
    (by simp)

theorem Fits.phPart (hx : Fits ext r x) (hr : r ∈ acres) :
    Bank.Fits Loft.tray ext r x.phPart := by
  unfold Sh.phPart
  induction (Finset.univ : Finset Clr) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hang hr (LoftLaws.ph_fits j) (hx.ph.apply j)).add ih

theorem Fits.cols (hx : Fits ext r x) (hr : r ∈ acres) :
    Bank.Fits Loft.tray ext r x.cols :=
  ((hang hr LoftLaws.time_fits hx.t).add (hang hr LoftLaws.tilt_fits hx.k)).add (hx.phPart hr)

end Sh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
