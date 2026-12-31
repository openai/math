module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Gauge bounds at early emissions

Physical metrics in the local chart. With
nondegeneracy of the nominal jet, the gauge solve acts with tame,
smooth coefficients on the 10-jet of variations.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open scoped Accelerate FastAdditive

/-- The nominal jet is in a safe subset of the open gauge locus.
We ask for higher symbol bounds at cap `z`, starting at order 11. -/
structure GaugeGood (K : Scale) (z : ℝ) (G : ℋ (X 4 → Mat 4)) (x : ℋ (X 4)) : Prop where
  jet : K.Sym z 0 (tape 11 G) x
  safe : K.g.Safe witOpen (tape 11 G x)

namespace GaugeGood
variable {K : Scale} {z b : ℝ} {G h : ℋ (X 4 → Mat 4)} {x : ℋ (X 4)}

open Filter Topology

-- begin internal

private def liner (j : Tape (Fin 4) (Mat 4) 11) : Tape (Fin 4) (Mat 4) 10 →L[ℝ] X 5 :=
  -((Mat.clmEquiv (witMat_jet.lift j).inv).comp (witCoeff true (j.trunc (by decide))))

-- end internal

/-- Linear readout on the variation jet. -/
def nozzle (g : X 4 → Mat 4) (y : X 4) : Tape (Fin 4) (Mat 4) 10 →L[ℝ] X 5 := /-impl-/
  liner (tape 11 g y)

theorem nozzle_sym (H : GaugeGood K z G x) :
    K.Sym z 0 (nozzle G) x := /-impl-/ by
  have hj := H.jet
  simp only [Scale.Sym, Real.rpow_zero] at hj ⊢
  refine hj.smooth (g := liner) (fun j hj => ?_) H.safe
  have hi := ((witMat_jet.reg hj.1).matInv hj.2).clm Mat.clmEquiv.toContinuousLinearMap
  have hc := witCoeff_cAt true (j := j.trunc (by decide)) hj.1
  exact (hi.clm_comp (hc.chain (Tape.cAt_trunc j (by decide)))).neg

theorem nozzle_eval (H : GaugeGood K z G x) :
    Ev (∀ᶠ y in 𝓝 x, ∀ h, CAt 10 h y → witGauge G h y = nozzle G y (tape 10 h y)) := /-impl-/ by
  have hr : K.Sym z 0 G x := H.jet.apply ⟨[], by simp⟩
  evt [hr.uc 11 le_top, H.safe.mem] with hg hs
  have hd : (G x).det ≠ 0 := hs.1
  filter_upwards [hg.ev (by decide), hg.continuousAt (Mat.isOpen_det.mem_nhds hd)]
    with y hg hd h hh
  exact congrArg₂ (fun (M : Mat 5) v => -M.inv.mv v)
    (witMat_jet.lift_tape hg hd).symm (linWit_coeff true (hg.lower (by decide)) hd hh)

/-- Gauge solve costs ten derivatives of the variation. -/
theorem gauge (H : GaugeGood K z G x) (hz : 0 ≤ z) (hh : K.Sym z b h x) :
    K.Sym z (b + 10*z) (witGauge G h) x := /-impl-/ by
  have ht : K.Sym z (b + 10*z) (tape 10 h) x := by
    apply Gauge.Sym.pi
    intro w
    refine (hh.kpds w.val).kmono ?_
    rw [mul_comm 10]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast w.property) hz)
  have solve := H.nozzle_sym.keval ht
  rw [zero_add] at solve
  refine solve.congr ?_
  evt [H.nozzle_eval, hh.uc 10 le_top] with he hh
  filter_upwards [he, hh.ev (by decide)] with y he hh using he _ hh

theorem chart (H : GaugeGood K z G x) (hz : 0 ≤ z) (hh : K.Sym z b h x) :
    K.Sym z (b + 10*z) (witChart G h) x := /-impl-/
  Gauge.Sym.pi (fun i => (H.gauge hz hh).apply i.succ)

theorem scale (H : GaugeGood K z G x) (hz : 0 ≤ z) (hh : K.Sym z b h x) :
    K.Bd (b + 10*z) (witScale G h x) := /-impl-/
  ((H.gauge hz hh).apply 0).kval

end GaugeGood

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
