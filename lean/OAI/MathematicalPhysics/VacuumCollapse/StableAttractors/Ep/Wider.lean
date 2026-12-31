module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentTone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCurtain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthPullFormula

-- end internal

/-!
# Centering operators globally

Estimates for the tensor pullback `centerCT` to centered print
coordinates and its inverse (`translate`). Even though used with equations
restricted to the patch, the operators themselves behave well on the
whole space thanks to `Photo`.

Used within Incident, and to transmit Screen outputs back to Eulerian coordinates.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Wider

set_option autoImplicit false

open scoped EvRW

open Fifth Fifth.Canon ER

-- begin internal

private theorem pull [Epoch] {φ : ℋ VecF} {x : ℋ (X 4)} {d b : ℝ}
    (hd : z ≤ d) (hf : K.Wander z (-z) φ x) {u : ℋ CT}
    (hu : K.Sym d b u (φ x)) : K.Sym d b (pullTenℂ φ u) x := by
  change K.Sym d b (fun y => pullTenℂ φ u y) x
  simp only [pullTenℂ_eq]
  have h : K.Wander d (-d) φ x := hf.kpay hd (by simp)
  exact ((curtain h.kjac_neg).keval (h.kthen hu)).kmono (by simp)

-- end internal

variable [Epoch] [Photo]
  (a : ℋ Bool) (i : ℋ ℤ)
  {x : ℋ (X 4)} {u w : ℋ CT} {d b : ℝ}

-- begin internal

private theorem pair (x : ℋ (X 4)) :
    Ev ((jac (toPrint a i) (fromPrint a i x)).mm (jac (fromPrint a i) x) = Mat.one 4) := by
  evt [(Photo.from_reg a i x).uc.diff le_top,
    (Photo.to_reg a i (fromPrint a i x)).uc.diff le_top, Photo.data] with f t h
  have e : (toPrint a i) ∘ (fromPrint a i) = id := funext (h.to_from a i)
  rw [← jac_comp t f, e, jac_id]

-- end internal

theorem nonsing (x : ℋ (X 4)) :
    Ev ((jac (fromPrint a i) x).det ≠ 0) := /-impl-/
  (pair a i x).mono fun h => Mat.det_ne_of_left_inv h

theorem map (x : ℋ (X 4)) : K.Sym z 0 (centerMap a i) x := /-impl-/
  curtain (Photo.from_reg a i x).kjac_neg

theorem inv (x : ℋ (X 4)) :
    K.Sym z 0 (fun y => (jac (fromPrint a i) y).inv) x := /-impl-/ by
  refine ((Photo.from_reg a i x).kthen (Photo.to_reg a i _).kjac_neg).congr ?_
  evt [Photo.data] with h
  exact Filter.Eventually.of_forall fun y => by simp only [h.jac_to, h.jac_from]

theorem map_bd (x : ℋ (X 4)) {v : ℋ (Ten ℂ)} (hv : K.Bd b v) :
    K.Bd b (centerMap a i x v) := /-impl-/
  ((map a i x).kval.clm_apply hv).mono (zero_add _).le

-- begin internal

private theorem map_negl (x : ℋ (X 4)) (v : ℋ (Ten ℂ)) :
    K.Negl (centerMap a i x v) ↔ K.Negl v := by
  constructor
  · intro h d
    have bd := (curtain (inv a i x)).kval.clm_apply (h d)
    rw [zero_add] at bd
    refine bd.congr ?_
    evt [nonsing a i x] with hx
    rw [centerMap, ← pullSymℂ_mm, Mat.mm_inv hx, pullSymℂ_one]
  · exact fun h d => map_bd _ _ _ (h d)

private theorem map_shift (j : ℋ ℤ) (x : ℋ (X 4)) :
    Ev (centerMap a i x = centerMap a j x) := by
  evt [Photo.data] with h
  simp only [centerMap, h.jac_from]

-- end internal

/-! ## Pull to centered print coordinates -/

theorem pull_sym (hd : z ≤ d) (hu : K.Sym d b u (fromPrint a i x)) :
    K.Sym d b (centerCT a i u) x := /-impl-/
  pull hd (Photo.from_reg a i x) hu

theorem negl (x : ℋ (X 4)) (u : ℋ CT) :
    K.Negl (centerCT a i u x) ↔ K.Negl (u (fromPrint a i x)) := /-impl-/ by
  simp only [centerCT_eq]
  exact map_negl ..

theorem pull_plot {m : PlotKind} {u : ℋ (ℝ → CT)}
    (hu : K.Plot m (fun t => u t (fromPrint a i x))) :
    K.Plot m (fun t => centerCT a i (u t) x) := /-impl-/ by
  simp only [centerCT_eq]
  exact hu.clm (map a i x).kval.modt

theorem sync (τ : RefTime) :
    K.Negl (centerCT a i u x - centerCT a (i + τ.epochs) w x) ↔
      K.Negl (u (fromPrint a i x) - w (fromPrint a i x + τ.offset)) := /-impl-/ by
  simp only [centerCT_eq]
  evrw [← map_shift a i (i + τ.epochs) x,
    Photo.data.mono (fun h => h.from_shift a i τ.epochs x)]
  simp only [← map_sub]
  exact map_negl ..

/-! ## Inverse pullback -/

abbrev translate [Cur] (a : Bool) (i : ℤ) : CT → CT := pullTenℂ (toPrint a i)

theorem center_translate (u : ℋ CT) :
    Ev (centerCT a i (translate a i u) = u) := /-impl-/ by
  simp only [funext_iff (α := X 4)]
  refine Ev.forall_iff.mpr fun y => ?_
  evt [Photo.data, pair a i y] with h hp
  rw [centerCT_eq, centerMap, translate, pullTenℂ_eq, h.to_from, ← pullSymℂ_mm, hp, pullSymℂ_one]

theorem translate_sym (hd : z ≤ d) (hu : K.Sym d b u (toPrint a i x)) :
    K.Sym d b (translate a i u) x := /-impl-/
  pull hd (Photo.to_reg a i x) hu

theorem translate_negl (hu : K.Negl (u (toPrint a i x))) :
    K.Negl (translate a i u x) := /-impl-/ by
  have h := negl a i (toPrint a i x) (translate a i u)
  evrw [center_translate a i u, Photo.data.mono (fun h => h.from_to a i x)] at h
  exact h.mp hu

theorem translate_plot {m : PlotKind} {u : ℋ (ℝ → CT)}
    (hu : K.Plot m (fun t => u t (toPrint a i x))) :
    K.Plot m (fun t => translate a i (u t) x) := /-impl-/ by
  simp only [translate, pullTenℂ_eq]
  exact hu.clm (curtain (Photo.to_reg a i x).kjac_neg).kval.modt

theorem translate_sync (τ : RefTime) (h : K.Negl (u (toPrint a i x) - w (toPrint a i x))) :
    K.Negl (translate a i u x - translate a (i + τ.epochs) w (x + τ.offset)) := /-impl-/ by
  have e := sync a i (x := toPrint a i x) (u := translate a i u)
    (w := translate a (i + τ.epochs) w) τ
  evrw [center_translate a i u, center_translate a (i + τ.epochs) w,
    Photo.data.mono (fun h => h.from_to a i x)] at e
  exact e.mp h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Wider
