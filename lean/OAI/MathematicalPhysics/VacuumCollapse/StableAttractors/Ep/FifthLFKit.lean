module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLF
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthRefTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Regularity of low prescriptions
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive
public section
noncomputable section

open ER Fifth

/-!
`outward` extends from work20 to the full cylinder;
`low` blurs it in spacetime at cap z.

`fullLF v` is essentially a change of representation for a full field v
(metric increment near gStar), adding also the readings.
`lowLF h` (for h only on work20) uses the actual readings but replaces the metric
itself by a low-frequency version. `linLowLF h` is its linearization.

For all three prescriptions watch for:

* rough estimates on increments (`Band 0`: no free derivatives), cost 3 powers;
* estimates with >=2 free derivatives: preserve them, pay only 0.000001 powers;
* agreement and plot properties as in `RefTime`.
-/

variable [Epoch]

local notation "Ω" => (workV 20)
local notation "Ωu" => (workV 55)
local notation "Ωg" => (View.all K (X 4))

/-- Extension and blur estimates. -/
class ExtLFKit : Prop where
  outward_band {n : ℕ} {x y : ℝ} {h : ℋ TenF} (hh : (Ω).Band n x y h) :
    (Ωg).Band n x y (outward h)
  outward_eq {x : ℝ} {h : ℋ TenF} (hh : (Ω).Cap x h) :
    Ev (Set.EqOn (outward h) h (work 20))
  outward_add {x : ℝ} {h h' : ℋ TenF} (hh : (Ω).Cap x h) (hh' : (Ω).Cap x h') :
    Ev (outward (h + h') = outward h + outward h')
  outward_smul {x : ℝ} {h : ℋ TenF} (hh : (Ω).Cap x h) (t : ℋ ℝ) :
    Ev (outward (t • h) = t • outward h)
  outward_agrees {x : ℝ} {h h' : ℋ TenF} {τ : RefTime}
      (hh : (Ω).Cap x h) (hh' : (Ω).Cap x h') (he : τ.Agrees Ω h h') :
    τ.Agrees Ωg (outward h) (outward h')
  outward_plot {x : ℝ} {k : PlotKind} {h : ℋ (ℝ → TenF)}
      (hh : ∀ t : ℋ ℝ, K.PlotDom k t → (Ω).Cap x (h t)) (hp : (Ω).Plot k h) :
    (Ωg).Plot k (fun t => outward (h t))

  low_band {n : ℕ} {x y : ℝ} {h : ℋ TenF} (hh : (Ω).Band n x y h) :
    (Ωg).Band n z y (low h)
  low_approx {n : ℕ} {x y : ℝ} {h : ℋ TenF} (hh : (Ω).Band n x y h)
      {i : ℕ} (hi : i ≤ n) :
    (Ω).Low i (y - (n - i : ℕ) * z) (low h - h)
  low_add {x : ℝ} {h h' : ℋ TenF} (hh : (Ω).Cap x h) (hh' : (Ω).Cap x h') :
    Ev (low (h + h') = low h + low h')
  low_smul {x : ℝ} {h : ℋ TenF} (hh : (Ω).Cap x h) (t : ℋ ℝ) :
    Ev (low (t • h) = t • low h)
  low_agrees {x : ℝ} {h h' : ℋ TenF} {τ : RefTime}
      (hh : (Ω).Cap x h) (hh' : (Ω).Cap x h') (he : τ.Agrees Ω h h') :
    τ.Agrees Ωg (low h) (low h')
  low_plot {x : ℝ} {k : PlotKind} {h : ℋ (ℝ → TenF)}
      (hh : ∀ t : ℋ ℝ, K.PlotDom k t → (Ω).Cap x (h t)) (hp : (Ω).Plot k h) :
    (Ωg).Plot k (fun t => low (h t))
  low_outward {n : ℕ} {x y : ℝ} {h : ℋ TenF} (hh : (Ω).Band n x y h) :
    (Ωg).Bd (y - n * z) (low h - outward h)

  /-- Generic approximation on work55. -/
  approx {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {n : ℕ} {x y r : ℝ} {f : ℋ (X 4 → F)} (hf : (Ωu).Band n x y f) (hr : 0 ≤ r) :
    ∃ g : ℋ (X 4 → F), (Ωu).Band n r y g ∧ (Ωu).Bd (y - n * r) (f - g)

/-- Regularity of prescriptions with full or low metric (but readings at full). -/
class LFKit : Prop extends ExtLFKit where
  frozen_eq : Ev (∀ u h : TenF, frozen (atLF u h) = law.freeze (gStar + h))

  lowLF_zero : Ev (lowLF 0 = 0)
  lowLF_rough {y : ℝ} {h : ℋ TenF} (hh : (Ω).Band 0 1 y h) (hy : y ≤ -10) :
    (Ωg).Band 0 z (y + 3) (lowLF h)
  lowLF_band {n : ℕ} {y : ℝ} {h : ℋ TenF}
      (hh : (Ω).Band n 1 y h) (hn : 2 ≤ n) (hy : y ≤ -10) :
    (Ωg).Band n z (y + 0.000001) (lowLF h)
  lowLF_agrees {h h' : ℋ TenF} {τ : RefTime}
      (hh : (Ω).Band 0 1 (-10) h) (hh' : (Ω).Band 0 1 (-10) h')
      (he : τ.Agrees Ω h h') :
    τ.Agrees Ωg (lowLF h) (lowLF h')
  lowLF_plot {h : ℋ (ℝ → TenF)}
      (hh : ∀ t : ℋ ℝ, K.Bd 0 t → (Ω).Band 0 1 (-10) (h t))
      (hp : (Ω).Plot .arc h) :
    (Ωg).Plot .arc (fun t => lowLF (h t))
  lowLF_quadratic {y : ℝ} {h : ℋ TenF} (hh : (Ω).Band 0 1 y h) (hy : y ≤ -10) :
    (Ωg).Band 0 0 (2*y + 10) (lowLF h - linLowLF h)

  linLowLF_rough {y : ℝ} {h : ℋ TenF} (hh : (Ω).Band 0 1 y h) :
    (Ωg).Band 0 z (y + 3) (linLowLF h)
  linLowLF_band {n : ℕ} {y : ℝ} {h : ℋ TenF} (hh : (Ω).Band n 1 y h) (hn : 2 ≤ n) :
    (Ωg).Band n z (y + 0.000001) (linLowLF h)
  linLowLF_add {h h' : ℋ TenF} (hh : (Ω).Cap 1 h) (hh' : (Ω).Cap 1 h') :
    Ev (linLowLF (h + h') = linLowLF h + linLowLF h')
  linLowLF_smul {h : ℋ TenF} (hh : (Ω).Cap 1 h) (t : ℋ ℝ) :
    Ev (linLowLF (t • h) = t • linLowLF h)
  linLowLF_agrees {h h' : ℋ TenF} {τ : RefTime}
      (hh : (Ω).Cap 1 h) (hh' : (Ω).Cap 1 h') (he : τ.Agrees Ω h h') :
    τ.Agrees Ωg (linLowLF h) (linLowLF h')
  linLowLF_plot {h : ℋ (ℝ → TenF)}
      (hh : ∀ t : ℋ ℝ, K.Bd 0 t → (Ω).Cap 1 (h t)) (hp : (Ω).Plot .arc h) :
    (Ωg).Plot .arc (fun t => linLowLF (h t))

  fullLF_diff {x y : ℝ} {v : ℋ TenF}
      (hv : (Ωu).Band 0 x y v) (hx : x ≤ 1) (hy : y ≤ -10) :
    (Ωu).Band 0 x (y + 3) (fullLF v - fullLF 0)
  fullLF_diff_band {n : ℕ} {x y : ℝ} {v : ℋ TenF}
      (hv : (Ωu).Band n x y v) (hn : 2 ≤ n) (hx : x ≤ 1) (hy : y ≤ -10) :
    (Ωu).Band n x (y + 0.000001) (fullLF v - fullLF 0)
  fullLF_settings {y : ℝ} {v : ℋ TenF} (hv : (Ωu).Band 0 1 y v) (hy : y ≤ -10) :
    (Ωg).Band 0 0 (y + 3) (fun x => (fullLF v x).2)
  fullLF_base : (Ωu).Band root eps0 (0.11 * b) (fullLF 0)
  fullLF_base_sup : (Ωu).Bd (-(0.5 * s * z)) (fullLF 0)
  fullLF_band {x y : ℝ} {v : ℋ TenF}
      (hv : (Ωu).Band 0 x y v) (hx : eps0 ≤ x) (hx' : x ≤ 1)
      (hy : y ≤ -10) (hy' : -(0.5 * s * z) ≤ y) :
    (Ωu).Band 0 x (y + 3) (fullLF v)
  fullLF_agrees {v v' : ℋ TenF} {τ : RefTime}
      (hv : (Ωu).Band 0 1 (-10) v) (hv' : (Ωu).Band 0 1 (-10) v')
      (he : τ.Agrees Ωu v v') :
    τ.Agrees Ωu (fullLF v) (fullLF v')
  fullLF_plot {v : ℋ (ℝ → TenF)}
      (hv : ∀ t : ℋ ℝ, K.Bd 0 t → (Ωu).Band 0 1 (-10) (v t))
      (hp : (Ωu).Plot .arc v) :
    (Ωu).Plot .arc (fun t => fullLF (v t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
