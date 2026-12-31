module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

-- internal

/-!
# Sharpening the costs of oscillation

For a phase function, rebudget positive derivative orders so as to
have exponent zero (and pay per derivative, including the first).
High orders follow immediately from the starting slope and the cost
of two derivatives. Use a tighter bound on the gradient
(`via_gradient`), or gradient error after demodulation (`via_affine`);
or deduce such a bound from mismatch zero nearby (`affine_near`).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped EvRW

variable {K : Scale}
variable {d m b : ℝ} {n : ℕ} {x : ℋ (X n)} {f : ℋ (X n → ℝ)}

theorem via_gradient (h : K.Wander d m f x)
    (hg : ∀ i, K.Bd b (pd i f x)) (hd : d ≤ b) (hm : m + 2*d ≤ 2*b) :
    K.Wander b 0 f x := /-impl-/
  Gauge.Drift.kof_pd h.uc fun i =>
    ((h.kpd i).drift.kpay hd (by linarith only [hm])).ksym ((hg i).mono (zero_add b).ge)

theorem affine_deriv {f : X n → ℝ} {x : X n} (hf : DifferentiableAt ℝ f x)
    (a : X n) (i : Fin n) :
    pd i (fun y => f y - y ⬝ᵥ a) x = pd i f x - a i := /-impl-/ by
  let L := (dotCLM _).flip a
  change pd i (fun y => f y - L y) x = _
  rw [pd_sub _ hf L.differentiableAt, pd, pd, L.fderiv]
  simp [L, dotCLM_apply, dotProduct]

theorem via_affine {a : ℋ (X n)}
    (h : K.Wander d m f x) (hg : ∀ i, K.Bd b (pd i f x - a i))
    (hd : d ≤ b) (hm : m + 2*d ≤ 2*b) :
    K.Wander b 0 (fun y => f y - y ⬝ᵥ a) x := /-impl-/ by
  apply Gauge.Drift.kof_pd
  · intro k hk
    evt [h.uc k hk] with hf
    apply ContDiffAt.sub hf
    unfold dotProduct
    fun_prop
  · intro i
    have hi : K.Wander b (0+b) (fun y => pd i f y - a i) x :=
      ((h.kpd i).drift.kpay hd (by linarith only [hm] : m + d + d ≤ (0+b) + b)).sub (.const _)
    apply (hi.ksym ((hg i).mono (zero_add b).ge)).congr
    evt [h.uc 1 le_top] with hf
    filter_upwards [hf.ev_nat] with y hy
    exact affine_deriv hy.diff1 a i

theorem affine_near {a y : ℋ (X n)} {r : ℝ}
    (h : ∀ z : ℋ (X n), K.Bd r (z-y) → K.Wander d m f z)
    (hy : Ev (∀ i, pd i f y = a i)) (hx : K.Bd r (x-y))
    (hd : d ≤ b) (hm : m + 2*d ≤ 2*b) (hr : m + 2*d + r ≤ b) :
    K.Wander b 0 (fun z => f z - z ⬝ᵥ a) x := /-impl-/ by
  apply via_affine (h _ hx) _ hd hm
  intro i
  evrw [← hy.mono (fun he => he i)]
  exact (hx.wander_lip fun _ hz => ((h _ hz).kpd i).drift).mono (by linarith only [hr])

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
