module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Symbol bounds on Jacobians

If a coordinate map is bounded in drift (positive-order derivatives),
its Jacobian is a symbol (one derivative down); for instance at unit
derivative cost no extra size factor is needed.
Also versions with costs given by powers of a scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift

set_option autoImplicit false
open scoped Accelerate

public section
open scoped EO

variable {G : Gauge} {k : ℕ∞} {s : ℋ ℝ}
variable {d e : ℕ} {φ ψ : ℋ (X d → X e)} {p : ℋ (X d)} {l : ℕ∞}

theorem along_jac_bound {c : ℋ (Fin d → ℝ)} {r : ℋ ℝ} (h : G.Drift k φ p c s) (hl : l+1 ≤ k)
    (hs : ∀ j, G.Dom (s * c j) r) :
    G.Sym l (jac φ) p c r := /-impl-/
  .pi fun i => .pi fun j => ((h.pd j hl).mono (hs j)).apply i

theorem along_jac_iso {r : ℋ ℝ} (h : G.Drift k φ p (fun _ => r) s) (hl : l+1 ≤ k) :
    G.Sym l (jac φ) p (fun _ => r) (s*r) := /-impl-/
  h.along_jac_bound hl fun _ => .refl

theorem along_jac (h : G.Drift k φ p 1 s) (hl : l+1 ≤ k) :
    G.Sym l (jac φ) p 1 s := /-impl-/ by
  simpa only [mul_one] using! (Drift.along_jac_iso (r := 1) h hl)

theorem along_jac_sub (h : G.Drift k (φ - ψ) p 1 s)
    (hψ : UCAt k ψ p) (hl : l+1 ≤ k) :
    G.Sym l (jac φ - jac ψ) p 1 s := /-impl-/ by
  apply (h.along_jac hl).congr
  have hφ : UCAt k φ p := by simpa only [Pi.sub_apply, sub_add_cancel] using h.uc.add hψ
  have hk : (1 : ℕ∞) ≤ k := by enat_omega
  evt [hφ 1 hk, hψ 1 hk] with ha hb
  filter_upwards [ha.ev_nat, hb.ev_nat] with _ ha hb
  funext i j
  exact congrFun (pd_sub j (ha.diff le_rfl) (hb.diff le_rfl)).symm i

variable {f : ℋ (X d → X e)} {x : ℋ (X d)} {K : Scale} {a b : ℝ}

theorem kjac_sym (hf : K.g.Drift ⊤ f x (fun _ => K.val ^ a) (K.val ^ b)) :
    K.g.Sym ⊤ (jac f) x (fun _ => K.val ^ a) (K.val ^ (b+a)) := /-impl-/ by
  simp only [fun [Cur] => Real.rpow_add K.pos]
  exact hf.along_jac_iso le_top

theorem kjac_neg (hf : K.g.Drift ⊤ f x (fun _ => K.val ^ a) (K.val ^ (-a))) :
    K.g.Sym ⊤ (jac f) x (fun _ => K.val ^ a) (K.val ^ (0 : ℝ)) := /-impl-/ by
  simpa only [neg_add_cancel] using hf.kjac_sym

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift
