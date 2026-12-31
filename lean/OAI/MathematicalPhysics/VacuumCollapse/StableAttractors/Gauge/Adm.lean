module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Pairing and perturbation estimates for ray directions

Two direct forms of `Gauge.Adm.ham_gap`, useful e.g. for ray
crossings and noncharacteristic phases. Also the basic Lipschitz bound for
the factors in these pairings (covector and velocity).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Adm

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance

variable {P : Gauge} {n : ℕ} {g : ℋ (Mat (n+1))} {p q : ℋ (X n)}

/-- The null covector evaluated on a cylinder-time velocity. -/
lemma angle_gap (h : P.Adm g) (h1 : Ev (len p = 1 ∧ len q = 1)) :
    P.Dom (Ray.cov g 0 p ⬝ᵥ X.cons 1 (Ray.speed g 0 q)) (dist p q ^ 2) ∧
    P.Dom (dist p q ^ 2) (Ray.cov g 0 p ⬝ᵥ X.cons 1 (Ray.speed g 0 q)) := /-impl-/ by
  have e : Ev (Ray.cov g 0 p ⬝ᵥ X.cons 1 (Ray.speed g 0 q) =
      -(Ray.ham g 0 p - Ray.speed g 0 q ⬝ᵥ p)) := by
    evt []
    rw [Ray.cov, X.dot_cons, dotProduct_comm p, mul_one, neg_sub, add_comm]
    rfl
  constructor <;> dominance only [h.ham_gap h1, e]

/-- Null covectors paired with the dual metric. -/
lemma bil_gap (h : P.Adm g) (h1 : Ev (len p = 1 ∧ len q = 1)) :
    P.Dom (dist p q ^ 2) (g.inv.bil (Ray.cov g 0 p) (Ray.cov g 0 q)) := /-impl-/ by
  have e : Ev (Ray.cov g 0 p ⬝ᵥ X.cons 1 (Ray.speed g 0 q) =
      (Ray.vel g 0 q 0)⁻¹ * g.inv.bil (Ray.cov g 0 p) (Ray.cov g 0 q)) := by
    evt [h.temporal, h1] with ht h1
    have hr := (Ray.radicand_zero_pos ht).mpr (len_pos.mp (h1.2.symm ▸ zero_lt_one))
    rw [Ray.cons_speed ht hr, Ray.clock_eq ht, dotProduct_smul, Mat.bil_eq_dot]
    rfl
  dominance only [(h.angle_gap h1).2, e, (h.lo_vel q).len, h1.mono And.right]

/-- Lipschitz stability of both factors in the angular gap. -/
lemma direction_lip {S : Scale} {G H' : ℋ (Mat (n+1))} {u v : ℋ (X n)}
    (g : S.g.Adm G) (h : S.g.Adm H') (hu : S.Mag 0 u) (hv : S.Mag 0 v) :
    let r : ℋ ℝ := ‖G - H'‖ + ‖u - v‖
    S.g.Dom (Ray.cov G 0 u - Ray.cov H' 0 v) r ∧
    S.g.Dom (Ray.speed G 0 u - Ray.speed H' 0 v) r := /-impl-/ by
  intro r
  have tm := Twin.pair g.bd h.bd (d := r) (by unfold r; dominance only)
  have tp := Twin.pair (Scale.Bd.zero_iff.mp hu.bd) (Scale.Bd.zero_iff.mp hv.bd)
    (d := r) (by unfold r; dominance only)
  have l : S.g.Dom (1 : ℋ ℝ) ‖u‖ := by dominance only [hu]
  have k : S.g.Dom (1 : ℋ ℝ) ‖v‖ := by dominance only [hv]
  exact ⟨(tm.cov g h tp l k).diff, (tm.speed g h tp l k).diff⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Adm
