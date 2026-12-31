module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Taylor vertices on fields

Real multilinear extensions. The operator `jetop` returns zero jets at the origin;
this ensures that outputs of these vertices vanish there. On sufficiently
regular inputs away from the origin, the vertices realize L, Q, T. They
let us manipulate sums freely and keep track of polynomial noise
dependence independently of regularity proofs.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay

set_option autoImplicit false

open Filter Topology

local notation "Metric" => (X 4 → Mat 4)

private def pdop (d : Dr) : Metric →ₗ[ℝ] Metric :=
  match d with
  | .val => .id
  | .one i => Hamel.pd i
  | .two i j => Hamel.pd i ∘ₗ Hamel.pd j

private theorem pdop_eq {f : Metric} {x} (hf : CAt 2 f x) (d : Dr) :
    pdop d f x = pds d.word f x := by
  have h := hf.diff (by norm_num)
  cases d with
  | val => rfl
  | one i => exact Hamel.pd_eq h i
  | two i j =>
    have he : (Hamel.pd j f) =ᶠ[𝓝 x] pd j f := by
      filter_upwards [hf.ev (by simp)] with y hy
      exact Hamel.pd_eq (hy.diff (by norm_num)) _
    have hg : CAt 1 (Hamel.pd j f) x := (hf.pd j le_rfl).congr he
    exact (Hamel.pd_eq hg.diff1 i).trans (pd_congr i he)

/-- Extended jet map (with radial weights). -/
def jetop (x : X 4) : Metric →ₗ[ℝ] Jt ℝ :=
  open Classical in
  if x = 0 then 0 else LinearMap.pi fun s =>
    (len x ^ deg s) • (LinearMap.proj s.2.2 ∘ₗ LinearMap.proj s.2.1 ∘ₗ LinearMap.proj x ∘ₗ pdop s.1)

theorem jetop_zero : jetop 0 = 0 := by simp [jetop]

theorem jetop_eq {f : Metric} {x} (hx : x ≠ 0) (hf : CAt 2 f x) :
    jetop x f = atx f x := by
  rw [jetop, ite_eq_right hx]
  funext s
  change (len x ^ deg s) • (pdop _ f x _ _) = _
  rw [pdop_eq hf]
  rfl

/-- Linear vertex (including gauge). -/
def Lop (bg g : Metric) : Metric →ₗ[ℝ] Metric where
  toFun f x := lin (atx bg x) (atx g x) (jetop x f)
  map_add' _ _ := by
    funext x
    rw [Pi.add_apply, map_add]
    simp only [lin, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    funext x
    rw [Pi.smul_apply, map_smul, RingHom.id_apply]
    simp only [lin, Pi.smul_apply, smul_assoc, Finset.smul_sum]

/-- Quadratic vertex. -/
def Qop (g : Metric) : Metric →ₗ[ℝ] Metric →ₗ[ℝ] Metric := by
  refine LinearMap.mk₂ ℝ
    (fun u v x => quad (atx g x) (jetop x u) (jetop x v)) ?_ ?_ ?_ ?_
  all_goals
    intros
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, quad,
      add_mul, mul_add, add_smul, smul_mul_assoc, mul_smul_comm,
      smul_assoc, Finset.sum_add_distrib, Finset.smul_sum]

/-- Cubic vertex. -/
def Top (g : Metric) : Metric →ₗ[ℝ] Metric →ₗ[ℝ] Metric →ₗ[ℝ] Metric := by
  refine LinearMap.mk₂ ℝ (fun u v => {
    toFun := fun w x => cub (atx g x) (jetop x u) (jetop x v) (jetop x w)
    map_add' := ?_
    map_smul' := ?_
  }) ?_ ?_ ?_ ?_
  -- The six goals are the linearity checks in the three slots.
  all_goals
    intros
    try apply LinearMap.ext; intro w
    funext x
    dsimp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      RingHom.id_apply, Pi.add_apply, Pi.smul_apply]
    simp only [map_add, map_smul, cub, Pi.add_apply, Pi.smul_apply, add_mul, mul_add, add_smul,
      smul_mul_assoc, mul_smul_comm, smul_assoc, Finset.sum_add_distrib, Finset.smul_sum]

variable (bg g : Metric)

theorem Lop_apply (u : Metric) (x : X 4) :
    Lop bg g u x = lin (atx bg x) (atx g x) (jetop x u) := by rfl

theorem Lop_zero (u : Metric) :
    Lop bg g u 0 = 0 := by
  simp [Lop_apply, jetop_zero, lin]

theorem Lop_eq {u : Metric} {x} (hx : x ≠ 0)
    (hu : CAt 2 u x) :
    Lop bg g u x = L bg g u x := by
  rw [Lop_apply, jetop_eq hx hu]
  rfl

theorem Qop_apply (u v : Metric) (x : X 4) :
    Qop g u v x = quad (atx g x) (jetop x u) (jetop x v) := by rfl

theorem Qop_zero (u v : Metric) :
    Qop g u v 0 = 0 := by
  simp [Qop_apply, jetop_zero, quad]

theorem Qop_eq {u v : Metric} {x} (hx : x ≠ 0)
    (hu : CAt 2 u x) (hv : CAt 2 v x) :
    Qop g u v x = Q g u v x := by
  rw [Qop_apply, jetop_eq hx hu, jetop_eq hx hv]
  rfl

theorem Top_apply (u v w : Metric) (x : X 4) :
    Top g u v w x = cub (atx g x) (jetop x u) (jetop x v) (jetop x w) := by rfl

theorem Top_zero (u v w : Metric) :
    Top g u v w 0 = 0 := by
  simp [Top_apply, jetop_zero, cub]

theorem Top_eq {u v w : Metric} {x} (hx : x ≠ 0)
    (hu : CAt 2 u x) (hv : CAt 2 v x) (hw : CAt 2 w x) :
    Top g u v w x = T g u v w x := by
  rw [Top_apply, jetop_eq hx hu, jetop_eq hx hv, jetop_eq hx hw]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay
