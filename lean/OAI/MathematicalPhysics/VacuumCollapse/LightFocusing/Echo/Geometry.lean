module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Seed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The spacetime in a global chart, and the two similarity horizons
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo

set_option autoImplicit false

open StableAttractors
open scoped StableAttractors.Price

open Set Filter Topology Real
open StableAttractors.Cyl
open StableAttractors.First

variable {e : ℝ}

theorem domain_iff {x : X 4} : x ∈ domain e ↔ x 0 < e * len x := not_le

public theorem domain_ne {x : X 4} (hx : x ∈ domain e) : x ≠ 0 := by
  rintro rfl
  simp [domain_iff] at hx

public theorem isOpen_domain : IsOpen (domain e) :=
  (isClosed_le (continuous_const.mul continuous_len) (continuous_apply 0)).isOpen_compl

public theorem smul_domain {c : ℝ} (hc : 0 < c) (x : X 4) : c • x ∈ domain e ↔ x ∈ domain e := by
  rw [domain_iff, domain_iff, len_smul, abs_of_pos hc, Pi.smul_apply, smul_eq_mul,
    mul_left_comm e c, mul_lt_mul_iff_right₀ hc]

public theorem connected_domain (he : 0 < e) : IsConnected (domain e) := by
  rcases lt_or_ge 1 e with h|h
  · have : domain e = {0}ᶜ := Set.ext fun x => ⟨domain_ne, fun hx => domain_iff.mpr (by
      price only [h, len_pos.mpr hx, abs_apply_le_len x 0])⟩
    rw [this]
    apply isConnected_compl_singleton_of_one_lt_rank
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    decide
  · let c : X 4 := Pi.single 0 (-1)
    have c0 : c 0 = -1 := Pi.single_eq_same ..
    have cl : len c = 1 := by simp [c]
    have cm : c ∈ domain e := domain_iff.mpr (by price)
    suffices s : StarConvex ℝ c (domain e) from (s.isPathConnected cm).isConnected
    intro x hx a b ha hb eq
    rcases hb.eq_or_lt with rfl|p
    · rw [zero_smul, add_zero, (add_zero a).symm.trans eq, one_smul]
      exact cm
    rw [domain_iff] at hx ⊢
    have t := len_sub_le (a • c + b • x) (a • c)
    rw [add_sub_cancel_left, len_smul, len_smul] at t
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    price +defeq

namespace Seed

variable {k : ℕ} (S : Seed k) {x : X 4} {s : Side}

public theorem components (x : X 4) : S.g (exp (-S.L) • x) = S.g x :=
  (S.dilation _).symm.trans (by rw [smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul])

public theorem metric (hx : x ≠ 0) : TemporalAt 20 S.g x :=
  (temporal_of_good S.good hx).of_le (le_max_left ..)

public theorem vacuumEcho_of_killing
    (H : ∀ V : X 4 → X 4, (∀ x ∈ S.D, DifferentiableAt ℝ V x ∧ lie V S.g x = 0) →
      ∀ x ∈ S.D, V x = 0) :
    VacuumEcho k S.D S.g S.L where
  open_ := isOpen_domain
  connected := connected_domain S.he
  regular _ hx := (temporal_of_good S.good (domain_ne hx)).of_le (le_max_right ..)
  vacuum x hx := by
    have eq := ein_add_eq_zero_iff_four (S.metric (domain_ne hx)).temporal.isMetric 0
    rw [zero_smul, add_zero] at eq
    exact eq.mp (S.ein_zero x hx)
  positive := S.pos
  invariant := smul_domain (exp_pos _)
  components x _ := S.components x
  no_killing := H

theorem graph_rad (hx : gap (S.h s) x = 0) : rad x ≤ 0.6 := by
  rw [sub_eq_zero.mp hx]
  exact ((S.horizon s).range x trivial).2.le.trans (by price)

public theorem graph_tube (hx : gap (S.h s) x = 0) : x ∈ tube 1 :=
  (S.graph_rad hx).trans (by price)

public theorem sheet_metric (s : Side) : (S.sheet s).metric S.g = S.P s :=
  (phys_toPair S.g s).symm

public theorem similarity (s : Side) :
    Similarity k S.D S.g S.L s (S.sheet s) where
  smooth x _ := pun_cAt s ⊤ x
  det _ hx := pun_det s (tube_subset_chart hx)
  injective := by
    suffices Set.LeftInvOn (unpun s) (pun s) (tube 1) from this.injOn
    exact fun _ hx => unpun_pun s (tube_subset_chart hx)
  mem := by
    rintro _ ⟨x, hx, rfl⟩
    change gap (S.h s) x = 0 at hx
    cases s with
    | inner => exact S.inner (S.graph_tube hx)
    | outer => exact S.outer (S.graph_tube hx) hx.ge
  temporal x hx := by
    rw [S.sheet_metric]
    exact (S.good.good s x (S.graph_tube hx)).temporal.smul (exp_pos _)
  oriented x hx := by
    rw [S.sheet_metric]
    exact (isTime_smul (exp_pos _)).mpr (pun_isTime S.good s (S.graph_tube hx))
  horizon := by
    rw [S.sheet_metric]
    have p := (S.horizon s).of_le (le_max_right ..)
    refine { p with null := fun x hu hx => ?_ }
    rw [P, phys, lightlike_smul (exp_pos _), Mat.inv_smul, Mat.smul_mv]
    exact (p.null x hu hx).smul (inv_pos.mpr (exp_pos _))
  periodic := S.periodic s
  scales x _ := pun_echo s S.L x

public theorem disjoint : Disjoint (S.sheet .inner).points (S.sheet .outer).points := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
  change pun .outer y = pun .inner x at eq
  rw [pun_inner (S.graph_rad hx), pun_outer (S.graph_rad hy)] at eq
  have e := congrFun eq 0
  simp only [Pi.smul_apply, X.cons_zero, smul_eq_mul] at e
  price only [e]

public theorem G_periodic (s : Side) : Periodic (S.G s) S.L :=
  toPair_periodic s S.dilation

public theorem marked (t : ℝ) : S.m.x t ∈ tube 1 :=
  S.graph_tube (S.on_graph t)

public theorem ray_mem (t : ℝ) : S.ray t ∈ S.D :=
  S.inner (S.marked t)

end Seed

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo
