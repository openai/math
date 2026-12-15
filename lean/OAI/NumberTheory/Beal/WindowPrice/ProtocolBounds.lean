module

public import OAI.NumberTheory.Beal.WindowPrice.Grid
import OAI.NumberTheory.Beal.WindowPrice.Candidate

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)

namespace Pool

variable (v₀ : FinPlace K)
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {D : Type} [Fintype D] (P : Mux K A Unit D 1)
variable {κ : ℝ}
variable (h : Z.WindowProtocol)
include h

/-! ## Single-scale properties -/

private lemma stretch (g : Factor) (δ : D → ℝ) :
    (P.stretch g).cost (Z.coldLab v₀) δ =
      g.val * P.cost (frozen Z v₀ g) δ := by
  rw [frozen, (h P).cold_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

private lemma stretch_v (g : Factor) (v : FinPlace K) (hk : 0 < κ) (z : Z.Z v κ) :
    (P.stretch g).cost (Z.thermalLab hk z) 0 =
      g.val * P.cost (scaledWarm Z v hk g z) 0 := by
  rw [scaledWarm, (h P).thermal_scale, mul_inv_cancel_left₀ g.property.ne']
  rfl

private lemma homogeneous {a : ℝ} (ha : 0 < a) :
    (P.scale a 1 one_pos).cost (Z.coldLab v₀) 0 = a * P.cost (Z.coldLab v₀) 0 := by
  simpa using (h P).hom v₀ 0 ha

variable {t : Test K A} (m : P.Match t)
include m

private lemma same (ht : t.Taps) (g : Factor) :
    (frozen Z v₀ g).testPrice.cost t = (Z.coldLab v₀).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.cost₀, ← m.cost₀, ← stretch _ _ _ h, Mux.stretch,
    P.solo_scale_empty (m.win _ ht)]
  exact homogeneous Z v₀ P h g.property

private lemma hom {a : ℝ} (ha : 0 < a) (g : Factor) :
    (frozen Z v₀ g).testPrice.cost (t.scale a) = a * (frozen Z v₀ g).testPrice.cost t := by
  apply mul_left_cancel₀ g.property.ne'
  rw [← m.scaled, ← m.cost₀, mul_left_comm _ a,
    ← stretch _ _ _ h, ← stretch _ _ _ h]
  rw [Mux.stretch, Mux.stretch, P.solo_scale_comm]
  exact homogeneous Z v₀ _ h ha

private lemma dom (ht : t.Pure) (v : FinPlace K) (hk : 0 < κ)
    (g : Factor) (z : Z.Z v κ) :
    (scaledWarm Z v hk g z).testPrice.cost t ≤ (frozen Z v₀ g).testPrice.cost t := by
  rw [← m.cost₀, ← m.cost₀, ← mul_le_mul_iff_right₀ g.property,
    ← stretch _ _ _ h, ← stretch_v _ _ h]
  exact (h (P.stretch g)).dom v₀ (fun i => (m.win _ ht i).1) hk z _

/-! ## Costs of the packed protocol

On each sheet we use a new unit of measurement given by that sheet's
scale factor.
-/

section

variable [DecidableEq D] (g : Factor) (n : ℕ)

private lemma cold_grid :
    (P.grid g n).cost (Z.coldLab v₀) 0 =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen Z v₀ (P.factor g s)).testPrice.cost t := by
  refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [stretch _ _ _ h, m.cost₀]

private lemma warm_grid (v : FinPlace K) (hk : 0 < κ) :
    Z.mean v κ (fun z => (P.grid g n).cost (Z.thermalLab hk z) 0) =
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (thermal Z v hk (P.factor g s)).cost t := by
  have eq (z : Z.Z v κ) :
      (P.grid g n).cost (Z.thermalLab hk z) 0 =
        ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
          (scaledWarm Z v hk (P.factor g s) z).testPrice.cost t := by
    refine (P.cost_grid g _ 0 n).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [stretch_v _ _ h, m.cost₀]
  simp only [eq, Mean.sum, Mean.mul]
  rfl

variable [pr : Profiles]
include pr

private lemma discount_grid (hk : 0 < κ) :
    (P.grid g n).cost (Z.coldLab v₀) ((P.grid g n).discount κ) ≤
      ∑ s : Mux.WindowProtocol D n, (P.factor g s).val *
        (frozen Z v₀ (P.factor g s)).testPrice.cost (t.discount κ) := by
  refine (P.cost_grid g _ (P.discount κ) n).trans_le (Finset.sum_le_sum fun s _ => ?_)
  rw [stretch _ _ _ h]
  exact mul_le_mul_of_nonneg_left (m.discount_le _ hk.le) (P.factor g s).property.le

/-- Weighted product formula for the grid's scale template times arbitrary g. -/
private lemma gap_grid (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    ∑ s : Mux.WindowProtocol D n, (P.factor g s).val * gap Z v₀ t V hk (P.factor g s) ≤
      (∑ s : Mux.WindowProtocol D n, (P.factor g s).val) * (κ * P.gridFee n) := by
  have ineq := ((h (P.grid g n)).pf v₀ (V := V) (fun i => m.win _ hc i.1) hk).trans
    (add_le_add (sub_le_sub (discount_grid Z v₀ P h m g n hk) le_rfl) le_rfl)
  simp only [cold_grid _ _ _ h m, warm_grid _ _ h m, P.fee_grid g n] at ineq
  rw [← sub_le_iff_le_add', mul_left_comm κ] at ineq
  refine le_trans (le_of_eq ?_) ineq
  simp only [gap, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 2
  all_goals rw [Finset.sum_comm]; simp only [mul_left_comm]

end

private lemma final_gap [Profiles]
    (V : Finset (FinPlace K)) (hc : t.Covered V) (hk : 0 < κ) :
    factorMean (gap Z v₀ t V hk) ≤ κ * t.fee := by
  classical
  refine ge_of_tendsto' ((Mux.Match.limit_gridFee P m).const_mul κ) fun n => ?_
  exact factorMean_le (gap_bdd Z v₀ t V hk) (P.ratioProd (n := n)) fun g =>
    gap_grid Z v₀ P h m g n V hc hk

omit m in
private theorem literal [Profiles] (ht : t.Literal) : (frame Z v₀).OK t := by
  obtain ⟨D, _, P, m⟩ := Mux.exists_match t ht
  exact ok Z v₀ t (same Z v₀ P h m) (hom Z v₀ P h m)
    (fun hp v _ hk => dom Z v₀ P h m hp v hk)
    (fun s hc _ hk => final_gap Z v₀ P h m s hc hk)

end Pool

public theorem exists_system_of_sheet [Profiles]
    (v₀ : FinPlace K) (h : Z.WindowProtocol) : Nonempty (System K) :=
  (Pool.frame Z v₀).reduce fun _ => Pool.literal Z v₀ h

end OAI.NumberTheory.Beal.WindowPrice
