module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Debt

/-!
# Splitting pole by place
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

open Filter Topology

namespace Depth

variable (d e : Depth A)

lemma Kills.zone_fee {d : Depth A} (h : d.Kills X) : d.zone.fee X = deg X := by
  have := h.torsion
  apply le_antisymm (d.zone.le_deg _)
  have le := d.bandFee_le_zone X
  rwa [bandFee_eq, d.kills_iff_down.mp h, subdeg_bot, sub_zero] at le

@[simp] lemma zone_cost : d.zone.cost d = d.cost := by
  simp [Meter.cost,(d.kills_red _).zone_fee,deg_red]

lemma cost_eq_of_ge {m : Meter A} (h : d.zone ≤ m) : m.cost d = d.cost :=
  le_antisymm (m.cost_le _) ((zone_cost _).ge.trans (Meter.cost_mono h _))

lemma compl_cost_eq_zero {m : Meter A} (h : d.zone ≤ m) : mᶜ.cost d = 0 := by
  rw [Meter.compl_cost, d.cost_eq_of_ge h, sub_self]

@[simp] lemma zone_zero : (0 : Depth A).zone = ⊥ := by
  ext X _
  exact tendsto_nhds_unique ((0 : Depth A).tends_zone X) (by simp [bandFee_eq])

variable {d e}

lemma Coprm.bandFee_add (h : d.Coprm e) (X : A.C) :
    (d+e).bandFee X = d.bandFee X + e.bandFee X := by
  rw [bandFee_eq,bandFee_eq,bandFee_eq,h.down_inf]
  have g := subdeg_modular (d.down X) (e.down X)
  rw [h.down_sup,subdeg_top] at g
  linarith only [g]

private lemma coprm_mul (h : d.Coprm e) (n : ℕ) : (n • d).Coprm e := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact ih.add_left h

lemma Coprm.zone_add (h : d.Coprm e) (X : A.C) :
    (d+e).zone.fee X = d.zone.fee X + e.zone.fee X := by
  by_cases hx : Torsion X
  · apply tendsto_nhds_unique ((d+e).tends_zone X)
    refine ((d.tends_zone X).add (e.tends_zone X)).congr (fun n => ?_)
    rw [smul_add, (coprm_mul (coprm_mul h.symm n).symm n).bandFee_add]
  rw [Meter.off _ hx,Meter.off _ hx,Meter.off _ hx,zero_add]

lemma Coprm.zone_le_compl (h : d.Coprm e) : d.zone ≤ e.zoneᶜ := by
  intro X
  change d.zone.fee X ≤ (⊤ : Meter A).fee X - e.zone.fee X
  rw [le_sub_iff_add_le, ← h.zone_add]
  exact Meter.fee_mono le_top X

lemma Coprm.zone_cost (h : d.Coprm e) : d.zone.cost e = 0 :=
  le_antisymm
    ((Meter.cost_mono h.zone_le_compl e).trans_eq (e.compl_cost_eq_zero le_rfl))
    (Meter.cost_nonneg ..)

lemma zone_sum {ι : Type*} {s : Finset ι} {d : ι → Depth A}
    (h : (s : Set ι).Pairwise fun i j => (d i).Coprm (d j)) (X : A.C) :
    (∑ i ∈ s, d i).zone.fee X = ∑ i ∈ s, (d i).zone.fee X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hc : (d i).Coprm (∑ j ∈ s, d j) :=
      coprm_sum_right fun j hj => h (Finset.mem_insert_self ..)
        (Finset.mem_insert_of_mem hj) (by rintro rfl; exact hi hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hc.zone_add, ih (h.mono (by simp))]

end Depth

namespace Shift

variable (v : Shift A)

@[simp] lemma zone_cost (t : ℝ) : v.zone.cost (v t) = (v t).cost :=
  (v t).cost_eq_of_ge (v.zone_le t)

lemma Coprm.zone_le_compl {v w : Shift A} (h : v.Coprm w) :
    v.zone ≤ w.zoneᶜ :=
  (h 1 1).zone_le_compl

lemma Coprm.zone_cost {v w : Shift A} (h : v.Coprm w) (t : ℝ) :
    v.zone.cost (w t) = 0 :=
  (h 1 t).zone_cost

variable {ι : Type*} {s : Finset ι} {V : ι → Shift A}

/-- Residual meter outside finitely many places. -/
def residual (s : Finset ι) (V : ι → Shift A) : Meter A :=
  (∑ i ∈ s, V i 1).zoneᶜ

lemma residual_cost (V : ι → Shift A) {i : ι} (hi : i ∈ s) (t : ℝ) :
    (residual s V).cost (V i t) = 0 :=
  Depth.compl_cost_eq_zero _ (((V i).zone_le t).trans
    (Depth.zone_mono (Finset.single_le_sum (f := fun j => V j 1)
      (fun _ _ => Depth.nonneg _) hi)))

lemma residual_cost_sum (s : Finset ι) (V : ι → Shift A) (t : ι → ℝ) :
    (residual s V).cost (∑ i ∈ s, V i (t i)) = 0 := by
  rw [Meter.cost_sum]
  exact Finset.sum_eq_zero fun _ hi => residual_cost V hi _

lemma zone_le_residual (h : ∀ i ∈ s, v.Coprm (V i)) :
    v.zone ≤ residual s V :=
  (Depth.coprm_sum_right fun i hi => h i hi 1 1).zone_le_compl

variable (h : (s : Set ι).Pairwise fun i j => (V i).Coprm (V j))
include h

lemma zone_cost_sum {i : ι} (hi : i ∈ s) (t : ι → ℝ) :
    (V i).zone.cost (∑ j ∈ s, V j (t j)) = (V i (t i)).cost := by
  rw [Meter.cost_sum, Finset.sum_eq_single_of_mem i hi, zone_cost]
  exact fun j hj ne => (h hi hj ne.symm).zone_cost _

lemma fee_split (X : A.C) :
    (⊤ : Meter A).fee X =
      (residual s V).fee X + ∑ i ∈ s, (V i).zone.fee X := by
  rw [residual, Meter.compl_fee, Depth.zone_sum
    (show (s : Set ι).Pairwise (fun i j => (V i 1).Coprm (V j 1)) from
      fun _ hi _ hj ne => h hi hj ne _ _)]
  simp [zone]

end Shift

namespace RHom
variable {ι : Type*} {s : Finset ι} {V : ι → Shift A}
    (h : (s : Set ι).Pairwise fun i j => (V i).Coprm (V j))
    (f : RHom X Y)
include h

lemma pole_split :
    f.pole ⊤ = f.pole (Shift.residual s V) + ∑ i ∈ s, f.pole (V i).zone :=
  Shift.fee_split h _

lemma sum_pole_le :
    ∑ i ∈ s, f.pole (V i).zone ≤ f.pole ⊤ := by
  rw [pole_split h]
  exact le_add_of_nonneg_left (pole_nonneg ..)

lemma debt_split (d e : Depth A) :
    f.debt ⊤ d e = f.debt (Shift.residual s V) d e + ∑ i ∈ s, f.debt (V i).zone d e :=
  pole_split h _

lemma sum_debt_le (d e : Depth A) :
    ∑ i ∈ s, f.debt (V i).zone d e ≤ f.debt ⊤ d e :=
  sum_pole_le h _

variable [Bundle X] [Bundle Y]

lemma debt_zone_sum {i : ι} (hi : i ∈ s) (r t : ι → ℝ) :
    f.debt (V i).zone (∑ j ∈ s, V j (r j)) (∑ j ∈ s, V j (t j)) =
      f.debt (V i).zone (V i (r i)) (V i (t i)) := by
  classical
  have k (u : ι → ℝ) : (V i).zone.cost (∑ j ∈ s.erase i, V j (u j)) = 0 := by
    rw [Meter.cost_sum]
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
    exact (h hi hj ne.symm).zone_cost _
  rw [← Finset.add_sum_erase _ _ hi, debt_add_source _ _ _ _ (k r),
    ← Finset.add_sum_erase _ _ hi, debt_add_target _ _ _ _ (k t)]

lemma debt_sum_split (r t : ι → ℝ) :
    f.debt ⊤ (∑ j ∈ s, V j (r j)) (∑ j ∈ s, V j (t j)) =
      f.pole (Shift.residual s V) +
      ∑ i ∈ s, f.debt (V i).zone (V i (r i)) (V i (t i)) := by
  rw [debt_split h, debt_eq_pole _ _ _ (Shift.residual_cost_sum ..)
    (Shift.residual_cost_sum ..)]
  congr 1
  exact Finset.sum_congr rfl fun i hi => debt_zone_sum h f hi r t

end RHom

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
