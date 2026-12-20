module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Groups
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Includes
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap
import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.CRT

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob Cut

set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] {v z : W.Place}
  {A : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut} {h : ℝ}
  {ι : Type*} {s : Finset ι} {w : ι → W.Place}

namespace Groups

variable (g : v.Groups s w)
include g

theorem includes {i} (hi : i ∈ s) : v.Includes (w i) :=
  fun _ => g.below hi

theorem nonempty : s.Nonempty := by
  by_contra! e
  exact v.pos.ne' (by rw [g.weight, e, Finset.sum_empty])

/-! ## Reduction charges -/

variable (p : 0 ≤ h)
include p

theorem gap_reduce (a : W.Bundle A) (u : U ≤ A.full) (y : V ≤ A.full) :
    W.charge.gap ((v.reduce h A).map U) ((v.reduce h A).map V) =
      ∑ i ∈ s, W.charge.gap (((w i).reduce h A).map U) (((w i).reduce h A).map V) := by
  refine W.gap_map_eq_sum s (fun i => (w i).reduce h A) _ (by intros; wt)
    (fun _ hi _ hj n _ => (g.coprime hi hj n).crt p p) (by wt)
    (fun _ hi => (g.includes hi).ker_reduce_le p A) ?_ ?_ u y
  · rw [ker_reduce, v.eta_power p]
  · have e (z : W.Place) : W.charge (z.reduce h A).im = z.weight * h * W.r A := by
      rw [(z.epi_reduce ..).im, tgt_reduce, W.charge_full, z.d_red p a]
    simp_rw [e, g.weight, Finset.sum_mul]

theorem charge_reduce (a : W.Bundle A) (u : U ≤ A.full) :
    W.charge ((v.reduce h A).map U) = ∑ i ∈ s, W.charge (((w i).reduce h A).map U) := by
  simpa [Charge.gap] using g.gap_reduce p a u bot_le

theorem gap_spec (a : W.Reg A X) (b : W.Reg A Y) :
    W.charge.gap (v.spec h A X) (v.spec h A Y) =
      ∑ i ∈ s, W.charge.gap ((w i).spec h A X) ((w i).spec h A Y) := by
  simp_rw [a.spec_eq_reduce _ p, b.spec_eq_reduce _ p]
  exact g.gap_reduce p a.bundle a.sat_le b.sat_le

theorem charge_spec (a : W.Reg A X) :
    W.charge (v.spec h A X) = ∑ i ∈ s, W.charge ((w i).spec h A X) := by
  simp_rw [a.spec_eq_reduce _ p]
  exact g.charge_reduce p a.bundle a.sat_le

theorem charge_spec_sup (a : W.Reg A X) (b : W.Reg A Y) :
    W.charge (v.spec h A X ⊔ v.spec h A Y) =
      ∑ i ∈ s, W.charge ((w i).spec h A X ⊔ (w i).spec h A Y) := by
  simp_rw [a.spec_eq_reduce _ p, b.spec_eq_reduce _ p, ← map_sup]
  exact g.charge_reduce p a.bundle (sup_le a.sat_le b.sat_le)

theorem charge_spec_inf (a : W.Reg A X) (b : W.Reg A Y) :
    W.charge (v.spec h A X ⊓ v.spec h A Y) =
      ∑ i ∈ s, W.charge ((w i).spec h A X ⊓ (w i).spec h A Y) := by
  have e := g.gap_spec p a b
  simp_rw [Charge.gap, Finset.sum_sub_distrib, g.charge_spec p a] at e
  exact sub_right_injective e

theorem map_reduce_le_iff (a : W.Bundle A) (u : U ≤ A.full) (y : V ≤ A.full) :
    (v.reduce h A).map U ≤ (v.reduce h A).map V ↔
      ∀ i ∈ s, ((w i).reduce h A).map U ≤ ((w i).reduce h A).map V := by
  have m (z : W.Place) : (z.reduce h A).map U ≤ (z.red h A).full := by wt
  rw [← (v.tor_red p A).strict.gap_eq_zero (m v), g.gap_reduce p a u y,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => ((w i).tor_red p A).strict.gap_nonneg (m (w i)) _)]
  exact forall₂_congr fun i _ => ((w i).tor_red p A).strict.gap_eq_zero (m (w i))

theorem spec_le_iff (a : W.Reg A X) (b : W.Reg A Y) :
    v.spec h A X ≤ v.spec h A Y ↔ ∀ i ∈ s, (w i).spec h A X ≤ (w i).spec h A Y := by
  simp_rw [a.spec_eq_reduce _ p, b.spec_eq_reduce _ p]
  exact g.map_reduce_le_iff p a.bundle a.sat_le b.sat_le

/-! ## Canonicity and coprimality -/

theorem le_power_iff (a : W.Bundle A) (u : U ≤ A.full) :
    U ≤ v.power h A ↔ ∀ i ∈ s, U ≤ (w i).power h A := by
  have e (z : W.Place) :
      U ≤ z.power h A ↔ (z.reduce h A).map U ≤ (z.reduce h A).map ⊥ := by
    rwₒ [map_bot, le_bot_iff, map_eq_bot_iff, ker_reduce]
  simp_rw [e]; exact g.map_reduce_le_iff p a u bot_le

theorem sup_power_iff (a : W.Bundle A) (u : U ≤ A.full) :
    v.power h A ⊔ U = A.full ↔ ∀ i ∈ s, (w i).power h A ⊔ U = A.full := by
  have e (z : W.Place) :
      z.power h A ⊔ U = A.full ↔ (z.reduce h A).map A.full ≤ (z.reduce h A).map U := by
    rwₒ [map_le_iff_le_comap, comap_map, ker_reduce, src_reduce, inf_of_le_left u]
    exact ⟨fun e => e.ge, le_antisymm (sup_le (z.power_le ..) u)⟩
  simp_rw [e]; exact g.map_reduce_le_iff p a le_rfl u

omit p

theorem includes_iff : z.Includes v ↔ ∀ i ∈ s, z.Includes (w i) := by
  refine ⟨fun j _ hi => j.trans (g.includes hi), fun j _ p => ?_⟩
  rw [below_neg_iff_power p p, g.le_power_iff p W.bundle_one (z.power_le ..)]
  exact fun i hi => (j i hi).power_le p _

theorem line_eq (e : z.Groups s w) : v.line = z.line :=
  funext ((e.includes_iff.mpr fun _ hi => g.includes hi).line_eq (g.weight.trans e.weight.symm).le)

theorem coprime_iff : v.Coprime z ↔ ∀ i ∈ s, (w i).Coprime z :=
  ⟨fun c _ hi => (g.includes hi).coprime c, fun c _ _ p q =>
    (g.sup_power_iff p W.bundle_one (z.power_le ..)).mpr (fun i hi => c i hi p q)⟩

end Groups

/-! ## Existence -/

private theorem exists_joint (v z : W.Place) :
    ∃ u : W.Place, u.Includes v ∧ u.Includes z ∧ u.weight = v.weight + z.weight := by
  let u : W.Place := Place.basic (v.weight + z.weight) (fun t => v.line t * z.line t)
    (add_pos v.pos z.pos)
    (by rw [v.zero, z.zero, one_mul])
    (by
      intro a b
      rw [v.add, z.add, mul_assoc, ← mul_assoc (v.line b),
        (v.isLine b).central.mul_comm (z.line a)]
      simp only [mul_assoc])
    (fun t => (v.isLine t).mul (z.isLine t))
    (fun l => (v.mono l).mul (z.mono l))
    (fun t => by
      rw [(v.isLine t).d_mul, (z.isLine t).r, d_line, d_line, mul_one, add_mul, add_comm])
  refine ⟨u, fun h p => ?_, fun h p => ?_, rfl⟩
  · rw [← mul_one (v.line _)]
    exact (v.isLine _).below (z.below_line_neg p)
  · rw [← one_mul (z.line _)]
    exact (v.below_line_neg p).mul (z.isLine _).bundle.below

theorem groups_singleton (w : ι → W.Place) (i : ι) : (w i).Groups {i} w where
  coprime := by simp
  below hi := by cases Finset.mem_singleton.mp hi; exact fun p => Includes.refl _ p
  weight := by simp

theorem exists_groups (w : ι → W.Place) (hs : s.Nonempty)
    (c : (s : Set ι).Pairwise fun i j => (w i).Coprime (w j)) : ∃ v : W.Place, v.Groups s w := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨_, groups_singleton w i⟩
  | cons i s _ _ ih =>
    obtain ⟨v, g⟩ := ih (fun _ h _ k =>
      c (Finset.mem_cons.mpr (.inr h)) (Finset.mem_cons.mpr (.inr k)))
    obtain ⟨z, a, b, e⟩ := exists_joint (w i) v
    refine ⟨z, c, ?_, by rw [e, g.weight, Finset.sum_cons]⟩
    intro j hj _ p
    rcases Finset.mem_cons.mp hj with rfl | hj
    · exact a p
    · exact (b.trans (g.includes hj)) p

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
