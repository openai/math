module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Pole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.BoxLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Uniform

/-!
# The data of the pole projection on a lifted sheet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Polynomial BLine Pole

def polyRing {R : Type*} [CommRing R] (S : Subring R) : Subring R[X] where
  carrier := {p | ∀ i, p.coeff i ∈ S}
  zero_mem' := by simp
  one_mem' := by intro i; rw [coeff_one]; split <;> simp
  add_mem' hp hq i := by rw [coeff_add]; exact S.add_mem (hp _) (hq _)
  neg_mem' hp i := by rw [coeff_neg]; exact S.neg_mem (hp _)
  mul_mem' hp hq i := by rw [coeff_mul]; exact sum_mem (fun _ _ => S.mul_mem (hp _) (hq _))

section
variable {R : Type*} [CommRing R] {S : Subring R}

lemma ring_C {a : R} (ha : a ∈ S) : C a ∈ polyRing S := by
  intro i
  rw [coeff_C]
  split
  · exact ha
  exact zero_mem _

lemma ring_X : X ∈ polyRing S := by
  intro i
  rw [coeff_X]
  split <;> simp

lemma ring_map_C {p : R[X]} (hp : p ∈ polyRing S) : p.map C ∈ polyRing (polyRing S) := by
  intro i
  rw [coeff_map]
  exact ring_C (hp _)

end

def integers (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := Ultra.add
  neg_mem' hx := by change ‖-_‖ ≤ 1; rw [norm_neg]; exact hx
  mul_mem' := Ultra.left

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {A : S.Star}

namespace Sheet

def diskRing (p : ℕ) [Fact p.Prime] :=
  (algField p).toSubring ⊓ integers (Cp p)

variable (L : Sheet A) {c : Cp p}

lemma outer_mem : L.base.outer.c ∈ diskRing p ∧ gen L.base.outer ∈ diskRing p := by
  refine ⟨⟨L.outer_lift.alg,L.outer_lift.norm_c A.center_le⟩,gen_alg _, ?_⟩
  change ‖_‖ ≤ 1
  rw [norm_gen]
  exact L.outer_lift.r_le A.outer_le

lemma hole_mem (e) (he : e ∈ L.base.holes) :
    e.c ∈ diskRing p ∧ gen e ∈ diskRing p ∧ 3/4 < e.r := by
  obtain ⟨d,hd⟩ := L.holes.surjective ⟨e,he⟩
  have h := L.hole_lift d
  rw [hd] at h
  refine ⟨⟨h.alg,h.norm_c (star_hole d.2)⟩,⟨gen_alg _, ?_⟩,h.thick⟩
  change ‖_‖ ≤ 1
  rw [norm_gen]
  exact h.r_le ((A.base.inside _ d.2).2.trans A.outer_le)

lemma data_mem (hc : c ∈ diskRing p) :
    num L.base c ∈ polyRing (diskRing p) ∧ den L.base ∈ polyRing (diskRing p) := by
  classical
  have fac {s} (hs : s ⊆ L.base.holes) : factors s ∈ polyRing (diskRing p) :=
    prod_mem fun d hd => sub_mem ring_X (ring_C (L.hole_mem d (hs hd)).1)
  have cor : correction L.base c ∈ polyRing (diskRing p) :=
    add_mem (sum_mem (fun d hd => mul_mem (ring_C (L.hole_mem d hd).2.1)
      (fac (Finset.erase_subset d _)))) (mul_mem (ring_C hc) (fac (by rfl)))
  exact ⟨add_mem (mul_mem (sub_mem ring_X (ring_C L.outer_mem.1)) (fac (by rfl)))
    (mul_mem (ring_C L.outer_mem.2) cor),
    mul_mem (ring_C L.outer_mem.2) (fac (by rfl))⟩

lemma eqn_mem (hc : c ∈ diskRing p) :
    eqn L.base c ∈ polyRing (polyRing (diskRing p)) :=
  sub_mem (ring_map_C (L.data_mem hc).1)
    (mul_mem (ring_C ring_X) (ring_map_C (L.data_mem hc).2))

lemma over_T (hc : c ∈ diskRing p) :
    ∀ᶠ E in stages p, L.Over E (fun x => T L.base c (L.z x)) := by
  obtain ⟨hn,hd⟩ := L.data_mem hc
  filter_upwards [stages_poly (P := num L.base c) (fun i => (hn i).1),
    stages_poly (P := den L.base) (fun i => (hd i).1)] with E h₁ h₂ x hx
  have hs := safe _ (L.maps x)
  have := E.div_mem (eval_mem h₁ hx.1) (eval_mem h₂ hx.1)
  rwa [num_eval _ hs, mul_div_cancel_right₀ _ (den_ne _ hs)] at this

lemma reg_T (c : Cp p) : L.Reg (fun x => T L.base c (L.z x)) := by
  refine L.arena.add ?_ (L.arena.add (L.arena.sum ?_) (L.arena.const _))
  · simp only [outside, div_eq_mul_inv]
    exact L.arena.mul (L.arena.sub L.reg_z (L.arena.const _)) (L.arena.const _)
  · intro d hd
    exact L.arena.div (L.arena.const _) (L.arena.sub L.reg_z (L.arena.const _)) d.pos
      (fun x => (L.maps x).2 d hd |>.trans_eq (dist_eq_norm ..))

lemma offset (x : SheetDom A) : ∃ c ∈ diskRing p, ‖T L.base c (L.z x)‖ < 1 := by
  obtain ⟨a,ha,hd⟩ := exists_alg (T L.base 0 (L.z x)) zero_lt_one
  have hm : a ∈ diskRing p := ⟨ha,Ultra.via ((dist_comm ..).trans_le hd.le)
    (T_le _ (by simp) (L.maps x))⟩
  exact ⟨-a,neg_mem hm,by simpa [T, dist_eq_norm, sub_eq_add_neg, add_assoc] using hd⟩

end Sheet

namespace Pole

variable {z w : Cp p}

lemma dist_outside (d : Disk (Cp p)) (z w : Cp p) :
    dist (outside d z) (outside d w) = dist z w / d.r := by
  simp [outside, dist_eq_norm, ← sub_div]

lemma dist_inside {d : Disk (Cp p)}
    (hz : d.r ≤ dist z d.c) (hw : d.r ≤ dist w d.c) :
    dist (inside d z) (inside d w) ≤ dist z w / d.r := by
  simp only [inside, div_eq_mul_inv]
  have h1 := sub_ne_zero.mpr (dist_pos.mp (d.pos.trans_le hz))
  have h2 := sub_ne_zero.mpr (dist_pos.mp (d.pos.trans_le hw))
  rw [dist_eq_norm, ← mul_sub, norm_mul, norm_gen, ← dist_eq_norm, dist_inv_inv₀ h1 h2,
    dist_sub_right, ← dist_eq_norm, ← dist_eq_norm]
  rw [← mul_div_assoc, ← div_eq_mul_inv, div_le_div_iff₀
    (mul_pos (d.pos.trans_le hz) (d.pos.trans_le hw)) d.pos,
    mul_comm d.r, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hz hw d.pos.le dist_nonneg) dist_nonneg

lemma dist_T {b : Box (Cp p)} {r : ℝ}
    (ho : dist (outside b.outer z) (outside b.outer w) ≤ r)
    (hi : ∀ d ∈ b.holes, dist (inside d z) (inside d w) ≤ r)
    (c : Cp p) : dist (T b c z) (T b c w) ≤ r := by
  refine Ultra.dist_add ho ?_
  rw [dist_add_right, dist_eq_norm, ← Finset.sum_sub_distrib]
  exact Ultra.sum (dist_nonneg.trans ho) (fun d hd => (dist_eq_norm ..).symm.trans_le (hi d hd))

lemma T_lip (L : Sheet A) (hz : pt z ∈ L.base.set) (hw : pt w ∈ L.base.set)
    (c : Cp p) : dist (T L.base c z) (T L.base c w) ≤ dist z w / (3/4) := by
  apply dist_T
  · rw [dist_outside]
    exact div_le_div_of_nonneg_left dist_nonneg (by norm_num) L.outer_lift.thick.le
  · intro d hd
    exact (dist_inside (hz.2 d hd) (hw.2 d hd)).trans
      (div_le_div_of_nonneg_left dist_nonneg (by norm_num) (L.hole_mem d hd).2.2.le)

end Pole

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
