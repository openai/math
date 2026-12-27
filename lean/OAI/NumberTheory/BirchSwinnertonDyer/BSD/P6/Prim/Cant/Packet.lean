module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Factors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Dye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj

/-!
# Finite Kummer packets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

open Finset

variable {p : Primes} (i : ℤ_[p] →+* R) (o : Gauge)
variable {d D : ℕ} {a b : Gauss ℤ}

def up : ℤ_[p] →+* Gauss R := (algebraMap R (Gauss R)).comp i

theorem star_up (x : ℤ_[p]) : star (up i x) = up i x := by
  simpa only [skew_conj] using! (skew_algebraMap c (i x))

variable (T : Tint R)

def packet (a : Gauss ℤ) (d : ℕ) (g : Γ) :=
  ∑ᶠ u : Paint d, T.val (read u) * up i (o.k p g (dye a u))

theorem pkt [NeZero d] (g : Γ) :
    packet i o T a d g =
      ∑ u : Paint d, T.val (read u) * up i (o.k p g (dye a u)) :=
  finsum_eq_sum_of_fintype _

theorem map_packet [NeZero d] (f : R →+* S) (g : Γ) :
    gMap f (packet i o T a d g) = packet (f.comp i) o (T.move f) a d g := by
  simp [pkt, up, gMap_algebraMap, Tint.move_val]

/-! ## Gauge on dyes -/

variable {T} (ha : Good a d) [NeZero d]

theorem act_dye {g : Γ} (hg : g ∈ gSub) (u : Paint d) :
    g (dye a u) = dye a (chip d g * u) := by
  rw [gal_dye, skew_pos hg, skewPaint_pos hg]

theorem dye_conj (u : Paint d) : c (dye a u) = dye (star a) (star u) := by
  rw [gal_dye, skew_conj, chip_conj, skewPaint_conj, one_mul]

include ha

theorem dark (u : Paint d) : o.Dark (dye a u) :=
  dark_of_comm o (dye_ne ha.base ha.clean u) fun g hg h hh => by
    rw [act_dye hg, act_dye hh, act_dye hh, act_dye hg, mul_left_comm]

theorem packet_conj : packet i o T a d c = 0 := by
  rw [pkt]
  exact sum_eq_zero fun u _ => by rw [Gauge.k_conj p (dark o ha _), map_zero, mul_zero]

variable (ht : Through T d)
include ht

theorem packet_mul {g : Γ} (hg : g ∈ gSub) (h : Γ) :
    packet i o T a d (g*h) =
      packet i o T a d g + up i (κ p g) * T.val g * packet i o T a d h := by
  simp_rw [pkt, Gauge.k_mul p (dark o ha _), map_add, map_mul, mul_add]
  rw [sum_add_distrib, mul_sum]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (chip d g)) _ _ fun u => ?_
  have e : g⁻¹ (dye a (chip d g * u)) = dye a u := by
    rw [← act_dye hg]; exact g.symm_apply_apply _
  rw [Equiv.coe_mulLeft, ht.mul hg, e, show κ p g = (cyc ℚ p g).val from rfl]
  ring

theorem packet_vic (g : Γ) :
    packet i o T a d (c*g) = -star (packet i o T (star a) d g) := by
  rw [pkt, pkt, star_sum, ← sum_neg_distrib]
  symm
  let e : Paint d ≃ Paint d := ⟨star,star,star_star,star_star⟩
  refine Fintype.sum_equiv e _ _ fun u => ?_
  rw [show e u = star u from rfl, Gauge.k_mul p (dark o ha _), Gauge.k_conj p (dark o ha _),
    zero_add, cyc_qbarConj, Units.val_neg, Units.val_one, neg_one_mul, inv_qbarConj,
    dye_conj, star_star, star_mul', star_up, map_neg, mul_neg, ht.starred]

/-! ## Smoothing -/

omit ha in
theorem packet_shift {x : Γ} (hx : x ∈ gSub) (g : Γ) :
    ∑ u : Paint d, T.val (read u) * up i (o.k p g (dye a (u / chip d x))) =
      T.val x * packet i o T a d g := by
  rw [pkt, mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (chip d x)) _ _ fun u => ?_
  rw [Equiv.coe_mulLeft, ht.mul hx, mul_div_cancel_left, mul_assoc]

private theorem toll_mul (hb : Good b d) (g : Γ) :
    toll T b * packet i o T a d g =
      ∑ u : Paint d, T.val (read u) * up i (o.k p g
        (dye a u ^ gNorm b / thetaQ a (cm b (badge u)))) := by
  have hs := stamp_frank hb.main
  have he : gCast _ b = (chip d (frank b)).val.val :=
    (hs.betaMod (NeZero.ne d) hb.clean).symm
  have inv : chip d (frank b)⁻¹ = (chip d (frank b))⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← skewPaint_pos hs.mem (chip d (frank b)⁻¹), ← chip_mul, mul_inv_cancel, chip_one]
  rw [toll, sub_mul, ← packet_shift i o ht (inv_mem hs.mem), pkt, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [cm_badge _ _ _ he, inv, div_inv_eq_mul, mul_comm u]
  obtain ⟨k,h⟩ := Gauge.k_nsmul p (dark o ha u) g (gNorm b)
  rw [← dye, div_eq_mul_inv, Gauge.k_add p h (dark o ha _).inv, ← k,
    Gauge.k_neg p (dark o ha _), map_add, map_neg, map_nsmul, nsmul_eq_mul]
  ring

theorem packet_smooth (hb : Good b d) (g : Γ) :
    toll T b * packet i o T a d g = toll T a * packet i o T b d g := by
  rw [toll_mul i o ha ht hb, toll_mul i o hb ht ha]
  refine sum_congr rfl fun u _ => ?_
  rw [dye, dye, theta_smooth ha.mild hb.mild]
  apply safe_badge ha.base
  rw [map_mul]
  exact ha.clean.mul_left hb.clean

/-! ## Level change -/

omit ha in
open Classical in
theorem fibers [NeZero D] (ha' : Good a D) (e : d ∣ D) (g : Γ) :
    packet i o T a D g =
      ∑ u : Paint d, T.val (read u) * up i (o.k p g
        (∏ v with dropPaint e v = u, dye a v)) := by
  rw [pkt, ← sum_fiberwise _ (dropPaint e)]
  refine sum_congr rfl fun u _ => ?_
  rw [← (Gauge.k_prod p _ _ (dark o ha') g).1, map_sum, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [ht.drop e, (mem_filter.mp hv).2]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
