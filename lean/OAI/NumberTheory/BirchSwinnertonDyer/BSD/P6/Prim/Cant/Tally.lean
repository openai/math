module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Wash

/-!
# Norm relations of packets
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
variable {d : ℕ} [NeZero d] {a : Gauss ℤ} {T : Tint R} (ha : Good a d)
include ha

open scoped BSD.LocalNorm in
theorem packet_quiet {q : Primes} (ne : q ≠ p) (nd : ¬ q.val ∣ d)
    {g : Γ} (hg : g ∈ (ratPlace q).inertia) : packet i o T a d g = 0 := by
  have hq := sound_iff.mpr (fun h => nd (h.trans ha.base))
  rw [pkt]
  refine sum_eq_zero fun u _ => ?_
  have e : g (dye a u) = dye a u := by
    rw [act_dye (inertia_mem hq hg),
      show chip d g = 1 from Subtype.ext (betaMod_inertia hq nd hg), one_mul]
  rw [Gauge.k_unram p (ratPlace q) ne (dark o ha u) hg e, map_zero, mul_zero]
  rw [Gauge.D_apply, act_dye (σ_mem o), act_dye (inv_mem (σ_mem o)), map_div₀, map_pow,
    map_mul, norm_div, norm_pow, norm_mul]
  simp only [norm_prolong_dye_of_not_dvd nd (conductor_dvd_gt_one ha.base) ha.clean]
  simp

variable (ht : Through T d)
include ht

theorem packet_raise (dv : p.val ∣ d) (g : Γ) :
    packet i o T a (p.val * d) g = packet i o T a d g := by
  have ha' : Good a (p.val * d) := {
    ha with
    base := ha.base.trans (dvd_mul_left ..)
    clean := (ha.clean.of_dvd_right dv).mul_right ha.clean }
  rw [fibers i o ht ha' (dvd_mul_left ..), pkt]
  refine sum_congr rfl fun u _ => ?_
  rw [dye_norm rfl _ ha.base (fun q h => h.trans dv) ha.mild ha'.clean]

theorem packet_extra {q : Primes} (hc : (gNorm a).Coprime q.val) (nd : ¬ q.val ∣ d) (g : Γ) :
    packet i o T a (q.val * d) g = fee T q * packet i o T a d g := by
  have ha' : Good a (q.val * d) := {
    ha with
    base := ha.base.trans (dvd_mul_left ..)
    clean := hc.mul_right ha.clean }
  rw [fibers i o ht ha' (dvd_mul_left ..)]
  have hq := sound_iff.mpr (fun h => nd (h.trans ha.base))
  simp only [fee]
  let F := (ratPlace q).arithFrob
  split
  next hf =>
    obtain ⟨π,hπ⟩ := split_pi hq hf
    have he : chip d (F * flip F) = chip d F * chip d (flip F) := by
      rw [chip_mul, skewPaint_pos hf]
    simp only [dye_norm_split rfl _ ha.base nd ha.mild ha'.clean _ hπ, div_eq_mul_inv,
      Gauge.k_add p ((dark o ha _).mul (dark o ha _))
        ((dark o ha _).mul (dark o ha _)).inv,
      Gauge.k_neg p ((dark o ha _).mul (dark o ha _)),
      Gauge.k_add p (dark o ha _) (dark o ha _),
      map_add, map_neg, mul_add, mul_neg, sum_add_distrib, sum_neg_distrib]
    unfold F at he
    simp only [← div_eq_mul_inv, ← he, ← chip_flip]
    have hv : flip F ∈ gSub := flip_mem hf
    rw [← pkt, packet_shift i o ht (mul_mem hf hv), packet_shift i o ht hf,
      packet_shift i o ht hv, T.product hf, T.vic hf]
    ring
  next hf =>
    have hi : IsInert q := ⟨hq,hf⟩
    simp only [dye_norm_inert rfl _ ha.base nd ha.mild ha'.clean _ hi, div_eq_mul_inv,
      Gauge.k_add p (dark o ha _) (dark o ha _).inv, Gauge.k_neg p (dark o ha _),
      map_add, map_neg, mul_add, mul_neg, sum_add_distrib, sum_neg_distrib]
    simp only [← div_eq_mul_inv]
    rw [← pkt, packet_shift i o ht (square_mem F)]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
