module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Generate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Negative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Reduction

/-!
# Quarter level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open Complex (I)
open scoped ComplexConjugate West

noncomputable def gF : Gauss ℤ := ⟨2,2⟩

@[simp] theorem gNorm_gF : gNorm gF = 8 := by
  rw [← Int.ofNat_inj,gNorm_ref]; decide

@[simp] theorem gF_ne : gF ≠ 0 := by rw [Ne, ← gNorm_eq_zero]; simp

/-- A chosen f-torsion point. -/
def tip : refE.pts Qa := tor 4 (gCast _ (1 - gI))

theorem gF_axis : (gF : Gauss ℤ) * (1 - gI) = 4 := by
  ext <;> norm_num [gF]

theorem gArch_gF_ne : gArch gF ≠ 0 := by
  simp [gArch_eq_zero]

theorem map_tip : refE.mapPts qbarComplex tip = wave (1 / gArch gF) := by
  rw [tip, tor_wave]
  have h := congrArg gArch gF_axis
  rw [map_mul, map_ofNat] at h
  have hn : gArch gF ≠ 0 := gArch_gF_ne
  congr 1
  norm_num only [Nat.cast_ofNat]
  rw [div_eq_div_iff (by norm_num) hn, mul_comm, h, one_mul]

theorem dup_tip : tip + tip = D 1 Qa := by
  apply refE.mapPts_injective qbarComplex
  rw [map_add, tip, tor_wave, map_D, ← wave_D]
  have e : gArch (1 - gI) / (4:ℂ) + gArch (1 - gI) / 4 = (1 + I)/2 - gArch gI := by simp; ring
  rw [← map_add, Nat.cast_ofNat, e, map_sub, wave_gArch, sub_zero]

theorem tip_ne : tip ≠ 0 := by
  intro h
  exact D_ne _ _ (by rw [← dup_tip, h, add_zero])

theorem sq_x_tip : x tip ^ 2 = -1 := by
  have hy : y tip ≠ 0 := by rw [Ne, ← dup_zero_E, dup_tip]; exact D_ne _ _
  have := x_dup tip
  rw [dup_tip, x_D] at this
  have hz := this.symm
  simp [hy] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem gal_tip {g : GalAbs ℚ} (hg : g ∈ gSub) : g • tip = tip := by
  have hx : g (x tip) = x tip := by
    have hi := (mem_gaussSub g).mp hg
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq_x_tip.trans iQbar_sq.symm) with h|h <;>
      simp [h, hi]
  have hy : g (y tip) = y tip := by
    have e : y tip ^ 2 = (1 - x tip)^2 := by
      rw [eqnE]; push_cast
      linear_combination (x tip - 1) * sq_x_tip
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h <;> simp [h,hx]
  rw [GS.smul_pts]
  refine xy_ext ?_ tip_ne (by rw [x_mapPts]; exact hx) (by rw [y_mapPts]; exact hy)
  exact fun h => tip_ne (refE.mapPts_injective g.toAlgHom (by rw [h,map_zero]))

variable {a : Gauss ℤ}

theorem four_to_F (ha : MainAt 4 a) : gF ∣ a - 1 := by
  obtain ⟨⟨x,g,hg⟩,e⟩ := ha
  change gCast _ a = x.val at e
  subst x
  change gCast _ a = (betaMod 4 g).val at e
  have h := gal_tip g.prop
  rw [tip, gal_tor (by decide), skew_pos g.prop, ← e] at h
  have hd : ((4:ℕ):Gauss ℤ) ∣ (a-1) * (1-gI) := (gCast_mod_eq_zero _).mp (by
    rw [sub_mul,map_sub,map_mul,tor_injective (by decide) h,one_mul,sub_self])
  rw [Nat.cast_ofNat, ←gF_axis] at hd
  exact (mul_dvd_mul_iff_right (by
    intro h; apply (show (4:Gauss ℤ) ≠ 0 by simp); rw [←gF_axis,h,mul_zero])).mp hd

theorem unit_congr (hn : gNorm a = 1) (hd : gF ∣ a - 1) : a = 1 := by
  by_contra h
  have h8 := Nat.le_of_dvd (Nat.pos_of_ne_zero (gNorm_eq_zero.not.mpr (sub_ne_zero.mpr h)))
    (map_dvd gNorm hd)
  have m := gNorm_ref a
  rw [gNorm_gF, ← Int.ofNat_le, gNorm_ref] at h8
  rw [hn] at m
  simp at h8 m
  nlinarith [sq_nonneg (a.re+1)]

theorem sound_ref (q : Primes) (hq : q.val ≠ 2) : Sound q := by
  have : ¬ q.val ∣ 2*1 := by simpa [Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two]
  exact Star.goodAt 1 q this

theorem sound_ref_iff (q : Primes) : Sound q ↔ q.val ≠ 2 := by
  refine ⟨fun h hq => ?_, sound_ref q⟩
  obtain ⟨p,hp⟩ := exists_unsound
  exact hp (sound_ref p (fun e => hp ((Subtype.ext (hq.trans e.symm)) ▸ h)))

theorem valid_four : Valid 4 where
  ne := by decide
  support q := by
    rw [sound_ref_iff, Ne, not_not, show 4=(2:ℕ)^2 from rfl,
      sq,q.prop.dvd_mul,or_self, Nat.prime_dvd_prime_iff_eq q.prop Nat.prime_two]
  units _ ha hn := unit_congr hn (four_to_F ha)

theorem gConductor_ref : gConductor = 4 := gConductor_four valid_four

theorem to_F (ha : IsMain a) : gF ∣ a - 1 :=
  four_to_F (gConductor_ref ▸ (ha : MainAt _ a))

theorem isMain_ref : IsMain a ↔ gF ∣ a - 1 := by
  refine ⟨to_F,fun h => ?_⟩
  have hcop : (gNorm a).Coprime gConductor := by
    have h2 : (2:Gauss ℤ) ∣ a - 1 := dvd_trans ⟨1+gI, by ext <;> norm_num [gF]⟩ h
    rw [gConductor_ref, show 4=(2:ℕ)^2 from rfl]
    apply Nat.Coprime.pow_right
    rw [← isUnit_gCast_mod_norm]
    have : ((2:ℕ):Gauss ℤ) ∣ a - 1 := by simpa
    rw [←gCast_mod_eq_zero,map_sub,map_one,sub_eq_zero] at this
    rw [this]
    exact isUnit_one
  obtain ⟨b,u,g,hb,hu,rfl,_⟩ := normalize_primary hcop
  have : gF ∣ u - 1 := by
    rw [show u - 1 = (b*u-1) - (b-1)*u by ring]
    exact dvd_sub h (dvd_mul_of_dvd_left (to_F hb) _)
  rwa [unit_congr hu this,mul_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
