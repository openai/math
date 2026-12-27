module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Dye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Wash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Spec

/-!
# The real theta unit in the ray field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West LocalNorm
variable {p : Primes} {u : Gauss ℤ}

lemma conductor_level (p : Primes) : gConductor ∣ 4*p.val := by
  rw [gConductor_ref]; exact dvd_mul_right ..

lemma Cleans.level (h : Cleans p u) : (gNorm u).Coprime (4*p.val) :=
  gConductor_ref ▸ (h.main.coprime.mul_right h.coprime)

variable (hq : Quarter p u)
local notation "M" => 4*p.val

private def mix (u : Gauss ℤ) (a : Paint (M)) :=
  dye u a * dye (star u) a

private def batch (u : Gauss ℤ) (b : GLabel p) :=
  ∏ a : Paint (M) with pour p a = b, mix u a

include hq in
private lemma ne (b : GLabel p) : batch u b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => mul_ne_zero
    (dye_ne (conductor_level p) hq.clean.level _)
    (dye_ne (conductor_level p) hq.clean.star.level _)

private lemma gal_mix (g : GalAbs ℚ) (a : Paint (M)) :
    g (mix u a) = mix u (chip (M) g * skewPaint g a) := by
  rw [mix,mix,map_mul,gal_dye,gal_dye]
  by_cases hg : g ∈ gSub
  · rw [skew_pos hg,skew_pos hg]
  rw [skew_neg hg,skew_neg hg,star_star,mul_comm]

private lemma gal_batch (g : GalAbs ℚ) :
    g (batch u (1:GLabel p)) = batch u (betaMod p g) := by
  rw [batch,batch,map_prod]
  refine Finset.prod_equiv ((skewPaint g).toEquiv.trans (Equiv.mulLeft (chip (M) g)))
    (fun a => ?_) (fun a _ => gal_mix g a)
  have : pour p (skewPaint g a) = skewU g (pour p a) := dropLabel_skewU ..
  simp [this]

private lemma mem : batch u (1:GLabel p) ∈ rayField p :=
  (mem_rayField ..).mpr (fun g _ hg => by rw [gal_batch,hg])

/-- The real ray unit, still carrying the two smoothing factors. -/
@[no_expose] def rayTheta (hq : Quarter p u) : (rayField p)ˣ :=
  Units.mk0 ⟨batch u (1:GLabel p),mem⟩ (fun h => ne hq 1 (congrArg Subtype.val h))

lemma val_rayTheta (hq : Quarter p u) :
    ((rayTheta hq).val : Qa) =
      ∏ a : Paint (M) with pour p a = 1, (dye u a * dye (star u) a) := by rfl

lemma spin_rayTheta (hq : Quarter p u) (hp : p.val ≠ 2) (b : GLabel p) :
    ((spin hp).symm b (rayTheta hq) : Qa) =
      ∏ a : Paint (M) with pour p a = b, (dye u a * dye (star u) a) := by
  obtain ⟨g,hg,rfl⟩ := ref_onto hp b
  rw [val_spin_symm hp hg]; exact gal_batch g

lemma rayTheta_real (hq : Quarter p u) :
    qbarConj (rayTheta hq).val = (rayTheta hq).val := by
  change qbarConj (batch u (1:GLabel p)) = _
  rw [gal_batch,betaMod_conj]; rfl

lemma rayTheta_unit (hq : Quarter p u) (hp : p.val ≠ 2) [Places (rayField p)]
    (w : FPlace (rayField p)) :
    w.abs (rayTheta hq).val = 1 := by
  let v := w.below ℚ
  obtain ⟨i, hi⟩ := v.exists_over (w:=w) rfl
  rw [←hi, FPlace.abs_over]
  let j : rayField p →ₐ[ℚ] Qa := RingHom.toRatAlgHom (rayField p).val.toRingHom
  obtain ⟨g, hg⟩ := exists_gal_postcomp j i
  rw [←hg]
  change v.absClosure (g (batch u (1:GLabel p))) = 1
  obtain ⟨q,ne,d⟩ : ∃ q : Primes, (v : Primes) ≠ q ∧ q.val ∣ 4*p.val := by
    by_cases h : (v : Primes) = p
    · exact ⟨evenPrime,h ▸ (fun e => hp (congrArg Subtype.val e)), dvd_mul_of_dvd_left (by decide) _⟩
    exact ⟨p,h,dvd_mul_left ..⟩
  rw [gal_batch,batch,map_prod]
  refine Finset.prod_eq_one (fun a _ => ?_)
  rw [mix,map_mul]
  exact (congrArg₂ (· * ·) (norm_prolong_dye ne d hq.clean.level a)
    (norm_prolong_dye ne d hq.clean.star.level a)).trans (one_mul _)

theorem rayTheta_deriv (hq : Quarter p u) (hp : p.val ≠ 2)
    (ξ : GLabel p →* ℂ) (hξ : ξ ≠ 1) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → HasProd
        (fun v : {v // v ∉ rayS p} =>
          (1 - ξ (ray p v.val.arithFrob) / (v.val.q : ℂ)^s)⁻¹) (F s)) ∧
      F 0 = 0 ∧
      ∑ b : GLabel p, ξ b *
        (2 * Real.log ‖rayArch p ((spin hp).symm b (rayTheta hq))‖ : ℂ) =
        (2*(gNorm u : ℂ) - ξ gIU - ξ (gIU⁻¹)) * deriv F 0 := by
  obtain ⟨F,hf,he,hz,h⟩ := deriv_formula p hp ξ hξ
  refine ⟨F,hf,he,hz,?_⟩
  obtain ⟨a,ha⟩ := hq.clean.main.mainAt hq.clean.level
  have i : pour p a = gIU := Units.ext (by
    change gMod (dvd_mul_left ..) a.val.val = _
    rw [←ha,gMod_cast,hq.rot,val_gIU])
  have big := congrArg₂ (· + ·) (h _ hq.clean.mild a ha)
    (h _ hq.clean.star.mild (star a) (by rw [gCast_star,ha]; rfl))
  have inv : ξ (gIU⁻¹) = (ξ gIU)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←map_mul]; simp only [inv_mul_cancel,map_one])
  rw [←add_mul,gNorm_star,pour_star,i,show star (gIU:GLabel p) = gIU⁻¹ by simp,
    inv,inv_inv, ←Finset.sum_add_distrib,
    ←Finset.sum_fiberwise_of_maps_to (g:=pour p) (fun _ _ => Finset.mem_univ _)] at big
  rw [inv]
  refine Eq.trans ?_ (big.trans (by ring))
  refine Finset.sum_congr rfl fun b _ => ?_
  have n (w) := dye_ne (conductor_level p) hq.clean.level w
  have m (w) := dye_ne (conductor_level p) hq.clean.star.level w
  rw [rayArch_apply,spin_rayTheta,map_prod,norm_prod,Real.log_prod (by
      intro w _; rw [Ne,norm_eq_zero,map_eq_zero]; exact mul_ne_zero (n w) (m w)),
    Complex.ofReal_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain rfl := (Finset.mem_filter.mp hw).2
  rw [map_mul,norm_mul,Real.log_mul _ _,Complex.ofReal_add,mul_add,mul_add]
  · rw [Ne,norm_eq_zero,map_eq_zero]; exact n w
  · rw [Ne,norm_eq_zero,map_eq_zero]; exact m w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
