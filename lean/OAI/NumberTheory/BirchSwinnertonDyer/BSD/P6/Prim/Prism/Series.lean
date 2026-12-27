module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.AAn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism.Formula

/-!
# Two series by label
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism

open Common Finset
open Shifts (Levels)
open Glass (power power_mul power_ne power_diff)
open scoped ComplexConjugate

variable [Palette] {d : ℕ}

abbrev mark (a : Paint d) := refE.mapPts qbarComplex (badge a)

lemma cmC_mark (a b : Paint d) (u : Gauss ℤ) (ha : gCast _ u = a.val.val) :
    cmC u (mark b) = mark (a*b) := by
  rw [mark,← map_cm,cm_badge a b u ha]

variable [NeZero d]

omit [Palette] in
private lemma length_ne : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _

section
variable (hd : gConductor ∣ d)

private abbrev Stripe (a : Paint d) := {u // IsMain u ∧ gCast _ u = a.val.val}

include hd

lemma mark_ne (a : Paint d) : mark a ≠ 0 := by
  rw [mark,Ne,map_eq_zero_iff _ (refE.mapPts_injective _)]
  simpa using smul_badge_ne (conductor_dvd_gt_one hd) a (Nat.coprime_one_left d)

private def strip (a : Paint d) :
    Stripe a ≃ {z // mirror.p z = mark a} :=
  Equiv.ofBijective (fun u => ⟨gArch u.val / d, (badge_wave a _ u.property.2).symm⟩) (by
    constructor
    · intro u v e
      exact Subtype.ext (gArch_injective ((div_left_inj' length_ne).mp (congrArg Subtype.val e)))
    · rintro ⟨z,hz⟩
      obtain ⟨u,e⟩ := gCast_mod_surjective d a.val.val
      obtain ⟨b,hb⟩ := (wave_eq_zero (z - gArch u / d)).mp (by
        rw [map_sub,← badge_wave a _ e]
        exact sub_eq_zero.mpr hz)
      have v : gCast _ (u + (d : Gauss ℤ) * b) = a.val.val := by
        rw [map_add,e,map_mul,map_natCast,show (d:Gd d) = 0 by ext <;> simp,zero_mul,add_zero]
      refine ⟨⟨_,isMain_of_paint hd v,v⟩,Subtype.ext ?_⟩
      change gArch (u + (d : Gauss ℤ) * b) / d = z
      rw [map_add,map_mul,map_natCast,add_div,mul_div_cancel_left₀ _ length_ne,hb]
      abel)

private lemma readout (u : Paint d) (a : Stripe u) :
    (d:ℂ) * (strip hd u a).val = gArch a.val :=
  mul_div_cancel₀ _ (length_ne)

private lemma rate (u : Paint d) (a : Stripe u) (s : ℂ) :
    (gNorm a.val : ℂ) ^ s = power (d:ℂ) s * power (strip hd u a).val s := by
  rw [← power_mul, readout, power, gNorm_arch, Complex.ofReal_natCast]

end

omit [Palette] in
private lemma layers {α : Type} [Fintype α] {β : α → Type} {f : (Σ a, β a) → ℂ}
    (g : α → ℂ) (h : ∀ a, HasSum (fun b => f ⟨a,b⟩) (g a)) :
    HasSum f (∑ a, g a) := by
  refine (hasSum_fintype g).sigma_of_hasSum h ?_
  exact (summable_sigma_of_nonneg (fun i => norm_nonneg (f i))).mpr
    ⟨fun a => (h a).summable.norm,(hasSum_fintype _).summable⟩ |>.of_norm

def flat (ξ : Paint d →* ℂ) (s : ℂ) :=
  (∑ u, ξ u * mirror.Z (mark u) s) / power (d:ℂ) s

section

variable (hd : gConductor ∣ d) (ξ : Paint d →* ℂ)
include hd

lemma sum_flat {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun x : Levels d => ξ x.1 / (gNorm x.2.val : ℂ)^s) (flat ξ s) := by
  rw [flat,Finset.sum_div]
  refine layers _ (fun u => ?_)
  refine ((((strip hd u).hasSum_iff.mpr (mirror.sum_Z (mark_ne hd u) hs)).mul_left
    (ξ u)).div_const _).congr_fun (fun a => ?_)
  simp only [Function.comp_apply]
  rw [rate hd,mul_one_div,div_div, mul_comm (power (d:ℂ) s)]

omit hd in
lemma flat_zero : flat ξ 0 = 0 := by
  simp [flat, mirror.Z_zero]


omit hd in
private lemma shift (a : Paint d) (f : Paint d → ℂ) :
    ∑ b, ξ b * f (a*b) = (ξ a)⁻¹ * ∑ b, ξ b * f b := by
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun b => ξ b * f b),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Equiv.coe_mulLeft,map_mul,mul_assoc,inv_mul_cancel_left₀ (show IsUnit (ξ a) from (Group.isUnit a).map ξ).ne_zero]

lemma diff_flat (hξ : ξ ≠ 1) :
    Differentiable ℂ (flat ξ) := by
  obtain ⟨a,n⟩ : ∃ a, ξ a ≠ 1 :=
    not_forall.mp (fun h => hξ (MonoidHom.ext h))
  have z : ∑ b, ξ b = 0 := by
    have t := shift ξ a (fun _ => 1)
    simp only [mul_one] at t
    by_contra e
    exact n (inv_eq_one.mp (mul_right_cancel₀ e (by rw [one_mul]; exact t.symm)))
  refine Differentiable.div ?_ (power_diff length_ne) (power_ne length_ne)
  have e s : ∑ b, ξ b * mirror.Z (mark b) s =
      ∑ b, ξ b * (mirror.Z (mark b) s - mirror.Z (mark a) s) := by
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul,z,zero_mul,sub_zero]
  simp_rw [e]
  exact Differentiable.fun_sum (fun b _ =>
    (mirror.difference_Z (mark_ne hd b) (mark_ne hd a)).const_mul (ξ b))

private lemma flat_der :
    deriv (flat ξ) 0 = ∑ u, ξ u * mirror.g (mark u) := by
  have h : HasDerivAt (fun s => ∑ u, ξ u * mirror.Z (mark u) s)
      (∑ u, ξ u * mirror.g (mark u)) 0 :=
    HasDerivAt.fun_sum fun u _ => (mirror.Z_deriv (mark_ne hd u)).const_mul _
  have nz := length_ne (d := d)
  have e0 : power (d:ℂ) 0 = 1 := by simp [power]
  simpa [e0,mirror.Z_zero] using!
    (h.fun_div (power_diff nz 0).hasDerivAt (power_ne nz _)).deriv


lemma log_flat {u : Gauss ℤ} (hu : Mild u) (a : Paint d)
    (ha : gCast _ u = a.val.val) :
    ∑ b, ξ b * doubleLog (qbarComplex (thetaQ u (badge b))) =
      ((gNorm u : ℂ) - (ξ a)⁻¹) * deriv (flat ξ) 0 := by
  rw [flat_der hd,sub_mul,← shift ξ a (fun b => mirror.g (mark b)),mul_sum,
      ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  have n : cmC u (mark b) ≠ 0 := by rw [cmC_mark a b u ha]; exact mark_ne hd _
  rw [map_thetaQ,theta_log hu n,cmC_mark a b u ha]
  ring

end

/-- Twisted EC series; for ξ the pullback via norm. -/
def spinSeries (ξ : Paint d →* ℂ) (s : ℂ) :=
  conj (d:ℂ) * (∑ u, ξ u * mirror.S (mark u) s) / power (d:ℂ) s

variable (hd : gConductor ∣ d) (ξ : Paint d →* ℂ)
include hd

lemma sum_spin {s : ℂ} (hs : 3/2 < s.re) :
    HasSum (fun x : Levels d =>
      ξ x.1 * gArch (star x.2.val) / (gNorm x.2.val : ℂ)^s) (spinSeries ξ s) := by
  rw [spinSeries,Finset.mul_sum,Finset.sum_div]
  refine layers _ (fun u => ?_)
  refine (((((strip hd u).hasSum_iff.mpr (mirror.sum_S (mark_ne hd u) hs)).mul_left
    (ξ u)).mul_left _).div_const _).congr_fun (fun a => ?_)
  simp only [Function.comp_apply]
  rw [rate hd,gArch_star, ← readout hd,map_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma diff_spin : Differentiable ℂ (spinSeries ξ) :=
  ((Differentiable.fun_sum (fun u _ =>
    (mirror.S_diff (mark_ne hd u)).const_mul (ξ u))).const_mul _).div
      (power_diff (length_ne)) (power_ne (length_ne))

omit hd in
lemma spin_one :
    d * spinSeries ξ 1 = ∑ u, ξ u * mirror.S (mark u) 1 := by
  rw [spinSeries, ← mul_div_assoc, ← mul_assoc]
  apply (div_eq_iff (power_ne length_ne _)).mpr
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,power,Complex.cpow_one,mul_comm]

lemma dog_spin {u : Gauss ℤ} (hu : Mild u) (a : Paint d)
    (ha : gCast _ u = a.val.val) :
    Omega * (∑ b, ξ b * qbarComplex (dthetaQ u (badge b))) =
      -((gNorm u : ℂ) - gArch u * (ξ a)⁻¹) * d * spinSeries ξ 1 := by
  rw [mul_assoc,spin_one,neg_sub,sub_mul,mul_assoc,
    ← shift ξ a (fun b => mirror.S (mark b) 1),mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  have n : cmC u (mark b) ≠ 0 := by rw [cmC_mark a b u ha]; exact mark_ne hd _
  rw [mul_left_comm,map_dthetaQ,dtheta_S hu n,cmC_mark a b u ha]
  ring

open Nat (Primes)

/-- Logarithmic derivatives and twisted critical value. -/
theorem sum_impl
    (ν : (ZMod d)ˣ →* ℂ) {u : Gauss ℤ} (hu : Mild u)
    (a : Paint d) (ha : gCast _ u = a.val.val)
    (S : Finset Primes) (hS : ∀ q, q ∈ S ↔ q.val ∣ d)
    (loc : Primes → ℂ)
    (hl : ∀ q ∉ S, ∀ v : (ZMod d)ˣ, v.val = (q.val:_) → ν v = loc q) :
    Omega * (∑ b : Paint d, ν (gN b.val) * qbarComplex (dthetaQ u (badge b))) =
      -((gNorm u : ℂ) - gArch u * (ν (gN a.val))⁻¹) * d * refE.twS S loc := by
  have h q : MulChar.ofUnitHom ν.toHomUnits q.val = if q ∈ S then 0 else loc q := by
    have iff : IsUnit (q.val : ZMod d) ↔ q ∉ S := by
      rw [ZMod.isUnit_iff_coprime,q.prop.coprime_iff_not_dvd,hS]
    split
    · rename_i h
      exact MulChar.map_nonunit _ (fun n => iff.mp n h)
    · rename_i n
      obtain ⟨v,e⟩ := iff.mpr n
      rw [← e,MulChar.ofUnitHom_coe]
      exact hl q n v e
  let χ := ν.comp (gN.comp (mainGroup d).subtype)
  rw [tw_euler ν h _ (fun s _ => (diff_spin hd χ).analyticAt s) (fun _ => sum_spin hd χ)]
  exact dog_spin hd χ hu a ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Prism
