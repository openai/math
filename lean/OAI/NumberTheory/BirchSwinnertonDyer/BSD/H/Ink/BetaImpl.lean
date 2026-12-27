module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Xi

/-!
# Principal evaluation kernel

On the lamp component use the uniformizer minus an untilt lift of its value;
on other components, one. Verify generation first modulo p: by the residue
property of the lamp, we need no further generators besides the uniformizer,
so imposing that relation reduces us to the scalar ring. The appropriate
power of the uniformizer vanishes mod p here and this also forces the
residual scalar evaluation kernel to vanish. Finish by p-adic completeness.
This is an equivalent direct variant of the local Eisenstein description.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Ink
open Twist NumberField

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (σ : K →+* CPlus p)


private lemma scalar_mem (t : Ink p) (ht : ‖Font.lead t‖ = (p:ℝ)⁻¹) (y : Ink p)
    (hy : ‖Font.ghost 0 y‖ ≤ (p:ℝ)⁻¹) :
    ∃ z w, y - t*z = p*w := by
  have hd : Font.lead t ∣ Font.lead y := by
    refine (Tilt.algebraMap_dvd (Font.lead t) _).mpr ?_
    rw [ht, ← exp_neg_logp]
    apply (Font.deep_ghost y 0 (by simp)).mp
    rwa [zpow_zero,one_mul,Deep,exp_neg_logp]
  obtain ⟨z,hz⟩ := hd
  obtain ⟨z,rfl⟩ := Font.lead_surjective z
  exact ⟨z,(Font.lead_zero _).mp (by rw [map_sub,map_mul,hz,sub_self])⟩

private lemma quotient {R : Type*} [CommRing R] (f : Twist (Ink p) K →+* R) (hf : Lit σ f)
    {π : 𝓞 K} {k : ℕ}
    (hπ : ∀ x : 𝓞 K, ‖σ x‖ < 1 → ‖σ x‖ ≤ ‖σ π‖)
    (hk : ‖σ π‖^k = (p:ℝ)⁻¹)
    {t : Ink p} (ht : ‖Font.lead t‖ = ‖σ π‖)
    (hrel : f (inc _ π) = f (algebraMap _ _ t))
    (hclose : ∀ x, f x = 0 → ‖eval 0 σ x‖ ≤ (p:ℝ)⁻¹)
    (x : Twist (Ink p) K) (hx : eval 0 σ x = 0) :
    f x = 0 := by
  have hn : f (inc _ π)^k = 0 := by
    rw [← map_pow,← map_pow]; apply hf.zero; simpa using hk.le
  obtain ⟨y,hy⟩ := hf.iter hπ hrel k (f x)
  rw [hn,zero_dvd_iff,sub_eq_zero] at hy
  have hh := hclose (algebraMap _ _ y - x) (by rw [map_sub,hy,sub_self])
  rw [map_sub,hx,sub_zero,eval_left] at hh
  obtain ⟨z,w,h⟩ := scalar_mem (t^k) (by rw [map_pow,Tilt.norm_pow,ht,hk]) y hh
  rw [sub_eq_iff_eq_add] at h
  rw [hy,h,map_add,map_add,map_mul,map_natCast,map_mul,hf.p,zero_mul,zero_add,
    map_mul,map_pow,map_mul,map_pow,← hrel,hn,zero_mul]

private lemma quotient_exists (p : Nat.Primes) {T : Type} [CommRing T] [Algebra (Ink p) T]
    (a b : T) :
    ∃ (R : Type) (_ : CommRing R) (f : T →+* R),
      Function.Surjective f ∧ ∀ x, f x = 0 ↔ x ∈ pair p a b :=
  ⟨_,_,Ideal.Quotient.mk (Ideal.span {a} ⊔ Ideal.span {b}),Ideal.Quotient.mk_surjective,
    fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

lemma exists_generator : ∃ b : Twist (Ink p) K, ∀ x, b ∣ x ↔ eval 0 σ x = 0 := by
  have := twist_complete (p := p) (K := K)
  obtain ⟨π,k,hk,hπ⟩ := exists_maximal σ
  obtain ⟨a,ha⟩ := sharp_surj _ (bound_sigma σ π)
  let t := Font.teich a
  have ht : ‖Font.lead t‖ = ‖σ π‖ := by rw [Font.lead_teich,← Tilt.norm_sharp,ha]
  let b := lamp σ * (inc _ π - algebraMap _ _ t) + (1-lamp σ)
  have hb : eval 0 σ b = 0 := by
    rw [map_add,map_mul,(light σ).lit,map_sub,eval_inc,eval_left,Algebra.algebraMap_self_apply,
      Font.ghost_teich,Tilt.phi_zero,ha,sub_self,map_sub,map_one,(light σ).lit]
    simp
  refine ⟨b,ker_dvd_of_adic (p : Twist (Ink p) K) _ ?_ b hb ?_⟩
  · rw [map_natCast]
    exact (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)).1
  obtain ⟨R,_,f,hs,hz⟩ := quotient_exists p b p
  have hb' : f b = 0 := (hz _).mpr (left_mem_pair dvd_rfl)
  have hl : f (lamp σ) = 1 := by
    have h : (1-lamp σ) * b = 1-lamp σ := by
      have hz' : (1-lamp σ)*lamp σ = 0 := by rw [sub_mul,one_mul,(light σ).idem.eq,sub_self]
      rw [mul_add, ← mul_assoc,hz',zero_mul,zero_add,mul_sub,mul_one,hz',sub_zero]
    replace h := congrArg f h
    rw [map_mul,hb',mul_zero,map_sub,map_one] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hf : Lit σ f := ⟨hl,(hz _).mpr (right_mem_pair dvd_rfl),hs⟩
  rw [map_add,map_mul,hl,map_sub,map_sub,map_one,hl,sub_self,add_zero,one_mul,
    sub_eq_zero] at hb'
  intro x hx
  refine mem_pair.mp ((hz x).mp (quotient σ f hf hπ hk ht hb' ?_ x hx))
  intro y hy
  obtain ⟨u,v,h⟩ := mem_pair.mp ((hz y).mp hy)
  rw [sub_eq_iff_eq_add] at h
  rw [h,map_add,map_mul,map_natCast,map_mul,hb,zero_mul,add_zero,norm_mul,CPlus.norm_p]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (p_pos p).le) (eval_bound σ 0 v)

variable {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]

private lemma reduction {b : Twist (Ink p) K} (hb : ∀ x, b ∣ x ↔ eval 0 σ x = 0)
    (x : Twist (Font p A) K) :
    ∃ y : Font p A, base _ b ∣ x - algebraMap _ _ y := by
  induction x using induction with
  | zero => exact ⟨0,by simp⟩
  | add _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    exact ⟨u+v, by rw [map_add,add_sub_add_comm]; exact dvd_add hu hv⟩
  | simple a x =>
    obtain ⟨y,hy⟩ := ghost_surj 0 _ (bound_sigma σ x)
    have hh : b ∣ inc _ x - algebraMap _ _ y := (hb _).mpr (by
      rw [map_sub,eval_inc,Algebra.algebraMap_self_apply,eval_left,hy,sub_self])
    have := map_dvd (base (Font p A)) hh
    rw [map_sub,base_inc,base_left,IsScalarTower.algebraMap_apply (Ink p) (Font p A)
      (Twist (Font p A) K)] at this
    exact ⟨a * algebraMap _ _ y, by
      rw [smul_eq,map_mul,← mul_sub]
      exact dvd_mul_of_dvd_right this _⟩

lemma exists_beta_impl :
    ∃ b : Twist (Ink p) K, ∀ {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A],
      ∀ x : Twist (Font p A) K, base _ b ∣ x ↔ eval 0 σ x = 0 := by
  obtain ⟨b,hb⟩ := exists_generator σ
  refine ⟨b,?_⟩
  intro A _ _ _ _ x
  have he : eval 0 σ (base (Font p A) b) = 0 := by
    rw [eval_base,(hb _).mp dvd_rfl,map_zero]
  have hzero (x : Twist (Font p A) K) (hx : base _ b ∣ x) : eval 0 σ x = 0 := by
    obtain ⟨y,rfl⟩ := hx; rw [map_mul,he,zero_mul]
  refine ⟨hzero x,fun hx => ?_⟩
  obtain ⟨y,hy⟩ := reduction σ hb x
  have hh := hzero _ hy
  rw [map_sub,hx,eval_left,zero_sub,neg_eq_zero,← algebraMap_xi_dvd] at hh
  suffices base _ b ∣ algebraMap _ (Twist (Font p A) K) y by simpa using dvd_add hy this
  refine dvd_trans ?_ (map_dvd _ hh)
  rw [← IsScalarTower.algebraMap_apply, ← base_left]
  exact map_dvd _ ((hb _).mpr (by rw [eval_left,ghost_xi]))

end Ink
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
