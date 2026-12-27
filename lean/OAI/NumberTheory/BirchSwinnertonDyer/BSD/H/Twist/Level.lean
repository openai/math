module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BandAlg.Proj

/-!
# Residue-level estimates in the globally twisted Witt algebra
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Twist

-- keep [NumberField K] uniform for this API
open NumberField

section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [Places K]

/-- Simultaneous uniformizer at p. -/
def Pin (p : Nat.Primes) (π : 𝓞 K) : Prop :=
  ∀ v : FPlace K, v.p = p → π ∈ v.asIdeal ∧ π ∉ v.asIdeal ^ 2


namespace Pin

lemma asIdeal (I : Ideal (𝓞 K)) (h : I.IsPrime) (hp : (p:𝓞 K) ∈ I) :
    ∃ v : FPlace K, I = v.asIdeal ∧ v.p = p := by
  have hn : I ≠ ⊥ := fun he => Nat.cast_ne_zero (R := 𝓞 K) |>.mpr p.2.ne_zero
    (show (p:𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) from he ▸ hp)
  obtain ⟨v,hv⟩ := FPlace.equivPrime.surjective ⟨I,h,hn⟩
  have he : v.asIdeal = I := congrArg _ hv
  subst I
  exact ⟨v,rfl,Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.2 p.2).mp
    ((v.natCast_mem _).mp hp))⟩

variable {π : 𝓞 K} (hπ : Pin p π)
include hπ

lemma p_dvd_pow : ∃ n : ℕ, (p : 𝓞 K) ∣ π ^ n := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.mem_radical_iff, Ideal.radical_eq_sInf,
    Submodule.mem_sInf, _root_.Set.mem_ofPred_eq, Ideal.span_singleton_le_iff_mem]
  rintro _ ⟨hp,h⟩
  obtain ⟨v,rfl,hv⟩ := asIdeal _ h hp
  exact (hπ v hv).1

lemma dvd_of_mem (x : 𝓞 K) (hx : ∀ v : FPlace K, v.p = p → x ∈ v.asIdeal) :
    inc (Ink p) π ∣ inc (Ink p) x := by
  have := Ink.twist_complete (p := p) (K := K)
  by_contra hn
  obtain ⟨M,hM,h⟩ := Ideal.exists_le_maximal
    ((Ideal.span {inc (Ink p) π}).colon {inc (Ink p) x}) (by
      rwa [Ne, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton,one_smul,
        Ideal.mem_span_singleton])
  have hj : (⊥ : Ideal (Twist (Ink p) K)).jacobson ≤ M := sInf_le ⟨bot_le,hM⟩
  obtain ⟨v,hv,hp⟩ := asIdeal (p := p) (M.comap (inc (Ink p))) (by infer_instance) (by
    rw [Ideal.mem_comap,map_natCast]
    exact (Ideal.span_singleton_le_iff_mem ..).mp ((IsAdicComplete.le_jacobson_bot _).trans hj))
  obtain ⟨hv₁,hv₂⟩ := hπ v hp
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem ..).mpr hv₁)
  have hJ' : J ≤ v.asIdeal := by
    rw [← hv]
    intro u hu
    apply h
    rw [Submodule.mem_colon_singleton,smul_eq_mul,← map_mul,Ideal.mem_span_singleton]
    apply map_dvd
    rw [← Ideal.mem_span_singleton,hJ,mul_comm u]
    exact Ideal.mul_mem_mul (hx v hp) hu
  apply hv₂
  rw [← Ideal.span_singleton_le_iff_mem,hJ,pow_two]
  exact Ideal.mul_mono le_rfl hJ'

lemma dvd_p : inc (Ink p) π ∣ (p : Twist (Ink p) K) := by
  simpa using hπ.dvd_of_mem p (fun v hv => by rw [← hv]; exact v.p_mem)

lemma period : ∃ k : ℕ, 0 < k ∧
    ∀ x : 𝓞 K, inc (Ink p) π ∣ inc (Ink p) x ^ ((p:ℕ)^k) - inc (Ink p) x := by
  have := Ink.cut_finite (p := p) (K := K)
  have : Fact (¬ IsUnit (p : 𝓞 K)) := by
    let σ : K →ₐ[ℚ] CPlus p := IsAlgClosed.lift
    exact Ink.nonunit_of_map ((Ink.evalBall σ.toRingHom).comp (inc (Ink p)))
  obtain ⟨k,hk,h⟩ := Ink.period (R := ModP (𝓞 K) p) p
  refine ⟨k,hk,fun x => ?_⟩
  rw [← map_pow,← map_sub]
  apply hπ.dvd_of_mem
  intro v hv
  have hd : (p : 𝓞 K) ∣ (x^((p:ℕ)^k) - x)^((p:ℕ)^k) := by
    rw [← Ink.cut_zero,map_pow,map_sub,map_pow,sub_pow_char_pow,h,sub_self]
  exact (inferInstance : v.asIdeal.IsPrime).mem_of_pow_mem _
    (Ideal.mem_of_dvd v.asIdeal hd (by rw [← hv]; exact v.p_mem))

end Pin
end

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

private lemma addPow {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    (p:R) ∣ (x+y)^((p:ℕ)^k) - (x^((p:ℕ)^k) + y^((p:ℕ)^k)) := by
  rw [add_pow_prime_pow_eq p.2,add_sub_cancel_left,mul_assoc,mul_assoc]
  exact dvd_mul_right ..

section
variable {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]

omit [NumberField K] in
private lemma pow_simple [NumberField K]
    {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
    (a : Font p A) (x : Twist (Font p A) K) (k : ℕ) :
    (p : Twist (Font p A) K) ∣ (a • x)^((p:ℕ)^k) - Font.phi k a • x^((p:ℕ)^k) := by
  rw [smul_pow,← sub_smul,smul_eq]
  apply dvd_mul_of_dvd_left
  rw [← map_natCast (algebraMap (Font p A) (Twist (Font p A) K))]
  apply map_dvd
  rw [← Font.lead_zero,map_sub,map_pow,Font.lead_phi,Tilt.phi_nat,sub_self]

variable (A) [FontFrame p A] [Places K] {π : 𝓞 K}

lemma Pin.tw_dvd_p (h : Pin p π) :
    inc (Font p A) π ∣ (p : Twist (Font p A) K) := by
  simpa [base_inc] using map_dvd (base (Font p A)) h.dvd_p

lemma Pin.tw_period (h : Pin p π) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : Twist (Font p A) K,
      inc (Font p A) π ∣ x^((p:ℕ)^k) - phi k x := by
  obtain ⟨k,hk,hper⟩ := h.period
  refine ⟨k,hk,fun x => ?_⟩
  induction x using induction with
  | zero => simp [zero_pow (pow_ne_zero k p.2.ne_zero)]
  | add x y ih jh =>
    rw [map_add, ← sub_add_sub_cancel _ (x^((p:ℕ)^k) + y^((p:ℕ)^k))]
    apply dvd_add ((h.tw_dvd_p A).trans (addPow ..))
    rw [add_sub_add_comm]; exact dvd_add ih jh
  | simple a x =>
    rw [phi_smul,phi_inc,← sub_add_sub_cancel _ (Font.phi k a • inc _ x ^ ((p:ℕ)^k))]
    apply dvd_add ((h.tw_dvd_p A).trans (pow_simple ..))
    rw [← smul_sub,smul_eq]
    apply dvd_mul_of_dvd_right
    simpa [base_inc] using map_dvd (base (Font p A)) (hper x)
end

private lemma dvd_chain {R : Type*} [CommRing R] {a x y z : R}
    (h : a ∣ x-y) (h' : a ∣ y-z) : a ∣ x-z := by simpa using dvd_add h h'

lemma proj_pow_tower (A : BandAlg (CPlus p)) (P : Page) (U : Cell) (k : ℕ)
    (x : Twist (Font p A) K) :
    (p : Twist (Font p A) K) ∣
      A.twistProj P (U.dilate ((p:ℝ)^(k:ℤ))) (x^((p:ℕ)^k)) - (A.twistProj P U x)^((p:ℕ)^k) := by
  let f : Twist (Font p A) K →ₗ[Ink p] _ := A.twistProj P (U.dilate ((p:ℝ)^(k:ℤ)))
  have key {x y} (h : (p : Twist (Font p A) K) ∣ x-y) : (p : Twist (Font p A) K) ∣ f x - f y := by
    obtain ⟨z,hz⟩ := h
    rw [← map_sub,hz,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]; exact dvd_mul_right ..
  change _ ∣ f _ - _
  induction x using induction with
  | zero => simp [zero_pow (pow_ne_zero k p.2.ne_zero)]
  | add x y ih jh =>
    apply dvd_chain (key (addPow ..))
    rw [map_add,map_add]
    apply dvd_chain _ (dvd_sub_comm.mp (addPow ..))
    rw [add_sub_add_comm]; exact dvd_add ih jh
  | simple a x =>
    apply dvd_chain (key (pow_simple ..))
    unfold f
    rw [← map_pow,A.twistProj_simple, ← A.phi_fontProj,A.twistProj_simple,map_pow]
    exact dvd_sub_comm.mp (pow_simple ..)

lemma proj_pow (A : BandAlg (CPlus p)) (P : Page) (U : Cell)
    (x : Twist (Font p A) K) :
    (p : Twist (Font p A) K) ∣
      A.twistProj P (U.dilate p) (x^(p:ℕ)) - (A.twistProj P U x)^(p:ℕ) := by
  simpa using proj_pow_tower A P U 1 x

variable {ι : Type} [Fintype ι]

omit [NumberField K] in
lemma mem_map [NumberField K]
    {ι : Type} [Fintype ι] {R : Type} [CommRing R] (b : Module.Basis ι ℤ (𝓞 K))
    (I : Ideal R) (x : Twist R K) :
    x ∈ I.map (algebraMap _ _) ↔ ∀ i, coeff b i x ∈ I := by
  rw [← Submodule.restrictScalars_mem R,← Ideal.smul_top_eq_map]
  constructor
  · intro hx i
    have hh := Submodule.mem_map_of_mem (f := coeff b i) hx
    rw [Submodule.map_smul''] at hh
    exact (show I • _ ≤ I from _root_.Ideal.mul_le_left) hh
  · intro hx
    rw [← sum_coeff b x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx i) trivial

section
variable {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
variable (p A K) in
def hush : Ideal (Twist (Font p A) K) :=
  Ideal.map (algebraMap _ _) (Font.thick p A)

variable (x : Twist (Font p A) K)

lemma mem_hush (b : Module.Basis ι ℤ (𝓞 K)) :
    x ∈ hush p K A ↔ ∀ i, coeff b i x ∈ Font.thick p A := mem_map ..

lemma phi_hush (j : ℤ) :
    phi j x ∈ hush p K A ↔ x ∈ hush p K A := by
  simp only [mem_hush _ (RingOfIntegers.basis K),coeff_phi,Font.phi_mem_thick]

lemma p_mul_hush :
    (p : Twist (Font p A) K) * x ∈ hush p K A ↔ x ∈ hush p K A := by
  rw [← nsmul_eq_mul]
  simp only [mem_hush _ (RingOfIntegers.basis K),map_nsmul]
  exact forall_congr' fun i => by rw [nsmul_eq_mul, Font.p_mul_mem_thick]

def blot (z : Twist (Font p A) K) : Ideal (Twist (Font p A) K) :=
  hush p K A ⊔ Ideal.span {z}

variable {x} {z : Twist (Font p A) K}

lemma blot_pow (b : Module.Basis ι ℤ (𝓞 K)) (k : ℕ) :
    x ∈ blot ((p : Twist (Font p A) K)^k) ↔ ∀ i, coeff b i x ∈ Font.blur p A k := by
  rw [← mem_map,Font.blur_eq,Ideal.map_sup,Ideal.map_span,Set.image_singleton,map_pow,map_natCast]
  rfl

lemma all_blot_pow :
    (∀ k : ℕ, x ∈ blot ((p : Twist (Font p A) K)^k)) ↔ x ∈ hush p K A := by
  simp only [blot_pow (RingOfIntegers.basis K), mem_hush _ (RingOfIntegers.basis K),Font.mem_thick]
  exact forall_comm

omit [NumberField K] in
lemma mem_blot [NumberField K]
    {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
    {x z : Twist (Font p A) K} : x ∈ blot z ↔ ∃ y, x - z*y ∈ hush p K A := by
  rw [blot,Submodule.mem_sup]
  simp only [Ideal.mem_span_singleton]
  exact ⟨by rintro ⟨u,h,_,⟨y,rfl⟩,rfl⟩; exact ⟨y,by simpa⟩,
    fun ⟨y,h⟩ => ⟨_,h,_,⟨y,rfl⟩,sub_add_cancel ..⟩⟩

omit [NumberField K] in
lemma mem_blot_dvd [NumberField K]
    {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
    {x z : Twist (Font p A) K} (hx : z ∣ x) : x ∈ blot z :=
  Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr hx)

section
variable [Places K] {π : 𝓞 K} (hπ : Pin p π)
include hπ

lemma pin_mul_hush :
    inc (Font p A) π * x ∈ hush p K A ↔ x ∈ hush p K A := by
  refine ⟨fun h => (p_mul_hush _).mp ?_, fun h => Ideal.mul_mem_left _ _ h⟩
  obtain ⟨z,hz⟩ := hπ.tw_dvd_p A
  rw [hz,mul_comm _ z,mul_assoc]
  exact Ideal.mul_mem_left _ _ h

lemma pin_blot_pow :
    x ^ (p:ℕ) ∈ blot (inc (Font p A) π) ↔ x ∈ blot (inc (Font p A) π) := by
  constructor
  · intro hx
    obtain ⟨k,hk,h⟩ := hπ.tw_period A
    have hp : (p:ℕ) ≤ (p:ℕ)^k := Nat.le_self_pow hk.ne' _
    have hy := Ideal.mem_of_dvd _ (pow_dvd_pow x hp) hx
    have ht : phi k x ∈ blot (inc (Font p A) π) := by
      simpa using Submodule.sub_mem _ hy (mem_blot_dvd (h x))
    obtain ⟨y,hy⟩ := mem_blot.mp ht
    obtain ⟨y,rfl⟩ := (phi k).surjective y
    exact mem_blot.mpr ⟨y, by rw [← phi_hush _ k,map_sub,map_mul,phi_inc]; exact hy⟩
  · exact Ideal.mem_of_dvd _ (dvd_pow_self _ p.2.ne_zero)
end

variable {R : Type*} [CommRing R]

structure Hushed (f : Twist (Font p A) K →+* R) : Prop where
  surj : Function.Surjective f
  ker (x : _) : f x = 0 ↔ x ∈ hush p K A

lemma quotient_exists {T : Type} [CommRing T] (I : Ideal T) :
    ∃ (R : Type) (_ : CommRing R) (f : T →+* R), Function.Surjective f ∧ ∀ x, f x = 0 ↔ x ∈ I :=
  ⟨_,_,Ideal.Quotient.mk I,Ideal.Quotient.mk_surjective,fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

variable (p K) in
omit [NumberField K] in
lemma exists_hushed [NumberField K]
    (A : Type) [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A] :
    ∃ (R : Type) (_ : CommRing R) (f : Twist (Font p A) K →+* R), Hushed f := by
  obtain ⟨R,_,f,h₁,h₂⟩ := quotient_exists (hush p K A)
  exact ⟨_,_,f,h₁,h₂⟩

namespace Hushed
variable {f : Twist (Font p A) K →+* R} (hf : Hushed f)
include hf

lemma dvd : f z ∣ f x ↔ x ∈ blot z := by
  rw [mem_blot]
  simp only [← hf.ker,map_sub,map_mul,sub_eq_zero]
  exact ⟨by rintro ⟨u,h⟩; obtain ⟨y,rfl⟩ := hf.surj u; exact ⟨y,h⟩,fun ⟨_,h⟩ => ⟨_,h⟩⟩

lemma dvd_pow (b : Module.Basis ι ℤ (𝓞 K)) (k : ℕ) :
    (p:R)^k ∣ f x ↔ ∀ i, coeff b i x ∈ Font.blur p A k := by
  rw [← blot_pow,← hf.dvd,map_pow,map_natCast]

lemma separated (x : R) (hx : ∀ k : ℕ, (p:R)^k ∣ x) : x = 0 := by
  obtain ⟨x,rfl⟩ := hf.surj x
  rw [hf.ker,← all_blot_pow]
  simpa only [← hf.dvd,map_pow,map_natCast]

omit hf [NumberField K] in
lemma regular_of [NumberField K]
    {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
    {z : Twist (Font p A) K} {R : Type*} [CommRing R]
    {f : Twist (Font p A) K →+* R} (hf : Hushed f)
    (h : ∀ x, z*x ∈ hush p K A ↔ x ∈ hush p K A) : IsRegular (f z) := by
  have hr : IsLeftRegular (f z) := by
    rw [isLeftRegular_iff_right_eq_zero_of_mul]
    intro x; obtain ⟨x,rfl⟩ := hf.surj x
    rw [← map_mul,hf.ker,hf.ker,h]; exact id
  exact ⟨hr,fun x y h => hr (by simpa only [mul_comm] using h)⟩

lemma regular_p : IsRegular (p:R) := by simpa using hf.regular_of p_mul_hush

variable [Places K] {π : 𝓞 K} (hπ : Pin p π)

lemma regular_pin (hπ : Pin p π) : IsRegular (f (inc _ π)) :=
  hf.regular_of fun _ => pin_mul_hush hπ

include hπ

lemma reduced (x : R) : f (inc _ π) ∣ x ^ (p:ℕ) ↔ f (inc _ π) ∣ x := by
  obtain ⟨x,rfl⟩ := hf.surj x
  rw [← map_pow,hf.dvd,hf.dvd,pin_blot_pow hπ]

end Hushed
end

variable {A : BandAlg (CPlus p)} (P : Page) (U : Cell)

lemma proj_hush {x : Twist (Font p A) K} (hx : x ∈ hush p K A) :
    A.twistProj P U x ∈ hush p K A := by
  simp only [mem_hush _ (RingOfIntegers.basis K),BandAlg.coeff_twistProj] at hx ⊢
  exact fun i => Font.map_mem_thick _ (hx i)

lemma proj_blot {c : Twist (Ink p) K} {x : Twist (Font p A) K}
    (hx : x ∈ blot (base _ c)) :
    A.twistProj P U x ∈ blot (base _ c) := by
  obtain ⟨y,hy⟩ := mem_blot.mp hx
  exact mem_blot.mpr ⟨_,by rw [← A.twistProj_base_mul,← map_sub]; exact proj_hush _ _ hy⟩

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
