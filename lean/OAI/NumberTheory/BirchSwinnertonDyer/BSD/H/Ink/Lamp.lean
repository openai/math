module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

/-!
# Residue component for an embedding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Ink
open Twist NumberField

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (σ : K →+* CPlus p)

lemma exists_place [Places K] : ∃ v : FPlace K, ∀ x, v.abs x = ‖σ x‖ := by
  let a := (NormedField.toAbsoluteValue _).comp σ.injective
  have hn : IsNonarchimedean a := fun x y => by
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  obtain ⟨v,hv⟩ := FPlace.exists_abs a hn p (by
    change ‖σ _‖ = _
    rw [map_natCast,CPlus.norm_p])
  exact ⟨v, fun _ => by rw [hv]; rfl⟩

lemma bound_sigma (x : 𝓞 K) : ‖σ x‖ ≤ 1 := by
  let := (Places.nonempty K).some
  obtain ⟨v,hv⟩ := exists_place σ
  exact (hv x).symm.trans_le (v.abs_le_one _)

lemma div_sigma (x y : 𝓞 K) (h : ‖σ x‖ ≤ ‖σ y‖) :
    ∃ u : 𝓞 K, ‖σ u‖ = 1 ∧ y ∣ x * u := by
  by_cases hy : (y : K) = 0
  · rw [hy,map_zero,norm_zero,norm_le_zero_iff,map_eq_zero] at h
    have hx : x = 0 := Subtype.ext h
    exact ⟨1, by simp, by simp [hx]⟩
  let := (Places.nonempty K).some
  obtain ⟨v,hv⟩ := exists_place σ
  obtain ⟨z,⟨u,hu⟩,he⟩ := v.toPrime.exists_primeCompl_mul_eq_of_integer ((x : K)/y) (by
    rw [← v.val_algebraMap,LocalFld.val_le_one,← v.abs_apply,hv,map_div₀,norm_div]
    exact (div_le_one (norm_pos_iff.mpr ((map_ne_zero _).mpr hy))).mpr h)
  refine ⟨u, le_antisymm (bound_sigma σ u) ?_, z, Subtype.ext ?_⟩
  · rw [← hv, ← not_lt, v.abs_lt_one_iff_mem]; exact hu
  · change (x : K) * u = (y : K) * algebraMap _ _ z
    rw [← he, ← mul_assoc, mul_div_cancel₀ _ hy]

open WithZero in
lemma exists_maximal :
    ∃ (π : 𝓞 K) (k : ℕ), ‖σ π‖^k = (p:ℝ)⁻¹ ∧
      ∀ x : 𝓞 K, ‖σ x‖ < 1 → ‖σ x‖ ≤ ‖σ π‖ := by
  let := (Places.nonempty K).some
  obtain ⟨v,hv⟩ := exists_place σ
  obtain ⟨π,hπ⟩ := v.toPrime.intValuation_exists_uniformizer
  let val := v.toPrime.intValuation
  have hlt (x : 𝓞 K) : val x < 1 ↔ ‖σ x‖ < 1 := by
    rw [← v.val_intMap,LocalFld.val_lt_one, ← hv]; rfl
  have hle (x y : 𝓞 K) : val x ≤ val y ↔ ‖σ x‖ ≤ ‖σ y‖ := by
    rw [← v.val_intMap,← v.val_intMap,LocalFld.val_le_val, ← hv, ← hv]; rfl
  have hp : ‖σ ((p : 𝓞 K):K)‖ = (p:ℝ)⁻¹ := by simp [CPlus.norm_p]
  have hp0 : val p ≠ 0 := by
    rw [← pos_iff_ne_zero, ← map_zero val, ← not_le, hle, hp]
    simp [p.2.ne_zero]
  have hp1 : val p < 1 := by rw [hlt,hp]; exact inv_lt_one_of_one_lt₀ (p_one_lt p)
  rw [← exp_log hp0, ← exp_zero, exp_lt_exp] at hp1
  let k := (-log (val p)).toNat
  have hv : val (π^k) = val p := by
    rw [map_pow,hπ,← exp_nsmul, show k • (-1:ℤ) = log (val p) by
      rw [nsmul_eq_mul]; simp [k, hp1.le], exp_log hp0]
  refine ⟨π,k,?_, fun x hx => ?_⟩
  · rw [← hp, ← norm_pow, ← map_pow, show (π:K)^k = ((π^k:𝓞 K):K) by simp,
      le_antisymm_iff, ← hle, ← hle, hv]; simp
  · rw [← hlt] at hx
    rw [← hle,hπ]
    by_cases hx0 : val x = 0
    · rw [hx0]; exact zero_le
    rw [← exp_log hx0, ← exp_zero, exp_lt_exp] at hx
    rw [← exp_log hx0,exp_le_exp]; omega

private lemma mapS {R M N : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {I : Ideal R} (f : M →ₗ[R] N) {x y : M} (h : x ≡ y [SMOD I • (⊤ : Submodule R M)]) :
    f x ≡ f y [SMOD I • (⊤ : Submodule R N)] := by
  apply (h.map f).mono
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

lemma twist_adic : IsAdicComplete (Ideal.span {(p : Ink p)}) (Twist (Ink p) K) where
  haus' x hx := coeff_ext (RingOfIntegers.basis K) fun i => by
    rw [map_zero]
    exact IsHausdorff.haus (I := Ideal.span {(p : Ink p)}) inferInstance _ fun n =>
      by simpa only [map_zero] using mapS (coeff (RingOfIntegers.basis K) i) (hx n)
  prec' := by
    intro f hf
    let b := basis (Ink p) K
    choose y hy using fun i => IsPrecomplete.prec (I := Ideal.span {(p : Ink p)}) inferInstance
      (f := fun n => b.coord i (f n)) (fun h => mapS _ (hf h))
    refine ⟨∑ i, y i • b i, fun n => ?_⟩
    rw [← b.sum_repr (f n)]
    exact SModEq.sum fun i _ => mapS (LinearMap.toSpanSingleton _ _ (b i)) (hy i n)

lemma twist_complete : IsAdicComplete (Ideal.span {(p : Twist (Ink p) K)}) (Twist (Ink p) K) := by
  rw [← map_natCast (algebraMap (Ink p) (Twist (Ink p) K)), ← Set.image_singleton, ← Ideal.map_span,
    IsAdicComplete.map_algebraMap_iff]
  exact twist_adic

abbrev cut (p : Nat.Primes) {R : Type*} [CommRing R] : R →+* ModP R p := Ideal.Quotient.mk _

section
variable {R S : Type*} [CommRing R] [CommRing S]

lemma cut_zero (x : R) : cut p x = 0 ↔ (p : R) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def cutMap (p : Nat.Primes) (f : R →+* S) : ModP R p →+* ModP S p :=
  Ideal.quotientMap _ f (by
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_natCast,Ideal.mem_span_singleton])

lemma cutMap_cut (f : R →+* S) (x : R) :
    cutMap p f (cut p x) = cut p (f x) := rfl

lemma nonunit_of_map (f : R →+* BallRing (CPlus p)) :
    Fact (¬ IsUnit (p : R)) :=
  ⟨fun h => BallRing.p_not_unit p (A := CPlus p) |>.out (by simpa using h.map f)⟩

lemma lift_idem [IsAdicComplete (Ideal.span {(p:R)}) R] [Fact (¬ IsUnit (p:R))]
    (x : ModP R p) (hx : IsIdempotentElem x) :
    ∃ y, IsIdempotentElem y ∧ cut p y = x := by
  let X : Perfection (ModP R p) p := ⟨fun _ => x, fun _ => hx.pow_eq p.2.ne_zero⟩
  have hX : IsIdempotentElem X := Subtype.ext (funext fun _ => hx)
  exact ⟨_, hX.map _, Perfection.mk_teichmuller X⟩
end

lemma cut_finite : Finite (ModP (𝓞 K) p) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [p.2.ne_zero])

lemma period {R : Type*} [Monoid R] [Finite R] (p : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : R, (x^(p^k))^(p^k) = x^(p^k) := by
  obtain ⟨i,j,hij,h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => fun x : R => x^(p^(2^i)))
  wlog hij' : i < j generalizing i j
  · exact this j i hij.symm h.symm (by omega)
  have hh : 2^i*2 ≤ (2:ℕ)^j := by rw [← pow_succ]; gcongr; omega
  have : 0 < (2:ℕ)^i := by positivity
  let k := 2^j - 2^i
  let l := k - 2^i
  refine ⟨k, by omega, fun x => ?_⟩
  rw [← pow_mul,← pow_add,show k+k=2^j+l by omega, show k=2^i+l by omega]
  rw [pow_add,pow_mul, pow_add,pow_mul, show x^(p^(2^i))=_ from congrFun h x]

lemma lift_fixed {k : ℕ} (hk : 0 < k) (x : ModP (BallRing (CPlus p)) p)
    (hx : x^((p:ℕ)^k) = x) :
    ∃ y : Ink p, y^((p:ℕ)^k) = y ∧ cut p (Font.ghostPlus 0 y) = x := by
  let m := (p:ℕ)^(k-1)
  let f (n : ℕ) := x^(m^n)
  have hm : m * p = (p:ℕ)^k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  obtain ⟨t,ht⟩ := Tilt.stage_surj f (fun n => by
    unfold f; rw [← pow_mul,pow_succ,mul_assoc,hm,pow_mul',hx])
  have ht' : t ^ ((p:ℕ)^k) = t :=
    Tilt.ext fun n => by rw [map_pow,ht]; unfold f; rw [← pow_mul,pow_mul',hx]
  refine ⟨Font.teich t, by rw [← map_pow,ht'], ?_⟩
  have hh : Font.ghostPlus 0 (Font.teich t) = Tilt.sharpPlus t :=
    Subtype.ext (by change Font.ghost 0 _ = Tilt.sharp t; rw [Font.ghost_teich,Tilt.phi_zero])
  rw [hh, cut, Tilt.mk_sharpPlus, ht]; simp [f]

lemma eval_bound (j : ℤ) (x : Twist (Ink p) K) : ‖eval j σ x‖ ≤ 1 := by
  induction x using induction with
  | zero => simp
  | add _ _ h h' =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')
  | simple y x =>
    rw [eval_smul,eval_inc,Algebra.algebraMap_self_apply,norm_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (Font.norm_ghost_le ..)) (bound_sigma σ _)

def evalBall : Twist (Ink p) K →+* BallRing (CPlus p) :=
  (eval 0 σ).codRestrict _ (eval_bound σ 0)

lemma evalBall_left (x : Ink p) : evalBall σ (algebraMap _ _ x) = Font.ghostPlus 0 x :=
  Subtype.ext (eval_left ..)

lemma projector {R S ι : Type*} [CommRing R] [CommRing S] [Finite ι]
    (q : ℕ) (hq : 1 < q) (f : R →+* S) (x : ι → R) (hx : ∀ i, x i ^ q = x i)
    (hf : ∀ i, f (x i) = 0) :
    ∃ e, IsIdempotentElem e ∧ f e = 1 ∧ ∀ i, e * x i = 0 := by
  let := Fintype.ofFinite ι
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' hq
  let r i := 1 - x i ^ (q+1)
  have hr (i) : r i * x i = 0 := by rw [sub_mul,one_mul, ← pow_succ,hx,sub_self]
  refine ⟨∏ i, r i, ?_, by simp [r,hf], fun i => ?_⟩
  · rw [IsIdempotentElem, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change r i * (1 - _) = r i
    rw [mul_sub,pow_succ', ← mul_assoc,hr,zero_mul,sub_zero,mul_one]
  · obtain ⟨y,hy⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
    rw [hy,mul_right_comm,hr,zero_mul]

structure Light (e : Twist (Ink p) K) : Prop where
  idem : IsIdempotentElem e
  lit : eval 0 σ e = 1
  res (x : 𝓞 K) : ∃ (q : ℕ) (y : Ink p),
    0 < q ∧ ‖σ ((x-x^q : 𝓞 K):K)‖ < 1 ∧
    (p : Twist (Ink p) K) ∣ e * (inc _ (x^q) - algebraMap _ _ y)

lemma eval_small {x : Twist (Ink p) K} (h : (p : Twist (Ink p) K) ∣ x) :
    ‖eval 0 σ x‖ < 1 := by
  obtain ⟨y,rfl⟩ := h
  rw [map_mul,map_natCast,norm_mul,CPlus.norm_p]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (p_pos p).le) (eval_bound σ 0 y)).trans_lt
    (inv_lt_one_of_one_lt₀ (p_one_lt p))

lemma exists_light : ∃ e, Light σ e := by
  have := cut_finite (p := p) (K := K)
  have := nonunit_of_map (evalBall σ)
  have := twist_complete (p := p) (K := K)
  obtain ⟨k,hk,h⟩ := period (R := ModP (𝓞 K) p) p
  let q := (p:ℕ)^k
  have hq : 1 < q := one_lt_pow₀ p.2.one_lt hk.ne'
  let z (i : ModP (𝓞 K) p) := cutMap p (inc (Ink p)) (i^q)
  have hz (i) : z i ^ q = z i := by rw [← map_pow,h]
  let f := cutMap p (evalBall σ)
  choose y hy heval using fun i => lift_fixed hk (f (z i)) (by rw [← map_pow,hz])
  let d i := z i - cut p (algebraMap _ _ (y i))
  have hd (i) : d i ^ q = d i := by
    rw [sub_pow_char_pow,hz,← map_pow,← map_pow,hy]
  have hf (i) : f (d i) = 0 := by
    rw [map_sub,cutMap_cut,evalBall_left,heval,sub_self]
  obtain ⟨u,hu,hfu,hd⟩ := projector q hq f d hd hf
  obtain ⟨e,he,rfl⟩ := lift_idem u hu
  refine ⟨e,he,?_,fun x => ⟨q,y (cut p x), by omega, ?_, ?_⟩⟩
  · apply (IsIdempotentElem.iff_eq_zero_or_one.mp (he.map _)).resolve_left
    intro h0
    have h0' : evalBall σ e = 0 := Subtype.ext h0
    rw [cutMap_cut,h0',map_zero] at hfu
    exact zero_ne_one hfu
  · have hh : cut p (inc (Ink p) x) ^ q = z (cut p x) := by unfold z; rw [map_pow,cutMap_cut]
    have ht := eval_small σ (x := inc _ (x - x^q)^q) (by
      rw [← cut_zero,map_pow,map_sub,map_pow,map_sub,map_pow,sub_pow_char_pow,hh,hz,sub_self])
    rw [map_pow,eval_inc,Algebra.algebraMap_self_apply,norm_pow] at ht
    exact lt_of_not_ge fun h' => ht.not_ge (one_le_pow₀ h')
  · rw [← cut_zero,map_mul,map_sub,← cutMap_cut,map_pow]; exact hd _

def lamp : Twist (Ink p) K := (exists_light σ).choose

lemma light : Light σ (lamp σ) := (exists_light σ).choose_spec

lemma norm_one_of_close {x y : CPlus p} (hx : ‖x‖ = 1) (h : ‖x-y‖ < 1) : ‖y‖ = 1 := by
  rw [norm_sub_rev, ← hx] at h
  rw [← sub_add_cancel y x,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne,
    max_eq_right h.le, hx]

variable {R : Type*} [CommRing R]

/-- A quotient of the residue component modulo p. -/
structure Lit (f : Twist (Ink p) K →+* R) : Prop where
  lamp : f (lamp σ) = 1
  p : f p = 0
  surj : Function.Surjective f

namespace Lit
variable {σ} {f : Twist (Ink p) K →+* R} (h : Lit σ f)
include h

lemma eq_zero {x : Twist (Ink p) K} (hx : (p : Twist (Ink p) K) ∣ Ink.lamp σ * x) :
    f x = 0 := by
  have := map_dvd f hx
  rw [h.p,map_mul,h.lamp,one_mul,zero_dvd_iff] at this; exact this

lemma unit (x : 𝓞 K) (hx : ‖σ x‖ = 1) : IsUnit (f (inc _ x)) := by
  obtain ⟨q,y,hq,_,hy⟩ := (light σ).res x
  have he := eval_small σ hy
  rw [map_mul,(light σ).lit,one_mul,map_sub,map_pow,map_pow,eval_inc,eval_left,
    Algebra.algebraMap_self_apply] at he
  have hu : IsUnit y := (unit_iff_ghost _ 0).mpr
    (norm_one_of_close (by rw [norm_pow,hx,one_pow]) he)
  have hh := h.eq_zero hy
  rw [map_sub,sub_eq_zero,map_pow,map_pow] at hh
  rw [← isUnit_pow_iff hq.ne',hh]
  exact (hu.map _).map _

lemma dvd (x y : 𝓞 K) (hy : ‖σ y‖ ≤ ‖σ x‖) :
    f (inc _ x) ∣ f (inc _ y) := by
  obtain ⟨u,hu,h⟩ := div_sigma σ y x hy
  rename_i hl
  rw [← (hl.unit u hu).dvd_mul_right,← map_mul,← map_mul]
  exact map_dvd _ (map_dvd _ h)

lemma zero (x : 𝓞 K) (hx : ‖σ x‖ ≤ (p:ℝ)⁻¹) :
    f (inc _ x) = 0 := by
  have := h.dvd p x (by simpa [CPlus.norm_p])
  rw [map_natCast,h.p,zero_dvd_iff] at this; exact this

variable {π : 𝓞 K} (hπ : ∀ x : 𝓞 K, ‖σ x‖ < 1 → ‖σ x‖ ≤ ‖σ π‖)
include hπ

lemma step (x : R) : ∃ y : Ink p, f (inc _ π) ∣ x - f (algebraMap _ _ y) := by
  obtain ⟨x,rfl⟩ := h.surj x
  induction x using induction with
  | zero => exact ⟨0,by simp⟩
  | add _ _ ih jh =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := jh
    exact ⟨y+z, by rw [map_add,map_add,map_add,add_sub_add_comm]; exact dvd_add hy hz⟩
  | simple a x =>
    obtain ⟨q,y,_,hq,hy⟩ := (light σ).res x
    have hh := h.eq_zero hy
    rw [map_sub,sub_eq_zero] at hh
    refine ⟨a*y, ?_⟩
    rw [smul_eq,map_mul,map_mul,map_mul, ← mul_sub,← hh,← map_sub,← map_sub]
    exact dvd_mul_of_dvd_right (h.dvd _ _ (hπ _ hq)) _

lemma iter {t : Ink p} (ht : f (inc _ π) = f (algebraMap _ _ t)) (n : ℕ) (x : R) :
    ∃ y : Ink p, f (inc _ π)^n ∣ x - f (algebraMap _ _ y) := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨y,z,hy⟩ := h.step hπ x
    obtain ⟨u,hu⟩ := ih z
    exact ⟨y+t*u, by
      rw [pow_succ',map_add,map_add,sub_add_eq_sub_sub,hy,map_mul,map_mul,← ht,← mul_sub]
      exact mul_dvd_mul_left _ hu⟩

end Lit
end Ink
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
