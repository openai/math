/-
This construction uses Jiedong Jiang's implementation of Fontaine's theta map in Mathlib.
-/
module

public import OAI.NumberTheory.Beal.Jets.FontaineBase
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import OAI.NumberTheory.Transcendence.Arith.Local.Adic

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace WittBuild

open OAI.NumberTheory.Transcendence.Arith.Local

variable (p : Nat.Primes)

local instance : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨p_mem_maximalIdeal _ _⟩

abbrev B := PreTilt (OC p) p
abbrev W := WittVector p (B p)

local instance : IsDomain (B p) :=
  PreTilt.isDomain _ _ _ valuation_integers _

open Perfection

def seq : B p ≃* Perfection (OC p) p :=
  (quotientMulEquiv p (Ideal.span {(p.val : OC p)})).symm

variable {p}

lemma seq_zero (x : B p) :
    coeffMonoidHom _ _ 0 (seq p x) = x.untilt :=
  coeff_zero_symm_quotientMulEquiv _

lemma seq_dvd {x y : Perfection (OC p) p}
    (h : ‖coeffMonoidHom _ _ 0 y‖ ≤ ‖coeffMonoidHom _ _ 0 x‖) : x ∣ y := by
  let a i : ℂ_[p] := coeffMonoidHom (OC p) p i x
  let b i : ℂ_[p] := coeffMonoidHom (OC p) p i y
  have hi i : ‖b i‖ ≤ ‖a i‖ := by
    change ‖coeffMonoidHom _ _ i y‖ ≤ ‖coeffMonoidHom _ _ i x‖
    apply le_of_pow_le_pow_left₀ (pow_ne_zero i p.prop.ne_zero) (norm_nonneg _)
    rwa [← norm_pow, ← norm_pow, coeffMonoidHom_pow_p_pow_self, coeffMonoidHom_pow_p_pow_self]
  let z i : OC p := ⟨b i / a i, by
    change ‖_‖ ≤ 1
    rw [norm_div]
    exact div_le_one_of_le₀ (hi i) (norm_nonneg _)⟩
  have hz i : z (i+1) ^ p.val = z i := by
    apply Subtype.ext
    change (b (i+1) / a (i+1)) ^ p.val = b i / a i
    rw [div_pow]
    exact congrArg₂ (· / ·)
      (congrArg Subtype.val (coeffMonoidHom_pow_p' y i))
      (congrArg Subtype.val (coeffMonoidHom_pow_p' x i))
  refine ⟨⟨z,hz⟩, extMonoid fun i => Subtype.ext ?_⟩
  change b i = a i * (b i / a i)
  by_cases ha : a i = 0
  · have : b i = 0 := by simpa [ha] using hi i
    rw [this, ha, zero_mul]
  · rw [mul_div_cancel₀ _ ha]

lemma dvd_of_untilt {x y : B p} (h : ‖y.untilt‖ ≤ ‖x.untilt‖) : x ∣ y := by
  have h' : seq p x ∣ seq p y := seq_dvd (by rwa [seq_zero, seq_zero])
  simpa using map_dvd (seq p).symm h'

lemma surj_untilt (z : OC p) : ∃ x : B p, x.untilt = z := by
  have H (x : OC p) : ∃ y, y ^ p.val = x := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[p]) p.prop.pos
    exact ⟨⟨a, show ‖a‖ ≤ 1 from le_of_pow_le_pow_left₀ p.prop.ne_zero zero_le_one
      (by rw [one_pow, ← norm_pow, ha]; exact x.property)⟩, Subtype.ext ha⟩
  choose f hf using H
  let y : Perfection (OC p) p := ⟨fun i => f^[i] z, fun i => by
    dsimp only
    rw [Function.iterate_succ_apply', hf]⟩
  obtain ⟨x, hx⟩ := (seq p).surjective y
  exact ⟨x, by rw [← seq_zero, hx]; rfl⟩

lemma adic_dvd {R} [CommRing R] (c : R) [IsAdicComplete (Ideal.span {c}) R]
    (N : Ideal R) {x} (hx : x ∈ N)
    (h : ∀ y ∈ N, ∃ a, ∃ z ∈ N, y - a * x = c * z)
    (y) (hy : y ∈ N) : x ∣ y := by
  let f : R →ₗ[R] N := LinearMap.toSpanSingleton R N ⟨x, hx⟩
  have : IsHausdorff (Ideal.span {c}) N := by
    refine AdicCompletion.of_injective_iff.mp (fun a b hab => N.injective_subtype ?_)
    apply AdicCompletion.of_injective (Ideal.span {c})
    rw [← AdicCompletion.map_of, ← AdicCompletion.map_of, hab]
  have hs : Function.Surjective f := by
    apply surjective_of_mkQ_comp_surjective (I := Ideal.span {c})
    intro q
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨a, z, hz, he⟩ := h t t.property
    refine ⟨a, Eq.symm ((Submodule.Quotient.eq _ (y := f a)).mpr ?_)⟩
    rw [show t - f a = c • (⟨z, hz⟩ : N) from Subtype.ext he]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  obtain ⟨a, ha⟩ := hs ⟨y, hy⟩
  exact ⟨a, (show y = a * x from congrArg Subtype.val ha.symm).trans (mul_comm ..)⟩

open WittVector

def θ (p : Nat.Primes) : W p →+* ℂ_[p] :=
  (algebraMap (OC p) _).comp (fontaineTheta (OC p) p)

lemma norm_le (x : W p) : ‖θ p x‖ ≤ 1 :=
  (fontaineTheta (OC p) p x).property

lemma θ_t (x : B p) : θ p (WittVector.teichmuller p x) = x.untilt :=
  congrArg Subtype.val (fontaineTheta_teichmuller x)

lemma diff (x : W p) :
    ‖θ p x - ((constantCoeff x).untilt : ℂ_[p])‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  have h : (p.val : OC p) ∣ fontaineTheta (OC p) p x - (constantCoeff x).untilt := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, mk_fontaineTheta,
      PreTilt.mk_untilt_eq_coeff_zero, constantCoeff_apply, sub_self]
  exact dvd_iff_norm_le.mp h

lemma unit {x : W p} (hx : ‖θ p x‖ = 1) : IsUnit x := by
  have h : ‖(constantCoeff x).untilt‖ = 1 := by
    have hd := (diff x).trans_lt ((norm_p_lt_one _ _).trans_eq hx.symm)
    have := Fontaine.norm_sub_of_lt hd
    rw [sub_sub_cancel, hx] at this
    exact this
  have h₀ : IsUnit (constantCoeff x) := isUnit_iff_dvd_one.mpr
    (dvd_of_untilt (by rw [h, map_one]; exact (1 : OC p).property))
  exact (mkUnit (A := x) (a := h₀.unit) rfl).isUnit

lemma ker {u : B p} (hu : (u.untilt : ℂ_[p]) = p.val)
    (x : W p) (hx : θ p x = 0) :
    p.val - WittVector.teichmuller p u ∣ x := by
  let ξ : W p := p.val - WittVector.teichmuller p u
  have hξ : θ p ξ = 0 := by simp [ξ, θ_t, hu]
  refine adic_dvd (p.val : W p) (RingHom.ker (θ p)) hξ ?_ x hx
  intro y hy
  change θ p y = 0 at hy
  obtain ⟨a,ha⟩ : u ∣ constantCoeff y := by
    apply dvd_of_untilt
    have := diff y
    rw [hy, zero_sub, norm_neg, ← hu] at this
    exact this
  obtain ⟨z,hz⟩ : (p.val : W p) ∣ y - -(WittVector.teichmuller p a) * ξ := by
    rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker]
    unfold ξ
    rw [map_sub, map_mul, map_sub, map_neg, map_natCast, CharP.cast_eq_zero, ha]
    simp [mul_comm]
  refine ⟨_, z, ?_, hz⟩
  have := congrArg (θ p) hz.symm
  rw [map_mul, map_natCast, map_sub, hy, map_mul, hξ, mul_zero, sub_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (norm_ne_zero_iff.mp (Fontaine.normP_pos p).ne')

variable (p)

abbrev φ (s) := iterateFrobeniusEquiv (B p) p s

def Φ (s : ℕ) : W p ≃+* W p :=
  RingEquiv.ofBijective (WittVector.map (φ p s).toRingHom)
    ⟨map_injective _ (φ p s).injective, map_surjective _ (φ p s).surjective⟩

abbrev t : B p →* W p := WittVector.teichmuller p

lemma Φ_t (s) (x) : Φ p s (t p x) = t p (φ p s x) :=
  map_teichmuller p (φ p s).toRingHom x

lemma root (s) (x) : ((φ p s).symm x) ^ (p.val ^ s) = x := by
  exact (φ p s).apply_symm_apply x

def flat (x : ℂ_[p]) : B p :=
  if h : ‖x‖ ≤ 1 then (surj_untilt (p := p) ⟨x,h⟩).choose else 0

lemma untilt_flat (x) (hx : ‖x‖ ≤ 1) :
    ((flat p x).untilt : ℂ_[p]) = x := by
  rw [flat, dite_eq_left hx]
  exact congrArg Subtype.val (surj_untilt _).choose_spec

lemma lift (m : ℕ) {S : Type} [CommRing S] (hp : (p.val : S) = 0) (c : OC p →+* S) :
    ∃ f : W p →+* WittVector p S, ∀ x ∈ MonoidHom.mrange (t p), ∃ z : OC p,
      f x = WittVector.teichmuller p (c z) ∧ θ p x = (z : ℂ_[p]) ^ (p.val ^ m) := by
  have hc : Ideal.span {(p.val : OC p)} ≤ RingHom.ker c := by
    rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
  let g := Ideal.Quotient.lift _ c hc
  let j := (g.comp (PreTilt.coeff 0)).comp (φ p m).symm.toRingHom
  refine ⟨WittVector.map j, ?_⟩
  rintro _ ⟨x,rfl⟩
  let y := (φ p m).symm x
  refine ⟨y.untilt, (map_teichmuller p j x).trans (congrArg _ ?_), (θ_t x).trans ?_⟩
  · exact congrArg g (PreTilt.mk_untilt_eq_coeff_zero y).symm
  · exact congrArg Subtype.val (show x.untilt = y.untilt ^ (p.val ^ m) from
      (congrArg PreTilt.untilt (root p m x).symm).trans (map_pow _ y _))

def model : Fontaine p where
  A := W p
  θ := θ p
  norm_le := norm_le
  unit := unit
  T := MonoidHom.mrange (t p)
  T_zero := ⟨0, by simp [t]⟩
  T_dvd := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
    unfold t at h
    rw [θ_t, θ_t] at h
    exact map_dvd (t p) (dvd_of_untilt h)
  bracket x := t p (flat p x)
  bracket_mem _ := ⟨_, rfl⟩
  bracket_spec hx := (θ_t _).trans (untilt_flat p _ hx)
  ker := ker (untilt_flat p _ (norm_p_lt_one _ _).le)
  frob := Φ p
  frob_mem := by
    rintro s _ ⟨x,rfl⟩
    refine ⟨(φ p s).symm x, (Φ p s).injective ?_⟩
    rw [Φ_t, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  frob_teich := by
    rintro s _ ⟨x,rfl⟩
    rw [Φ_t, ← map_pow]
    rfl
  lift m := lift p m
  hom_ext hp f g h := eq_of_apply_teichmuller_eq f g hp (fun x => h _ ⟨x,rfl⟩)

end WittBuild

public theorem nonempty_fontaine (p : Nat.Primes) : Nonempty (Fontaine p) :=
  ⟨WittBuild.model p⟩

end OAI.NumberTheory.Beal.Jets
