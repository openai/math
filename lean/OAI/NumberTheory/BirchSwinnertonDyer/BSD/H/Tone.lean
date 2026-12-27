module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Xi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Beta
public import Mathlib.NumberTheory.RamificationInertia.Valuation

/-!
# Scalar tones for unramified branches
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Ink
open Twist NumberField

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (σ : K →+* CPlus p)


/-- Discrete norm criterion at an embedding. -/
def Unram : Prop :=
  ∀ x : 𝓞 K, ‖σ x‖ < 1 → ‖σ x‖ ≤ (p:ℝ)⁻¹

variable {σ}

private lemma quo (p : Nat.Primes) {T : Type} [CommRing T] [Algebra (Ink p) T]
    (a b : T) :
    ∃ (R : Type) (_ : CommRing R) (f : T →+* R),
      Function.Surjective f ∧ ∀ x, f x = 0 ↔ x ∈ pair p a b :=
  ⟨_,_,Ideal.Quotient.mk (Ideal.span {a} ⊔ Ideal.span {b}),Ideal.Quotient.mk_surjective,
    fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

lemma Unram.scalar_mod (h : Unram σ) (x : Twist (Ink p) K) :
    ∃ y : Ink p, x - algebraMap _ _ y ∈ pair p (1-lamp σ) p := by
  obtain ⟨R,_,f,hs,hz⟩ := quo p (1-lamp σ) p
  have hf : Lit σ f :=
    ⟨by
      have := (hz _).mpr (left_mem_pair dvd_rfl)
      rw [map_sub,map_one,sub_eq_zero] at this; exact this.symm,
      (hz _).mpr (right_mem_pair dvd_rfl),hs⟩
  obtain ⟨y,hy⟩ := hf.step (π := p) (by simpa [Unram,CPlus.norm_p] using h) (f x)
  rw [map_natCast,hf.p,zero_dvd_iff,← map_sub,hz] at hy
  exact ⟨y,hy⟩

lemma Unram.scalar (h : Unram σ) (x : Twist (Ink p) K) :
    ∃ y : Ink p, x * lamp σ = y • lamp σ := by
  let N := (Algebra.linearMap (Ink p) (Twist (Ink p) K)).range ⊔
    (Ideal.span {1-lamp σ}).restrictScalars (Ink p)
  have hN : ⊤ ≤ N := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : Ink p)}))
    intro u _
    obtain ⟨y,hy⟩ := h.scalar_mod u
    obtain ⟨z,t,he⟩ := mem_pair.mp hy
    rw [sub_sub,sub_eq_iff_eq_add',← map_natCast (algebraMap (Ink p) (Twist (Ink p) K)),
      ← smul_eq] at he
    rw [he]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (show _ ∈ LinearMap.range _ from ⟨y,rfl⟩)
      (show _ ∈ (Ideal.span _).restrictScalars (Ink p) from
        Ideal.mem_span_singleton.mpr (dvd_mul_right ..)))
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr dvd_rfl) trivial)
  obtain ⟨_,⟨y,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp (hN (show x ∈ _ from trivial))
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hz
  exact ⟨y,by rw [add_mul,mul_right_comm _ z, sub_mul,one_mul,(light σ).idem.eq,sub_self,
    zero_mul,add_zero,smul_eq,Algebra.linearMap_apply]⟩

variable (σ)

lemma tone_exists (h : Unram σ) :
    ∃ t : 𝓞 K →+* Ink p, ∀ x, t x • lamp σ = inc _ x * lamp σ := by
  choose f hf using fun x : 𝓞 K => h.scalar (inc _ x)
  have hn : lamp σ ≠ 0 := fun hh =>
    one_ne_zero ((light σ).lit.symm.trans (by rw [hh,map_zero]))
  have inj := smul_left_injective (Ink p) hn
  exact ⟨{
    toFun := f
    map_zero' := inj (by beta_reduce; rw [← hf,map_zero,zero_mul,zero_smul])
    map_one' := inj (by beta_reduce; rw [← hf,map_one,one_mul,one_smul])
    map_add' := fun x y => inj (by beta_reduce; rw [← hf,map_add,add_mul,hf,hf,add_smul])
    map_mul' := fun x y => inj (by
      beta_reduce; rw [← hf,map_mul,mul_assoc,hf y,mul_smul_comm,hf,smul_smul,mul_comm])
  }, fun x => (hf x).symm⟩

def tone (h : Unram σ) : 𝓞 K →+* Ink p := (tone_exists σ h).choose

variable {σ}

lemma tone_lamp (h : Unram σ) (x) : tone σ h x • lamp σ = inc _ x * lamp σ :=
  (tone_exists σ h).choose_spec x

@[simp] lemma ghost_tone (h : Unram σ) (x : 𝓞 K) :
    Font.ghost 0 (tone σ h x) = σ x := by
  have := congrArg (eval 0 σ) (tone_lamp h x)
  rwa [eval_smul,map_mul,eval_inc,Algebra.algebraMap_self_apply,(light σ).lit,mul_one,mul_one] at this

lemma tone_unique (h : Unram σ) (t : 𝓞 K →+* Ink p)
    (ht : ∀ x : 𝓞 K, ‖σ x - Font.ghost 0 (t x)‖ < 1) (x : 𝓞 K) :
    t x = tone σ h x := by
  let f := Twist.lift (RingHom.id _) t
  have hh (y : Twist (Ink p) K) : ‖eval 0 σ y - Font.ghost 0 (f y)‖ < 1 := by
    induction y using induction with
    | zero => simp
    | add _ _ ih jh =>
      rw [map_add,map_add,map_add,add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ih jh)
    | simple a x =>
      rw [eval_smul,eval_inc,Algebra.algebraMap_self_apply,lift_smul,lift_inc,RingHom.id_apply,
        map_mul,← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Font.norm_ghost_le ..)).trans_lt (ht x)
  have hu : IsUnit (f (lamp σ)) :=
    (unit_iff_ghost _ 0).mpr (norm_one_of_close (by rw [(light σ).lit,norm_one]) (hh _))
  have he := congrArg f (tone_lamp h x).symm
  rw [map_mul,lift_inc,lift_smul,RingHom.id_apply] at he
  exact hu.mul_right_cancel he

lemma phi_tone {τ : K →+* CPlus p} (h : Unram σ) (h' : Unram τ) (k : ℕ)
    (hf : ∀ x : 𝓞 K, ‖τ x - σ x ^ ((p:ℕ)^k)‖ < 1) (x : 𝓞 K) :
    Font.phi k (tone σ h x) = tone τ h' x := by
  refine tone_unique h' ((Font.phi k).toRingHom.comp _) (fun y => ?_) x
  change ‖τ y - Font.ghost 0 (Font.phi k (tone σ h y))‖ < 1
  obtain ⟨z,hz⟩ : (p:Ink p) ∣ tone σ h y ^ ((p:ℕ)^k) - Font.phi k (tone σ h y) := by
    rw [← Font.lead_zero,map_sub,map_pow,Font.lead_phi,Tilt.phi_nat,sub_self]
  replace hz := congrArg (Font.ghost 0) hz
  rw [map_sub,map_pow,ghost_tone,map_mul,map_natCast] at hz
  rw [← sub_add_sub_cancel (τ y) (σ y ^ ((p:ℕ)^k)),hz]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  refine max_lt (hf y) ?_
  rw [norm_mul,CPlus.norm_p]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (p_pos p).le) (Font.norm_ghost_le ..)).trans_lt
    (inv_lt_one_of_one_lt₀ (p_one_lt p))

end Ink

namespace Twist

open Ink NumberField

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {A : Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
  {σ τ : K →+* CPlus p} (h : Unram σ) (h' : Unram τ)

def unscrew : Twist (Font p A) K →+* Font p A :=
  lift (RingHom.id _) ((algebraMap _ _).comp (tone σ h))

variable (x : Twist (Font p A) K)

lemma unscrew_inc (a : 𝓞 K) :
    unscrew h (inc (Font p A) a) = algebraMap _ _ (tone σ h a) :=
  lift_inc ..

lemma unscrew_left (a : Font p A) :
    unscrew h (algebraMap _ _ a) = a := lift_left ..

lemma unscrew_smul (a : Font p A) :
    unscrew h (a • x) = a * unscrew h x := lift_smul ..

lemma unscrew_ink_smul (a : Ink p) :
    unscrew h (a • x) = a • unscrew h x := by
  rw [← algebraMap_smul (Font p A),unscrew_smul,← Algebra.smul_def]

def unscrewLinear : Twist (Font p A) K →ₗ[Ink p] Font p A where
  __ := unscrew h
  map_smul' _ _ := unscrew_ink_smul ..

lemma unscrew_base (y : Twist (Ink p) K) :
    unscrew h (base (Font p A) y) = algebraMap _ _ (unscrew h y) := by
  induction y using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih,jh]
  | simple a y =>
    rw [base_smul,base_inc,unscrew_ink_smul,unscrew_inc,unscrew_smul,unscrew_inc,
      Algebra.algebraMap_self_apply,map_mul,← Algebra.smul_def]

lemma unscrew_linear {B : Type} [NormedCommRing B] [WNice B]
    [NormedAlgebra (CPlus p) B] [FontFrame p B] (f : Font p A →ₗ[Ink p] Font p B) :
    unscrew h (mapLinear f x) = f (unscrew h x) := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih,jh]
  | simple a x =>
    rw [mapLinear_simple,unscrew_smul,unscrew_inc,unscrew_smul,unscrew_inc,mul_comm a,
      ← Algebra.smul_def,mul_comm,← Algebra.smul_def,map_smul]

lemma ghost_unscrew :
    Font.ghost 0 (unscrew h x) = eval 0 σ x := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih,jh]
  | simple a x =>
    rw [unscrew_smul,unscrew_inc,map_mul,Font.ghost_algebraMap,ghost_tone,eval_smul,eval_inc]

lemma unscrew_lamp :
    unscrew h x • base (Font p A) (lamp σ) = x * base (Font p A) (lamp σ) := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => rw [map_add,add_smul,ih,jh,add_mul]
  | simple a x =>
    rw [unscrew_smul,unscrew_inc,mul_smul,algebraMap_smul,← base_smul,tone_lamp,map_mul,
      base_inc,smul_mul_assoc]

lemma tag_compl_lamp (m : ℕ) : Tag 0 σ m (1-lamp σ) := by
  have h1 : Tag 0 σ 1 (1-lamp σ) := by rw [Tag.one_order,map_sub,map_one,(light σ).lit,sub_self]
  rcases eq_or_ne m 0 with rfl|hm
  · exact Tag.zero_order
  simpa only [one_mul,(light σ).idem.one_sub.pow_eq hm] using h1.pow m

lemma tag_unscrew (m : ℕ) :
    Tag 0 σ m x ↔ algebraMap _ _ (xi p 0)^m ∣ unscrew h x := by
  constructor
  · intro hx
    apply dvd_trans _ (map_dvd _ hx)
    rw [map_pow]
    apply pow_dvd_pow_of_dvd
    rw [algebraMap_xi_dvd,ghost_unscrew,eval_base,eval_beta,map_zero]
  · rintro ⟨y,hy⟩
    have hx : Tag 0 σ m (x * base _ (lamp σ)) := by
      rw [← unscrew_lamp h,hy,smul_eq,map_mul,map_pow,mul_assoc]
      apply Tag.mul_right
      rw [Tag]
      apply pow_dvd_pow_of_dvd
      rw [base_beta_dvd,eval_left,Font.ghost_algebraMap,ghost_xi,map_zero]
    simpa [mul_sub] using hx.add (((tag_compl_lamp m (σ := σ)).base).mul_left x)

lemma unscrew_phi (i : ℤ)
    (hf : ∀ y, Font.phi i (tone σ h y) = tone τ h' y) :
    unscrew h' (phi i x) = Font.phi i (unscrew h x) := by
  induction x using induction with
  | zero => simp
  | add _ _ ih jh => simp [ih,jh]
  | simple a x =>
    rw [phi_smul,phi_inc,unscrew_smul,unscrew_inc,unscrew_smul,unscrew_inc,map_mul,
      Font.phi_algebraMap,hf]

variable {x} {m : ℕ}

lemma Tag.unscrew (hx : Tag 0 σ m x) :
    algebraMap _ _ (xi p 0)^m ∣ Twist.unscrew h x := (tag_unscrew ..).mp hx

lemma Tag.shift (i : ℤ)
    (hf : ∀ y, Font.phi i (tone σ h y) = tone τ h' y)
    (hx : Tag 0 σ m x) :
    algebraMap _ _ (xi p (-i))^m ∣ Twist.unscrew h' (Twist.phi i x) := by
  have := map_dvd (Font.phi i) (hx.unscrew h)
  rwa [map_pow,Font.phi_algebraMap,phi_xi,zero_sub,← unscrew_phi h h' _ _ hf] at this

lemma deep_eval {j : ℤ} (hj : j < 0)
    (hx : algebraMap _ _ (xi p j)^m ∣ unscrew h x) :
    Deep (m * Real.log p) (eval 0 σ x) := by
  obtain ⟨y,hy⟩ := hx
  rw [← ghost_unscrew h,hy,map_mul,map_pow,Font.ghost_algebraMap,← map_pow,
    ← Algebra.smul_def,Deep,norm_smul,norm_pow,norm_ghost_xi p hj,← mul_neg,Real.exp_nat_mul]
  exact mul_le_of_le_one_right (by positivity) (Font.norm_ghost_le ..)

end Twist

namespace Ink
open NumberField

variable {K : Type} [Field K] [NumberField K] {F : Type} [Field F] [NumberField F] [Places F]
  (v : FPlace F) (h : v.ramificationIdx ℚ = 1)
open WithZero in
include h in
lemma embed_bound (x : F) (hx : ‖CPlus.embed v x‖ < 1) :
    ‖CPlus.embed v x‖ ≤ (v.p:ℝ)⁻¹ := by
  have hv := (v.below ℚ).toPrime.valuation_liesOver F v.toPrime (v.p : ℚ)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (v.below ℚ).toPrime.ne_bot,
    show v.toPrime.asIdeal.ramificationIdx (𝓞 ℚ) = 1 from h,pow_one,
    map_natCast (algebraMap ℚ F),← v.val_algebraMap,v.below_rat,← FPlace.val_algebraMap,map_natCast] at hv
  have hp := hv.symm.trans (LocalFld.val_padic_p v.p)
  rw [CPlus.norm_embed,← LocalFld.val_lt_one] at hx
  rw [CPlus.norm_embed,← v.abs_p,v.abs_apply,← LocalFld.val_le_val,hp]
  generalize LocalFld.val v.Completion _ = y at hx ⊢
  rcases eq_or_ne y 0 with rfl|hy
  · exact zero_le
  rw [← exp_log hy, ← exp_zero,exp_lt_exp] at hx
  rw [← exp_log hy,exp_le_exp]; omega

include h in
lemma embed_comp (g : K →ₐ[ℚ] F) : Unram ((CPlus.embed v).comp g.toRingHom) :=
  fun _ hx => embed_bound v h _ hx

variable [IsGalois ℚ F]

lemma frob_embed_bound (y : 𝓞 F) :
    ‖CPlus.embed v ((v.frobOver ℚ) y) - (CPlus.embed v y)^(v.p:ℕ)‖ < 1 := by
  have hs : (v.frobOver ℚ) • y - y^(v.below ℚ).q ∈ v.asIdeal := by
    rw [FPlace.q_eq,FPlace.asIdeal_below,Ideal.absNorm_apply]
    exact v.frobOver_spec ℚ y
  rw [← v.abs_lt_one_iff_mem,v.below_rat] at hs
  rw [← map_pow,← map_sub,CPlus.norm_embed]; exact hs

lemma phi_tone_embed {g g' : K →ₐ[ℚ] F} (k : ℕ)
    (hg : ∀ x, (v.frobOver ℚ ^ k) (g x) = g' x) (x : 𝓞 K) :
    Font.phi k (tone _ (embed_comp v h g) x) = tone _ (embed_comp v h g') x := by
  induction k generalizing g' with
  | zero =>
    rw [pow_zero] at hg
    have he : g = g' := AlgHom.ext hg
    simp [he]
  | succ k ih =>
    let g₁ := (v.frobOver ℚ ^ k).toAlgHom.comp g
    rw [Nat.cast_succ,add_comm,Font.phi_add,ih (g' := g₁) (fun _ => rfl)]
    refine phi_tone (embed_comp v h g₁) (embed_comp v h g') 1 (fun y => ?_) x
    rw [pow_one]
    change ‖CPlus.embed v (g' _) - _‖ < 1
    rw [← hg,pow_succ']
    exact frob_embed_bound v ⟨g₁ y,IsIntegral.map g₁ (show IsIntegral ℤ (y:K) from y.property)⟩

end Ink
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
