module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Primitive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Upgrade
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Petersson

/-!
# Upgrade Honda congruences

At `p∤N`, the oldspace coming from Γ₁(N) is `U`-stable with
`U` injective. This contains the defect `g = T f − c • f`.
Consider the sequence `(U/p)^r g`:
* bounded in Petersson sup norm since `U/p` nonexpanding;
* coefficients have bounded denominators (for fixed index;
  p-integrality input, away from p via a period module);
* hence finite range, so periodic, which contradicts contraction
  unless `g` is zero.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda

open Hecke Auto UpperHalfPlane CongruenceSubgroup Filter
open scoped ModularForm MatrixGroups Manifold Topology

variable {p : Nat.Primes} {N : ℕ} {f : ℍ → ℂ}

section old
variable [NeZero N]

def base (N : ℕ) := IsCuspForm.submodule (Gamma1 N) 2
def old (N : ℕ) (p : Nat.Primes) := base N ⊔ (base N).map (V p)

lemma old_level (N : ℕ) [NeZero N] (p : Nat.Primes) :
    ∃ M, M ≠ 0 ∧ old N p ≤ IsCuspForm.submodule (Gamma M) 2 := by
  obtain ⟨L,hL,le⟩ := (Gamma_is_cong_sub N).conjGL (vMat p).gl
  refine ⟨L*N,mul_ne_zero hL (NeZero.ne _),sup_le ?_ ?_⟩
  · intro f hf
    exact IsCuspForm.mono hf ((gamma_mono (dvd_mul_left ..)).trans (gamma_le_gamma1 N))
  · rintro - ⟨f,(hf : IsCuspForm _ _ _),rfl⟩
    have hi := ((hf.mono (gamma_le_gamma1 N)).invariant.slash_rat (vMat p))
    exact ⟨⟨hf.controlled.heckeV _, hi.mono ((gamma_mono (dvd_mul_right ..)).trans le)⟩,
      hf.vanishing.heckeV _⟩

instance : FiniteDimensional ℂ (old N p) := by
  obtain ⟨M,hM,le⟩ := old_level N p
  let : NeZero M := ⟨hM⟩
  have := IsCuspForm.finite_two M
  exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

omit [NeZero N] in
lemma slash_base (hf : IsCuspForm (Gamma1 N) 2 f) {γ : SL(2,ℤ)} (hg : γ ∈ Gamma0 N) :
    IsCuspForm (Gamma1 N) 2 (f ∣[(2:ℤ)] γ) := by
  refine ⟨⟨hf.controlled.slash _ _, fun δ hd => hf.invariant.slash_fix ?_⟩,fun δ => ?_⟩
  · let g : Gamma0 N := ⟨γ,hg⟩
    have hd' : (⟨δ,Gamma1_in_Gamma0 N hd⟩ : Gamma0 N) ∈ Gamma1' N :=
      (Gamma1_to_Gamma0_mem _).mpr ((Gamma1_mem _ _).mp hd)
    have nn : (Gamma1' N).Normal := (Gamma0Map N).normal_ker
    exact (Gamma1_mem _ _).mpr ((Gamma1_to_Gamma0_mem _).mp (nn.conj_mem _ hd' g))
  · rw [← SlashAction.slash_mul]
    exact hf.vanishing _

lemma old_image (h : ¬ p.val ∣ N) :
    (old N p).map (U p) = old N p := by
  have le : base N ≤ (old N p).map (U p) := by
    intro f (hf : IsCuspForm _ _ _)
    have hf' : V p f ∈ old N p :=
      (le_sup_right : (base N).map (V p) ≤ old N p) ⟨_,hf,rfl⟩
    refine ⟨_,(old N p).smul_mem (p.val : ℂ)⁻¹ hf',?_⟩
    have hs := hf.controlled.qseries zero_lt_one hf.invariant.period_one'
    rw [map_smul]
    apply QSeries.ext _ hs
    convert ((hs.heckeV p).heckeU p).smul (p.val : ℂ)⁻¹ using 1
    funext n; simp [p.property.pos, inv_mul_cancel_left₀ (cne p)]

  obtain ⟨a,b,e⟩ := (p.property.coprime_iff_not_dvd.mpr h).isCoprime
  let γ : SL(2,ℤ) := ⟨!![a, -b; (N:ℤ), p.val], by simpa [Matrix.det_fin_two]⟩
  have hg : γ ∈ Gamma0 N := by simp [γ]
  symm
  refine Submodule.eq_of_le_of_finrank_le (sup_le le ?_) (Submodule.finrank_map_le ..)
  rintro - ⟨f,(hf : IsCuspForm _ _ _),rfl⟩
  let g := f ∣[(2:ℤ)] γ⁻¹
  have hf' : IsCuspForm (Gamma1 N) 2 g := slash_base hf ((Gamma0 N).inv_mem hg)
  have ei := invariant_corrected (ℓ := p) hf'.invariant hg (by simp [γ])
  rw [show g ∣[(2:ℤ)] γ = f by
    rw [← SlashAction.slash_mul,inv_mul_cancel,SlashAction.slash_one]] at ei
  have hm : U p g + V p f ∈ base N :=
    ⟨⟨(hf'.controlled.heckeU _).add (hf.controlled.heckeV _), ei⟩,
      (hf'.vanishing.heckeU _).add (hf.vanishing.heckeV _)⟩
  have ht : U p g ∈ (old N p).map (U p) :=
    ⟨_,(le_sup_left : base N ≤ old N p) hf',rfl⟩
  simpa using sub_mem (le hm) ht

lemma old_maps (h : ¬ p.val ∣ N) (hf : f ∈ old N p) : U p f ∈ old N p :=
  (old_image h).le ⟨_,hf,rfl⟩

lemma old_kernel (h : ¬ p.val ∣ N) (hf : f ∈ old N p) (hu : U p f = 0) : f = 0 := by
  let F : old N p →ₗ[ℂ] old N p := (U p).restrict fun _ => old_maps h
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨x,hx,e⟩ := (old_image h).ge y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  have e : F ⟨f,hf⟩ = F 0 := by rw [map_zero]; exact Subtype.ext hu
  exact congrArg Subtype.val (F.injective_iff_surjective.mpr hs e)

end old

section contraction

def step (p : Nat.Primes) (f : ℍ → ℂ) := (p.val : ℂ)⁻¹ • U p f

def sizeAt (f : ℍ → ℂ) (z : ℍ) := ‖f z‖ * z.im

lemma shiftSize (f : ℍ → ℂ) (g : GQ) (z : ℍ) :
    sizeAt (f ∣[(2:ℤ)] g) z = sizeAt f (g.real • z) := by
  rw [sizeAt,sizeAt,GQ.slash_def,ModularForm.slash_apply,norm_mul,norm_mul,norm_σ,
    im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq]
  simp [zpow_ofNat]
  ring

lemma shiftSL (f : ℍ → ℂ) (γ : SL(2,ℤ)) (z : ℍ) :
    sizeAt (f ∣[(2:ℤ)] γ) z = sizeAt f (γ • z) := by
  rw [← GQ.slash_int,shiftSize,GQ.real_int]; rfl

lemma sizeStep (p : Nat.Primes) {C : ℝ} (h : ∀ z, sizeAt f z ≤ C) (z : ℍ) :
    sizeAt (step p f) z ≤ C ∧
    (sizeAt (step p f) z = C → sizeAt f ((uMat p 0).real • z) = C) := by
  let y (i : ZMod p) := f ∣[(2:ℤ)] (uMat p i.val)
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have h₀ : p.val * sizeAt (step p f) z ≤ ∑ i, sizeAt (y i) z := by
    rw [sizeAt,step,Pi.smul_apply,smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast,
      ← mul_assoc, mul_inv_cancel_left₀ hp.ne',U_apply,Finset.sum_apply]
    simp only [sizeAt,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le ..) z.im_pos.le
  have h₁ (i) (_ : i ∈ Finset.univ) : sizeAt (y i) z ≤ C := by rw [shiftSize]; apply h
  have e : ∑ _i : ZMod p, C = p.val * C := by simp [ZMod.card]
  constructor
  · exact le_of_mul_le_mul_left (h₀.trans ((Finset.sum_le_sum h₁).trans_eq e)) hp
  · intro he
    have eq := (Finset.sum_le_sum h₁).antisymm (e.le.trans (he ▸ h₀))
    simpa [y,shiftSize] using
      (Finset.sum_eq_sum_iff_of_le h₁).mp eq 0 (Finset.mem_univ _)

lemma block (p : Nat.Primes) {C : ℝ} (h : ∀ z, sizeAt f z ≤ C) (r : ℕ) (z : ℍ) :
    sizeAt ((step p)^[r] f) z ≤ C ∧
    (sizeAt ((step p)^[r] f) z = C →
      sizeAt f (((uMat p 0).real • ·)^[r] z) = C) := by
  induction r generalizing z with
  | zero => exact ⟨h z,id⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply]
    obtain ⟨a,b⟩ := sizeStep p (fun u => (ih u).1) z
    exact ⟨a,(ih _).2 ∘ b⟩


variable [NeZero N]

lemma sizeDecay (hf : IsCuspForm (Gamma N) 2 f) (γ : SL(2,ℤ)) :
    Tendsto (fun z => sizeAt f (γ • z)) atImInfty (𝓝 0) := by
  let F := (hf.slash_gamma γ).toCuspForm
  have h : Tendsto (petersson 2 F F) atImInfty (𝓝 0) :=
    (CuspFormClass.zero_at_infty F).petersson_isZeroAtImInfty_left 2 _ _
  have e (z : ℍ) : ‖petersson 2 F F z‖ = sizeAt f (γ • z) ^ 2 := by
    rw [← shiftSL,sizeAt]
    simp [petersson,zpow_ofNat,sq,abs_of_pos z.im_pos,F]
    ring
  have hn z : 0 ≤ sizeAt f z := mul_nonneg (norm_nonneg _) (im_pos _).le
  simpa [e, Real.sqrt_sq (hn _)] using h.norm.sqrt

open ModularGroup (fd truncatedFundamentalDomain S)

lemma size_max (hf : IsCuspForm (Gamma N) 2 f) (hne : f ≠ 0) :
    ∃ z, 0 < sizeAt f z ∧ ∀ w, sizeAt f w ≤ sizeAt f z := by
  obtain ⟨u,hu⟩ : ∃ u, 0 < sizeAt f u := by
    obtain ⟨u,hu⟩ := Function.ne_iff.mp hne
    exact ⟨u,mul_pos (norm_pos_iff.mpr hu) u.im_pos⟩
  let r (q : SL(2,ℤ) ⧸ Gamma N) := q.out⁻¹
  have h : ∀ᶠ z in atImInfty, ∀ q, sizeAt f (r q • z) < sizeAt f u :=
    eventually_all.mpr fun q => (sizeDecay hf _).eventually (gt_mem_nhds hu)
  obtain ⟨b,hb⟩ := (atImInfty_basis.eventually_iff).mp h
  let K := insert u (⋃ q, (r q • ·) '' truncatedFundamentalDomain b)
  have hk : IsCompact K :=
    (isCompact_iUnion fun q =>
      (ModularGroup.isCompact_truncatedFundamentalDomain b).image
        (continuous_const_smul ((r q).mapGL ℝ))).insert _
  have hc : Continuous (sizeAt f) :=
    hf.controlled.holo.continuous.norm.mul continuous_im
  have huK : u ∈ K := Set.mem_insert ..
  obtain ⟨x,_,hm⟩ := hk.exists_isMaxOn ⟨_,huK⟩ hc.continuousOn
  refine ⟨x,hu.trans_le (hm huK),fun w => ?_⟩
  obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd w
  let q : SL(2,ℤ) ⧸ Gamma N := γ
  have hy : r q * γ ∈ Gamma N := QuotientGroup.eq.mp q.out_eq
  have ew : sizeAt f (r q • γ • w) = sizeAt f w := by
    rw [← mul_smul,← shiftSL,hf.invariant _ hy]
  rw [← ew]
  rcases le_total (γ • w).im b with hb'|hb'
  · exact hm (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨q,_,⟨hγ,hb'⟩,rfl⟩))
  · exact (hb.2 (x := γ • w) hb' q).le.trans (hm huK)

lemma no_return (p : Nat.Primes) (hf : IsCuspForm (Gamma N) 2 f)
    (hne : f ≠ 0) : ∀ᶠ r in atTop, (step p)^[r] f ≠ f := by
  obtain ⟨z,hpos,hmax⟩ := size_max hf hne
  let w (r) := ((uMat p 0).real • ·)^[r] z
  have ht : Tendsto (fun r => S • w r) atTop atImInfty := by
    have he (r : ℕ) : (S • w r).im = p.val^r * (S • z).im := by
      induction r with
      | zero => rw [pow_zero,one_mul]; rfl
      | succ r ih =>
        rw [pow_succ',mul_assoc,← ih]
        have h : ((S • w (r+1) : ℍ) : ℂ) = p.val * ((S • w r : ℍ) : ℂ) := by
          have hw : w (r+1) = (uMat p 0).real • w r := Function.iterate_succ_apply' ..
          rw [hw,modular_S_smul,modular_S_smul]
          simp [uMat_smul,div_eq_mul_inv]
        simpa using congrArg Complex.im h
    rw [atImInfty,tendsto_comap_iff,Function.comp_def]
    simp_rw [he]
    exact (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast p.property.one_lt)).atTop_mul_const (im_pos _)
  filter_upwards [((sizeDecay hf S⁻¹).comp ht).eventually (gt_mem_nhds hpos)] with r hr he
  change sizeAt f (S⁻¹ • S • w r) < _ at hr
  rw [inv_smul_smul] at hr
  exact hr.ne ((block p hmax r z).2 (by rw [he]))

end contraction

public lemma no_p [NeZero N] {a : ℕ → ℂ} (p : Nat.Primes)
    (hf : IsCuspForm (Gamma N) 2 f) (hq : QSeries 1 f a) (h1 : a 1 = 1) :
    ¬ ∀ n, a (p * n) = p.val * a n := by
  intro h
  have he : step p f = f := by
    unfold step
    apply QSeries.ext _ hq
    convert (hq.heckeU p).smul (p.val : ℂ)⁻¹ using 1
    funext n; simp [h, inv_mul_cancel_left₀ (cne p)]
  have hz : f ≠ 0 := by
    rintro rfl; simp [hq.unique QSeries.zero zero_lt_one] at h1
  obtain ⟨k, hk⟩ := (no_return p hf hz).exists
  exact hk (Function.iterate_fixed he k)

section denominators

/-- A finitely generated subgroup of ℂ meets ℚ in a bounded-denominator group. -/
lemma clear {ι : Type} [Fintype ι] (b : ι → ℂ) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ Submodule.span ℤ (Set.range b), x ∈ rats → (d:ℂ) * x ∈ ints := by
  obtain ⟨L,hL⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  let d := ∏ i, (L (b i)).den
  refine ⟨d,Finset.prod_pos (fun _ _ => Rat.den_pos _),?_⟩
  suffices ∀ x ∈ Submodule.span ℤ (Set.range b), (d:ℂ) * (L x) ∈ ints by
    rintro x hx ⟨q,rfl⟩
    have e : L (q:ℂ) = q := LinearMap.congr_fun hL q
    simpa [e] using this (q:ℂ) hx
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ h k => rw [map_add,Rat.cast_add,mul_add]; exact add_mem h k
  | smul a x _ h =>
    rw [map_zsmul,zsmul_eq_mul,Rat.cast_mul,Rat.cast_intCast,mul_left_comm]
    exact mul_mem (intCast_mem ..) h
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    let q := L (b i)
    obtain ⟨t,e⟩ : q.den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine mem_ints.mpr ⟨q.num * t,?_⟩
    rw [e]
    exact_mod_cast (show (q.num:ℚ)*t = q.den * t * q by rw [← q.den_mul_eq_num,mul_right_comm])

lemma clear_pow {ι : Type} [Fintype ι] (b : ι → ℂ) (p : Nat.Primes) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ loc p, ∀ r : ℕ,
      (p.val:ℂ)^r * x ∈ Submodule.span ℤ (Set.range b) → (d:ℂ) * x ∈ ints := by
  obtain ⟨d,hd,h⟩ := clear b
  refine ⟨d,hd,fun x hx r hb => ints_of_loc fun q => ?_⟩
  by_cases hqp : q = p
  · subst q; exact mul_mem (natCast_mem ..) hx
  have hp : ¬ q.val ∣ p.val := fun hh =>
    hqp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hh))
  have hi := h _ hb (mul_mem (pow_mem (natCast_mem ..) _) (loc_rats p hx))
  rw [mul_left_comm] at hi
  simpa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (cne p))]
    using mul_mem (pow_mem (loc_inv_nat q hp) r) (ints_le (loc q) hi)

lemma finiteDen {a : ℕ → ℂ} {C : ℝ} {d : ℕ} (hd : 0 < d)
    (hb : ∀ r, ‖a r‖ ≤ C) (hi : ∀ r, (d:ℂ) * a r ∈ ints) : (Set.range a).Finite := by
  obtain ⟨m,hm⟩ := exists_int_gt (d*C)
  refine ((Set.finite_Icc (-m) m).image (fun n : ℤ => (n:ℂ)/d)).subset ?_
  rintro _ ⟨r,rfl⟩
  obtain ⟨n,e⟩ := mem_ints.mp (hi r)
  refine ⟨n, abs_le.mp ?_,(div_eq_iff (Nat.cast_ne_zero.mpr hd.ne')).mpr (e.trans (mul_comm ..))⟩
  have h : ‖(n:ℂ)‖ ≤ m := by
    rw [e,norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (hb r) (by positivity)).trans hm.le
  rw [Complex.norm_intCast] at h
  exact_mod_cast h

end denominators

open IsCuspForm

section orbit

variable [NeZero N] (g : ℕ → ℍ → ℂ)
variable (hc : ∀ r, IsCuspForm (Gamma N) 2 (g r))
  (hs : ∀ r, g (r+1) = step p (g r))

include hc hs

lemma coeff_finite (n : ℕ) (hl : ∀ r, qcoef N (g r) n ∈ loc p) :
    (Set.range fun r => qcoef N (g r) n).Finite := by
  obtain ⟨B,hB⟩ := (hc 0).bound_two
  let := Fintype.ofFinite (Side N)
  obtain ⟨c,hc'⟩ := in_edges ((LinearMap.proj n).comp (qmap N))
  let b (x : Side N × Side N) := c x.1 * x.2.value (g 0)
  let S := Submodule.span ℤ (Set.range b)
  obtain ⟨d,hd,h⟩ := clear_pow b p
  apply finiteDen (C := Real.exp (2 * Real.pi * (n*1) / N) * B) hd
  · have hg (r) : ∀ z, sizeAt (g r) z ≤ B := by
      induction r with
      | zero => exact hB
      | succ r ih => rw [hs]; exact fun z => (sizeStep p ih z).1
    intro r
    refine (hc r).controlled.qcoef_le (by exact_mod_cast NeZero.pos N) (hc r).invariant.period _ zero_lt_one ?_
    intro z hz
    simpa [sizeAt,hz] using hg r z

  have edge_mem (i : Side N) (r : ℕ) (u v) :
      c i * ((p.val:ℂ)^r * edge u v (g r)) ∈ S := by
    induction r generalizing u v with
    | zero =>
      rw [pow_zero,one_mul]
      exact (hc 0).edge_induct (S.comap (LinearMap.mulLeft ℤ (c i)))
        (fun j => Submodule.subset_span (Set.mem_range_self (f := b) (i,j))) u v
    | succ r ih =>
      rw [hs,step,map_smul,pow_succ,mul_assoc,smul_eq_mul,mul_inv_cancel_left₀ (cne p),
        U_apply,map_sum,Finset.mul_sum,Finset.mul_sum]
      refine S.sum_mem fun j _ => ?_
      rw [(hc r).edge_slash]
      apply ih

  intro r
  apply h _ (hl r) r
  have he : qcoef N (g r) n = ∑ i, c i * i.value (g r) := by
    refine Eq.trans ?_ (hc' ⟨_,hc r⟩)
    exact congrFun ((qmap_spec N ⟨_,hc r⟩).qcoef_eq (by exact_mod_cast NeZero.pos N)) n
  rw [he,Finset.mul_sum]
  refine S.sum_mem fun i _ => ?_
  rw [mul_left_comm]
  exact edge_mem i r _ _


lemma orbit_zero (hl : ∀ r n, qcoef N (g r) n ∈ loc p) :
    ∃ r, g r = 0 := by
  have := finite_two N
  let L (n : ℕ) := (LinearMap.proj n).comp (qmap N)
  let y (r) : submodule (Gamma N) 2 := ⟨_,hc r⟩
  have e r n : qcoef N (g r) n = L n (y r) :=
    congrFun ((qmap_spec N (y r)).qcoef_eq (by exact_mod_cast NeZero.pos N)) n
  let X (n) := Set.range fun r => qcoef N (g r) n
  let (n : ℕ) : Finite (X n) :=
    (coeff_finite g hc hs n fun r => hl r n).to_subtype
  obtain ⟨s,h⟩ := Finset.exists_inf_le fun n => (L n).ker
  have hq : ∃ᶠ r in atTop, ∃ x : (n : s) → X n.val, ∀ n, L n.val (y r) = (x n).val :=
    (Eventually.of_forall fun r => ⟨fun _ => ⟨_,r,rfl⟩,fun _ => (e r _).symm⟩).frequently
  obtain ⟨x,hx⟩ := frequently_exists.mp hq
  obtain ⟨r,hr⟩ := hx.exists
  have he : ∃ᶠ r' in atTop, g r' = g r := by
    apply hx.mono
    intro r' hr'
    apply (hc r').form.qseries.ext
    convert (hc r).form.qseries using 1
    funext n
    rw [e,e,← sub_eq_zero,← map_sub]
    apply h n
    exact Submodule.mem_finsetInf.mpr fun i hi =>
      LinearMap.mem_ker.mpr (by
        rw [map_sub]
        exact sub_eq_zero.mpr ((hr' ⟨i,hi⟩).trans (hr _).symm))

  refine ⟨r,?_⟩
  by_contra hn
  obtain ⟨m,hm⟩ := eventually_atTop.1 (no_return p (hc r) hn)
  obtain ⟨t,ht,he⟩ := frequently_atTop.mp he (r+m)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right ..).trans ht)
  have hi (j) : g (r+j) = (step p)^[j] (g r) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [← add_assoc,hs,ih,Function.iterate_succ_apply']
  exact hm k (Nat.le_of_add_le_add_left ht) ((hi k).symm.trans he)

end orbit

lemma old_zero [NeZero N] (h : ¬ p.val ∣ N) (hf : f ∈ old N p)
    {d : ℕ → ℂ} (hd : QSeries 1 f d)
    (hl : ∀ r n : ℕ, d (p.val^r*n) / p.val^r ∈ loc p) : f = 0 := by
  let g (r) := (step p)^[r] f
  have hs r : g (r+1) = step p (g r) := Function.iterate_succ_apply' ..
  have hm (r) : g r ∈ old N p := by
    induction r with
    | zero => exact hf
    | succ r ih => rw [hs]; exact (old N p).smul_mem _ (old_maps h ih)
  obtain ⟨M,hM,le⟩ := old_level N p
  let : NeZero M := ⟨hM⟩
  have hg (r) : QSeries 1 (g r) (fun n => d (p.val^r*n) / p.val^r) := by
    induction r with
    | zero => simpa [g] using hd
    | succ r ih =>
      rw [hs,step]
      convert (ih.heckeU p).smul (p.val : ℂ)⁻¹ using 1
      funext n
      simp [pow_succ,mul_assoc,div_eq_mul_inv]
      ring
  obtain ⟨r,hr⟩ : ∃ r, g r = 0 := by
    refine orbit_zero g (N := M) (fun r => le (hm r)) hs fun r n => ?_
    have hq := (hg r).widen (NeZero.pos M)
    rw [mul_one] at hq
    rw [hq.qcoef_eq (by exact_mod_cast NeZero.pos M)]
    dsimp only
    split
    · apply hl
    · exact zero_mem _
  induction r with
  | zero => exact hr
  | succ r ih =>
    rw [hs,step] at hr
    exact ih (old_kernel h (hm r)
      ((smul_eq_zero.mp hr).resolve_left (inv_ne_zero (cne p))))

public theorem preciseProof [NeZero N] {a d : ℕ → ℂ}
    (h : ¬ p.val ∣ N) (hf : IsCuspForm (Gamma N) 2 f) (ha : QSeries 1 f a)
    (c : ℂ) (hd : ∀ n, d n =
      a (p*n) + p.val * (if p.val ∣ n then a (n/p) else 0) - c * a n)
    (hl : ∀ r n : ℕ, d (p.val^r*n) / p.val^r ∈ loc p) :
    ∀ n, d n = 0 := by
  have hb : f ∈ base N :=
    ⟨⟨hf.controlled,invariant_gamma1_iff.mpr ⟨hf.invariant,ha.period one_ne_zero⟩⟩,hf.vanishing⟩
  have hm := (le_sup_left : base N ≤ old N p) hb
  have hv : V p f ∈ old N p :=
    (le_sup_right : (base N).map (V p) ≤ old N p) ⟨_,hb,rfl⟩
  have hm' : T p f - c • f ∈ old N p :=
    sub_mem (add_mem (old_maps h hm) hv) ((old N p).smul_mem _ hm)
  have hs : QSeries 1 (T p f - c • f) d := by
    convert (ha.heckeT p).sub (ha.smul c) using 1
    exact funext hd
  rw [old_zero h hm' hs hl] at hs
  exact congrFun (hs.unique QSeries.zero zero_lt_one)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda
