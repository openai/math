module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Plan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

/-!
# Sectors, addressed places and clearing denominators
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model

open NumberField Filter Real
section
variable {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)

theorem abs_other {q : Nat.Primes} (h : q ≠ v.p) : v.abs q = 1 := by
  have hz : (q : 𝓞 K) ∉ v.asIdeal :=
    fun he => h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.2 q.2).mp
      ((v.natCast_mem q).mp he)).symm)
  simpa using (v.abs_le_one q).antisymm (not_lt.mp (hz ∘ (v.abs_lt_one_iff_mem _).mp))

theorem integral_of_abs {z : K} (h : ∀ v : FPlace K, v.abs z ≤ 1) : IsIntegral ℤ z := by
  obtain ⟨x,rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 K) K z (by
      intro w
      obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective w
      exact (v.norm_le_one_iff z).mp (h v))
  exact x.property

private theorem pull_coord {L : Type} [Field L] [NumberField L] [Places L]
    (f : L →ₐ[ℚ] K) : ∃ w : FPlace L, ∀ x, v.abs (f x) = w.abs x := by
  let := f.toAlgebra
  exact ⟨v.below L,v.abs_algebraMap⟩

private theorem separates (w : FPlace K) (h : v ≠ w) :
    ∃ x : 𝓞 K, v.abs x = 1 ∧ w.abs x < 1 := by
  by_contra! e
  apply h
  symm
  apply FPlace.asIdeal_injective
  apply Ideal.IsMaximal.eq_of_le (by infer_instance) (Ideal.IsPrime.ne_top (by infer_instance))
  intro x hx
  rw [← FPlace.abs_lt_one_iff_mem] at hx ⊢
  exact (v.abs_le_one x).lt_of_ne fun he => hx.not_ge (e x he)
end

variable {F : Level} {v w : FPlace F}

private theorem clean_one (s : Shade F) (h : ¬ s.Above v w) (z : F) :
    ∃ x : 𝓞 s.K, v.abs (s.τ x) = 1 ∧ w.abs (s.incl x * z) ≤ 1 := by
  let := Places.canonical s.K
  obtain ⟨b,hb⟩ := pull_coord v s.τ
  obtain ⟨c,hc⟩ := pull_coord w s.incl
  have hne : b ≠ c := by
    rintro rfl
    exact h fun x => by rw [hc,hb]
  obtain ⟨x,hx,hx'⟩ := separates b c hne
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (c.abs.nonneg _) hx').mul_const (w.abs z)
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_le_const zero_lt_one).exists
  have he : ((x^n : 𝓞 s.K) : s.K) = (x:s.K)^n := rfl
  exact ⟨x^n,by rw [hb,he,map_pow,hx,one_pow],
    by rw [map_mul,hc,he,map_pow]; exact hn⟩

theorem clean {ι : Type*} [Finite ι] (s : Shade F) (z : ι → F)
    (hz : ∀ i w, s.Above v w → w.abs (z i) ≤ 1) :
    ∃ x : 𝓞 s.K, v.abs (s.τ x) = 1 ∧ ∀ i, IsIntegral ℤ (s.incl x * z i) := by
  let bad (i) := {w : FPlace F | ¬ w.abs (z i) ≤ 1}
  have hbad (i) : Finite (bad i) := (show (bad i).Finite from
    FPlace.eventually_norm_le_one (z i)).to_subtype
  let J := Σ i, bad i
  let := Fintype.ofFinite J
  choose x hx hx' using fun j : J => clean_one s (v := v) (w := j.2.val)
    (fun he => j.2.property (hz _ _ he)) (z j.1)
  refine ⟨∏ j, x j, ?_, fun i => integral_of_abs fun w => ?_⟩
  · change v.abs (s.τ (algebraMap _ _ (∏ j, x j))) = 1
    rw [map_prod,map_prod,map_prod]
    exact Finset.prod_eq_one fun j _ => hx j
  · have aux (a : 𝓞 s.K) {b : F} (hb : w.abs b ≤ 1) : w.abs (s.incl a * b) ≤ 1 := by
      rw [map_mul]
      exact _root_.le_trans (_root_.mul_le_of_le_one_left (w.abs.nonneg _) (w.abs_le_one ⟨_,IsIntegral.map s.incl a.2⟩)) hb
    by_cases h : w.abs (z i) ≤ 1
    · exact aux _ h
    let j : J := ⟨i,w,h⟩
    obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem x (Finset.mem_univ j)
    rw [ha,mul_comm _ a]
    change w.abs (s.incl (↑a * ↑(x j)) * z i) ≤ 1
    rw [map_mul s.incl,mul_assoc]
    exact aux _ (hx' j)

theorem InPart.prime {a : Sector} (h : InPart v a) : v.p = a.p := by
  cases a with
  | whole => exact h
  | single E z =>
    obtain ⟨he,h⟩ := h
    let := (Level.incl he).toAlgebra
    obtain rfl : v.below E = z := Place.finite.inj h
    exact (v.p_below E).symm

theorem inPart_self (v : FPlace F) : InPart v (.single F v) :=
  ⟨le_rfl, congrArg Place.finite v.below_self⟩

theorem Belongs.base {z : AbsPlace} {a : Sector} (h : Belongs z a) :
    z.base = .finite (ratPlace a.p) := by
  cases a with
  | whole => exact h
  | single E u =>
    change z.res E = _ at h
    rw [← z.below E,h]
    exact congrArg Place.finite u.below_rat

theorem Belongs.base_target {z : AbsPlace} {a : Route} (h : Belongs z a.target) :
    z.base = .finite (ratPlace a.prime) := by
  have e : a.target.p = a.prime := by
    cases a with
    | whole => rfl
    | single E u g => exact u.p_smul g
  rw [← e]
  exact h.base

theorem above_prime {s : Shade F} (h : s.Above v w) : w.p = v.p := by
  specialize h (v.p : s.K)
  rw [map_natCast s.incl,map_natCast s.τ,v.abs_p] at h
  by_contra e
  rw [abs_other w (Ne.symm e)] at h
  exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.2.one_lt : (1:ℝ) < v.p)).ne h.symm

private theorem reach {s : Shade F} (h : s.Above v w) :
    ∃ g ∈ s.colors, g • v = w := by
  obtain ⟨g,hg⟩ := s.colors_nonempty
  let := Places.canonical s.K
  let := s.incl.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ s.K F
  have e : (g • v).below s.K = w.below s.K := by
    apply FPlace.abs_injective
    apply DFunLike.ext
    intro x
    rw [← FPlace.abs_algebraMap,← FPlace.abs_algebraMap,FPlace.abs_smul]
    change v.abs (g⁻¹ (s.incl x)) = w.abs (s.incl x)
    rw [s.mem_colors.mp hg,h x]
  obtain ⟨k,hk⟩ := FPlace.exists_smul_eq e
  refine ⟨k.restrictScalars ℚ * g,s.mem_colors.mpr (fun x => ?_),?_⟩
  · rw [mul_inv_rev,AlgEquiv.mul_apply]
    change g⁻¹ (k⁻¹ (algebraMap s.K F x)) = _
    rw [k⁻¹.commutes]
    exact s.mem_colors.mp hg x
  · simpa [mul_smul,FPlace.restrictScalars_smul]

theorem belongs_target_of_above {a : Route} (ok : a.tint.Good F) {s : Shade F}
    (lands : Lands a s) (hv : InPart v a.sec)
    (hw : s.Above v w) {z : AbsPlace} (hz : z.res F = .finite w) :
    Belongs z a.target := by
  cases a with
  | whole p =>
    change z.base = .finite (ratPlace p)
    rw [← z.below F,hz,← (show w.p = p from (above_prime hw).trans hv)]
    exact congrArg Place.finite w.below_rat
  | single E u g =>
    change E ≤ F at ok
    obtain ⟨_,hv⟩ := hv
    obtain ⟨k,hk,rfl⟩ := reach hw
    obtain ⟨σ,rfl⟩ := F.surjective_res k
    have h : E.res σ • u = g • u := lands σ hk
    change z.res E = .finite (g • u)
    rw [← z.below_res ok,hz,← Place.smul_finite,Level.below_smul,hv,
      Level.restr_res,Place.smul_finite,h]

theorem abs_base_prime {z : AbsPlace} {p : Nat.Primes} (h : z.base = .finite (ratPlace p)) :
    z.abs p = (p : ℝ)⁻¹ := by
  have he := z.abs_base p
  rw [Rat.cast_natCast,h] at he
  exact he.trans (ratPlace p).abs_p

theorem clear_target {a : Route} (ok : a.tint.Good F) {s : Shade F}
    (lands : Lands a s) (hv : InPart v a.sec)
    {ι : Type*} [Finite ι] (m : ι → ℕ) (z : ι → Qbar) (hz : ∀ i, z i ∈ F.toIntermediateField)
    (hu : ∀ i (b : AbsPlace), Belongs b a.target → b.abs (z i) ≤ (v.p:ℝ)⁻¹ ^ m i) :
    ∃ (x : 𝓞 s.K) (y : ι → 𝓞 F), v.abs (s.τ x) = 1 ∧
      ∀ i, ↑(s.incl x) * z i = ↑(((v.p : 𝓞 F) ^ m i) * y i) := by
  let Z (i) : F := ⟨z i,hz i⟩
  obtain ⟨x,hx,hx'⟩ := clean (v := v) s (fun i => Z i / v.p ^ m i) (by
    intro i w hw
    obtain ⟨b,hb⟩ := AbsPlace.surjective_res F (.finite w)
    rw [map_div₀,map_pow]
    have he := b.abs_res (Z i)
    beta_reduce at hb
    rw [hb] at he
    apply div_le_one_of_le₀ _ (pow_nonneg (w.abs.nonneg _) _)
    have e : w.abs v.p = (v.p:ℝ)⁻¹ := by rw [← above_prime hw,w.abs_p]
    rw [e]
    exact he.le.trans (hu i b (belongs_target_of_above ok lands hv hw hb)))
  refine ⟨x,fun i => ⟨_,hx' i⟩,hx,fun i => ?_⟩
  refine congrArg (fun t : F => (t:Qbar)) (show s.incl x * Z i =
    (v.p:F) ^ m i * (s.incl x * (Z i / v.p ^ m i)) from ?_)
  have hp : (v.p:F) ≠ 0 := Nat.cast_ne_zero.mpr v.p.2.ne_zero
  rw [mul_left_comm,mul_div_cancel₀ _ (pow_ne_zero _ hp)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot
