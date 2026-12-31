module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

/-!
# At 2, a quadratic character restricts on inertia through cyclotomic

If an inertia element fixes eighth roots but is detected by the character,
pick an anti-invariant element x. Using √2 and √−1 adjust x so x² is
a unit 1 mod 4 in ℚ₂. Then (x−1)/2 is integral, a contradiction by
inertia.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace QuadTwo

open BSD.Common
open scoped LocalNorm

private lemma period {K : Type*} [Field K] [CharZero K]
    (χ : GalAbs K →ₜ* ℤˣ) (σ : GalAbs K) (hσ : χ σ ≠ 1) :
    ∃ (x : AlgebraicClosure K) (a : K), σ x = -x ∧ x ≠ 0 ∧
      algebraMap _ _ a = x ^ 2 := by
  let H : ClosedSubgroup (GalAbs K) :=
    ⟨χ.ker,isClosed_eq χ.continuous continuous_const⟩
  have h : σ ∉ (IntermediateField.fixedField H).fixingSubgroup := by
    rw [InfiniteGalois.fixingSubgroup_fixedField]
    exact hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at h
  push Not at h
  obtain ⟨y,hy,hy'⟩ := h
  rw [IntermediateField.mem_fixedField_iff] at hy
  change ∀ g, χ g = 1 → g y = y at hy
  have key {a b} (he : χ a = χ b) : a y = b y :=
    by
      have hb : b⁻¹ (a y) = y :=
        hy (b⁻¹ * a) (by rw [map_mul,map_inv,he,inv_mul_cancel])
      simpa using congrArg b hb
  have hm := (Int.units_eq_one_or _).resolve_left hσ
  let x := y - σ y
  have anti (g) (hg : χ g = -1) : g x = -x := by
    rw [show g x = g y - (g*σ) y from map_sub .., hy (g*σ) (by rw [map_mul,hg,hm]; simp),
      key (hg.trans hm.symm), ← neg_sub]
  suffices hh : ∀ g : GalAbs K, g (x ^ 2) = x ^ 2 by
    obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hh
    exact ⟨x,a,anti σ hm,sub_ne_zero.mpr hy'.symm,ha⟩
  intro g
  rw [map_pow]
  rcases Int.units_eq_one_or (χ g) with hg|hg
  · have hx : g x = x := by
      rw [show g x = g y - (g*σ) y from map_sub .., hy _ hg,
        key (show χ (g*σ) = χ σ by rw [map_mul,hg,one_mul])]
    rw [hx]
  · rw [anti _ hg,neg_sq]

private lemma sign (a : ℚ_[2]) (ha : ‖a‖ = 1) :
    ‖a - 1‖ ≤ 1/4 ∨ ‖a - (-1)‖ ≤ 1/4 := by
  let b : ℤ_[2] := ⟨a,ha.le⟩
  let f : ℤ_[2] →+* ZMod 4 := PadicInt.toZModPow 2
  have key (z : ℤ_[2]) (hz : f z = 0) : ‖(z : ℚ_[2])‖ ≤ 1/4 := by
    have h := (PadicInt.ker_toZModPow (p := 2) 2).le (show z ∈ RingHom.ker f from hz)
    have := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr h
    norm_num at this
    exact this
  have hu := (PadicInt.isUnit_iff (z := b)).mpr ha
  have hc : ∀ u : (ZMod 4)ˣ, u.val = 1 ∨ u.val = -1 := by decide
  rcases hc (hu.map f).unit with he|he
  · left
    exact key (b-1) (by rw [map_sub,map_one]; exact sub_eq_zero.mpr he)
  · right
    exact key (b- -1) (by rw [map_sub,map_neg,map_one]; exact sub_eq_zero.mpr he)

private abbrev two : Nat.Primes := ⟨2,Nat.prime_two⟩
private abbrev K := ℚ_[2]
private abbrev E := AlgebraicClosure K

private lemma roots (σ : GalAbs K) (h : cyc K two σ = 1) :
    (∃ i : E, i^2 = -1 ∧ σ i = i) ∧ (∃ b : E, b^2 = 2 ∧ σ b = b) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1:E) (n := 4) (by decide)
  have hz8 : z ^ (two.1^3) = 1 := by
    change z ^ (4 * 2) = 1
    rw [pow_mul,hz]; simp
  have hc := cyc_toZModPow σ two 3
  rw [h,Units.val_one,map_one] at hc
  have he : σ z = z := by rw [cycMod_spec σ hz8, ←hc]; exact pow_one _
  refine ⟨⟨z^2,?_,?_⟩,z - z^3,?_,?_⟩
  · rw [←pow_mul]; exact hz
  · rw [map_pow,he]
  · linear_combination (z^2 - 2) * hz
  · rw [map_sub,map_pow,he]

private lemma norm_two : ‖(2:K)‖ = (2:ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 2))

private lemma norm_map {F : Type*} [NontriviallyNormedField F] [LocalFld F] (a : F) :
    ‖algebraMap F (AlgebraicClosure F) a‖ = ‖a‖ :=
  norm_algebraMap' _ a

private lemma contra {σ : GalAbs K} (hσ : σ ∈ localInertia K)
    (i : E) (hi : i ^ 2 = -1) (hσi : σ i = i)
    (x : E) (hx : σ x = -x) (a : K) (ha : ‖a‖ = 1) (hax : algebraMap K E a = x ^ 2) :
    False := by
  have hn : ‖x‖ = 1 := by
    have : ‖x‖ ^ 2 = 1 := by rw [← norm_pow,← hax,norm_map,ha]
    nlinarith [norm_nonneg x]
  have h2 : ‖(2:E)‖ = (2:ℝ)⁻¹ := by simpa only [map_ofNat,norm_two] using norm_map (2:K)
  have far (d : E) (hd : σ d = d) : 1/2 < ‖x - d‖ := by
    by_contra! h
    have hc : ‖(x - d)/2‖ ≤ 1 := by rw [norm_div,h2,div_inv_eq_mul]; linarith
    have hs := hσ _ hc
    rw [map_div₀,map_ofNat,map_sub,hx,hd,
      show (-x-d)/2 - (x-d)/2 = -x by ring, norm_neg, hn] at hs
    exact lt_irrefl _ hs
  have bound (d : E) (hd : σ d = d) : 1/4 < ‖x^2 - d^2‖ := by
    rw [sq_sub_sq, norm_mul]
    have h := mul_lt_mul'' (far (-d) (by rw [map_neg,hd])) (far d hd) (by norm_num) (by norm_num)
    rw [sub_neg_eq_add,show (1:ℝ)/2 * (1/2) = 1/4 by norm_num] at h
    exact h
  rcases sign a ha with h|h
  · rw [← norm_map, map_sub,hax,map_one] at h
    exact h.not_gt (by simpa only [one_pow] using bound 1 (map_one _))
  · rw [← norm_map,map_sub,hax,map_neg,map_one,← hi] at h
    exact h.not_gt (bound i hσi)

private lemma trivial (χ : GalAbs K →ₜ* ℤˣ) (σ : GalAbs K) (hσ : σ ∈ localInertia K)
    (hc : cyc K two σ = 1) : χ σ = 1 := by
  by_contra h
  obtain ⟨⟨i,hi,hσi⟩,b,hb,hσb⟩ := roots σ hc
  obtain ⟨x,a,hx,h0,ha⟩ := period χ σ h
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact pow_ne_zero _ h0 ha.symm
  let n := Padic.valuation a
  apply contra hσ i hi hσi (x / b ^ n) _ (a / 2 ^ n)
  · rw [norm_div,norm_zpow,norm_two,Padic.norm_eq_zpow_neg_valuation ha0]
    push_cast
    rw [inv_zpow,zpow_neg,div_self]
    positivity
  · rw [map_div₀,map_zpow₀,map_ofNat,ha,div_pow,← hb]
    congr 1
    simp only [← zpow_natCast, ← zpow_mul, mul_comm]
  · rw [map_div₀,hx,map_zpow₀,hσb,neg_div]

end QuadTwo

open BSD.Common
lemma quad_two {q : Nat.Primes} (hq : q.val = 2) (χ : Gq q →ₜ* ℤˣ) :
    ∃ d : ℤ_[q]ˣ →ₜ* ℤˣ, ∀ σ ∈ Iq q, d (cyc ℚ_[q] q σ) = χ σ := by
  let f := (cyc ℚ_[q] q).comp (Iq q).subtype
  have hf : Continuous f := (cyc_continuous ..).comp continuous_subtype_val
  have hs : Function.Surjective f := by
    intro u
    obtain ⟨σ,hσ,h⟩ := cyc_Iq_surjective q u
    exact ⟨⟨σ,hσ⟩,h⟩
  let L := f.liftOfSurjective (G₃ := ℤˣ) hs
  let d := L ⟨χ.toMonoidHom.comp (Iq q).subtype, fun σ h => by
    obtain rfl : q = QuadTwo.two := Subtype.ext hq
    exact QuadTwo.trivial _ _ σ.2 h⟩
  have hd (σ : Iq q) : d (f σ) = χ σ.1 :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hc : Continuous d :=
    (hf.isClosedMap.isQuotientMap hf hs).continuous_iff.mpr
      ((χ.continuous.comp continuous_subtype_val).congr fun σ => (hd σ).symm)
  exact ⟨⟨d,hc⟩,fun σ hσ => hd ⟨σ,hσ⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
