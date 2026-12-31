module

public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds

/-!
# Digit products

Vertical letters and their prime-ideal interpretation.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

namespace AinfOrder

open NumberTheory.Langlands

open NumberField

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
local notation "T" => AinfOrder p K

variable [BoxBranchAPI] {σ τ : K →+* Cp p} {j k : ℤ}

theorem eval_motion_here (σ : K →+* Cp p) (j : ℤ) (π : 𝓞 K) (y : AinfC p) :
    eval p σ j (motion p (sheet p σ j) π y) =
      σ π - Ainf.thetaIterate p (Cp p) j y := by
  rw [motion, map_add, map_sub, map_one, map_mul, map_sub,
    (BoxBranchAPI.branch σ j).eval_idem_same, sub_self, zero_add, one_mul,
    eval_left, eval_right]

theorem eval_motion_else (hs : sheet p σ j ≠ sheet p τ k)
    (π : 𝓞 K) (y : AinfC p) :
    eval p σ j (motion p (sheet p τ k) π y) = 1 := by
  rw [motion, map_add, map_sub, map_one, map_mul,
    (BoxBranchAPI.branch σ j).eval_idem_diff hs, sub_zero, zero_mul, add_zero]

theorem sheet_of_motion_mem {I : Ideal (AinfOrder p K)} (hI : I.IsMaximal)
    {π : 𝓞 K} {y : AinfC p}
    (h : motion p (sheet p σ j) π y ∈ I) : (I : Set T) = sheet p σ j := by
  obtain ⟨τ,ht⟩ := BoxBranchAPI.cover I hI j
  have he : motion p (sheet p σ j) π y ∈ sheet p τ j := ht ▸ h
  rw [ht]
  by_contra hs
  change ‖eval p τ j _‖ < 1 at he
  rw [eval_motion_else hs, norm_one] at he
  exact lt_irrefl _ he

theorem coprime_motion_motion (hs : sheet p σ j ≠ sheet p τ k)
    (π π' : 𝓞 K) (y y' : AinfC p) :
    IsCoprime (motion p (sheet p σ j) π y) (motion p (sheet p τ k) π' y') := by
  suffices boxPair (motion p (sheet p σ j) π y) (motion p (sheet p τ k) π' y') = ⊤ from
    mem_boxPair.mp ((Ideal.eq_top_iff_one _).mp this)
  by_contra hn
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _ hn
  exact hs ((sheet_of_motion_mem hI (hle (boxPair_left _ _))).symm.trans
    (sheet_of_motion_mem hI (hle (boxPair_right _ _))))

/-- A vertical digit, given by the zero-parameter motion. -/
def DigitAt (σ : K →+* Cp p) (j : ℤ) (e : ℕ) (x : T) : Prop :=
  ∃ π : 𝓞 K, Uniform σ π e ∧ x = motion p (sheet p σ j) π 0

namespace DigitAt
variable {e f : ℕ} {x y : AinfOrder p K}

theorem letter (hx : DigitAt σ j e x) : BoxLetter p x := by
  obtain ⟨π,hπ,rfl⟩ := hx
  exact ((BoxBranchAPI.sheet hπ j).motionInfo zero_lt_one (dvd_zero _)).letter

theorem dvd (hx : DigitAt σ j e x) (n : ℕ) (a : 𝓞 K) :
    x^n ∣ algebraMap _ _ a ↔ ‖σ a‖ ≤ pRad p (n / (e : ℝ)) := by
  obtain ⟨π,hπ,rfl⟩ := hx
  exact (BoxBranchAPI.sheet hπ j).digit_dvd n a

theorem eval_norm (hx : DigitAt σ j e x) :
    ‖eval p σ j x‖ = pRad p (1 / e) := by
  obtain ⟨π,hπ,rfl⟩ := hx
  rw [eval_motion_here, map_zero, Subring.coe_zero, sub_zero, hπ.norm]

theorem eval_else (hx : DigitAt τ k e x) (hs : sheet p σ j ≠ sheet p τ k) :
    eval p σ j x = 1 := by
  obtain ⟨π,-,rfl⟩ := hx
  exact eval_motion_else hs ..

theorem transfer (hx : DigitAt σ j e x) (hs : sheet p σ j = sheet p τ k) :
    DigitAt τ k e x := by
  obtain ⟨π,hπ,rfl⟩ := hx
  rw [hs]
  exact ⟨π,(BoxBranchAPI.sheet hπ j).uniform hs,rfl⟩

theorem coprime (hx : DigitAt σ j e x) (hy : DigitAt τ k f y)
    (hs : sheet p σ j ≠ sheet p τ k) : IsCoprime x y := by
  obtain ⟨π,-,rfl⟩ := hx
  obtain ⟨π',-,rfl⟩ := hy
  exact coprime_motion_motion hs ..

theorem matchBranch (hx : DigitAt σ j e x) :
    BoxMatch p (branch p σ j) x ((p : ℚ)^(-j) / e) := by
  rw [(BoxBranchAPI.branch σ j).match_iff, hx.eval_norm]
  congr 1
  push_cast
  rw [← mul_div_assoc, ← zpow_add₀, add_neg_cancel, zpow_zero]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

end DigitAt

section product

variable {ι : Type*} [Fintype ι] {σ : ι → K →+* Cp p} {j : ι → ℤ}
variable {e : ι → ℕ} {D : ι → AinfOrder p K}
variable (hs : Function.Injective (fun i ↦ sheet p (σ i) (j i)))
variable (hD : ∀ i, DigitAt (σ i) (j i) (e i) (D i))
variable (n : ι → ℕ)
include hs hD

theorem prod_digit_dvd (a : 𝓞 K) :
    (∏ i, D i ^ n i) ∣ algebraMap _ _ a ↔
      ∀ i, ‖σ i a‖ ≤ pRad p (n i / (e i : ℝ)) := by
  constructor
  · exact fun h i ↦ ((hD i).dvd ..).mp
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans h)
  · intro h
    exact Finset.prod_dvd_of_coprime
      (fun i _ k _ hik ↦ ((hD i).coprime (hD k) (hs.ne hik)).pow)
      (fun i _ ↦ ((hD i).dvd ..).mpr (h i))

theorem prod_digit_norm (i : ι) :
    ‖eval p (σ i) (j i) (∏ k, D k ^ n k)‖ = pRad p (n i / (e i : ℝ)) := by
  have hp (m : ℕ) : pRad p (1 / e i) ^ m = pRad p (m / (e i : ℝ)) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_div, pRad_add]
  rw [map_prod, Finset.prod_eq_single i, map_pow, norm_pow, (hD i).eval_norm, hp]
  · intro k _ hk
    rw [map_pow, (hD k).eval_else (hs.ne (Ne.symm hk)), one_pow]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

variable (cover : ∀ τ : K →+* Cp p, ∃ i, sheet p τ 0 = sheet p (σ i) (j i))
include cover

/-- Extension of an ideal is principal, given its orders at the sheets. -/
theorem ideal_eq_prod_digit (I : Ideal (𝓞 K))
    (bounds : ∀ a ∈ I, ∀ i, ‖σ i a‖ ≤ pRad p (n i / (e i : ℝ)))
    (attains : ∀ i, ∃ a ∈ I, ‖σ i a‖ = pRad p (n i / (e i : ℝ))) :
    I.map (algebraMap _ T) = Ideal.span {∏ i, D i ^ n i} := by
  have hp (a : 𝓞 K) (ha : a ∈ I) : (∏ i, D i ^ n i) ∣ algebraMap _ _ a :=
    (prod_digit_dvd hs hD n a).mpr (bounds a ha)
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    exact fun a ha ↦ Ideal.mem_span_singleton.mpr (hp a ha)
  rw [Ideal.span_singleton_le_iff_mem]
  suffices h : (I.map (algebraMap _ T)).colon {∏ i, D i ^ n i} = ⊤ by
    rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul] at h
    exact h
  by_contra hne
  obtain ⟨M,hM,hLe⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨τ,hτ⟩ := BoxBranchAPI.cover M hM 0
  obtain ⟨i,hi⟩ := cover τ
  obtain ⟨a,ha,ha'⟩ := attains i
  obtain ⟨b,hb⟩ := hp a ha
  have hb' : b ∈ sheet p (σ i) (j i) := by
    rw [← hi, ← hτ]
    apply hLe
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, ← hb]
    exact Ideal.mem_map_of_mem _ ha
  rw [← eval_right p (σ i) (j i), hb, map_mul, norm_mul,
    prod_digit_norm hs hD n i] at ha'
  exact (mul_lt_of_lt_one_right (pRad_pos p _) hb').ne ha'

theorem assoc_prod_digit (a : 𝓞 K)
    (ha : ∀ i, ‖σ i a‖ = pRad p (n i / (e i : ℝ))) :
    Associated (∏ i, D i ^ n i) (algebraMap _ T a) := by
  obtain ⟨b,hb⟩ := (prod_digit_dvd hs hD n a).mpr (fun i ↦ (ha i).le)
  have hu : IsUnit b := by
    rw [← Ideal.span_singleton_eq_top]
    by_contra hne
    obtain ⟨M,hM,hLe⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨τ,hτ⟩ := BoxBranchAPI.cover M hM 0
    obtain ⟨i,hi⟩ := cover τ
    have hb' : b ∈ sheet p (σ i) (j i) := by
      rw [← hi, ← hτ]
      exact hLe (Ideal.mem_span_singleton_self _)
    specialize ha i
    rw [← eval_right p (σ i) (j i), hb, map_mul, norm_mul,
      prod_digit_norm hs hD n i] at ha
    exact (mul_lt_of_lt_one_right (pRad_pos p _) hb').ne ha
  exact ⟨hu.unit,hb.symm⟩

end product

/-- A fixed vertical digit on each sheet. -/
def digit (p : ℕ) [Fact p.Prime] (S : Set (AinfOrder p K)) : AinfOrder p K :=
  (pickAux (fun d ↦ ∃ σ j e, sheet p σ j = S ∧ DigitAt σ j e d)).1

theorem digitAt_digit {π : 𝓞 K} {e : ℕ} (hπ : Uniform σ π e) (j : ℤ) :
    DigitAt σ j e (digit p (sheet p σ j)) := by
  have h : ∃ τ k f, sheet p τ k = sheet p σ j ∧ DigitAt τ k f (digit p (sheet p σ j)) :=
    (pickAux (fun d ↦ ∃ τ k f, sheet p τ k = sheet p σ j ∧ DigitAt τ k f d)).2
      ⟨motion p (sheet p σ j) π 0,σ,j,e,rfl,π,hπ,rfl⟩
  obtain ⟨τ,k,f,hs,hd⟩ := h
  have hd' := hd.transfer hs
  have hef : e = f := by
    obtain ⟨_,hρ,-⟩ := hd'
    exact ((BoxBranchAPI.sheet hπ j).multiplicity 0).symm.trans
      ((BoxBranchAPI.sheet hρ j).multiplicity 0)
  exact hef.symm ▸ hd'

end AinfOrder
end OAI.ArithmeticGeometry.Langlands
