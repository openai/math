module

public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Independent square classes in a pair of regular Galois orbits

Elementary argument (cf. P2 recovery and P9 G-adjust); no Chebotarev input.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Conjugacy

open NumberField

local notation "K" => AlgebraicClosure ℚ

variable {F : Type*} [Field F] [NumberField F]

open Polynomial in
private lemma schur (b : 𝓞 F) (hb : b ≠ 0) :
    ∃ m : ℕ, ¬ IsUnit (1 + (m : 𝓞 F) * b) := by
  by_contra! h
  let p : (K)[X] := ∏ σ : F →ₐ[ℚ] K, (1 + X * C (σ b))
  have hp : p ^ 2 = 1 := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
    rintro _ ⟨m, rfl⟩
    let x : 𝓞 F := 1 + m * b
    have hx : p.eval (m : K) = ↑(Algebra.norm ℤ x) := by
      have := Algebra.norm_eq_prod_embeddings ℚ K (x : F)
      rw [← Algebra.coe_norm_int, map_intCast] at this
      rw [this]
      simp [p, eval_prod, x]
      exact Finset.prod_congr rfl fun _ _ => congrArg (1 + ·) (mul_comm _ _)
    change (p ^ 2).eval (m : K) = _
    rw [eval_one, eval_pow, hx]
    have : IsUnit (Algebra.norm ℤ x) := (h m).map _
    rcases Int.isUnit_iff.mp this with h | h <;> simp [h]
  let σ : F →ₐ[ℚ] K := IsAlgClosed.lift
  have he : p.eval (-(σ b)⁻¹) = 0 := by
    unfold p; rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ σ)
    have : σ b ≠ 0 := by simpa using hb
    rw [eval_add, eval_one, eval_mul, eval_X, eval_C, neg_mul, inv_mul_cancel₀ this, add_neg_cancel]
  simpa [he] using congrArg (eval (-(σ b)⁻¹)) hp

variable (k : Type*) [Field k] [NumberField k] [Algebra k F]
local notation "D" => F ≃ₐ[k] F

private lemma theta : ∃ θ : 𝓞 F, θ ≠ 0 ∧ ∀ g : D, g ≠ 1 → g • θ ≠ θ := by
  let pb := Field.powerBasisOfFiniteOfSeparable k F
  have ha : IsAlgebraic ℤ pb.gen :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨n, hn, hn'⟩ := ha.exists_integral_multiple
  let x : 𝓞 F := ⟨n • pb.gen, hn'⟩
  have hx (g : D) (hg : g ≠ 1) : g • x ≠ x := by
    intro he
    have h : g (n • pb.gen) = n • pb.gen := congrArg (fun y : 𝓞 F => (y : F)) he
    rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at h
    have hnF : (n : F) ≠ 0 := by exact_mod_cast hn
    have he' : g.toAlgHom = (1 : D).toAlgHom := pb.algHom_ext (mul_left_cancel₀ hnF h)
    have H := DFunLike.congr_fun he'
    exact hg (AlgEquiv.ext H)
  by_cases hx' : x = 0
  · exact ⟨1, one_ne_zero, fun g hg => False.elim (hx g hg (by simp [hx']))⟩
  exact ⟨x, hx', hx⟩

private lemma sparse' (t : 𝓞 F) (ht : t ≠ 0) :
    ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ (∀ g : D, g • t ∉ P) ∧
      ∃ x ∈ P, ∀ g : D, g ≠ 1 → g • x ∉ P := by
  classical
  let := AlgEquiv.fintype k F
  obtain ⟨θ, hne, hθ⟩ := theta (F := F) k
  let δ := ∏ g ∈ (Finset.univ.erase (1 : D)), (g • θ - θ)
  have hd : δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g hg =>
    sub_ne_zero.mpr (hθ _ (Finset.mem_erase.mp hg).1)
  let a := ∏ g : D, g • (t * δ)
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => by
    simpa only [ne_eq, smul_eq_zero_iff_eq] using mul_ne_zero ht hd
  have ha' (g : D) : g • a = a := by
    unfold a
    simp only [Finset.smul_prod', ← mul_smul]
    exact Equiv.prod_comp (Equiv.mulLeft g) (fun h : D => h • (t * δ))
  obtain ⟨m, hm⟩ := schur (a * θ) (mul_ne_zero ha hne)
  let c := m • a
  let x := 1 + c * θ
  have hn : ¬ IsUnit x := by simpa [x, c, nsmul_eq_mul, mul_assoc]
  obtain ⟨P, hP, hx⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hn)
  have hx : x ∈ P := hx (Ideal.subset_span (Set.mem_singleton _))
  have hc : c ∉ P := by
    intro h
    have := P.sub_mem hx (P.mul_mem_right θ h)
    exact hP.isPrime.one_notMem (by simpa only [x, add_sub_cancel_right] using this)
  have hd' (g : D) : g • (t * δ) ∉ P := by
    intro h
    have h' : a ∈ P := Ideal.IsPrime.prod_mem_iff.mpr ⟨g, Finset.mem_univ _, h⟩
    exact hc (nsmul_mem h' _)
  refine ⟨P, hP, fun g h => hd' g ?_, x, hx, fun g hg h => hd' 1 ?_⟩
  · rw [smul_mul']
    exact P.mul_mem_right _ h
  · have he : g • c = c := (smul_comm g m a).trans (by rw [ha'])
    unfold x at h
    rw [smul_add, smul_one, smul_mul', he] at h
    have h' := P.sub_mem h hx
    unfold x at h'
    rw [add_sub_add_left_eq_sub, ← mul_sub] at h'
    rw [one_smul]
    exact P.mul_mem_left t (Ideal.IsPrime.prod_mem_iff.mpr ⟨g, by simpa,
      (hP.isPrime.mem_or_mem h').resolve_left hc⟩)

omit [NumberField F] in
private lemma mul_notMem_sq {P : Ideal (𝓞 F)} (hP : P.IsMaximal) {x a : 𝓞 F}
    (hx : x ∈ P) (hx' : x ∉ P ^ 2) (ha : a ∉ P) : x * a ∉ P ^ 2 := by
  obtain ⟨y, b, hb, he⟩ := hP.exists_inv ha
  intro h
  apply hx'
  rw [← mul_one x, ← he, mul_add, mul_comm y, ← mul_assoc]
  exact (P ^ 2).add_mem ((P ^ 2).mul_mem_right _ h) (by rw [sq]; exact Ideal.mul_mem_mul hx hb)

private lemma sparse (t : 𝓞 F) (ht : t ≠ 0) :
    ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ (∀ g : D, g • t ∉ P) ∧
      ∃ x ∈ P, x ∉ P ^ 2 ∧ ∀ g : D, g ≠ 1 → g • x ∉ P := by
  classical
  let := AlgEquiv.fintype k F
  obtain ⟨P, hP, ht', x, hx, hx'⟩ := sparse' k t ht
  refine ⟨P, hP, ht', ?_⟩
  by_cases hx'' : x ∈ P ^ 2
  · let d := ∏ g ∈ (Finset.univ.erase (1 : D)), g • x
    have hd : d ∉ P := by
      intro h
      obtain ⟨g, hg, hh⟩ := Ideal.IsPrime.prod_mem_iff.mp h
      exact hx' g (Finset.mem_erase.mp hg).1 hh
    have gd (g : D) (hg : g ≠ 1) : g • d ∈ P := by
      unfold d
      rw [Finset.smul_prod']
      exact Ideal.IsPrime.prod_mem_iff.mpr ⟨g⁻¹, by simpa, by simpa⟩
    obtain ⟨c, hc, hc'⟩ := P.exists_mem_pow_notMem_pow_succ (NeZero.ne _) hP.ne_top 1
    rw [pow_one] at hc
    refine ⟨x + c * d, P.add_mem hx (P.mul_mem_right _ hc), fun h => ?_, fun g hg h => ?_⟩
    · exact mul_notMem_sq hP hc hc' hd (by simpa using (P ^ 2).sub_mem h hx'')
    · rw [smul_add, smul_mul'] at h
      exact hx' g hg (by simpa using P.sub_mem h (P.mul_mem_left (g • c) (gd g hg)))
  exact ⟨x, hx, hx'', hx'⟩

omit [NumberField F] in
private lemma no_sq {P : Ideal (𝓞 F)} (hP : P.IsMaximal) {x : 𝓞 F}
    (hx : x ∈ P) (hx' : x ∉ P ^ 2) (a : F) : a ^ 2 ≠ x := by
  intro h
  have hi : IsIntegral ℤ (a ^ 2) := h ▸ x.property
  let c : 𝓞 F := ⟨a, IsIntegral.of_pow (by decide) hi⟩
  have he : c ^ 2 = x := RingOfIntegers.ext h
  have hc : c ∈ P := hP.isPrime.mem_of_pow_mem 2 (he ▸ hx)
  rw [← he, sq, sq] at hx'
  exact hx' (Ideal.mul_mem_mul hc hc)

/-- Two elements whose Galois orbits together give independent square classes. -/
theorem independent_pair :
    ∃ x : Bool → F, ∀ s : Finset (Bool × (D)), s.Nonempty →
      ∀ a : F, a ^ 2 ≠ ∏ i ∈ s, i.2 (x i.1) := by
  classical
  obtain ⟨P, hP, -, x, hx, hx', gx⟩ := sparse (F := F) k 1 one_ne_zero
  have hxne : x ≠ 0 := fun h => hx' (by rw [h]; exact (P ^ 2).zero_mem)
  obtain ⟨Q, hQ, gx', y, hy, hy', gy⟩ := sparse k x hxne
  let t : Bool → 𝓞 F := fun b => if b then y else x
  refine ⟨fun b => t b, fun s hs a h => ?_⟩
  have aux (i : Bool) (g : D) (hi : (i, g) ∈ s) (R : Ideal (𝓞 F)) (hR : R.IsMaximal)
      (ht : t i ∈ R) (ht' : t i ∉ R ^ 2)
      (gt : ∀ j f, (j, f) ∈ s → (j, f) ≠ (i, g) → (g⁻¹ * f) • t j ∉ R) : False := by
    let z (r : Bool × (D)) := (g⁻¹ * r.2) • t r.1
    let u := ∏ r ∈ s.erase (i, g), z r
    have hu : u ∉ R := by
      intro h
      obtain ⟨⟨j, f⟩, hj, h⟩ := Ideal.IsPrime.prod_mem_iff.mp h
      exact gt j f (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1 h
    apply no_sq hR (R.mul_mem_right u ht) (mul_notMem_sq hR ht ht' hu) (g⁻¹ a)
    have e : t i * u = ∏ r ∈ s, z r := by
      rw [← Finset.mul_prod_erase _ z hi]
      have : z (i, g) = t i := by simp [z]
      rw [this]
    rw [e, ← map_pow, h, map_prod]
    exact (map_prod (algebraMap (𝓞 F) F) z s).symm
  by_cases h : ∃ g : D, (true, g) ∈ s
  · obtain ⟨g, hg⟩ := h
    apply aux true g hg Q hQ hy hy'
    rintro (_|_) f - hf
    · exact gx' _
    · exact gy _ (mt inv_mul_eq_one.mp fun he => hf (by rw [he]))
  · obtain ⟨⟨_|_, g⟩, hg⟩ := hs
    · apply aux false g hg P hP hx hx'
      rintro (_|_) f hh hf
      · exact gx _ (mt inv_mul_eq_one.mp fun he => hf (by rw [he]))
      · exact False.elim (h ⟨_, hh⟩)
    exact h ⟨_, hg⟩

end OAI.NumberTheory.Langlands.Conjugacy
