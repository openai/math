module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Taut

/-!
# Low-degree bounded interpolation
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open ArithmeticGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]


open MvPolynomial
open Module (finrank)
variable {ι : Type} [Fintype ι]

structure Crisp (n : ℕ) (p : MvPolynomial ι K) : Prop where
  short : p.totalDegree ≤ n
  taut : Taut (plug K ι p)

namespace Crisp
variable {n m : ℕ} {p q : MvPolynomial ι K}

lemma mono (h : Crisp n p) (e : n ≤ m) : Crisp m p := ⟨h.short.trans e, h.taut⟩

lemma const {c : K} (hc : ‖c‖ ≤ 1) : Crisp (ι := ι) n (C c) :=
  ⟨by simp, by simpa [plug] using Taut.const (ι := ι) hc⟩

lemma X' (i : ι) : Crisp (K := K) 1 (X i) :=
  ⟨by simp, by simpa [plug] using Taut.rim' (K := K) i⟩

lemma zero : Crisp (K := K) (ι := ι) n 0 :=
  map_zero (C (R := K)) ▸ const (by simp)

lemma add (h : Crisp n p) (g : Crisp n q) : Crisp n (p+q) :=
  ⟨(totalDegree_add ..).trans (max_le h.short g.short),
   by rw [map_add]; exact h.taut.add g.taut⟩

lemma mul (h : Crisp n p) (g : Crisp m q) : Crisp (n+m) (p*q) :=
  ⟨(totalDegree_mul ..).trans (Nat.add_le_add h.short g.short),
   by rw [map_mul]; exact h.taut.mul g.taut⟩

lemma sum {γ : Type} {p : γ → MvPolynomial ι K} (s : Finset γ) (h : ∀ i, Crisp n (p i)) :
    Crisp n (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert _ _ hi ih => rw [Finset.sum_insert hi]; exact (h _).add ih

lemma coeff (h : Crisp n p) (d) : ‖p.coeff d‖ ≤ 1 :=
  (flex_coeff _ _).trans (Taut.iff.mp h.taut)
end Crisp

variable {B : Type} [CommRing B] [Algebra K B] [Module.Finite K B]

private lemma cutdown (x : B →ₐ[K] K) (b : B) (e : x b = 0) :
    ∃ I : Ideal B, finrank K (B ⧸ I) < finrank K B ∧ ∀ a ∈ I, b * a = 0 := by
  let f := LinearMap.mulLeft B b
  refine ⟨LinearMap.ker f, ?_, fun _ h => h⟩
  let g := f.restrictScalars K
  have h : LinearMap.range g ≠ ⊤ := by
    rw [Ne, LinearMap.range_eq_top]
    intro s
    obtain ⟨a,ha⟩ := s 1
    have : x (b*a) = x 1 := congrArg x ha
    simp [e] at this
  change finrank K (B ⧸ LinearMap.ker g) < _
  rw [g.quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_lt h

lemma Taut.shrink {a h : Hoop K ι} (ha : Taut a) (hh : Taut h)
    (φ : Hoop K ι →ₐ[K] B) (good : ∀ x : B →ₐ[K] K, ‖x (φ h)‖ = 1)
    (n : ℕ) (hn : finrank K B ≤ n) :
    ∃ p, Crisp n p ∧ φ (plug K ι p * h) = φ a := by
  induction n using Nat.strong_induction_on generalizing a B with
  | _ n ih =>
    cases subsingleton_or_nontrivial B
    · exact ⟨0, Crisp.zero, Subsingleton.elim ..⟩
    obtain ⟨x⟩ : Nonempty (B →ₐ[K] K) := by
      obtain ⟨I,hI⟩ := Ideal.exists_maximal B
      exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ K I)⟩
    let y := x.comp φ
    have e : ‖y h‖ = 1 := good x
    let c := y a / y h
    have hc : ‖c‖ ≤ 1 := by simpa [c,e] using ha y
    let u := algebraMap K (Hoop K ι) c * h
    have eu : y (a-u) = 0 := by
      have ne : y h ≠ 0 := norm_ne_zero_iff.mp (by rw [e]; simp)
      simp [u,c,ne]
    obtain ⟨b,hb,eb⟩ := (ha.sub ((Taut.const hc).mul hh)).divide y
    rw [eu,map_zero,sub_zero] at eb
    let q i := X i + C (-y (rim K i))
    have ep (i) : plug K ι (q i) = rim K i - algebraMap K _ (y (rim K i)) := by
      simp [plug,q,sub_eq_add_neg]
    have aux (i) : ∃ p, Crisp n p ∧
        φ (plug K ι p * h) = φ ((rim K i - algebraMap K _ (y (rim K i))) * b i) := by
      rw [← ep]
      have z : x (φ (plug K ι (q i))) = 0 := by
        change y _ = 0
        rw [ep]
        simp
      obtain ⟨I,lt,eI⟩ := cutdown x _ z
      let π := Ideal.Quotient.mkₐ K I
      obtain ⟨p,hp,eq⟩ := ih _ (lt.trans_le hn) (hb i) (π.comp φ)
        (fun w => good (w.comp π)) le_rfl
      have hq : Crisp 1 (q i) := (Crisp.X' i).add (Crisp.const (by simp [hoop_norm]))
      refine ⟨q i * p, (hq.mul hp).mono (by omega), ?_⟩
      rw [map_mul (plug K ι), mul_assoc, map_mul, map_mul φ (plug K ι (q i)),
        ← sub_eq_zero, ← mul_sub]
      apply eI
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub]
      exact sub_eq_zero.mpr eq
    choose p hp eq using aux
    refine ⟨C c + ∑ i, p i, (Crisp.const hc).add (Crisp.sum _ hp), ?_⟩
    rw [map_add, add_mul, map_add]
    have ec : plug K ι (C c) * h = u := by simp [plug,u]
    rw [ec, ← eq_sub_iff_add_eq', ← map_sub, eb, map_sum, Finset.sum_mul, map_sum, map_sum]
    exact Finset.sum_congr rfl (fun i _ => eq i)

lemma blow {p : MvPolynomial ι K} {n} (d : p.totalDegree ≤ n)
    (h : ∀ i, ‖p.coeff i‖ ≤ 1) (x : ι → K) (r : ℝ) (hr : 1 ≤ r)
    (hx : ∀ i, ‖x i‖ ≤ r) :
    ‖aeval x p‖ ≤ r ^ n := by
  have r0 := zero_le_one.trans hr
  conv_lhs => rw [p.as_sum,map_sum]
  apply NA.sum_le (pow_nonneg r0 _)
  intro i hi
  rw [aeval_monomial, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (h i)).trans ?_
  rw [Finsupp.prod, norm_prod]
  suffices ∑ j ∈ i.support, i j ≤ n by
    refine le_trans ?_ (pow_le_pow_right₀ hr this)
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun j _ => by rw [norm_pow]; gcongr; exact hx _)
  exact le_trans (le_totalDegree hi) d

lemma point_plug (p : MvPolynomial ι K) (x : HoopPt K ι) :
    x (plug K ι p) = aeval (x ∘ rim K) p := by
  exact AlgHom.congr_fun (show x.comp (plug K ι) = aeval _ by ext; simp [plug]) p

lemma normalize_crisp {p : MvPolynomial ι K} (hp : p ≠ 0) {n} (d : p.totalDegree ≤ n) :
    ∃ c : K, Crisp n (c • p) ∧ flex K ι (plug K ι (c • p)) = 1 := by
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image p.support (fun i => ‖p.coeff i‖)
    (by simpa [Finset.nonempty_iff_ne_empty])
  have hi' := mem_support_iff.mp hi
  let c := (p.coeff i)⁻¹
  have short := (totalDegree_smul_le c p).trans d
  have b (j) : ‖(c • p).coeff j‖ ≤ 1 := by
    rw [coeff_smul, norm_smul, norm_inv, inv_mul_le_iff₀ (by positivity), mul_one]
    by_cases hj : p.coeff j = 0
    · simp [hj]
    exact h _ (mem_support_iff.mpr hj)
  have t : Taut (plug K ι (c • p)) := fun x => by
    rw [point_plug]
    simpa using blow short b (x ∘ rim K) 1 le_rfl (fun i => (hoop_norm x i).le)
  refine ⟨c, ⟨short,t⟩, le_antisymm (Taut.iff.mp t) (le_trans ?_ (flex_coeff _ i))⟩
  simp [c, hi']

end OAI.AlgebraicGeometry.Langlands.Affinoid
