module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.Concentration
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLifts
import all OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.Perron
import all OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.Cost
import all OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.Windows
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericEtaleProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLiftsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.MahlerMeasureProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.SamplingResults


noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds PreimageBounds MahlerSampling MvPolynomial

section

@[expose] public def pbase (m : ℕ) :=
  3 * (m+1) * (2 * (m+1+1)^m)

variable {σ τ : Type} [Fintype σ] [Fintype τ]

lemma perron' (hst : Fintype.card σ = Fintype.card τ + 1) :
    ∃ c, c = pbase (Fintype.card τ) ∧ 0 < c ∧
      ∀ (D : σ → ℕ), (∀ i, 1 ≤ D i) →
      ∀ (f g : σ → MvPolynomial τ ℤ),
        (∀ i, Ticket (f i) (D i)) → (∀ i, Ticket (g i) (D i)) →
    ∃ P : MvPolynomial σ ℤ, P ≠ 0 ∧ Ticket P (c * ∏ i, D i) ∧
      ∀ (R : Type) [CommRing R] (x : τ → R) (y : σ → R),
        (∀ i, IsUnit (aeval x (g i))) →
        (∀ i, aeval x (f i) = y i * aeval x (g i)) →
        aeval y P = 0 := by
  have hpos : 0 < Fintype.card σ := by omega
  -- Write n = #τ; then #σ = n + 1. Take N_i = floor(B / D_i).
  -- Need 2 * (H+1)^n ≤ ∏ (N_i + 1).
  -- 2 * (H+1)^n * ∏ D_i ≤ B^(n+1) by choice of B.
  let C := 2 * (Fintype.card σ + 1) ^ Fintype.card τ
  refine ⟨3 * Fintype.card σ * C, by simp [pbase,C,hst], by unfold C; positivity, ?_⟩
  intro D hD f g hf hg
  let B := C * ∏ i, D i
  have hprod : 0 < ∏ i, D i := Finset.prod_pos fun i _ => hD i
  have hB : 1 ≤ B := Nat.succ_le_of_lt (by unfold B C; positivity)
  rw [mul_assoc, mul_assoc]
  apply rectangular f g D (fun i => B / D i) B hf hg hD (fun i => Nat.div_mul_le_self ..)
  apply le_of_mul_le_mul_right _ hprod
  calc
    _ ≤ 2 * (Fintype.card σ * B + B) ^ Fintype.card τ * ∏ i, D i := by gcongr
    _ = B ^ Fintype.card σ := by
      nth_rw 2 [hst]
      rw [← Nat.succ_mul, mul_pow, pow_succ]
      change 2 * (((Fintype.card σ + 1) ^ _) * B ^ _) * _ = _
      nth_rw 3 [show B = 2 * (Fintype.card σ + 1) ^ Fintype.card τ * ∏ i, D i from rfl]
      ac_rfl
    _ ≤ _ := by
      rw [← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod fun i _ => (Nat.lt_mul_div_succ B (hD i)).le.trans_eq
        (Nat.mul_comm ..)

end

variable {ι : Type} [Fintype ι]

@[expose] public def arm (A : ℝ) (n : ℕ) : ℕ :=
  ⌈max (A+n) (2+n)⌉₊ + 1

@[expose] public def ebase (A : ℝ) (n : ℕ) : ℕ :=
  pbase (n+n) * (arm A n ^ (n+1) * arm A n ^ n)

@[expose] public def fee (A : ℝ) (n : ℕ) : ℝ :=
  3 * ebase A n

local notation "Bundle" => MvPolynomial (Option ι ⊕ ι) ℤ

open scoped MvPolynomialNorm in
lemma elimination' (A : ℝ) :
    ∃ c, c = ebase A (Fintype.card ι) ∧ 0 < c ∧
      ∀ (t : MapConcentration.Tree ι), t.Light A →
        ∃ P : Bundle, P ≠ 0 ∧
          Ticket P (c * t.D ^ Fintype.card ι) ∧ Relation t P := by
  obtain ⟨c, eq, hc, h⟩ := perron'
    (σ := Option ι ⊕ ι) (τ := ι ⊕ ι) (by simp; omega)
  let n := Fintype.card ι
  let m := arm A n
  have hm : max (A + n) (2 + n) < m := by
    exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  have hm₁ : A + n ≤ m := le_trans (le_max_left ..) hm.le
  have hm₂ : 2 + n ≤ m := by exact_mod_cast le_trans (le_max_right ..) hm.le
  have mpos : 0 < m := by omega
  refine ⟨c * (m ^ (n + 1) * m ^ n), by simp [ebase,m,n,eq], by positivity, ?_⟩
  intro t ht
  let dot : MvPolynomial (ι ⊕ ι) ℤ := ∑ i, X (.inl i) * X (.inr i)
  have bilinear : Ticket (-dot) m := by
    constructor
    · rw [totalDegree_neg]
      exact totalDegree_finsetSum_le fun i _ =>
        (totalDegree_mul ..).trans (by rw [totalDegree_X, totalDegree_X]; omega)
    · rw [norm_neg]
      refine (norm_sum_le_of_le _ (fun i _ => norm_mul_le _ _)).trans ?_
      simpa [n] using (show (n : ℝ) ≤ Real.exp m by
        refine (Nat.cast_le.mpr (show n ≤ m by omega)).trans ?_
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  let g (i : Option ι) : MvPolynomial (ι ⊕ ι) ℤ := rename Sum.inl (t.f i)
  have budget (i : Option ι) : Ticket (g i) (m * t.D) := by
    constructor
    · exact (totalDegree_rename_le ..).trans ((t.deg _).trans (le_mul_of_one_le_left
        (by simp) mpos))
    · refine (norm_rename_le ..).trans ((ht _).norm_le.trans ?_)
      rw [Real.exp_le_exp, Nat.card_eq_fintype_card, Nat.cast_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hm₁ (by positivity))
      rw [add_mul]
      gcongr
      exact t.deg _
  obtain ⟨P, hP, htP, hV⟩ := h
    (Sum.elim (fun _ => m) (fun _ => m * t.D))
    (by rintro (_|_); exact mpos; exact Nat.mul_pos mpos t.pos)
    (Sum.elim (fun i => i.elim (-dot) (fun j => X (.inr j))) (fun j => g (some j)))
    (Sum.elim (fun _ => 1) (fun _ => g none))
    (by
      rintro ((_ | i) | i)
      · exact bilinear
      · change Ticket (X (.inr i) : MvPolynomial (ι ⊕ ι) ℤ) m
        exact ⟨by rw [totalDegree_X]; exact mpos, by simp [Real.one_le_exp_iff]⟩
      · exact budget _)
    (by rintro (_|_); exact Ticket.one _; exact budget _)
  refine ⟨P, hP, ?_, ?_⟩
  · simpa [n, Fintype.prod_sum_type, mul_pow, mul_assoc] using htP
  · intro R _ x y he b hb
    apply hV R (Sum.elim x (b ∘ some))
    · rintro (i | i)
      · simp
      · simpa [g, aeval_rename] using he.1
    · rintro ((_ | i) | i)
      · simpa [dot] using (eq_neg_of_add_eq_zero_left hb).symm
      · simp
      · simpa [g, aeval_rename] using he.2 i

open OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly (totalDegree_map_le)

lemma price' [MahlerHeightLaws] (A : ℝ) :
    ∃ c, c = fee A (Fintype.card ι) ∧ 0 < c ∧ ∀ (t : MapConcentration.Tree ι), t.Light A →
      ∃ g : MvPolynomial ι ℚ, g ≠ 0 ∧
      ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
        [Algebra K L] (x : ι → L) (y : ι → K),
        (∀ i, IsIntegral ℤ (y i)) →
        (∀ (σ : K →+* ℂ) i, ‖σ (y i)‖ ≤ 2) →
        aeval y g ≠ 0 →
        Graph t x (algebraMap K L ∘ y) →
        (∀ (F : Type) [Field F] [Algebra K F],
          Function.Injective fun σ : L →ₐ[K] F => σ ∘ x) →
        Module.finrank K L * (1 + Arith.affineHeight x) ≤ c * t.D ^ Nat.card ι := by
  obtain ⟨c, eq, hc, h⟩ := elimination' (ι := ι) A
  refine ⟨3 * c, by rw [eq];rfl, by positivity, ?_⟩
  intro t ht
  obtain ⟨P, hP, htP, hp⟩ := h t ht
  obtain ⟨g, hg, hopen⟩ := open_target P hP
  refine ⟨g, hg, ?_⟩
  intro K L _ _ _ _ _ x y hi hs hy hxy hsep
  have hne := hopen K y hy
  have hb := both x (atTarget P y) hne (AlgebraicClosure K) (hsep _)
    fun σ => factor hp _ _ (by simpa [Function.comp_def] using hxy.map σ.toRingHom)
  rw [mul_add, mul_one, Nat.card_eq_fintype_card]
  have hd := (hb.1.trans (totalDegree_map_le ..)).trans
    ((totalDegree_sumAlgEquiv_le ..).trans htP.1)
  refine (add_le_add (Nat.cast_le.mpr hd) (hb.2.trans (cost P htP y hi hs hne))).trans ?_
  push_cast
  exact le_of_eq (by ring)

open MapConcentration ReturnBounds Module

public lemma window' (A : ℝ) :
    let c := fee A (Nat.card ι)
    0 < c ∧ ∀ (t : MapConcentration.Tree ι) (disk : Set (ι → ℂ)) (m : ℕ), 0 < m →
      t.Light A → t.Hits disk m →
      ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, ∃ H ≥ (1 : ℝ),
        Packets disk H ρ ∧ H * m ≤ c * t.D ^ Nat.card ι * ρ := by
  let k := ℂ
  have := OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.GenericEtale.holds
  have := OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.MahlerHeightLaws.holds
  have sam := OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.EtaleSamplingExists.holds
  have small := small_complex
  intro c
  obtain ⟨c', eq, hc, cost⟩ := price' (ι := ι) A
  have : c' = c := eq.trans (by simp [c, Nat.card_eq_fintype_card])
  clear eq
  subst c'
  refine ⟨hc, ?_⟩
  intro t disk m hm light hits
  obtain ⟨g, hg, cheap⟩ := cost t light
  obtain ⟨e, all_tests⟩ := draw (k := k) (t := t) sam fun y hy => by
    obtain ⟨z, _, hz⟩ := lifts hits y hy
    exact ⟨_, (hz ⟨0, hm⟩).2⟩
  have w : Window disk (c * t.D ^ Nat.card ι / e) ((m : ℝ) / e) := by
    intro T _ _ _ _
    obtain ⟨K, L, _, _, _, _, _, x, y, d, degree, avo, dom⟩ := all_tests T g hg
    rw [← degree]
    refine ⟨L, _, inferInstance, x, dom, ?_, d.mass hits small⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr finrank_pos), mul_comm]
    exact cheap K L x y d.integral d.small avo d.graph d.sep
  obtain ⟨one, le⟩ := bounds w
  have : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; norm_num at one)
  exact ⟨_, ⟨by positivity, le⟩, _, one, OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PacketBridge.holds _ _ _ _ _ w, le_of_eq (by ring)⟩

public lemma unit_cost :
    ∃ ρ ∈ Set.Ioc (0 : ℝ) 1, ∃ H ≥ (1 : ℝ),
      Packets (Metric.ball (0 : ι → ℂ) 1) H ρ ∧ H ≤ fee 3 (Nat.card ι) * ρ := by
  let t : MapConcentration.Tree ι :=
    { D := 1
      pos := Nat.one_pos
      f := fun j => j.elim 1 (fun i => C 3 * X i)
      deg := by
        rintro (_ | i)
        · simp
        · change (C 3 * X i : MvPolynomial ι ℤ).totalDegree ≤ 1
          exact (totalDegree_mul ..).trans (by rw [totalDegree_C, totalDegree_X, zero_add]) }
  have light : t.Light 3 := by
    classical
    rintro (_ | i) d
    · simp [t, coeff_one]
      split <;> simp [Real.exp_nonneg]
    · refine le_trans ?_ (Real.add_one_le_exp _)
      change ‖(C 3 * X i : MvPolynomial ι ℤ).coeff d‖ ≤ _
      rw [MvPolynomial.coeff, coeff_C_mul, coeff_X]
      split <;> norm_num [t, Int.norm_eq_abs]
  have hits : t.Hits (Metric.ball (0 : ι → ℂ) 1) 1 := by
    intro y hy
    refine ⟨fun _ i => y i / 3, fun _ _ _ => Subsingleton.elim .., fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
      intro i
      rw [norm_div, Complex.norm_ofNat]
      linarith only [hy i]
    · simp [t]
    · intro i
      simp [t]; ring
  obtain ⟨r,hr,H,hH,w,b⟩ := (window' 3).2 t _ _ Nat.one_pos light hits
  exact ⟨r,hr,H,hH,w,by simpa [t] using b⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
