module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Sheet

/-!
# Press a labelled column to its coarse position

Last coarse-precision step in the mixed jets argument.
Fine, variable precision is already in the
comparisons of the trials; *coarse* here is what each summand in the
finite-column formula banks in advance.

Each summand looks like
`(∑ j, λ j • β j) * term`,
where λ ≡ v mod pᵏ and we have one fixed denominator d for all
the terms. Thus we can force the finite column arbitrarily close
to its position, namely `(∑ j, v j • β j) * (sum of terms)`.
This is used for pitch control of a sheet of approximations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Filter
open scoped ENNReal

namespace Ops

section

variable {p : Nat.Primes}

variable {O : Ops p} {a b : Type} [Finite a] [Finite b]

private theorem on_tail {P : ℕ → ℕ → Prop} {N : ℕ}
    (h : ∀ᶠ i in comap (max N) atTop, P i (max N i)) :
    ∀ᶠ i in comap id atTop, P i (id i) := by
  rw [comap_id]
  have hle : (atTop : Filter ℕ) ≤ comap (max N) atTop :=
    map_le_iff_le_comap.mp (tendsto_atTop_mono (fun _ => le_max_right N _) tendsto_id)
  filter_upwards [h.filter_mono hle, eventually_ge_atTop N] with i h hi
  rwa [max_eq_right hi] at h

theorem Cheap.of_tail {X : ℕ → Matrix a b O.R} {N : ℕ}
    (h : O.Cheap (max N) X) : O.Cheap id X := by
  obtain ⟨c,e,he,h⟩ := h
  exact ⟨c,e,he,on_tail (P := fun i n => O.cost (X i) (polylog c n) ≤
    ENNReal.ofReal (Real.exp (-e * Real.log n ^ 4))) h⟩


theorem Tiny.of_tail {X : ℕ → Matrix a b O.R} {N : ℕ}
    (h : O.Tiny (max N) X) : O.Tiny id X := by
  obtain ⟨c,hc,e,he,h⟩ := h
  exact ⟨c,hc,e,he,on_tail (P := fun i n => O.cost (X i) (-c * (n:ℝ)^2) ≤
    ENNReal.ofReal (Real.exp (-e * Real.log n ^ 4))) h⟩

theorem Brief.of_tail {X : ℕ → Matrix a b O.F} {N : ℕ}
    (h : O.Brief (max N) X) : O.Brief id X := by
  obtain ⟨d,pos,fi,c,p,h⟩ := h
  refine ⟨d,pos,fi,c,p,?_⟩
  exact on_tail (P := fun i n => O.len (d • X i) (n^2) ≤
    ENNReal.ofReal (Real.exp (-c * Real.log n ^ 4))) h

omit [Finite a] [Finite b] in
theorem Cong.of_tail {X : ℕ → Matrix a b O.F} {N : ℕ}
    (h : O.Cong (max N) X) : O.Cong id X := by
  have dv i : mord p i ∣ mord p (max N i) :=
    pow_dvd_pow _ (Nat.pow_le_pow_left (le_max_right N i) _)
  choose d hd using dv
  unfold Cong at *
  have e i : d i • ((mord p (max N i) : ℚ)⁻¹ • X i) = (mord p i : ℚ)⁻¹ • X i := by
    have hp : 0 < d i := Nat.pos_of_mul_pos_left (by rw [← hd i]; exact mord_pos ..)
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, hd, Nat.cast_mul,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  simpa only [e,id_eq] using h.nsmul d


end

variable {p : Nat.Primes} (O : Ops p)
variable {a b c t V : Type} [Fintype t] [Fintype V]

/-- The coarse estimate on a finite-column formula (or partial sum thereof).
Significant because its quantification is independent of the terms. -/
def Align (d k : ℕ) (β : V → Matrix c t O.F) (v : V → ℤ)
    (cut : Matrix t t O.F) (Z : Matrix c t O.F) : Prop :=
  ∀ q : ℚ, (∀ j, O.FI ((p.val ^ k : ℕ) • ((d : ℚ)⁻¹ • q • β j))) →
    O.FI (q • (Z - (∑ j, v j • β j) * cut))

variable {O} {d k : ℕ} {β : V → Matrix c t O.F} {v : V → ℤ}

theorem Align.sum {I : Type} [Fintype I] {cut : I → Matrix t t O.F} {Z : I → Matrix c t O.F}
    (h : ∀ i, O.Align d k β v (cut i) (Z i)) :
    O.Align d k β v (∑ i, cut i) (∑ i, Z i) := by
  intro q hq
  rw [Matrix.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Entries.sum fun i _ => h i q hq

theorem Align.single {M : Matrix t t O.F} {lam : V → ℤ} (hd : 0 < d) (hm : O.FI (d • M))
    (congr : ∃ w, lam = v + (p.val ^ k : ℕ) • w) :
    O.Align d k β v M ((∑ j, lam j • β j) * M) := by
  intro q hq
  obtain ⟨w,rfl⟩ := congr
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  rw [← Matrix.sub_mul, add_sub_cancel_left, Matrix.sum_mul, Finset.smul_sum]
  refine Entries.sum fun j _ => ?_
  rw [smul_assoc, smul_comm _ (w j), Matrix.smul_mul, Matrix.smul_mul, smul_comm q]
  refine Entries.zsmul ?_ _
  have hf := (hq j).mul hm
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_comm q d, ← Nat.cast_smul_eq_nsmul ℚ d,
    inv_smul_smul₀ (by positivity)] at hf
  rwa [smul_comm]

variable [O.Background] [Fintype a] [Fintype b] [Fintype c]

variable {cut : Matrix t t O.F}

lemma Pitch.of_aligned {Z : ℕ → ℕ → Matrix c t O.F}
    {K : ℕ → ℕ} (hd : ∀ k, k ≤ K k)
    (h : ∀ k n, O.Align d (K k) β v cut (Z k n)) :
    O.Pitch (fun k n => Z k n - (∑ j, v j • β j) * cut) := by
  obtain ⟨e,he⟩ := PClear.power (O := O) <|
    Clear.choose (fun j : V => PClear.const ((d : ℚ)⁻¹ • β j)) id
  refine ⟨e, fun i k hk => Eventually.of_forall (fun n => h k n _ (fun j => ?_))⟩
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show i ≤ K k by have := hd k; omega)
  have le : e ≤ l := by have := hd k; omega
  have hp : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [smul_comm (d : ℚ)⁻¹, hl, add_comm i, pow_add,
    mul_smul, ← Nat.cast_smul_eq_nsmul ℚ (p.val ^ i), Nat.cast_pow,
    smul_inv_smul₀ (pow_ne_zero _ hp)]
  exact (he j).of_dvd (pow_dvd_pow _ le)


theorem Sheet.of_aligned {E : Matrix a a O.A} {cp : Matrix b a O.F} {cr : Matrix b a O.R}
    {sx sy : Set O.A} {T : Matrix a c O.A} {X : ℕ → ℕ → Matrix c t O.A}
    {Y : ℕ → ℕ → Matrix b t O.A}
    (pT : E * T = T)
    (h : ∀ k, ∃ (N K : ℕ) (Z : ℕ → Matrix c t O.F),
      k ≤ K ∧
      O.AClear (X k) ∧ O.Cheap (max N) (fun i => O.Rm (X k i)) ∧
      (∀ i, Entries sx (T * X k i)) ∧
      O.Brief (max N) (fun i => O.Fm (X k i) - Z i) ∧
      O.AClear (Y k) ∧ O.Cheap (max N) (fun i => O.Rm (Y k i)) ∧
      (∀ i, Entries sy (Y k i)) ∧
      O.Cong (max N) (fun i => cp * O.Fm T * Z i - O.Fm (Y k i)) ∧
      O.Tiny (max N) (fun i => cr * O.Rm T * O.Rm (X k i) - O.Rm (Y k i)) ∧
      (∀ i, O.Align d K β v cut (Z i))) :
    O.Sheet E cp cr sx sy (O.Fm T * ((∑ j, v j • β j) * cut))
      (fun k n => T * X k n) Y := by
  choose N K Z hd ax cx xs fx ay cy ys fy tiny align using h
  constructor
  · intro k
    refine ⟨⟨(AClear.const T).mul (ax k), ?_, xs k⟩,
      ⟨ay k,(cy k).of_tail,ys k⟩, ?_, ?_⟩
    · simp only [Rm_mul]
      exact (Cheap.arith _ T).mul (cx k).of_tail
    · intro n; rw [← Matrix.mul_assoc, pT]
    · simp only [Rm_mul,← Matrix.mul_assoc]
      exact (tiny k).of_tail
  · intro k
    have t := PClear.mul_brief (PClear.const (cp * O.Fm T)) (fx k).of_tail
    simp only [Fm_mul,← Matrix.mul_assoc]
    simpa only [Matrix.mul_sub,sub_add_sub_cancel] using t.add (fy k).of_tail.brief
  · rw [← Matrix.mul_assoc]
    simpa only [Matrix.mul_sub,sub_sub_sub_cancel_left] using
      ((Pitch.of_aligned hd align).left (cp * O.Fm T)).sub
        (Pitch.of_cong (fun k => (fy k).of_tail))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
