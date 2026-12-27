module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.Defs

/-!
# From second and fourth moments to a peek

Choose phase before Hermitian symmetrization; use the same moment
bounds on its eigenvalues to see many positive eigenvalues. Then
we can peek even avoiding a small list of columns.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment

open Matrix Kernel Finset Complex
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι]

public lemma hs_nonneg (A : Mat ι) : 0 ≤ hs A := by unfold hs; positivity

public lemma trace_hs (A : Mat ι) : (A*Aᴴ).trace = hs A := by
  simp [trace, mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]

public lemma hs_smul (z : ℂ) (A : Mat ι) : hs (z • A) = ‖z‖^2 * hs A := by
  simp [hs,mul_pow,mul_sum]

public lemma hs_add (A B : Mat ι) : hs (A+B) ≤ 2*(hs A + hs B) := by
  simp only [hs, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A i j) (B i j)) 2).trans ?_
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

public lemma hs_sum {I : Type} (s : Finset I) (A : I → Mat ι) :
    hs (∑ n ∈ s, A n) ≤ #s * ∑ n ∈ s, hs (A n) := by
  unfold hs
  conv_rhs =>
    rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.sum_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun n => ‖A n i j‖)

/-- Mixed trace. -/
public lemma mixed (A B : Mat ι) : (Aᴴ*A*(Bᴴ*B)).trace = hs (A*Bᴴ) := by
  rw [← trace_hs, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc _ B Aᴴ,trace_mul_cycle (A*Bᴴ)]
  simp only [Matrix.mul_assoc]

private lemma adj_fourth (A : Mat ι) : hs (Aᴴ*A) = hs (A*Aᴴ) := by
  apply Complex.ofReal_injective
  rw [← trace_hs, ← mixed, conjTranspose_mul, conjTranspose_conjTranspose]

private lemma hs_self (A : Mat ι) : hs (A*A) ≤ hs (A*Aᴴ) := by
  let X := Aᴴ * A
  let Y := A*Aᴴ
  have hx : Xᴴ = X := by simp [X]
  have hy : Yᴴ = Y := by simp [Y]
  have hxy : (X*Y).trace = hs (A*A) := by simpa using mixed A Aᴴ
  have h : hs (X-Y) = hs X - hs (A*A) - (hs (A*A) - hs Y) := by
    apply Complex.ofReal_injective
    push_cast
    rw [← trace_hs, ← trace_hs X, ← trace_hs Y,conjTranspose_sub,hx,hy]
    rw [sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,trace_mul_comm Y X,hxy]
  linarith [hs_nonneg (X-Y), adj_fourth A]

private lemma sym_fourth (A : Mat ι) :
    hs ((A+Aᴴ)*(A+Aᴴ)) ≤ 16 * hs (A*Aᴴ) := by
  have u := hs_self Aᴴ
  rw [conjTranspose_conjTranspose,adj_fourth] at u
  rw [add_mul,mul_add,mul_add]
  exact (hs_add ..).trans (by
    linarith [hs_add (A*A) (A*Aᴴ), hs_add (Aᴴ*A) (Aᴴ*Aᴴ), adj_fourth A, hs_self A])

private lemma sym_lower (A : Mat ι) (h : 0 ≤ (A*A).trace.re) :
    2 * hs A ≤ hs (A+Aᴴ) := by
  have e := trace_hs (A+Aᴴ)
  rw [conjTranspose_add,conjTranspose_conjTranspose,add_mul,mul_add,mul_add,
    trace_add,trace_add,trace_add,trace_mul_comm Aᴴ A,trace_hs, ← conjTranspose_mul,
    trace_conjTranspose] at e
  have := congrArg re e
  simp at this
  linarith

private lemma phase (A : Mat ι) (p : Prop)
    (h : p → A.trace = 0 ∧ (A*A).trace = 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (p → z = 1) ∧ 0 ≤ (z • A).trace.re ∧
      0 ≤ ((z • A)*(z • A)).trace.re := by
  by_cases hp : p
  · exact ⟨1,norm_one,fun _ => rfl,by simp [(h hp).1],by simp [(h hp).2]⟩
  obtain ⟨z,nz,hz⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ 0 ≤ ((z • A)*(z • A)).trace.re := by
    rcases le_total 0 (A*A).trace.re with g|g
    · exact ⟨1,norm_one,by simpa⟩
    refine ⟨I, norm_I, ?_⟩
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,I_mul_I]
    simpa
  rcases le_total 0 (z • A).trace.re with g|g
  · exact ⟨_,nz,by simp [hp],g,hz⟩
  exact ⟨-z, by simpa, by simp [hp], by rw [neg_smul,trace_neg,neg_re]; linarith,
    by rw [neg_smul, neg_mul_neg]; exact hz⟩

variable [DecidableEq ι]

private lemma power {A : Mat ι} (h : A.IsHermitian) (n : ℕ) :
    (A^n).trace = ((∑ i, h.eigenvalues i ^ n : ℝ) : ℂ) := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle]
  simp [diagonal_pow]

private lemma scalar (x : ℝ) {δ : ℝ} (hp : 0 < δ) :
    x^2 + x ≤ 2*x^4 + 2*δ + (if δ ≤ x then 2 else 0) := by
  have hx : x^2 - |x| ≤ 2*x^4 := by
    rcases le_total |x| 1 with h|h
    · nlinarith [sq_abs x,abs_nonneg x,sq_nonneg (x^2)]
    have : 1 ≤ x^2 := by nlinarith [sq_abs x]
    nlinarith [abs_nonneg x]
  split_ifs with hd
  · nlinarith [sq_nonneg (x-1), sq_nonneg (x^2-1)]
  · rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h] at hx; linarith
    · rw [abs_of_nonneg h] at hx; linarith

private lemma many {δ K : ℝ} (hp : 0 < δ) (hk : 0 < K)
    {A : Mat ι} (ha : A.IsHermitian) (h : 0 ≤ A.trace.re)
    (hs2 : 8 * δ * Fintype.card ι * K^2 ≤ hs A)
    (hs4 : hs (A*A) ≤ δ * Fintype.card ι * K^4) :
    ∃ s : Finset ι, 2 * δ * Fintype.card ι ≤ #s ∧ ∀ i ∈ s, δ * K ≤ ha.eigenvalues i := by
  let y i := ha.eigenvalues i / K
  have p (n : ℕ) : (∑ i, (y i)^n) = (A^n).trace.re / K^n := by
    simp only [y, div_pow, ← sum_div, power ha, ofReal_re]
  have h1 : 0 ≤ ∑ i, y i := by
    rw [show ∑ i, y i = A.trace.re / K by simpa using p 1]
    exact div_nonneg h hk.le
  have e : (A^2).trace = hs A := by rw [sq,← trace_hs,ha.eq]
  have e' : (A^4).trace = hs (A*A) := by
    rw [show A^4 = A^2*A^2 by rw [← pow_add],sq, ← trace_hs,conjTranspose_mul,ha.eq]
  have h2 : 8*δ*Fintype.card ι ≤ ∑ i, (y i)^2 := by
    rw [p,e,ofReal_re, le_div_iff₀ (by positivity)]
    exact hs2
  have h4 : (∑ i, (y i)^4) ≤ δ*Fintype.card ι := by
    rw [p,e',ofReal_re, div_le_iff₀ (by positivity)]
    exact hs4
  refine ⟨univ.filter (fun i => δ ≤ y i),?_,fun i hi => (le_div_iff₀ hk).mp (mem_filter.mp hi).2⟩
  have := sum_le_sum (s := univ) (fun i _ => scalar (y i) hp)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib, ← mul_sum, ← sum_filter] at this
  simp only [sum_const, card_univ,nsmul_eq_mul] at this
  linarith

/-- The bounds force detection even on approximations and after excluding a
small number of columns. The side condition indicates when we want phase one. -/
public lemma force {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ {J : Type} [Fintype J] [DecidableEq J] {A X : Mat J} {L : ℝ}, 0 < L →
      a * Fintype.card J * L^2 ≤ hs A →
      hs (A*Aᴴ) ≤ b * Fintype.card J * L^4 →
      hs (X-A) ≤ ε^2 * Fintype.card J * L^2 →
      (p : Prop) → (p → A.trace = 0 ∧ (A*A).trace = 0) →
      ∀ {α : Type} (s : Finset α), #s ≤ ε * Fintype.card J →
      ∀ col : α → J → ℂ,
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (p → ζ = 1) ∧
      ∃ m : Mask J, (∀ i ∈ s, m.kills (col i)) ∧
        ε * Fintype.card J * L ≤ (m.peek (ζ • X)).re := by
  let c := √(max 1 (64*b/a))
  have hc := Real.one_le_sqrt.mpr (le_max_left 1 (64*b/a))
  change 1 ≤ c at hc
  have cp : 0 < c := by linarith
  let δ := a / (4*c^2)
  have dp : 0 < δ := by unfold δ; positivity
  have da : 8*δ*c^2 ≤ 2*a := by apply le_of_eq; unfold δ; field_simp; ring
  have db : 16*b ≤ δ*c^4 := by
    rw [show δ*c^4 = a*c^2/4 by unfold δ; field_simp]
    have : 64*b/a ≤ c^2 := by
      unfold c
      rw [Real.sq_sqrt (by positivity)]
      exact le_max_right _ _
    linarith [(div_le_iff₀ ha).mp this]
  let ε := min δ (δ^2 / 4)
  have ep : 0 < ε := by unfold ε; positivity
  refine ⟨ε,ep,?_⟩
  intro J _ _ A X L hl h2 h4 he p ph α s hs' col
  obtain ⟨z,nz,z1,hz,hzz⟩ := phase A p ph
  refine ⟨z,nz,z1,?_⟩
  let B := z • A
  let H := B+Bᴴ
  have hH : H.IsHermitian := by simp [H,IsHermitian,add_comm]
  obtain ⟨t,ht,hv⟩ := many dp (mul_pos cp hl) hH (by
    change 0 ≤ B.trace.re at hz
    simp [H]
    linarith) (by
      refine le_trans ?_ (sym_lower B hzz)
      unfold B
      rw [hs_smul,nz,one_pow,one_mul]
      calc
        _ = 8*δ*c^2 * Fintype.card J * L^2 := by ring
        _ ≤ 2*a * Fintype.card J * L^2 := by gcongr
        _ ≤ _ := by linarith)
      ((sym_fourth B).trans (by
        unfold B
        rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,hs_smul,hs_smul,norm_star,nz,
          one_pow,one_mul,one_mul]
        calc
          _ ≤ 16*b * Fintype.card J * L^4 := by linarith
          _ ≤ δ*c^4 * Fintype.card J * L^4 := by gcongr
          _ = _ := by ring))
  obtain ⟨m,mk,hm⟩ := Mask.exists_high (c := δ * (c*L)) (g := 1) hH t (by positivity)
    (by simpa) s col
  refine ⟨m,mk,?_⟩
  simp [H,Mask.peek_conjTranspose] at hm
  have peek : 4*ε*Fintype.card J * L ≤ (m.peek B).re + (m.peek B).re := by
    refine le_trans ?_ hm
    calc
      _ ≤ δ^2 * Fintype.card J * L := by
        have : ε ≤ δ^2 / 4 := min_le_right _ _
        gcongr; linarith
      _ = δ*Fintype.card J * (δ*L) := by ring
      _ ≤ _ := by
        have : (#s:ℝ) ≤ δ * Fintype.card J :=
          hs'.trans (by gcongr; exact min_le_left _ _)
        have dt : δ * Fintype.card J ≤ (#t:ℝ) - #s := by linarith
        exact mul_le_mul dt (by gcongr; exact le_mul_of_one_le_left hl.le hc)
          (by positivity) (le_trans (by positivity) dt)
  have err : -(m.peek (z • (X-A))).re ≤ ε * Fintype.card J * L := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ((m.peek_frobenius _).trans ?_))
    rw [← hs,hs_smul,nz,one_pow,one_mul,← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,
      (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)⟩
  rw [smul_sub,map_sub,sub_re] at err
  unfold B at peek
  linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment
