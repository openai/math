module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Interpolate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Taylor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart

open Filter
open scoped Topology

open CategoryTheory Polynomial P3.Vol

/-- The scaled chart `r • phi((1+w)/(1-w))`. -/
def g (r : ℝ) (w : ℂ) : ℂ := r * phi ((1+w)/(1-w))

lemma g_zero (r : ℝ) : g r 0 = 0 := by simp [g, phi_one]

lemma cayley_re (w : ℂ) :
    ((1+w)/(1-w)).re = (1-‖w‖^2) / ‖1-w‖^2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
  congr 1
  simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma analyticAt_g (r : ℝ) {w : ℂ} (hw : ‖w‖ < 1) : AnalyticAt ℂ (g r) w := by
  have hn : 1-w ≠ 0 := sub_ne_zero.mpr (Ne.symm (by rintro rfl; simp at hw))
  refine analyticAt_const.mul ((analyticAt_phi ?_).comp
    ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hn))
  rw [cayley_re]
  exact div_pos (by nlinarith [norm_nonneg w]) (by positivity)

def jet (r : ℝ) (n k : ℕ) : ℝ :=
  (iteratedDeriv n (fun w => g r w ^ k) 0).re / n.factorial

open scoped ComplexOrder in
private lemma jet_aux (r : ℝ) (k n : ℕ) {x : ℝ} (hx : |x| < 1) :
    let F := iteratedDeriv n (fun w => g r w ^ k)
    AnalyticAt ℂ F x ∧ ((F x).re : ℂ) = F x := by
  induction n generalizing x with
  | zero =>
    rw [iteratedDeriv_zero]
    refine ⟨(analyticAt_g _ (by simpa)).pow _, ?_⟩
    dsimp [g, phi]
    let y := (1+x)/(1-x)
    have hy : 0 < y := div_pos (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
    rw [show (1+(x : ℂ))/(1-x) = (y : ℂ) by simp [y], Complex.sqrt_of_nonneg (by positivity)]
    generalize Real.sqrt _ = s
    norm_cast
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have h := (ih hx).1
    have hd := h.differentiableAt.hasDerivAt
    exact ⟨h.deriv, (hd.real_of_complex.ofReal_comp.congr_of_eventuallyEq
      ((continuous_abs.continuousAt.eventually (gt_mem_nhds hx)).mono
        fun _ ht => (ih ht).2.symm)).unique hd.comp_ofReal⟩

lemma coe_jet (r : ℝ) (n k : ℕ) : (jet r n k : ℂ) =
    iteratedDeriv n (fun w => g r w ^ k) 0 / n.factorial := by
  have := (jet_aux r k n (x := 0) (by simp)).2
  rw [Complex.ofReal_zero] at this
  simp [jet, this]

/-- Polynomial giving coefficient n of `exp(-t*g(r,w))`. -/
def q (r : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n+1), (jet r n k * (-1)^k / k.factorial) • (X^k)

lemma degree_q (r : ℝ) (n : ℕ) : (q r n).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_smul_le ..).trans
    (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hk)

lemma eval_q (r t : ℝ) (n : ℕ) : Complex.ofReal ((q r n).eval t) =
    iteratedDeriv n (fun w => Complex.exp (-t * g r w)) 0 / n.factorial := by
  let h (w : ℂ) := -t * g r w
  have hg := analyticAt_g r (w := 0) (by simp)
  have hh : AnalyticAt ℂ h 0 := analyticAt_const.mul hg
  have h0 : h 0 = 0 := by simp [h, g_zero]
  obtain ⟨B, hB, eq⟩ := (analyticAt_cexp (z := 0)).exists_eq_sum_add_pow_mul (n+1)
  let R := h^(n+1) * (B ∘ h)
  have hB' : AnalyticAt ℂ (B ∘ h) 0 := AnalyticAt.comp (by rwa [h0]) hh
  have hR : AnalyticAt ℂ R 0 := (hh.pow _).mul hB'
  have hR0 : iteratedDeriv n R 0 = 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR).mp _ n (Nat.lt_succ_self n)
    rw [analyticOrderAt_mul (hh.pow _) hB', analyticOrderAt_pow hh, nsmul_eq_mul]
    exact le_self_add.trans' (le_mul_of_one_le_right' (Order.one_le_iff_ne_zero.mpr
      (analyticOrderAt_ne_zero.mpr ⟨hh,h0⟩)))
  let P (k : ℕ) (w : ℂ) := (- (t : ℂ))^k / k.factorial * g r w ^ k
  have hP (k : ℕ) : AnalyticAt ℂ (P k) 0 := analyticAt_const.mul (hg.pow _)
  have e : (fun w => Complex.exp (-t * g r w)) =
      (∑ k ∈ Finset.range (n+1), P k) + R := by
    ext1 w
    rw [eq, Pi.add_apply, Finset.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have he : ∀ j, iteratedDeriv j Complex.exp = Complex.exp := fun j => by
      induction j <;> simp [iteratedDeriv_succ, *]
    simp [P, he]; ring
  rw [e, iteratedDeriv_add (Finset.analyticAt_sum _ (fun k _ => hP k)).contDiffAt
    hR.contDiffAt, hR0, add_zero, iteratedDeriv_sum (fun k _ => (hP k).contDiffAt),
    q, eval_finsetSum, Complex.ofReal_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDeriv_const_mul_field]
  simp [coe_jet]
  ring

open P4.Interp in
private lemma eval_q_add (r s t : ℝ) (n : ℕ) :
    (q r n).eval (s+t) = ∑ p ∈ Finset.antidiagonal n,
      (q r p.1).eval s * (q r p.2).eval t := by
  let A (s : ℝ) (w : ℂ) := Complex.exp (-s * g r w)
  have ha (u) : AnalyticAt ℂ (A u) 0 :=
    (analyticAt_const.mul (analyticAt_g _ (by simp))).cexp
  have ea : A (s+t) = A s * A t := by
    ext1; simp [A, ← Complex.exp_add]; ring_nf
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, eval_q, ← coeff_taylor]
  change PowerSeries.coeff n (P4.Interp.taylor 0 (A (s+t))) = _
  rw [ea, taylor_mul (ha _) (ha _), PowerSeries.coeff_mul]

variable {D : Type*} [Category D] [Preadditive D] [Linear ℝ D] {A B M : D}

def subst (r : ℝ) (F : Series A B) : Series A B :=
  fun n => moment F (q r n)

lemma subst_atom (r t : ℝ) (f : A ⟶ B) (n : ℕ) :
    subst r (Formal.atom t f) n = (q r n).eval t • f := moment_atom ..

lemma subst_eq (r : ℝ) (F : Series A B) (n : ℕ) :
    subst r F n = ∑ k ∈ Finset.range (n+1), jet r n k • F k := by
  simp only [subst, q, map_sum, map_smul, moment_X_pow, smul_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by simp [Nat.factorial_ne_zero]),
    mul_assoc, ← mul_pow]
  simp

lemma subst_const (r : ℝ) (f : A ⟶ B) :
    subst r (Formal.const f) = Formal.const f := by
  apply Formal.ext; intro n
  have hn : (q r n).eval 0 = if n = 0 then 1 else 0 := by
    apply Complex.ofReal_injective
    cases n <;> simp [eval_q, iteratedDeriv_const]
  simp [subst, hn, ite_smul, Formal.const_apply]

private lemma subst_sum (r : ℝ) {I : Type*} [Fintype I] (F : I → Series A B) :
    subst r (∑ i, F i) = ∑ i, subst r (F i) := by
  apply Formal.ext; intro n; simp [subst]

private lemma subst_eqThrough (r : ℝ) {n : ℕ} {F G : Series A B}
    (h : Formal.EqThrough n F G) : Formal.EqThrough n (subst r F) (subst r G) :=
  fun i hi => h.moment ((degree_q _ i).trans hi)

private lemma atom_mul (r s t : ℝ) (f : A ⟶ B) (h : B ⟶ M) :
    subst r (Formal.atom s f ≫ Formal.atom t h) =
      subst r (Formal.atom s f) ≫ subst r (Formal.atom t h) := by
  rw [Formal.atom_comp_atom]
  apply Formal.ext; intro n
  simp [Formal.comp_apply, subst_atom, eval_q_add, Finset.sum_smul, smul_smul, mul_comm]

lemma subst_comp (r : ℝ) (F : Series A B) (G : Series B M) :
    subst r (F ≫ G) = subst r F ≫ subst r G := by
  apply Formal.ext; intro n
  have hf := (Formal.Carried.of_lt zero_lt_one F).interpolate n
  have hg := (Formal.Carried.of_lt zero_lt_one G).interpolate n
  rw [subst_eqThrough r (hf.comp hg) n le_rfl,
    (subst_eqThrough r hf).comp (subst_eqThrough r hg) n le_rfl]
  unfold Formal.interpolate
  rw [Preadditive.sum_comp, subst_sum, subst_sum, subst_sum, Preadditive.sum_comp]
  simp only [Preadditive.comp_sum, subst_sum, atom_mul]

/-- `exp(b*g(w)) F(g(w))`. -/
def tilt (b : ℝ) (F : Series A B) : Series A B :=
  subst 1 (F ≫ Formal.time B (-b))

lemma tilt_comp (b c : ℝ) (F : Series A B) (G : Series B M) :
    tilt (b+c) (F ≫ G) = tilt b F ≫ tilt c G := by
  have h : Formal.time B (-b) ≫ G = G ≫ Formal.time M (-b) := moment_ext
    (fun p => by rw [Formal.moment_time_comp, Formal.moment_comp_time])
  unfold tilt
  rw [← subst_comp, Category.assoc F (Formal.time _ _),
    ← Category.assoc (Formal.time _ _), h, Category.assoc G, Formal.time_comp_time,
    Category.assoc, neg_add]

lemma tilt_id (X : D) :
    tilt 0 (𝟙 (Formal.of X)) = 𝟙 (Formal.of X) := by
  rw [tilt, Category.id_comp, neg_zero, Formal.time_zero]
  exact subst_const 1 (𝟙 X)

def tilt_coeff (b : ℝ) (n i : ℕ) : ℝ :=
  ((q 1 n).comp (X + C (-b))).coeff i * ((-1)^i * i.factorial)

lemma tilt_eq (b : ℝ) (F : Series A B) (n : ℕ) :
    tilt b F n = ∑ i ∈ Finset.range (n+1), tilt_coeff b n i • F i := by
  rw [tilt, subst, Formal.moment_comp_time, moment_eq_sum]
  apply Finset.sum_subset
  · apply Finset.range_mono
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
    exact Nat.succ_le_succ (degree_q ..)
  · intro i _ hi
    rw [Finset.mem_range] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart
