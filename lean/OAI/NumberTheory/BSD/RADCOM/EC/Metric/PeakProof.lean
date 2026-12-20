module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.PeakAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.PeakSection

/-!
# Peak change of basis

The translates of a peaked section give a well-conditioned spanning
family by the trace-basis calculation. Select columns by maximal minor,
then approximate over the prescribed field at the given embedding.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Peak

open AG OAI.NumberTheory.RankCircuits.EC Matrix

section Select
variable {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι]


private lemma select (v : Abs none) (w : ι → m → KB) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ j, ∃ c : ι → KB, ∑ i, c i • w i = Pi.single j 1 ∧ ∀ i, v.abs (c i) ≤ K) :
    ∃ (A : Matrix m m KB) (s : m → ι),
      IsUnit A.det ∧
      (∀ i, A.col i = w (s i)) ∧
      ∀ i j, v.abs (A⁻¹ i j) ≤ Fintype.card ι * K := by
  choose c he hc using h
  let M (s : m → ι) := (Matrix.of (fun i => w (s i)))ᵀ
  have hz : ∃ s, (M s).det ≠ 0 := by
    by_contra! bad
    let D := (detRowAlternating (n := m) (R := KB)).toMultilinearMap
    apply (one_ne_zero (α := KB))
    have e : D (fun j => ∑ i, c j i • w i) = 1 := by
      simp_rw [he]
      have e : Matrix.of (fun j : m => Pi.single j (1:KB)) = 1 := by
        ext i j
        simp [Pi.single_apply, one_apply, eq_comm]
      exact (congrArg det e).trans det_one
    rw [← e, D.map_sum (fun j i => c j i • w i)]
    apply Finset.sum_eq_zero
    intro s _
    rw [D.map_smul_univ (fun j => c j (s j)) (fun j => w (s j))]
    have g : D (fun j => w (s j)) = 0 := (det_transpose _).symm.trans (bad s)
    rw [g, smul_zero]

  obtain ⟨s₀,h₀⟩ := hz
  have : Nonempty (m → ι) := ⟨s₀⟩
  obtain ⟨s,hs⟩ := Finite.exists_max (fun t => v.abs (M t).det)
  let A := M s
  have p : 0 < v.abs A.det := (v.abs.pos h₀).trans_le (hs _)
  have u : IsUnit A.det := isUnit_iff_ne_zero.mpr (fun h => by simp [h] at p)
  refine ⟨A, s, u, fun _ => rfl, fun i j => ?_⟩
  rw [← mul_le_mul_iff_right₀ p, ← map_mul]
  have e := congrFun (A.det_smul_inv_mulVec_eq_cramer (Pi.single j 1) u) i
  rw [mulVec_single_one] at e
  change A.det * A⁻¹ i j = _ at e
  rw [e, ← he, map_sum, Finset.sum_apply, mul_comm (v.abs A.det), mul_assoc]
  have ub k : v.abs ((A.cramer) (c j k • w k) i) ≤ K * v.abs A.det := by
    have eq : A.updateCol i (w k) = M (Function.update s i k) := by
      ext x y
      by_cases hy : y = i <;> simp [A, M, hy]
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, cramer_apply, eq]
    exact mul_le_mul (hc _ _) (hs _) (v.abs.nonneg _) hK
  simpa only [archLoss_none, Finset.card_univ] using
    v.sum_le Finset.univ (mul_nonneg hK p.le) (fun k _ => ub k)

end Select

section Approx

open Filter Topology

variable (σ : Emb KB none) (F : NF)


private lemma seq (h : kbRootI.val ∈ F) (z : ℂ) :
    ∃ a : ℕ → F, Tendsto (fun n => (σ.restr F (a n) : ℂ)) atTop (𝓝 z) := by
  obtain ⟨i,hi⟩ : ∃ i : F, σ.restr F i = Complex.I := by
    rcases (kbRootI.map σ).eq_or_eq_neg complexRootI with h'|h'
    · exact ⟨⟨_,h⟩, congrArg RootI.val h'⟩
    refine ⟨-⟨_,h⟩, ?_⟩
    rw [map_neg]
    exact (congrArg Neg.neg (congrArg RootI.val h')).trans (neg_neg _)
  obtain ⟨x,-,-,hx⟩ := Real.exists_seq_rat_strictMono_tendsto z.re
  obtain ⟨y,-,-,hy⟩ := Real.exists_seq_rat_strictMono_tendsto z.im
  refine ⟨fun n => x n + y n * i, ?_⟩
  simpa only [map_add, map_mul, map_ratCast, hi, Complex.ofReal_ratCast, Complex.re_add_im] using
    hx.ofReal.add (hy.ofReal.mul_const Complex.I)


variable {m : Type} [Fintype m] [DecidableEq m]

private lemma approx (h : kbRootI.val ∈ F) {A : Matrix m m KB} (ha : IsUnit A.det)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B D : Matrix m m KB, B * D = 1 ∧ (∀ i j, B i j ∈ F) ∧ (∀ i j, D i j ∈ F) ∧
      (∀ i j, σ.av.abs (B i j - A i j) ≤ ε) ∧
      (∀ i j, σ.av.abs (D i j - A⁻¹ i j) ≤ ε) := by
  let σ' : KB →+* ℂ := σ
  let A' := σ'.mapMatrix A
  let τ : F →+* ℂ := σ.restr F
  have p : A'.det ≠ 0 := by
    rw [← σ'.map_det]
    exact (ha.map _).ne_zero
  choose a hseq using fun i j => seq σ F h (A' i j)
  let X (n : ℕ) := Matrix.of (fun i j => a i j n)
  let Y n := τ.mapMatrix (X n)
  have lim : Tendsto Y atTop (𝓝 A') :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hseq i))
  have limdet : Tendsto (fun n => (Y n).det) atTop (𝓝 A'.det) :=
    (continuous_id.matrix_det.tendsto A').comp lim
  have liminv : Tendsto (fun n => (Y n)⁻¹) atTop (𝓝 A'⁻¹) :=
    (continuousAt_matrix_inv A' (by
      rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ p)).tendsto.comp lim

  have close {Z : ℕ → Matrix m m ℂ} {B} (l : Tendsto Z atTop (𝓝 B)) :
      ∀ᶠ n in atTop, ∀ i j, dist (Z n i j) (B i j) < ε :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
      Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp l i) j) ε he))
  obtain ⟨n,pn,b,d⟩ := ((limdet.eventually_ne p).and ((close lim).and (close liminv))).exists
  rw [← τ.map_det] at pn
  have e := (X n).mul_nonsing_inv (by simpa using pn)
  let f := algebraMap F KB
  refine ⟨f.mapMatrix (X n), f.mapMatrix (X n)⁻¹, by rw [← map_mul, e, map_one],
    fun i j => F.coe_mem (X n i j), fun i j => F.coe_mem ((X n)⁻¹ i j),
    fun i j => ?_, fun i j => ?_⟩
  · rw [Emb.abs_av, map_sub, ← dist_eq_norm]
    exact (b i j).le
  have e₁ : (Y n)⁻¹ = τ.mapMatrix (X n)⁻¹ :=
    inv_eq_right_inv (by rw [← map_mul, e, map_one])
  have e₂ : A'⁻¹ = σ'.mapMatrix A⁻¹ :=
    inv_eq_right_inv (by rw [← map_mul, A.mul_nonsing_inv ha, map_one])
  rw [e₁, e₂] at d
  rw [Emb.abs_av, map_sub, ← dist_eq_norm]
  exact (d i j).le

end Approx

variable {E : Curve} {σ : Emb KB none} {n : ℕ} {K c : ℝ}

private def gauss (σ : Emb KB none) (n : ℕ) (c : ℝ) (P : E.Point KB) (a : Pt) : ℝ :=
  Real.exp (-c * n * dist (E.arch σ P) a ^ 2)

private lemma raw_matrix [CubeLaw] [UnaryStable] [UnaryCover] [BandBasis]
    (hn : 0 < n) (hk : 0 ≤ K) (h : E.BandBound n σ.av K)
    (hc : 0 < c) {s : V E n} {a : E.Point KB} (ha : 1/2 ≤ valNorm σ.av s a)
    (peak : ∀ P, valNorm σ.av s P ≤ 2 * gauss σ n c P (E.arch σ a)) :
    ∃ (A : Matrix (Fin n) (Fin n) KB) (site : Fin n → Pt),
      IsUnit A.det ∧
      (∀ i j, σ.av.abs (A i j) ≤ K * 2) ∧
      (∀ i j, σ.av.abs (A⁻¹ i j) ≤ (n:ℝ) ^ 2 * (2 * K)) ∧
      ∀ i (P : E.Point KB),
        (n • E.theta KB).size σ.av (E.bandSec KB n (A.col i)) P.toProj ≤
          2 * gauss σ n c P (site i) := by
  have : Finite (Tor E n) := Nat.finite_of_card_ne_zero (by rw [card_tor E hn]; positivity)
  let := Fintype.ofFinite (Tor E n)
  obtain ⟨w, hw, span⟩ := translates hn ha
  let e := E.bandEquiv KB hn
  let W T := e.symm (w T)

  have e_val x : (e x).val = E.bandSec KB n x := by
    rw [show e = E.bandEquiv KB hn from rfl, E.bandEquiv_apply, E.coe_bandBundle]
  obtain ⟨A,t,u,col,inv⟩ := select σ.av W (show 0 ≤ 2 * K by positivity) (by
    intro j
    obtain ⟨f,hf,b⟩ := span (e (Pi.single j 1)) K (fun P => by
      rw [valNorm, e_val, E.bandSec_single, one_smul]
      exact h.single _ _)
    refine ⟨f, ?_, b⟩
    simpa only [map_sum, map_smul, LinearEquiv.symm_apply_apply] using
      congrArg e.symm hf)
  rw [← Nat.card_eq_fintype_card, card_tor E hn, Nat.cast_pow] at inv
  have col' i (P : E.Point KB) : (n • E.theta KB).size σ.av (E.bandSec KB n (A.col i)) P.toProj =
      valNorm σ.av s (P + (t i).val) := by
    rw [← e_val, col, show e (W _) = w (t i) from e.apply_symm_apply _]
    exact hw _ _
  refine ⟨A, fun i => E.arch σ a - E.arch σ (t i).val, u, fun i j => ?_, inv, fun i P => ?_⟩
  · exact h.lower (c := A.col j) (fun P => by
      obtain ⟨P,rfl⟩ := (E.project KB).surjective P
      rw [E.project_apply, col']
      refine (peak _).trans (mul_le_of_le_one_right (by norm_num) ?_)
      rw [gauss, Real.exp_le_one_iff, neg_mul, neg_mul, neg_nonpos]
      positivity) i
  rw [col']
  refine (peak _).trans_eq ?_
  rw [gauss, gauss, map_add, ← dist_add_right (E.arch σ P) _ (E.arch σ (t i).val), sub_add_cancel]


private lemma loss (C : ℝ) (hn : 0 < n) (hk : 1 ≤ K)
    (hk' : K = Real.exp (C * Real.sqrt n)) :
    1 + (n:ℝ)^2 * (2*K) ≤ Real.exp ((C+6) * Real.sqrt n) := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : (n:ℝ)^2 ≤ Real.exp (4 * Real.sqrt n) := by
    rw [show (4:ℝ) = ((2*2:ℕ):ℝ) from by norm_num, Real.exp_nat_mul, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [Real.add_one_le_exp (Real.sqrt n)]) _)
  have h3 : 3 ≤ Real.exp (2 * Real.sqrt n) :=
    le_trans (by linarith [Real.one_le_sqrt.mpr h1]) (Real.add_one_le_exp _)
  calc
    _ ≤ 3 * ((n:ℝ)^2 * K) := by
      linarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) h1) hk]
    _ ≤ Real.exp (2 * Real.sqrt n) * (Real.exp (4 * Real.sqrt n) * K) := by gcongr
    _ = _ := by rw [hk', ← Real.exp_add, ← Real.exp_add]; ring_nf


public theorem peaks [CubeLaw] [UnaryStable] [UnaryCover] [BandBasis] [BandAPI] :
    PeakAPI where
  exists_peak E := by
    obtain ⟨C,hC,band⟩ := BandAPI.bound E
    obtain ⟨c,hc,hc1,pk⟩ := single E
    refine ⟨c, C+6, hc, hc1, by positivity, ?_⟩
    intro n hd σ F hF
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · refine ⟨1,1,0,mul_one _,mul_one _,?_⟩
      simp
    obtain ⟨s,a,ha,h⟩ := pk n hn hd σ
    let K := Real.exp (C * Real.sqrt n)
    have bb : E.BandBound n σ.av K := band n _ _
    have hk : 1 ≤ K := Real.one_le_exp (by positivity)
    obtain ⟨A,t,u,hA,hI,hpk⟩ := raw_matrix hn (by positivity) bb hc ha h
    let ε := Real.exp (-c * n) / K
    have he : 0 < ε := by unfold ε; positivity
    have he1 : ε ≤ 1 := (div_le_one (by positivity)).mpr (le_trans
      (Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_nonpos]; positivity)) hk)
    obtain ⟨B,D,m,b,d,hB,hD⟩ := approx σ F hF u he
    refine ⟨B,D,t,m,mul_eq_one_comm.mp m,b,d,?_,?_,?_⟩

    · intro i j
      rw [← sub_add_cancel (B i j) (A i j)]
      refine (σ.av.abs.add_le _ _).trans (le_trans
        (add_le_add ((hB i j).trans he1) ((hA i j).trans ?_)) (loss C hn hk rfl))
      rw [mul_comm K]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast hn))
    · intro i j
      rw [← sub_add_cancel (D i j) (A⁻¹ i j)]
      exact (σ.av.abs.add_le _ _).trans
        ((add_le_add ((hD i j).trans he1) (hI i j)).trans (loss C hn hk rfl))
    · intro i P
      let g := gauss σ n c P (t i)
      have pg : 0 < g := Real.exp_pos _
      have eg : K * ε ≤ g := by
        unfold ε g gauss
        rw [mul_div_cancel₀ _ (Real.exp_ne_zero _), Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff,
          dist_eq_norm]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _)
          ((Pt.norm_le _).trans (by norm_num)))
      change (n • E.theta KB).size σ.av (E.bandSec KB n (B.col i)) _ ≤ 10 * g
      rw [← sub_add_cancel (B.col i) (A.col i), map_add]
      refine (Line.size_add_le ..).trans ?_
      rw [archLoss_none]
      refine (mul_le_mul_of_nonneg_left (max_le (le_trans
        (bb.upper he.le (c := B.col i - A.col i) (fun j => hB j i) _)
        (eg.trans (show g ≤ 2 * g by linarith only [pg]))) (hpk i P)) (by norm_num)).trans ?_
      linarith only [pg]

end OAI.NumberTheory.BSD.RADCOM.Peak
