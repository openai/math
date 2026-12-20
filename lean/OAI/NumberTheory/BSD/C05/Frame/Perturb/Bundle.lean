module
public import OAI.NumberTheory.BSD.C05.Frame.Perturb.Matrix
public import OAI.NumberTheory.HeckeWeil.AR.Cone
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory WithLp
namespace OAI.NumberTheory.BSD.GFrame.Perturb
open Matrix
open scoped Matrix.Norms.Frobenius
open HeckeWeil.AR
open scoped RealInnerProductSpace
set_option synthInstance.maxSize 512
attribute [local fun_prop] slow_dir slow_proj slow_sample slow_bad

public structure Bundle (m : ℕ) (E : Type*) (F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Cone F] (B δ L : ℝ) where
  C : Mat m →ₗ[ℝ] E
  f : Mat m → F
  Y : Mat m → F
  hs : ∑ i, ∑ j, ‖C (single i j 1)‖ ^ 2 ≤ (B*m)^2
  trace : ‖C 1‖ ≤ B*√m
  fsize (A) : size (f A) = ‖C A‖
  fdist (A A') : dist (f A) (f A') ≤ ‖C A - C A'‖
  radial {r : ℝ} : 0 ≤ r → ∀ A, f (r • A) = dil r (f A)
  orth (x : Fin m → ℝ) (A : Mat m) : x ⬝ᵥ x = 1 → Aᵀ = A → A *ᵥ x = 0 → ‖A‖ ≤ 4*m →
    pair (f (vecMulVec x x)) (f A) - ⟪C (vecMulVec x x), C A⟫ ≤ δ
  Ydist (A A') : dist (Y A) (Y A') ≤ ‖C A - C A'‖
  lower (A Q) : -(L*δ*‖C Q‖) ≤ pair (Y A) (f Q) - ⟪C A, C Q⟫
  upper (A) : pair (Y A) (f A) - ⟪C A, C A⟫ + dist (Y A) (f A)^2 ≤
    (L*B/√m)*size (Y A)

/-- Numerical parameters. Noise scale will be s. -/
public structure Params (m : ℕ) (B δ L s η : ℝ) : Prop where
  b : 1 ≤ B
  l : 1 ≤ L
  spos : 0 < s
  ηpos : 0 < η
  ηle : η ≤ 1
  δpos : 0 < δ
  dim : L ≤ m
  noise : s * m ≤ √m
  δsmall : δ ≤ B / √m
  δadd : 2*m*√(8*δ) ≤ L*B/√m
  δerr : 4*m*(L*δ*(B*m)) ≤ 1

@[expose] public def cost (m : ℕ) (B L s η : ℝ) :=
  9*B^2/L + (11*L*B^2/(m*(η*s)) + 288*B^2*s^4*m^3 + 6*η*B^2)

namespace Bundle

variable {m : ℕ} {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Cone F] {B δ L : ℝ} (P : Bundle m E F B δ L)

private def h (A Q) := pair (P.Y A) (P.f Q) - ⟪P.C A, P.C Q⟫

public def D (t : ℝ) (A Q : Mat m) := (P.h A Q - P.h (A + t • Q) Q) / t

private theorem fzero : P.f 0 = 0 := by simpa using P.radial le_rfl 0

private theorem hzero (A) : P.h A 0 = 0 := by simp [h,P.fzero]

public theorem slow_of_dist {X : Type*} [PseudoMetricSpace X]
    {f : Mat m → X} (h : ∀ A A', dist (f A) (f A') ≤ ‖P.C A - P.C A'‖) :
    Slow f := by
  have g := lipschitzWith_iff_dist_le_mul.mp
    (LinearMap.toContinuousLinearMap P.C).lipschitzWith
  exact Slow.of_lipschitz (lipschitzWith_iff_dist_le_mul.mpr fun x y =>
    (h x y).trans ((dist_eq_norm ..).symm.le.trans (g x y)))

@[local fun_prop] public theorem slow_f : Slow P.f := P.slow_of_dist P.fdist
@[local fun_prop] public theorem slow_Y : Slow P.Y := P.slow_of_dist P.Ydist

section Slow
variable {X : Type*} [PseudoMetricSpace X] {a q : X → Mat m}

@[local fun_prop] private theorem slow_size {x : X → F} (hx : Slow x) :
    Slow (fun z => size (x z)) := by unfold size; fun_prop

@[local fun_prop] private theorem slow_h (ha : Slow a) (hq : Slow q) :
    Slow (fun z => P.h (a z) (q z)) := by unfold h pair; fun_prop

@[local fun_prop] public theorem slow_D (t : ℝ) (ha : Slow a) (hq : Slow q) :
    Slow (fun z => P.D t (a z) (q z)) := by unfold D; fun_prop

end Slow
attribute [local fun_prop] slow_D slow_size

public theorem D_eq {t : ℝ} (ht : 0 < t) (A Q) :
    P.D t A Q = ‖P.C Q‖^2 -
      (pair (P.Y (A+t • Q)) (P.f Q) - pair (P.Y A) (P.f Q)) / t := by
  rw [D,h,h,map_add,map_smul,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  cash

public theorem D_bound {t : ℝ} (ht : 0 < t) (A Q) :
    0 ≤ P.D t A Q ∧ P.D t A Q ≤ 2*‖P.C Q‖^2 := by
  have a := P.Ydist (A+t • Q) A
  rw [map_add,map_smul,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at a
  have b := abs_pair_sub_left (P.Y (A+t • Q)) (P.Y A) (P.f Q)
  rw [P.fsize] at b
  rw [P.D_eq ht]
  replace b := b.trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))
  constructor <;> cash

section Superadditive

private theorem fpair (A A') :
    ⟪P.C A, P.C A'⟫ ≤ pair (P.f A) (P.f A') := by
  have h := pow_le_pow_left₀ dist_nonneg (P.fdist A A') 2
  rw [dist_sq_eq,P.fsize,P.fsize,norm_sub_sq_real] at h
  cash

private theorem cadd_sq (M N) :
    dist (cadd (P.f N) (P.f M)) (P.f (M+N)) ^ 2 ≤
      2 * (pair (P.f N) (P.f M) - ⟪P.C N, P.C M⟫) := by
  have a : ‖P.C (M+N)‖^2 ≤ pair (cadd (P.f N) (P.f M)) (P.f (M+N)) := by
    refine le_trans ?_ ((add_le_add (P.fpair N _) (P.fpair M _)).trans (pair_cadd ..))
    rw [← inner_add_left,map_add,add_comm (P.C N),real_inner_self_eq_norm_sq]
  have b : ‖P.C (M+N)‖^2 = _ :=
    (congrArg (‖·‖^2) ((map_add P.C M N).trans (add_comm ..))).trans (norm_add_sq_real ..)
  rw [dist_sq_eq,size_sq_cadd,P.fsize,P.fsize,P.fsize]
  cash

private theorem increment (A M Q : Mat m)
    (hd : pair (P.f Q) (P.f M) - ⟪P.C Q, P.C M⟫ ≤ δ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 4) :
    P.h A M + (t * P.h A Q - √(8*δ)*size (P.Y A)) ≤ P.h A (M + t • Q) := by
  let R := cadd (P.f (t • Q)) (P.f M)
  have de : dist R (P.f (M+t • Q)) ≤ √(8*δ) := by
    apply Real.le_sqrt_of_sq_le
    refine (P.cadd_sq M (t • Q)).trans ?_
    rw [P.radial ht,pair_dil_left ht,map_smul,real_inner_smul_left]
    cash [P.fpair Q M]
  have a : t * pair (P.Y A) (P.f Q) + pair (P.Y A) (P.f M) ≤ pair (P.Y A) R := by
    rw [pair_comm _ R,pair_comm _ (P.f M),pair_comm _ (P.f Q),
      ← pair_dil_left ht, ← P.radial ht]
    exact pair_cadd ..
  have b := abs_pair_sub_right (P.Y A) R (P.f (M+t • Q))
  rw [h,h,h,map_add,map_smul,inner_add_right,real_inner_smul_right]
  cash [size_nonneg (P.Y A)]

private theorem defect_extend (Q M : Mat m)
    (hd : pair (P.f Q) (P.f M) - ⟪P.C Q, P.C M⟫ ≤ δ) {s : ℝ} (hs : 0 ≤ s) :
    pair (P.f Q) (P.f (M + s • Q)) - ⟪P.C Q, P.C (M + s • Q)⟫ ≤ δ := by
  have a := abs_pair_sub_right (P.f Q) (P.f (M+s • Q)) (P.f M)
  rw [P.fsize] at a
  have b := P.fdist (M+s • Q) M
  rw [map_add,add_sub_cancel_left,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at b
  rw [map_add,map_smul,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  cash [norm_nonneg (P.C Q)]

variable (b : OrthonormalBasis (Fin m) ℝ (Vect m))

private theorem defect_diag (a : Fin m → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 4) (i : Fin m) :
    pair (P.f (proj (b i))) (P.f (diagonalIn b a)) -
      ⟪P.C (proj (b i)), P.C (diagonalIn b a)⟫ ≤ δ := by
  let c := a - Pi.single i (a i)
  have hz : c i = 0 := by simp [c]
  have e : diagonalIn b a = diagonalIn b c + (a i) • proj (b i) := by
    rw [← diagIn_single, ← map_add, sub_add_cancel]
  rw [e]
  refine P.defect_extend _ _ (P.orth _ _ ?_ (diagIn_symm ..) ?_ ?_) (ha i).1
  · rw [← norm_sq_dot,b.norm_eq_one,one_pow]
  · rw [diagIn_mulVec,hz,zero_smul]
  · refine diagIn_norm _ _ fun j => ?_
    by_cases h : j = i
    · rw [h,hz]; norm_num
    · simpa [c,h,abs_of_nonneg (ha j).1] using (ha j).2

private theorem diag_bound (A : Mat m) (a c : Fin m → ℝ)
    (h0 : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ c i) (h4 : ∀ i, c i ≤ 4) :
    P.h A (diagonalIn b a) +
      (∑ i, (c i - a i) * P.h A (proj (b i)) - m*√(8*δ)*size (P.Y A)) ≤
      P.h A (diagonalIn b c) := by
  let f i := (c i - a i) * P.h A (proj (b i)) - √(8*δ)*size (P.Y A)
  let v (s : Finset (Fin m)) (i : Fin m) := if i ∈ s then c i else a i
  have claim (s : Finset (Fin m)) :
      P.h A (diagonalIn b a) + ∑ i ∈ s, f i ≤ P.h A (diagonalIn b (v s)) := by
    induction s using Finset.induction_on with
    | empty => simp [v]
    | @insert i s hi ih =>
      have hv (j) : v s j ∈ Set.Icc 0 4 := by
        unfold v; split
        · exact ⟨(h0 j).trans (h j),h4 j⟩
        · exact ⟨h0 j,(h j).trans (h4 j)⟩
      have eq : v (insert i s) = v s + Pi.single i (c i - a i) := by
        funext j
        by_cases e : j = i <;> simp [v,e,hi]
      rw [Finset.sum_insert hi,eq,map_add,diagIn_single,add_comm (f i),← add_assoc]
      refine (add_le_add ih le_rfl).trans (P.increment _ _ _
        (P.defect_diag b _ hv i) (sub_nonneg.mpr (h i)) ?_)
      cash only [h0 i, h4 i]
  simpa [v,f,Finset.sum_sub_distrib,mul_assoc] using claim Finset.univ

private theorem form_one (A : Mat m) :
    ∑ i, P.h A (proj (b i)) - m*√(8*δ)*size (P.Y A) ≤ P.h A 1 := by
  simpa [diagIn_one,P.hzero] using
    P.diag_bound b A 0 1 (by simp) (by simp) (by norm_num)

end Superadditive

public theorem op_bound (hB : 0 ≤ B) (A : Mat m) : ‖P.C A‖ ≤ ‖A‖*(B*m) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  exact (hs_bound P.C A).trans (mul_le_mul_of_nonneg_left P.hs (sq_nonneg _))

private theorem hupper (A) : P.h A A ≤ (L*B/√m)*size (P.Y A) :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (P.upper A)

variable {s η : ℝ} (w : Params m B δ L s η)
include w

private theorem hlower (b : OrthonormalBasis (Fin m) ℝ (Vect m)) (i) (A) :
    -(L*δ*(B*m)) ≤ P.h A (proj (b i)) := by
  have g := P.op_bound (zero_le_one.trans w.b) (proj (b i))
  rw [norm_proj,b.norm_eq_one,one_pow,one_mul] at g
  refine le_trans ?_ (P.lower A _)
  cash [w.l,w.δpos]

private theorem one_bound (z : Noise m) (good : bad s z ≤ 1) (A : Mat m)
    (hA : A = sample s z) :
    P.h A 1 ≤ P.h A A + m*√(8*δ)*size (P.Y A) + 3*m*(L*δ*(B*m)) := by
  obtain ⟨b,a,eq,ha⟩ := sample_good s z good
  have eq' := hA.trans eq
  have h := P.diag_bound b A 1 a (by simp) (fun i => (ha i).1) (fun i => (ha i).2)
  rw [diagIn_one,← eq'] at h
  have g : ∑ _ : Fin m, -(3*(L*δ*(B*m))) ≤
      ∑ i, (a i - 1)*P.h A (proj (b i)) := Finset.sum_le_sum fun i _ => by
    cash only [P.hlower w b i A,(ha i).1,(ha i).2,w.l,w.b,w.δpos]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  simp only [Pi.one_apply] at h
  cash

private theorem sum_D (z : Noise m) (good : bad s z ≤ 1) {t : ℝ} (ht : 0 < t)
    (b : OrthonormalBasis (Fin m) ℝ (Vect m)) (A : Mat m) (hA : A = sample s z) :
    ∑ i, t*P.D t A (proj (b i)) ≤ 2*(L*B/√m)*size (P.Y A) + 1 := by
  have step (i) :
      t*P.D t A (proj (b i)) ≤ P.h A (proj (b i)) + L*δ*(B*m) := by
    cash [P.hlower w b i (A+t • proj (b i))] unfold [D]
  refine (Finset.sum_le_sum fun i _ => step i).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  cash [P.one_bound w z good A hA,P.hupper A,P.form_one b A,
    w.δerr, mul_le_mul_of_nonneg_right w.δadd (size_nonneg (P.Y A))]

variable [NeZero m]

omit w in
@[expose] public def avD (t : ℝ) (A : Mat m) :=
  av (angles (Vect m)) fun x => P.D t A (proj x.val)

omit w in
@[local fun_prop] public theorem slow_avD (t : ℝ) : Slow (P.avD t) := by
  unfold avD; fun_prop

omit w in
public theorem avD_nn {t : ℝ} (ht : 0 < t) (A : Mat m) : 0 ≤ P.avD t A :=
  av_nonneg fun _ => (P.D_bound ht _ _).1

omit w in
private theorem avD_bound [FiniteDimensional ℝ E] {t : ℝ} (ht : 0 < t) (A : Mat m) :
    P.avD t A ≤ 6*B^2 := by
  unfold avD
  refine (av_mono (fun x : Dir (Vect m) => (P.D_bound ht A (proj x.val)).2)).trans ?_
  rw [av_const_mul]
  cash [angles_bound P.C P.hs P.trace]

private theorem avD_sample [FiniteDimensional ℝ E] {t : ℝ} (ht : 0 < t) (z : Noise m) :
    P.avD t (sample s z) ≤
      (2*(L*B/√m)*size (P.Y (sample s z)) + 1) / (m*t) + 6*B^2 * bad s z := by
  rcases le_total (bad s z) 1 with g|g
  · have h := frame_av (fun x => t*P.D t (sample s z) (proj x))
      (EuclideanSpace.basisFun _ _) (fun b => P.sum_D w z g ht b _ rfl)
    rw [av_const_mul,Fintype.card_fin] at h
    cash [NeZero.ne m,bad_nn s z] unfold [avD]
  · have hn : 0 ≤ (2*(L*B/√m)*size (P.Y (sample s z)) + 1) / (m*t) := by
      have := size_nonneg (P.Y (sample s z))
      have := zero_le_one.trans w.b
      have := zero_le_one.trans w.l
      positivity
    exact (P.avD_bound ht _).trans (le_add_of_nonneg_of_le hn
      (le_mul_of_one_le_right (by positivity) g))

omit [NeZero m] in
private theorem size_Y (A) : size (P.Y A) ≤ ‖P.C A‖ + L*B/√m := by
  have a := P.upper 0
  rw [P.fzero,pair_zero_right,map_zero,inner_zero_left,dist_origin] at a
  have b := P.Ydist A 0
  rw [map_zero,sub_zero] at b
  cash [size_triangle (P.Y A) (P.Y 0),w.l,w.b]

omit [NeZero m] in
private theorem av_C :
    av (noise m) (fun z => ‖P.C (sample s z)‖) ≤ 4*B*√m := by
  refine (av_sample P.C (mul_nonneg (zero_le_one.trans w.b) (by positivity))
    w.spos.le P.hs).trans ?_
  cash [P.trace,w.noise,w.b]

private theorem av_Y :
    av (noise m) (fun z => size (P.Y (sample s z))) ≤ 5*B*√m := by
  refine (av_mono (fun z => P.size_Y w (sample s z))).trans ?_
  rw [av_add,av_const]
  cash [P.av_C w,w.dim,w.b,NeZero.ne m]

private theorem av_disp :
    av (noise m) (fun z => dist (P.Y (sample s z)) (P.f (sample s z))^2) ≤
      9*L*B^2 := by
  have h (A) : dist (P.Y A) (P.f A)^2 ≤
      L*B/√m * size (P.Y A) + L*δ*‖P.C A‖ := by
    cash [P.upper A,P.lower A A]
  refine (av_mono (fun z => h (sample s z))).trans ?_
  rw [av_add,av_const_mul,av_const_mul]
  have := zero_le_one.trans w.b
  have := zero_le_one.trans w.l
  have := w.δpos
  refine (add_le_add (mul_le_mul_of_nonneg_left (P.av_Y w) (by positivity))
    (mul_le_mul_of_nonneg_left (P.av_C w) (by positivity))).trans ?_
  have rep : L*δ ≤ L*B/√m := by cash [w.l,w.δsmall]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right rep (by positivity))).trans ?_
  cash [NeZero.ne m]

private theorem av_avD [FiniteDimensional ℝ E] {t : ℝ} (ht : 0 < t) :
    av (noise m) (fun z => P.avD t (sample s z)) ≤
      11*L*B^2 / (m*t) + 288*B^2*s^4*m^3 := by
  refine (av_mono (P.avD_sample w ht)).trans ?_
  rw [av_add,av_div_const,av_add,av_const,av_const_mul,av_const_mul]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) ?_
  · cash [P.av_Y w,w.l,w.b,NeZero.ne m]
  · refine (mul_le_mul_of_nonneg_left (av_bad m s) (by positivity)).trans_eq ?_
    ring

omit w [NeZero m] in
private theorem D_scale (n : ℕ) (hn : 0 < n) (t : ℝ) (A Q) :
    ∑ j ∈ Finset.range n, P.D t (A + (j*t) • Q) Q = n * P.D (n*t) A Q := by
  unfold D
  have eq (j : ℕ) :
      A + (j*t) • Q + t • Q = A + ((↑(j+1 : ℕ) : ℝ)*t) • Q := by
    push_cast; rw [add_mul,one_mul,add_smul,add_assoc]
  simp_rw [eq]
  rw [← Finset.sum_div,Finset.sum_range_sub' (fun j => P.h (A+(j*t) • Q) Q),
    Nat.cast_zero,zero_mul,zero_smul,add_zero]
  cash

omit [NeZero m] in
private theorem D_transfer (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (h : n*t ≤ η*s) (Q : Mat m) (hs : Qᵀ = Q) (hone : ‖Q‖ = 1) :
    av (noise m) (fun z => P.D t (sample s z) Q) ≤
      av (noise m) (fun z => P.D (n*t) (sample s z) Q) + η*(2*‖P.C Q‖^2) := by
  have step (j : ℕ) (hj : j ∈ Finset.range n) :
      av (noise m) (fun z => P.D t (sample s z) Q) ≤
      av (noise m) (fun z => P.D t (sample s z + (j*t) • Q) Q) + η*(2*‖P.C Q‖^2) :=
    translate_sample hs hone w.spos (by positivity) (by cash [Finset.mem_range.mp hj])
      w.ηle (fun A => P.D t A Q) (fun A => P.D_bound ht A Q)
  have g := Finset.sum_le_sum step
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,nsmul_eq_mul,← av_sum] at g
  simp_rw [P.D_scale n hn,av_const_mul] at g
  cash

variable [FiniteDimensional ℝ E]

omit w [FiniteDimensional ℝ E] in
private theorem av_swap_D (s t : ℝ) :
    av (noise m) (fun z => P.avD t (sample s z)) =
      av (angles (Vect m)) (fun x => av (noise m)
        fun z => P.D t (sample s z) (proj x.val)) := by
  unfold avD
  exact av_swap (μ := noise m) (ν := angles (Vect m))
    (fun z x => P.D t (sample s z) (proj x.val))

private theorem avD_transfer (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (h : n*t ≤ η*s) :
    av (noise m) (fun z => P.avD t (sample s z)) ≤
      av (noise m) (fun z => P.avD (n*t) (sample s z)) + 6*η*B^2 := by
  have g (x : Dir (Vect m)) :=
    P.D_transfer w n hn ht h (proj x.val) (by simp [proj]) (by simp [norm_proj])
  rw [P.av_swap_D,P.av_swap_D]
  refine (av_mono g).trans ?_
  rw [av_add,av_const_mul,av_const_mul]
  refine add_le_add le_rfl ?_
  cash [angles_bound P.C P.hs P.trace,w.ηpos]

public theorem exists_score {tmax : ℝ} (hmax : 0 < tmax) :
    ∃ t : ℝ, 0 < t ∧ t < tmax ∧ ∃ A,
      dist (P.Y A) (P.f A)^2 / L^2 + P.avD t A ≤ cost m B L s η := by
  have h : 0 < η*s := mul_pos w.ηpos w.spos
  obtain ⟨n,hn⟩ := exists_nat_gt (η*s/tmax)
  have npos : 0 < n := by cash
  let t := η*s/n
  have ht : 0 < t := by cash
  have eq : n*t = η*s := by cash
  obtain ⟨z,hz⟩ := exists_le_av (noise m) (fun z =>
    dist (P.Y (sample s z)) (P.f (sample s z))^2 / L^2 + P.avD t (sample s z))
  refine ⟨t,ht,by cash,sample s z,hz.trans ?_⟩
  rw [av_add,av_div_const,cost]
  refine add_le_add ?_ ((P.avD_transfer w n npos ht eq.le).trans ?_)
  · cash only [P.av_disp w,w.l]
  · rw [eq]
    exact add_le_add (P.av_avD w h) le_rfl

end Bundle

/-! ## Parameters and net selection -/

attribute [local fun_prop] Bundle.slow_D
open Filter

private theorem exists_δ {m : ℕ} {B L s η : ℝ}
    (hb : 1 ≤ B) (hl : 1 ≤ L) (hs : 0 < s) (hm : L ≤ m) (heta : 0 < η) (he : η ≤ 1)
    (hs' : s*m ≤ √m) : ∃ δ, Params m B δ L s η := by
  have mpos : (0:ℝ) < m := by cash
  let F := nhdsWithin (0:ℝ) (Set.Ioi 0)
  have small {f : ℝ → ℝ} {c : ℝ} (h : f 0 < c)
      (hf : Continuous f := by fun_prop) : ∀ᶠ δ in F, f δ < c :=
    (hf.continuousAt.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds
  have h : ∀ᶠ δ in F, Params m B δ L s η := by
    filter_upwards [show ∀ᶠ δ in F, 0 < δ from self_mem_nhdsWithin,
      small (f := fun x => x) (c := B/√m) (by cash),
      small (f := fun x => 2*m*√(8*x)) (c := L*B/√m) (by cash),
      small (f := fun x => 4*m*(L*x*(B*m))) (c := 1) (by cash)]
      with δ hp ha hb' hc
    exact ⟨hb,hl,hs,heta,he,hp,hm,hs',ha.le,hb'.le,hc.le⟩
  exact h.exists

public theorem eventually_params {B κ : ℝ} (hb : 1 ≤ B) (hk : 0 < κ) :
    ∀ᶠ m : ℕ in atTop, ∃ δ L s η, Params m B δ L s η ∧ cost m B L s η ≤ κ := by
  obtain ⟨L,hl,h⟩ : ∃ L : ℝ, 1 ≤ L ∧ 26*B^2/L ≤ κ/2 :=
    ⟨1+52*B^2/κ, by cash, by cash⟩
  obtain ⟨u,hu,eq⟩ : ∃ u : ℝ, 0 < u ∧ u = L^3 := ⟨L^3, by cash, rfl⟩
  have large (c : ℝ) : ∀ᶠ m : ℕ in atTop, c ≤ m :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [large L, large (u^2), large (576*B^2*u^4/κ)] with m hm hs he
  obtain ⟨δ,w⟩ := exists_δ (s := u/m) (η := L⁻¹) hb hl
    (by cash only [hl,hm,hu]) hm (by cash only [hl]) (by cash only [hl])
    (by
      rw [div_mul_cancel₀ _ (by cash only [hl,hm])]
      exact Real.le_sqrt_of_sq_le hs)
  refine ⟨δ,L,u/m,L⁻¹,w,?_⟩
  have red : cost m B L (u/m) L⁻¹ = 26*B^2/L + 288*B^2*u^4/m := by
    unfold cost
    rw [eq]
    have : (0 : ℝ) < m := by cash
    have : 0 < L := by cash
    field_simp
    ring
  rw [red]
  have : 288*B^2*u^4/m ≤ κ/2 := by cash only [hl,hm,he,hk]
  exact (add_le_add h this).trans_eq (add_halves κ)

private theorem near_min {X : Type*} {s : Set X} (hs : s.Nonempty)
    (d : X → ℝ) (hd : ∀ x, 0 ≤ d x) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ s, ∀ x ∈ s, d y ≤ d x + r := by
  obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := exists_lt_of_csInf_lt (hs.image d)
    (lt_add_of_pos_right _ hr)
  have bd : BddBelow (d '' s) := by
    use 0; rintro _ ⟨x,_,rfl⟩; exact hd x
  exact ⟨y,hy,fun x hx => h.le.trans
    (add_le_add (csInf_le bd (Set.mem_image_of_mem _ hx)) le_rfl)⟩

private theorem net {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {s : Set X} (hs : IsCompact s) {c : X → Y} (hc : Continuous c) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, ∀ d : X → ℝ, (∀ x, 0 ≤ d x) →
      ∃ y : Fin n → X, (∀ i, y i ∈ s) ∧ ∀ x ∈ s,
        ∃ i, dist (c x) (c (y i)) ≤ r ∧ d (y i) ≤ d x + r := by
  let U (x : s) := c ⁻¹' Metric.ball (c x.val) (r/2)
  have mem (x : s) : x.val ∈ U x := Metric.mem_ball_self (half_pos hr)
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover U (fun _ => Metric.isOpen_ball.preimage hc)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  refine ⟨Fintype.card t,fun d hd => ?_⟩
  choose y hy h using fun z : s => near_min (s := s ∩ U z) ⟨z,z.prop,mem z⟩ d hd hr
  let e := (Fintype.equivFin t).symm
  refine ⟨fun i => y (e i).val,fun i => (hy _).1, fun x hx => ?_⟩
  obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.mp (ht hx)
  refine ⟨e.symm ⟨z,hz⟩, ?_⟩
  simp only [Equiv.apply_symm_apply]
  refine ⟨?_, h z x ⟨hx,hxz⟩⟩
  refine (dist_triangle_right _ _ (c z.val)).trans ?_
  exact (add_le_add (Metric.mem_ball.mp hxz).le
    (Metric.mem_ball.mp (hy z).2).le).trans_eq (add_halves _)

namespace Bundle

variable {m : ℕ} [NeZero m] {E : Type*} {F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Cone F]
  {B δ L : ℝ} (P : Bundle m E F B δ L)

private theorem via_angles (r : Mat m → ℝ)
    (hom : ∀ a : ℝ, 0 ≤ a → ∀ Q, r (a • Q) = a * r Q)
    (hr : Slow r) :
    av (white (Fin m)) (fun x => r ((m:ℝ)⁻¹ • vecMulVec x x)^2) ≤
      3 * av (angles (Vect m)) (fun x => r (proj x.val)^2) := by
  simp_rw [hom _ (by positivity : 0 ≤ (m:ℝ)⁻¹),mul_pow,av_const_mul]
  change _ * av _ (fun x => r (proj (toLp 2 x))^2) ≤ _
  rw [white_radial (fun x => r (proj x)^2), Fintype.card_fin, ← mul_assoc]
  · refine mul_le_mul_of_nonneg_right ?_ (av_nonneg (fun _ => sq_nonneg _))
    cash [NeZero.ne m]
  · intro a _ x; rw [proj_smul,hom _ (sq_nonneg _)]; ring

public theorem select [FiniteDimensional ℝ E] {s η κ : ℝ}
    (hk : 0 < κ) (hsmall : κ ≤ 1)
    (w : Params m B δ L s η) (hc : cost m B L s η ≤ κ) :
    ∃ n : ℕ, ∀ tmax : ℝ, 0 < tmax →
      ∃ (t : ℝ) (A : Mat m) (Q : Fin n → Mat m),
        0 < t ∧ t < tmax ∧ (∀ i, ‖P.C (Q i)‖ ≤ B*m) ∧
        dist (P.Y A) (P.f A) ≤ √κ*L ∧
        ∀ r : Mat m → ℝ,
          (∀ a : ℝ, 0 ≤ a → ∀ M, r (a • M) = a * r M) →
          (∀ M N, dist (r M) (r N) ≤ ‖P.C M - P.C N‖) →
          (∀ i, r (Q i)^2 ≤ κ + 2*P.D t A (Q i)) →
          av (white (Fin m)) (fun x => r ((m:ℝ)⁻¹ • vecMulVec x x)^2) ≤ 36*κ := by
  obtain ⟨n,hn⟩ := net (isCompact_closedBall (0 : Mat m) 1)
    P.C.continuous_of_finiteDimensional hk
  refine ⟨n,fun tmax hmax => ?_⟩
  obtain ⟨t,ht,ht',A,hA⟩ := P.exists_score w hmax
  obtain ⟨Q,hQ,h⟩ := hn (P.D t A) (fun M => (P.D_bound ht A M).1)
  refine ⟨t,A,Q,ht,ht',fun i => ?_,?_,fun r hom hd hr => ?_⟩
  · refine (P.op_bound (zero_le_one.trans w.b) _).trans ?_
    have le := hQ i
    rw [Metric.mem_closedBall,dist_zero_right] at le
    cash only [le,w.b]
  · have hl := zero_le_one.trans w.l
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt hk.le]
    cash only [hA.trans hc,P.avD_nn ht A,w.l]
  · have step (M : Mat m) (hm : M ∈ Metric.closedBall 0 1) :
        r M^2 ≤ 4*P.D t A M + 8*κ := by
      obtain ⟨i,hi,hi'⟩ := h M hm
      rw [dist_eq_norm] at hi
      have k := (hd M (Q i)).trans hi
      rw [Real.dist_eq] at k
      cash only [hk,hsmall,hr i,k,hi',sq_nonneg (r M - 2*r (Q i))]
    have slow := P.slow_of_dist hd
    have g := av_mono (μ := angles (Vect m))
      (fun x => step (proj x.val) (by simp [norm_proj]))
    rw [av_add,av_const_mul,av_const] at g
    refine (via_angles r hom slow).trans ?_
    cash only [g,hA.trans hc] unfold [avD]

end Bundle
end OAI.NumberTheory.BSD.GFrame.Perturb
