module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Sections
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Multiply
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Repair
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.BandFrame
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Theta
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-! # Unary scalar splitting

We construct small columns spanning the kernel of the desired jet
prefix. Take products of sections of bounded degree; the spanning
assertion is pencil surjectivity, with room for the degree overhead
because we treat a fixed fraction strictly below one. Then apply
the rounding lemma.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.RowAux
set_option autoImplicit false

open Real Filter Matrix AG

variable {E : Curve} {P : E.Point KB} {F : NF} {N n k : ℕ} {t : ℝ}

private def shortSecs (F : NF) (P : E.Point KB) (N k n : ℕ) : Set (E.X KB).Fn :=
  {s | s ∈ E.VanSub P.toProj k n ∧ s.Over F ∧
    ∀ r (v : Abs r) x, (n • E.theta KB).size v s x ≤ (kCost r N)^n}

private def SpanOK (F : NF) (P : E.Point KB) (N k n : ℕ) : Prop :=
  E.VanSub P.toProj k n ≤ Submodule.span KB (shortSecs F P N k n)

private lemma span_mul [Unary] [CubeLaw] [JetDivision] {i j : ℕ} (hj : j+2 < n)
    (h1 : SpanOK F P N i (i+2)) (h2 : SpanOK F P N j n) :
    SpanOK F P N (i+j) (i+2+n) := by
  unfold SpanOK at *
  rw [← VanSub_mul _ _ _ _ hj]
  refine (mul_le_mul' h1 h2).trans ?_
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨s,⟨hs,os,bs⟩,t,⟨ht,ot,bt⟩,rfl⟩
  refine ⟨VanSub_mul_le _ _ _ _ (Submodule.mul_mem_mul hs ht), os.mul ot, fun r v x => ?_⟩
  rw [add_smul, Line.size_mul, pow_add _ (i+2)]
  exact mul_le_mul (bs ..) (bt ..) (Line.size_nonneg ..) (pow_nonneg (kCost_nonneg ..) _)

private lemma short_fixed (hn : 0 < n) {s : (E.X KB).Fn}
    (hs : s ∈ E.VanSub P.toProj k n) (os : s.Over F) :
    ∀ᶠ l : ℕ in atTop, s ∈ shortSecs F P l.factorial k n := by
  obtain ⟨N,hN,h⟩ := (E.theta_canonical.nsmul n).bound (mem_VanSub.mp hs).1
  filter_upwards [eventually_ge_atTop N] with l hl
  refine ⟨hs,os,fun r v x => (h v x).trans
    ((kCost_mono r l.factorial_pos (Nat.dvd_factorial hN hl)).trans ?_)⟩
  exact le_self_pow₀ (one_le_kCost r l.factorial_pos) hn.ne'

private lemma span_fixed [JetRowThm] [BandBasis] (hp : P ∈ E.rational F) (hk : k < n) :
    ∀ᶠ l : ℕ in atTop, SpanOK F P l.factorial k n := by
  have hn : 0 < n := by omega
  let J := E.adapt n P
  let g i := J⁻¹ *ᵥ Pi.single i 1
  have short (i : Fin n) :
      ∀ᶠ l : ℕ in atTop, k ≤ i.val →
        E.bandSec KB n (g i) ∈ shortSecs F P l.factorial k n := by
    by_cases hi : k ≤ i.val
    · simp only [hi, true_implies]
      apply short_fixed hn
      · exact mem_VanSub.mpr ⟨E.bandSec_mem ..,
          (E.adapt_van _ P hk _).mp (cutRowsInv (E.adapt_unit ..) _ hi)⟩
      · unfold g
        rw [over_bandSec_iff, mulVec_single_one]
        exact fun j => inv_field (E.adapt_field n hp) j i
    · simp [hi]
  filter_upwards [eventually_all.mpr short] with l hl
  intro s hs
  obtain ⟨hs,hv⟩ := mem_VanSub.mp hs
  obtain ⟨x,rfl⟩ := BandBasis.surj E KB hn hs
  have zero := (cutRows_mulVec_zero_iff J x).mp ((E.adapt_van _ P hk _).mpr hv)
  have e : ∑ i, (J *ᵥ x) i • g i = x := by
    unfold g
    simp_rw [← mulVec_smul]
    rw [← mulVec_sum]
    have e : (∑ i, (J *ᵥ x) i • Pi.single i (1 : KB)) = J *ᵥ x := by
      ext; simp [Pi.single_apply]
    rw [e, mulVec_mulVec,
      nonsing_inv_mul _ (E.adapt_unit_det ..), one_mulVec]
  rw [← e, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  obtain hi|hi := lt_or_ge i.val k
  · rw [zero i hi, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (hl i hi))

private lemma slope_lt (ht : t < 1) (hn : 0 < n) (hk : k ≤ t * (n : ℝ)) : k < n := by
  have : (k : ℝ) < n := hk.trans_lt (mul_lt_of_lt_one_left (by positivity) ht)
  exact_mod_cast this

private lemma peel (ht : t < 1) {m : ℕ} (hm : 4 < (1 - t) * m)
    (hn : m+2 < n) (hk : k ≤ t * (n : ℝ)) :
    ∃ i j d : ℕ, k = i+j ∧ n = i+2+d ∧ i ≤ m ∧ j+2 < d ∧ j ≤ t * (d : ℝ) := by
  let i := min k m
  let j := k - i
  let d := n - (i+2)
  have e : k = i+j := by unfold j i; omega
  have hi : i ≤ m := min_le_right ..
  have f : n = i+2+d := by unfold d; omega
  have h : k+4 < n := by
    have le : (m:ℝ) ≤ n := by exact_mod_cast show m ≤ n by omega
    have : (k:ℝ)+4 < n := by
      linarith only [hk, hm.trans_le (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht.le))]
    exact_mod_cast this
  refine ⟨i,j,d,e,f,hi,by omega,?_⟩
  obtain hi|hi : i = k ∨ i = m := min_choice ..
  · have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hk)
      (by exact_mod_cast show 0 < n by omega)
    rw [show j = 0 by omega, Nat.cast_zero]
    positivity
  · rw [e,f,hi] at hk
    push_cast at hk
    linarith only [hk, ht, hm]

private lemma span_uniform [JetRowThm] [BandBasis] [Unary] [CubeLaw] [JetDivision]
    (hp : P ∈ E.rational F) (ht : t < 1) :
    ∃ N, 0 < N ∧ ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ t * (n : ℝ) → SpanOK F P N k n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (4 / (1 - t))
  rw [div_lt_iff₀' (sub_pos.mpr ht)] at hm
  have small : ∀ᶠ l : ℕ in atTop, ∀ n ≤ m+2, ∀ k < n, SpanOK F P l.factorial k n :=
    (eventually_all_finite (Set.finite_Iic _)).mpr fun _ _ =>
     (eventually_all_finite (Set.finite_Iio _)).mpr fun _ hk => span_fixed hp hk
  obtain ⟨l,hl⟩ := small.exists
  refine ⟨_, l.factorial_pos, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn k hk
    obtain h|h := le_or_gt n (m+2)
    · exact hl n h k (slope_lt ht hn hk)
    · obtain ⟨i,j,d,e,f,hi,hj,hj'⟩ := peel ht hm h hk
      rw [e,f]
      exact span_mul hj (hl _ (by omega) i (by omega))
        (ih d (by omega) (by omega) j hj')

private lemma sqrt_le_n (hn : 0 < n) : √n ≤ n :=
  (sqrt_le_iff).mpr ⟨by positivity, le_self_pow₀ (by exact_mod_cast hn) (by decide)⟩

private lemma band_cost [BandAPI] (E : Curve) :
    ∃ M, 0 < M ∧ ∀ n : ℕ, 0 < n → ∀ r (v : Abs r), E.BandBound n v ((kCost r M)^n) := by
  obtain ⟨C,hC,h⟩ := BandAPI.bound E
  obtain ⟨M,hM,e⟩ := E.clip_le_kCost (exp C)
  refine ⟨M,hM,fun n hn r v => (h n r v).mono ?_⟩
  calc
    _ ≤ E.clip r (exp (C*n)) :=
      E.clip_mono _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_le_n hn) hC.le))
    _ ≤ _ := by
      rw [mul_comm, exp_nat_mul, clip_pow]
      exact pow_le_pow_left₀ (E.clip_pos _ (exp_pos _)).le (e r) _

private lemma clear_tiny {x : KB} (hx : x ∈ F) (hN : 0 < N)
    (h : ∀ r (v : Abs r), v.abs x ≤ (kCost r N)^n) :
    Tiny F (exp ((2 * N) * n)) ((N : KB)^n * x) := by
  refine ⟨mul_mem (pow_mem (natCast_mem F N) _) hx, fun {r} v => ?_⟩
  rw [map_mul, map_pow]
  refine (mul_le_mul_of_nonneg_left (h _ v) (pow_nonneg (v.abs.nonneg _) _)).trans ?_
  rw [← mul_pow]
  cases r with
  | none =>
    rw [kCost_none, v.nat_none, archLoss_none, mul_comm _ (n:ℝ), exp_nat_mul, two_mul, exp_add]
    have le : (N:ℝ) ≤ exp N := by linarith only [add_one_le_exp (N:ℝ)]
    gcongr
  | some p =>
    rw [v.kCost_eq, mul_inv_cancel₀ (v.abs.pos (Nat.cast_ne_zero.mpr hN.ne')).ne', one_pow, archLoss_some]

private lemma tiny_cols [JetRowThm] [BandBasis] [BandAPI] [Unary] [CubeLaw] [JetDivision]
    (hp : P ∈ E.rational F) (ht : t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ t * (n : ℝ) →
      TinyGen F (exp (C*n)) (LinearMap.ker (cutRows k (E.adapt n P)).mulVecLin) := by
  obtain ⟨N,hN,h⟩ := span_uniform hp ht
  obtain ⟨M,hM,b⟩ := band_cost E
  refine ⟨2 * ((M*N : ℕ) : ℝ), by positivity, fun n hn k hk => ?_⟩
  let W := LinearMap.ker (cutRows k (E.adapt n P)).mulVecLin
  have kern (x) : x ∈ W ↔ E.Van P.toProj k (E.bandSec KB n x) :=
    E.adapt_van n P (slope_lt ht hn hk) _
  let U := Submodule.span KB
    {x | x ∈ W ∧ ∀ i, Tiny F (exp (2 * ((M*N : ℕ) : ℝ) * n)) (x i)}
  change W ≤ U
  suffices E.VanSub P.toProj k n ≤ U.comap (E.bandFrame n).coord by
    intro x hx
    rw [← E.bandFrame_coord_bandSec n x]
    exact this (mem_VanSub.mpr ⟨E.bandSec_mem .., (kern _).mp hx⟩)
  refine (h n hn k hk).trans (Submodule.span_le.mpr ?_)
  rintro s ⟨hs,os,bs⟩
  obtain ⟨hs,hv⟩ := mem_VanSub.mp hs
  obtain ⟨x,rfl⟩ := BandBasis.surj E KB hn hs
  rw [SetLike.mem_coe, Submodule.mem_comap, bandFrame_coord_bandSec]
  have ne : (((M*N : ℕ) : KB)^n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (mul_pos hM hN).ne')
  apply (U.smul_mem_iff ne).mp
  exact Submodule.subset_span ⟨W.smul_mem _ ((kern _).mpr hv), fun i =>
    clear_tiny ((E.over_bandSec_iff _).mp os i) (mul_pos hM hN) (fun r v => by
      rw [kCost_mul, mul_pow]
      exact (b n hn r v).lower (bs r v) i)⟩

private lemma tiny_rows [JetRowThm] (hp : P ∈ E.rational F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) i j, Tiny F (exp (C*n)) (E.adapt n P i j) := by
  have h1 := E.jetC_nonneg
  have h2 := E.jetD_nonneg (E.pointField P) ∅
  refine ⟨|E.height P| + E.jetC + E.jetD (E.pointField P) ∅, by positivity, fun n i j => ?_⟩
  rw [tiny_iff]
  refine ⟨E.adapt_field n hp i j, E.adapt_integral .., fun v =>
    ((E.adapt_arch n P).bound v i j).trans ?_⟩
  have hn := Fin.pos i
  rw [exp_le_exp, add_mul, add_mul, mul_comm _ (E.height P)]
  gcongr
  · exact le_abs_self _
  · exact jetErr_upper (by positivity) (by positivity)
  · exact sqrt_le_n hn

private lemma cut_surj (hk : k ≤ n) (P : E.Point KB) :
    Function.Surjective (cutRows k (E.adapt n P)).mulVec := by
  intro y
  let x : Fin n → KB := fun i => if h : i.val < k then y ⟨i.val,h⟩ else 0
  refine ⟨(E.adapt n P)⁻¹ *ᵥ x, funext fun i => ?_⟩
  rw [cutRows_mulVec_le _ _ hk, mulVec_mulVec, mul_nonsing_inv _ (E.adapt_unit_det ..),
    one_mulVec]
  exact dite_eq_left i.isLt

public theorem rowSplit_service [JetRowThm] [BandBasis] [BandAPI] [Unary] [CubeLaw] [JetDivision] :
    RowSplitThm := by
  constructor
  intro E F P hp t ht
  obtain ⟨B,hB,cols⟩ := tiny_cols hp ht
  obtain ⟨C,hC,rows⟩ := tiny_rows hp
  have hfee := fee_nonneg F ∅
  refine ⟨1 + ((1 + (fee F ∅ + B)) + C), by positivity, ?_⟩
  intro n k hk z hz iz
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact ⟨0, ⟨fun _ => Subsingleton.elim .., Subsingleton.elim ..⟩,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
  have h := slope_lt ht hn hk
  let A := cutRows k (E.adapt n P)
  have ha (i j) : Tiny F (exp (C*n)) (A i j) := by
    unfold A
    rw [cutRows_apply_le _ h.le]
    exact rows ..
  obtain ⟨Y,e,o,int,b⟩ := repair_pivot (cut_surj h.le P) (exp_nonneg _) (exp_nonneg _)
    (cols n hn k hk) ha hz iz
  refine ⟨Y * A, ⟨?_,?_⟩,o,int,fun v i j => (b v i j).trans (add_le_add le_rfl ?_)⟩
  · intro x hx
    rw [← mulVec_mulVec, show A *ᵥ x = 0 from hx, mulVec_zero]
  · rw [← Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.one_mul]
  · have le : (n : ℝ) ≤ exp n := by linarith only [add_one_le_exp (n:ℝ)]
    simp only [add_mul, one_mul, exp_add]
    gcongr
    · exact (Nat.cast_le.mpr h.le).trans le
    · exact le_mul_of_one_le_right hfee (by exact_mod_cast hn)

end OAI.NumberTheory.BSD.RADCOM.Curve.RowAux
