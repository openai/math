module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Parts
import Mathlib.RingTheory.RootsOfUnity.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-!
# From samples to discounted Taylor coefficients
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

/-! ## Discrete Fourier transform -/

namespace Lens

open Real

/-- radius l/(U−1). -/
abbrev radius (T : ℝ) (l : ℕ) := (l : ℝ) / (2*T+4)

/-- scaled averaging coefficient, before center factors. -/
def gain (l : ℕ) := (l.factorial : ℝ) / (l:ℝ)^l

variable {T : ℝ} {l : ℕ} {z : ℂ}

lemma gain_nonneg (l : ℕ) : 0 ≤ gain l := by unfold gain; positivity

lemma gain_one (hl : 0 < l) : gain l ≤ 1 := by
  refine (div_le_one (by positivity)).mpr ?_
  exact_mod_cast Nat.factorial_le_pow l

lemma gain_stirling (l : ℕ) (hl : 1 ≤ l) :
    gain l * exp l ≤ exp 1 * l := by
  induction l,hl using Nat.le_induction with
  | base => simp [gain]
  | succ l hl ih =>
    have lp : 0 < (l : ℝ) := by exact_mod_cast hl
    have a : ((l:ℝ)/(l+1))^(l+1) ≤ exp (-1) := by
      rw [show (-1 : ℝ) = ((l+1 : ℕ) : ℝ) * (-(l+1:ℝ)⁻¹) by push_cast; field_simp,
        exp_nat_mul]
      gcongr
      exact le_trans (le_of_eq (by field_simp; ring)) (add_one_le_exp _)
    calc
      _ = gain l * exp l * (((l:ℝ)/(l+1))^(l+1) * (exp 1 * (l+1) / l)) := by
        rw [gain,gain,Nat.factorial_succ,pow_succ,div_pow]
        push_cast
        rw [exp_add]
        field_simp
        ring
      _ ≤ exp 1 * l * (exp (-1) * (exp 1 * (l+1) / l)) := by gcongr
      _ = _ := by rw [exp_neg]; push_cast; field_simp

lemma gain_bound (l : ℕ) : gain l * exp l ≤ exp 1 * (1+l) := by
  rcases Nat.eq_zero_or_pos l with rfl|p
  · simp [gain]
  · exact (gain_stirling l p).trans (by gcongr; linarith)

def ray (N : ℕ) := Complex.exp (2 * π * Complex.I / N)

variable {N : ℕ}

def point (j : Fin N) := ray N ^ (j : ℕ)

lemma norm_point (j : Fin N) : ‖point j‖ = 1 := by
  rw [point,norm_pow,ray,Complex.norm_exp]
  simp

lemma grid (p : 0 < N) (k l : ℕ) :
    ∑ j : Fin N, point j ^ k / point j ^ l =
      if k % N = l % N then N else 0 := by
  have prim : IsPrimitiveRoot (ray N) N := Complex.isPrimitiveRoot_exp N p.ne'
  have tor : IsOfFinOrder (ray N) := orderOf_pos_iff.mp (by rw [← prim.eq_orderOf]; exact p)
  have cut : ray N ^ k / ray N ^ l = 1 ↔ k % N = l % N := by
    rw [div_eq_one_iff_eq (pow_ne_zero _ (prim.ne_zero p.ne')),
      tor.pow_eq_pow_iff_modEq,← prim.eq_orderOf]
    rfl
  have each (j : Fin N) :
      point j ^ k / point j ^ l = (ray N ^ k / ray N ^ l)^(j:ℕ) := by
    rw [point,div_pow,pow_right_comm _ _ k,pow_right_comm _ _ l]
  simp_rw [each]
  split
  next h => simp [cut.mpr h]
  next h =>
    rw [Fin.sum_univ_eq_sum_range (fun j => (ray N ^ k / ray N ^ l)^j),
      geom_sum_eq (cut.not.mpr h),div_pow,pow_right_comm _ k, pow_right_comm _ l,
      prim.pow_eq_one]
    simp

def spark (T : ℝ) (z : ℂ) (l : ℕ) (j : Fin N) : ℂ :=
  z + (radius T l : ℂ) * point j

def rim (T : ℝ) (z : ℂ) (l : ℕ) (j : Fin N) : ℂ :=
  gain l * (exp (headwind T (spark T z l j) - headwind T z) : ℝ) /
    N / point j ^ l

def note (l k : ℕ) : ℝ :=
  gain l * ((l:ℝ)^k / k.factorial)

lemma note_self (l : ℕ) : note l l = 1 := by
  rcases Nat.eq_zero_or_pos l with rfl|p
  · simp [note,gain]
  · unfold note gain; field_simp

lemma note_scalar (t : 0 ≤ T) (z : ℂ) (l k : ℕ) (j : Fin N) :
    rim T z l j * token T (2*T+4) (spark T z l j) 0 *
        ((radius T l : ℂ) * point j)^k =
      (point j ^ k / point j ^ l) * ((note l k : ℂ) / N) * token T (2*T+4) z k := by
  have b : 0 < 2*T+4 := by positivity
  have r : point j ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_point]; simp)
  have n := j.pos
  rw [rim,token_eq _ _ _ _ b,token_eq _ _ _ _ b,radius,mul_pow,exp_sub,exp_neg,exp_neg,note,Nat.factorial_zero]
  push_cast
  rw [div_pow]
  have nb : (2 * (T:ℂ)+4) ≠ 0 := by exact_mod_cast b.ne'
  have nf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have nn : (N:ℂ) ≠ 0 := by exact_mod_cast n.ne'
  field_simp

lemma radius_nonneg (t : 0 ≤ T) (l : ℕ) : 0 ≤ radius T l :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

lemma norm_offset (t : 0 ≤ T) (l : ℕ) (j : Fin N) :
    ‖(radius T l : ℂ) * point j‖ = radius T l := by
  rw [norm_mul,norm_point,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (radius_nonneg t _)]

lemma spark_height (t : 0 ≤ T) (z : ℂ) (l : ℕ) (j : Fin N) :
    slopeHeight (spark T z l j) ≤ slopeHeight z + l := by
  refine (slopeHeight_add_le ..).trans ?_
  rw [norm_offset t]
  have h := ell_le (radius T l)
  rw [abs_of_nonneg (radius_nonneg t _)] at h
  exact add_le_add le_rfl (h.trans (div_le_self (Nat.cast_nonneg _) (by linarith)))

lemma spark_headwind (t : 0 ≤ T) (z : ℂ) (l : ℕ) (j : Fin N) :
    headwind T (spark T z l j) - headwind T z ≤ l := by
  have step (c : ℝ) (p : 0 ≤ c) (q : c ≤ 2*T+4) :
      -c * (spark T z l j).re ≤ -c * z.re + l := by
    rw [spark,Complex.add_re,mul_add,add_le_add_iff_left,neg_mul,← mul_neg]
    have lower := (abs_le.mp (Complex.abs_re_le_norm ((radius T l : ℂ) * point j))).1
    rw [norm_offset t,neg_le] at lower
    refine (mul_le_mul_of_nonneg_left lower p).trans
      ((mul_le_mul_of_nonneg_right q (radius_nonneg t _)).trans ?_)
    rw [radius,mul_div_cancel₀ _ (by positivity)]
  rw [sub_le_iff_le_add',headwind,headwind,← max_add_add_right]
  exact max_le_max (step _ (by positivity) (by linarith)) (step _ (by positivity) (by linarith))

lemma norm_rim (t : 0 ≤ T) (z : ℂ) (l : ℕ) (j : Fin N) :
    ‖rim T z l j‖ ≤ exp 1 * (1+l) := by
  rw [rim,norm_div,norm_div,norm_mul,norm_pow,norm_point,one_pow,div_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gain_nonneg _),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),Complex.norm_natCast]
  refine (div_le_self (mul_nonneg (gain_nonneg _) (exp_pos _).le)
    (by exact_mod_cast j.pos)).trans ?_
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (spark_headwind t z l j))
    (gain_nonneg _)).trans (gain_bound _)

/-- All high aliases at once. -/
lemma note_small (t : 20 ≤ T) (lo : (l : ℝ) < exp T) (k : ℕ) (hi : exp (2*T) ≤ k) :
    ‖(note l k : ℂ)‖ ≤ exp (-exp (2*T)-k) := by
  have loose : gain l ≤ 1 := by
    rcases Nat.eq_zero_or_pos l with rfl|p
    · simp [gain]
    · exact gain_one p
  rw [note, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (gain_nonneg _) (by positivity))]
  refine (mul_le_of_le_one_left (by positivity) loose).trans ?_
  rw [← mul_le_mul_iff_right₀ (exp_pos ((k:ℝ)*3)),← mul_div_assoc,
    ← exp_add,exp_nat_mul,← mul_pow]
  refine (pow_div_factorial_le_exp _ (by positivity) _).trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ exp 3 * exp T := by gcongr
    _ ≤ exp (2*T) := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    _ ≤ _ := by linarith

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [Linear ℂ C] [CostLinear ℂ C] {X Y : EntCat C}
    (W : X ⟶ Y) (x : X.seq.ι) (y : Y.seq.ι)

abbrev view (T : ℝ) (z : ℂ) (k : ℕ) :=
  (voucher T (2*T+4) z k W).mat y x

theorem sample (t : 0 ≤ T) (z : ℂ) (l : ℕ) (j : Fin N) :
    HasSum (fun k => ((point j ^ k / point j ^ l) * ((note l k : ℂ) / N)) • view W x y T z k)
      (rim T z l j • view W x y T (spark T z l j) 0) := by
  have e : Mat.EntireEntries (W.mat.center z 1) :=
    ((EntCat.center z 1).map W).entireEntries
  have s := e.hasSum_eval ((radius T l : ℂ) * point j)
  rw [W.entireEntries.eval_center,one_mul] at s
  rw [view,voucher_head]
  refine (((Mat.hasSum_iff.mp s y x).const_smul _).const_smul _).congr_fun (fun k => ?_)
  rw [view,voucher_mat,Mat.smul_apply,Mat.smul_apply,
    smul_smul,smul_smul,smul_smul]
  congr 1
  exact (note_scalar t z l k j).symm

def aliasing (N l k : ℕ) : ℂ :=
  if k % N = l % N ∧ k ≠ l then note l k else 0

theorem recover (t : 0 ≤ T) (z : ℂ) (l : ℕ) (p : 0 < N) :
    view W x y T z l =
      (∑ j : Fin N, rim T z l j • view W x y T (spark T z l j) 0) -
      ∑' k, aliasing N l k • view W x y T z k := by
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
  apply HasSum.tsum_eq
  have s : HasSum (fun k => if k = l then view W x y T z k else 0)
      (view W x y T z l) := by
    simpa only [↓reduceIte] using
      (hasSum_single (f := fun k => if k = l then view W x y T z k else 0)
        l (fun _ h => _root_.ite_eq_right h))
  refine ((hasSum_sum (fun j _ => sample W x y t z l j)).sub s).congr_fun (fun k => ?_)
  rw [← Finset.sum_smul,← Finset.sum_mul,grid p,aliasing]
  have n : (N : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rcases eq_or_ne k l with rfl|h
  · simp [note_self,n]
  · by_cases g : k % N = l % N <;> simp [g,h,mul_div_cancel₀ _ n]

def count (T : ℝ) : ℕ := ⌈exp (2*T)⌉₊

lemma count_pos (T : ℝ) : 0 < count T := by unfold count; positivity

lemma alias_small (t : 20 ≤ T) (lo : (l : ℝ) < exp T) (k : ℕ) :
    ‖aliasing (count T) l k‖ ≤ exp (-exp (2*T)-k) := by
  rw [aliasing]
  split
  next h =>
    refine note_small t lo k ((Nat.le_ceil _).trans ?_)
    have p : l < count T := Nat.cast_lt.mp (lo.trans_le
      ((exp_le_exp.mpr (by linarith : T ≤ 2*T)).trans (Nat.le_ceil _)))
    exact Nat.cast_le.mpr (le_of_not_gt fun q => h.2
      ((Nat.mod_eq_of_lt q).symm.trans (h.1.trans (Nat.mod_eq_of_lt p))))
  · rw [norm_zero]; positivity

end Lens

/-! ## Estimates -/

open Real Lens

namespace Lens

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

/-- A large negative weight gives even the sharp cost class.
In fact one could use bounded log radius here. -/
lemma cheap {J : Type*} {T w : J → ℝ} {A B : J → C}
    {f : ∀ j, A j ⟶ B j} (h : Weight T w f)
    (t : ∀ j, 20 ≤ T j) (neg : ∀ j, w j ≤ -(exp (T j) / (2*T j+4))) :
    SubQ T f := by
  obtain ⟨P,hP⟩ := weight_iff.mp h
  apply affordable_iff_ocost.mpr
  intro m
  let d j := 2*T j+4
  let b j := 1 + |m| * pace (T j)
  have poly : Poly T (fun j => d j * P (|T j| + b j)) :=
    ((((Lin.refl _).const_mul _).add (.const _ _)).poly).mul
      (((Poly.refl _).abs.add ((Poly.const _ _).add
        (((lin_pace T).const_mul _).poly))).growth P)
  obtain ⟨Q,hQ⟩ := poly
  obtain ⟨c,p,q⟩ := Q.ell_absorb zero_lt_one
  refine ⟨fun _ => c,.const _ _ _, fun j => ?_⟩
  have dp : 1 ≤ d j := by dsimp [d]; linarith [t j]
  refine (ocost_mono _ ?_).trans ((hP j (b j) (le_add_of_nonneg_right (by positivity))).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)))
  · have tj : |T j| ≤ ell (exp (T j)) := by
      rw [abs_of_nonneg (by linarith [t j]), ← exp_le_exp,exp_ell,abs_of_pos (exp_pos _)]
      linarith
    have e := ((le_abs_self _).trans (hQ j)).trans ((Q.mono tj).trans (q _))
    rw [one_mul,abs_of_pos (exp_pos _)] at e
    refine (add_le_add (neg j) le_rfl).trans ?_
    have : P (|T j| + b j) ≤ (c + exp (T j)) / d j :=
      (le_div_iff₀' (by linarith)).mpr e
    rw [add_div] at this
    change -(exp (T j) / d j) + _ ≤ c
    linarith [div_le_self p dp]
  · unfold b
    linarith [mul_le_mul_of_nonneg_right (le_abs_self m) (pace_pos (T j)).le]

lemma rebate {T : ℝ} (p : 20 ≤ T) (l : ℕ) :
    log (((2*T+3) / (2*T+4)) ^ l) ≤ -(l / (2*T+4)) := by
  have b : 0 < 2*T+4 := by linarith
  rw [log_pow]
  exact (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) b))
    (Nat.cast_nonneg _)).trans (le_of_eq (by field_simp; ring))

variable [Linear ℂ C] [CostLinear ℂ C] {I : Type*}
variable {T S K : I → ℝ} {X : I → EntCat C}
    {W : ∀ i, X i ⟶ X i} {c : ℝ}

abbrev R (q : Special T S X c) := T q.val.i.i
abbrev z (q : Special T S X c) := q.val.i.z
abbrev n (q : Special T S X c) := q.val.i.l

abbrev atSpot (W : ∀ i, X i ⟶ X i) (q : Special T S X c) :=
  view (W q.val.i.i) q.val.x q.val.y (R q)

abbrev asked (W : ∀ i, X i ⟶ X i) (q : Special T S X c) :=
  atSpot W q (z q) (n q)

theorem light
    (p : Prices T S K (fun i => 2 * T i + 3) W)
    (t : ∀ i, 20 ≤ T i) (c : ℝ) :
    Weight R (fun q : Special T S X c => -(n q / (2*R q+4))) (asked W) := by
  have a := p.adjust (fun i => by linarith [t i]) (B' := tare T)
    (fun i => by unfold tare; linarith [t i])
  refine ((a.reindex Subtype.val).mono ?_).of_le fun q =>
    (add_le_of_nonpos_right (min_le_right ..)).trans (rebate (t _) _)
  refine Lin.poly ⟨|c|,abs_nonneg _,fun q => ?_⟩
  change |Entry.param _ q.val| ≤ _
  rw [Entry.param,q.property.1,q.property.2.1,Int.cast_zero,
    ell_zero,add_zero,add_zero,abs_abs,OrderForm.size,
    abs_of_nonneg (add_nonneg (abs_nonneg _) (ell_nonneg _))]
  exact q.property.2.2.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (pace_pos _).le)

abbrev noteAt (q : Special T S X c) (k : ℕ) : Special T S X c :=
  ⟨⟨⟨q.val.i.i,z q,k⟩,q.val.x,q.val.y⟩, q.property⟩

omit [Linear ℂ C] [CostLinear ℂ C] in
lemma on_sample (q : Special T S X c)
    (t : 20 ≤ R q) (l : (n q : ℝ) < exp (R q))
    (j : Fin (count (R q))) :
    OrderForm.size S ⟨q.val.i.i, spark (R q) (z q) (n q) j,0⟩ ≤
      (c+1) * pace (R q) := by
  have h : ell (slopeHeight (spark (R q) (z q) (n q) j)) ≤
      ell (slopeHeight (z q) + exp (R q)) := by
    rw [← exp_le_exp,exp_ell,exp_ell,add_le_add_iff_left,
      abs_of_pos (slopeHeight_pos _)]
    exact ((spark_height (by linarith) _ _ _).trans
      (add_le_add le_rfl l.le)).trans (le_abs_self _)
  rw [add_mul,one_mul]
  refine (add_le_add le_rfl (h.trans ((ell_add ..).trans
    (add_le_add le_rfl (ell_exp _))))).trans ?_
  rw [← add_assoc]
  exact add_le_add q.property.2.2 le_rfl

variable {J : Type*} (q : J → Special T S X c)

theorem mean
    (v : SubQ R (fun i : Special T S X (c+1) => atSpot W i (z i) 0))
    (t : ∀ i, 20 ≤ R (q i)) (l : ∀ i, (n (q i) : ℝ) < exp (R (q i))) :
    SubQ (R ∘ q) (fun i => ∑ j : Fin (count (R (q i))),
      rim (R (q i)) (z (q i)) (n (q i)) j •
        atSpot W (q i) (spark (R (q i)) (z (q i)) (n (q i)) j) 0) := by
  refine Affordable.sum ?_ ?_
  · refine (((Lin.refl _).const_mul 2).exp.add (.const _ 1)).of_le' fun i => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _),Fintype.card_fin]
    exact (Nat.ceil_lt_add_one (exp_pos _).le).le
  · refine (v.reindex (fun a : Σ i, Fin (count (R (q i))) =>
      ⟨⟨⟨(q a.1).val.i.i,_,0⟩,(q a.1).val.x,(q a.1).val.y⟩,
        (q a.1).property.1,(q a.1).property.2.1,
        on_sample (q a.1) (t a.1) (l a.1) a.2⟩)).smul ?_
    refine ((ExpLin.const _ (exp 1)).mul
      ((ExpLin.const _ 1).add (Lin.refl _).exp)).of_le' fun a => ?_
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (norm_rim (by linarith [t a.1]) _ _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (l a.1).le) (exp_pos _).le)

theorem error
    (pay : Weight R (fun s : Special T S X c => -(n s / (2*R s+4))) (asked W))
    (t : ∀ i, 20 ≤ R (q i)) (l : ∀ i, (n (q i) : ℝ) < exp (R (q i))) :
    SubQ (R ∘ q) (fun i => ∑' k,
      aliasing (count (R (q i))) (n (q i)) k • atSpot W (q i) (z (q i)) k) := by
  refine cheap (w := fun i => -exp (2*R (q i))) ?_ t ?_
  · refine Weight.tsum (Grading.nat _) ?_
    refine (((pay.reindex (fun a : Σ _ : J, ℕ => noteAt (q a.1) a.2)).mono
      ?_).smul (fun a => alias_small (t a.1) (l a.1) a.2)).of_le ?_
    · exact (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
    · intro a
      exact add_le_of_nonpos_right (neg_nonpos.mpr
        (div_nonneg (Nat.cast_nonneg _) (show 0 ≤ 2 * R (q a.1) + 4 by linarith [t a.1])))
  · intro i
    dsimp
    exact neg_le_neg ((div_le_self (exp_pos _).le (by linarith [t i])).trans
      (exp_le_exp.mpr (by linarith [t i])))

theorem scan
    (pay : Weight R (fun s : Special T S X c => -(n s / (2*R s+4))) (asked W))
    (v : SubQ R (fun i : Special T S X (c+1) => atSpot W i (z i) 0))
    (t : ∀ s : Special T S X c, 20 ≤ R s) :
    SubQ R (fun s : Special T S X c => asked W s) := by
  refine Affordable.cases (fun s => (n s : ℝ) < exp (R s)) ?_ ?_
  · refine ((mean Subtype.val v (fun i => t i.val) (fun i => i.property)).sub
      (error Subtype.val pay (fun i => t i.val) (fun i => i.property))).congr ?_
    exact fun i => (recover _ _ _ (by linarith [t i.val]) _ _ (count_pos _)).symm
  · refine cheap (pay.reindex Subtype.val) (fun i => t i.val) ?_
    exact fun i => neg_le_neg (div_le_div_of_nonneg_right
      (le_of_not_gt i.property) (by linarith [t i.val]))

end Lens

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [Linear ℂ C] [CostLinear ℂ C]
    {I : Type*} {T S K : I → ℝ} {X : I → EntCat C}
    {W : ∀ i, X i ⟶ X i}

/-- Sharp estimate on the zero-depth block for all Taylor orders,
from values. -/
public theorem Discount.of_values
    (p : Prices T S K (fun i => 2 * T i + 3) W)
    (large : ∀ i, 20 ≤ T i)
    (v : ∀ c, SubQ (fun q : Special T S X c => T q.val.i.i)
      (fun q => (Complex.ofReal (exp (-headwind (T q.val.i.i) q.val.i.z))) •
        ((EntCat.eval q.val.i.z).map (W q.val.i.i)).mat q.val.y q.val.x)) :
    Discount T S W := by
  intro c
  refine scan (light p large c) ((v _).congr (fun q => ?_)) (fun _ => large _)
  rw [atSpot, view, voucher_head, token, tag_zero]
  rfl

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
