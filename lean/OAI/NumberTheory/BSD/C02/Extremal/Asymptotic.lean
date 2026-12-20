module

public import OAI.NumberTheory.BSD.C02.Extremal.API
public import OAI.NumberTheory.BSD.C02.Pair.API
import OAI.NumberTheory.BSD.C02.Extremal.Amplify
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.NumberTheory.BSD.C02.Extremal.WebExp

/-!
# Extracting moments from pressure asymptotics

Work at arbitrary ultrafilters, with only one-sided control
of exponential moments.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Extremal

open HeckeWeil HeckeWeil.AR
open Filter MeasureTheory Real Set
open scoped Topology

def remd (J z : ℝ) := J^2 * (exp (z/J) - 1 - z/J)

lemma remd_tendsto {l : Filter ℝ} (hl : l ≤ atTop)
    {q : ℝ → ℝ} {v : ℝ} (h : Tendsto q l (𝓝 v)) :
    Tendsto (fun J => remd J (q J)) l (𝓝 (v^2/2)) := by
  have t : Tendsto (fun J => J) l atTop := tendsto_id'.mpr hl
  suffices h' : Tendsto (fun J => remd J (q J) - q J ^ 2 / 2) l (𝓝 0) by
    simpa using h'.add ((h.pow 2).div_const 2)
  refine squeeze_zero_norm' ?_ (((h.abs.pow 3).mul_const (2/9)).div_atTop t)
  filter_upwards [((h.div_atTop t).abs).eventually
    (ge_mem_nhds (show |(0:ℝ)| < 1 by norm_num)), t.eventually (eventually_gt_atTop 0)]
    with J small hJ
  have e := Real.exp_bound small (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at e
  have : remd J (q J) - q J ^ 2 / 2 =
      J^2 * (exp (q J/J) - (1 + q J/J + (q J/J)^2 / 2)) := by
    unfold remd
    field_simp
    ring
  rw [this, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hJ)]
  refine le_trans (mul_le_mul_of_nonneg_left e (sq_nonneg _)) ?_
  rw [abs_div, abs_of_pos hJ]
  apply le_of_eq
  field_simp

section
variable {u : Ultrafilter ℝ} {Q : ℝ → ℝ} {v m : ℝ}

variable {X : Type*} [BT X] [LawTheory X] {x y : X}

@[expose] public def MGF (x y : X) (Q : ℝ → ℝ) : Prop :=
  ∀ J, 0 < J → Integrable (fun z => exp (z/J)) (displ x y) ∧
    ∫ z, exp (z/J) ∂displ x y ≤ Q J

lemma remd_nonneg (J z : ℝ) : 0 ≤ remd J z :=
  mul_nonneg (sq_nonneg _) (by linarith [add_one_le_exp (z / J)])

lemma remd_le (g : MGF x y Q) (r : rate X = 1) {J : ℝ} (j : 0 < J) :
    Integrable (remd J) (displ x y) ∧
    ∫ z, remd J z ∂displ x y ≤ J * (J * (Q J - 1) - (len y - len x)) := by
  obtain ⟨i, e⟩ := g J j
  have i' := (displ_int x y).div_const J
  refine ⟨((i.sub (integrable_const _)).sub i').const_mul _, ?_⟩
  unfold remd
  have i₀ : Integrable (fun z => exp (z/J) - 1) (displ x y) := i.sub (integrable_const _)
  rw [integral_const_mul, integral_sub i₀ i',
    integral_sub i (integrable_const _), integral_div,
    integral_const, displ_mass, r, one_smul, displ_mean]
  have er : J^2 * ((len y - len x)/J) = J * (len y - len x) := by field_simp
  rw [mul_sub, er, mul_sub J (J * _), ← mul_assoc J J, ← pow_two]
  gcongr

public lemma MGF.mean_le (g : MGF x y Q) (r : rate X = 1)
    (h : Tendsto (fun J => J * (Q J - 1)) atTop (𝓝 v)) :
    len y - len x ≤ v := by
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop 0] with J j
  have := (integral_nonneg (remd_nonneg J)).trans (remd_le g r j).2
  apply (mul_le_mul_iff_right₀ j).mp
  linarith

public lemma MGF.dist_le (g : MGF x y Q) (r : rate X = 1)
    (hu : (u : Filter ℝ) ≤ atTop)
    (h : Tendsto (fun J => J * (J * (Q J - 1) - v)) u (𝓝 m))
    (hv : len y - len x = v) :
    dist x y ^ 2 / 2 ≤ m := by
  subst v
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro c hc
  rw [← displ_second (bt_tight x) (bt_tight y), ← integral_div]
  refine (real_fatou _ remd (by fun_prop) (by unfold remd; fun_prop) remd_nonneg
    (fun _ => remd_tendsto le_rfl tendsto_const_nhds) ?_).2
  refine Frequently.filter_mono (Eventually.frequently ?_) hu
  filter_upwards [(eventually_gt_atTop 0).filter_mono hu,
    h.eventually (ge_mem_nhds hc)] with J j e
  exact ⟨(remd_le g r j).1, (remd_le g r j).2.trans e⟩

end

variable {I : Type 1} {K S : Type} [Field K] {a : Atmos I K} {C F : Catalog S}
  {L : Panel a C} {R : Panel a F} [CharZero K] [a.Air] (B : Bilateral L R)
  {A : Row I} {w : Rack C} {r : Rack F}

/-- Enough to reach estimates. -/
@[expose] public def Tested {W : WOps a F} [WCore W] (D : B.paint.Recovery W) : Prop :=
  ∀ {A w r} {x : L.T w A} {y z : R.T r A}, B.Aligned x y → B.Gen z →
  MGF (D.rep y) (D.rep z) (fun j => B.Qr j x z)

structure Zoom where
  f : Ultrafilter ℝ
  high : (f : Filter ℝ) ≤ atTop

variable (u : Zoom)

def second (x : L.T w A) (y : R.T r A) :=
  limUnder (u.f : Filter ℝ) (fun j => B.jet j x y)

def rectangle (x x' : L.T w A) (y y' : R.T r A) :=
  second B u x y + second B u x' y' - second B u x y' - second B u x' y

def rect (x x' : L.T w A) (y y' : R.T r A) (j : ℝ) :=
  j^2 * (B.Qr j x y + B.Qr j x' y' - B.Qr j x y' - B.Qr j x' y)

variable [PairAPI] [B.Sound]
  {x x' : L.T w A} {y y' : R.T r A}

lemma limit (hx : B.op.Gen x) (hy : B.Gen y) :
    Tendsto (fun j => B.jet j x y) u.f (𝓝 (second B u x y)) := by
  refine tendsto_nhds_limUnder ?_
  obtain ⟨c,hc⟩ := B.effects.speed hx hy
  have h : Icc 0 c ∈ u.f.map (fun j => B.jet j x y) := by
    change ∀ᶠ j in (u.f : Filter ℝ), B.jet j x y ∈ Icc 0 c
    apply Eventually.filter_mono u.high
    filter_upwards [hc, eventually_gt_atTop 0] with j h hj
    exact ⟨mul_nonneg hj.le (sub_nonneg.mpr ((B.effects.trend hx hy).le_exposure hj)), h⟩
  obtain ⟨z,_,hz⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc _ h
  exact ⟨z,hz⟩

lemma rect_limit (hx : B.op.Gen x) (hx' : B.op.Gen x') (hy : B.Gen y) (hy' : B.Gen y') :
    Tendsto (rect B x x' y y') u.f (𝓝 (rectangle B u x x' y y')) := by
  refine ((((limit B u hx hy).add (limit B u hx' hy')).sub (limit B u hx hy')).sub
    (limit B u hx' hy)).congr ?_
  intro j
  unfold rect Bilateral.jet Bilateral.exposure
  ring

lemma rect_step (hx : B.op.Gen x) (hx' : B.op.Gen x') (hy : B.Gen y) (hy' : B.Gen y') :
    4 * rectangle B u x x' y y' =
    rectangle B u (L.ten x x) (L.ten x' x') (R.ten y y) (R.ten y' y') +
    rectangle B u (L.ten x x') (L.ten x' x) (R.ten y y') (R.ten y' y) := by
  have hl := Paint.Valid.stbGen (N := B.op.paint)
  have hr := Paint.Valid.stbGen (N := B.paint)
  have t := (rect_limit B u (hl.ten hx hx) (hl.ten hx' hx') (hr.ten hy hy) (hr.ten hy' hy')).add
    (rect_limit B u (hl.ten hx hx') (hl.ten hx' hx) (hr.ten hy hy') (hr.ten hy' hy))
  have c {x : L.T w A} {y : R.T r A} (hx : B.op.Gen x) (hy : B.Gen y) :=
    (B.effects.trend hx hy).tendsto_Qr.mono_left u.high
  have sum := (((c hx hy).add (c hx' hy')).add (c hx hy')).add (c hx' hy)
  norm_num only at sum
  refine tendsto_nhds_unique ((sum.mul (rect_limit B u hx hx' hy hy')).congr' ?_) t
  refine Eventually.filter_mono u.high ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  simp only [rect, B.effects.Qr_ten hj hx hy hx hy, B.effects.Qr_ten hj hx' hy' hx' hy',
    B.effects.Qr_ten hj hx hy' hx hy', B.effects.Qr_ten hj hx' hy hx' hy,
    B.effects.Qr_ten hj hx hy hx' hy', B.effects.Qr_ten hj hx' hy' hx hy,
    B.effects.Qr_ten hj hx hy' hx' hy, B.effects.Qr_ten hj hx' hy hx hy']
  ring

lemma rect_amplify (hx : B.op.Gen x) (hx' : B.op.Gen x') (hy : B.Gen y) (hy' : B.Gen y') (n) :
    rectangle B u x x' y y' ≤
    (B.op.paint.diagSq n x x' + B.paint.diagSq n y y') / 2 := by
  induction n generalizing w r A with
  | zero =>
    rw [Paint.diagSq, Paint.diagSq]
    apply le_of_forall_pos_le_add
    intro ε hε
    refine le_of_tendsto (rect_limit B u hx hx' hy hy') ?_
    refine Eventually.filter_mono u.high ?_
    filter_upwards [B.effects.rectangle hx hx' hy hy' ε hε] with j hj
    refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)) (hj.trans_eq ?_)
    change _ = (2 * (B.op.area x x' + B.op.area x' x) +
      2 * (B.area y y' + B.area y' y)) / 2 + ε
    ring
  | succ n ih =>
    have hl := Paint.Valid.stbGen (N := B.op.paint)
    have hr := Paint.Valid.stbGen (N := B.paint)
    have h := add_le_add (ih (hl.ten hx hx) (hl.ten hx' hx') (hr.ten hy hy) (hr.ten hy' hy'))
      (ih (hl.ten hx hx') (hl.ten hx' hx) (hr.ten hy hy') (hr.ten hy' hy))
    rw [← rect_step B u hx hx' hy hy'] at h
    rw [Paint.diagSq, Paint.diagSq]
    linear_combination h / 4

lemma second_zero (h : B.Aligned x y) : second B u x y = 0 := by
  refine tendsto_nhds_unique (limit B u h.left h.right) (tendsto_const_nhds.congr' ?_)
  refine Eventually.filter_mono u.high ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  simp [Bilateral.jet, Bilateral.exposure, B.effects.aligned_v h, B.effects.aligned_Qr h hj]

variable [DisplAPI.{1}]
  {W : WOps a F} [WCore W] (D : B.paint.Recovery W)
  {V : WOps a C} [WCore V] {E : B.op.paint.Recovery V}

/-- Rectangle with one zero corner. Lower bound the left edge using
left-space exponential bound; get sharp upper bound for right side with
a remainder (zero if the opposite corner is aligned too). -/
lemma second_sub_le (left : Tested B.op E)
    (h : B.Aligned x y) (hx : B.op.Gen x') (hy : B.Gen y') :
    second B u x y' - second B u x' y' ≤ dist (D.rep y) (D.rep y') ^ 2 / 2 := by
  have lower : dist (E.rep x) (E.rep x') ^ 2 / 2 ≤ second B u x' y :=
    (left h.op hx).dist_le (WAlgebra.rate_one ..) u.high (limit B u hx h.right) (by
      rw [E.len_rep hx, E.len_rep h.left]
      change B.op.v x' - B.op.v x = _
      linarith only [B.effects.aligned_v h])
  have rect := ge_of_tendsto'
    (((E.tendsto_diagSq h.left hx).add (D.tendsto_diagSq hy h.right)).div_const 2)
    (rect_amplify B u h.left hx hy h.right)
  rw [rectangle, second_zero B u h, dist_comm (D.rep y')] at rect
  linarith only [lower,rect]

public lemma jet_limit (left : Tested B.op E) (right : Tested B D)
    (h : B.Aligned x y) (h' : B.Aligned x' y') :
    Tendsto (fun j => B.jet j x y') atTop (𝓝 (dist (D.rep y) (D.rep y')^2 / 2)) := by
  rw [tendsto_iff_ultrafilter]
  intro f hf
  let u : Zoom := ⟨f,hf⟩
  have t := limit B u h.left h'.right
  have lower : dist (D.rep y) (D.rep y')^2 / 2 ≤ second B u x y' :=
    (right h h'.right).dist_le (WAlgebra.rate_one ..) hf t (by
      rw [D.len_rep h'.right, D.len_rep h.right]
      change B.v y' - B.v y = _
      linarith only [B.effects.aligned_v h])
  have upper := second_sub_le B u D left h h'.left h'.right
  rw [second_zero B u h', sub_zero] at upper
  rwa [le_antisymm lower upper]

public lemma jet_bound (left : Tested B.op E) (h : B.Aligned x y) (hy : B.Gen y')
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, B.jet j x y' - B.jet j (L.o w A) y' ≤ dist (D.rep y) (D.rep y')^2 / 2 + ε := by
  refine mem_iff_ultrafilter.mpr (fun f hf => ?_)
  let u : Zoom := ⟨f,hf⟩
  have ho := (B.effects.aligned_o w r A).left
  exact ((limit B u h.left hy).sub (limit B u ho hy)).eventually
    (ge_mem_nhds ((second_sub_le B u D left h ho hy).trans_lt (lt_add_of_pos_right _ hε)))

/-- Uniform excess bound for any other pair of points priced by the same pressure. -/
public lemma reading_bound (left : Tested B.op E) (w : Rack C) (hy : B.Gen y') :
    ∃ C : ℝ, ∀ {x : L.T w A} {y : R.T r A}, B.Aligned x y →
      ∀ {X : Type 1} [BT X], rate X = 1 → ∀ {z z' : X},
      MGF z z' (fun j => B.Qr j x y') → len z' - len z = B.v y' - B.v y →
      dist z z' ^ 2 ≤ dist (D.rep y) (D.rep y') ^ 2 + C := by
  let u : Zoom := ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  refine ⟨2 * second B u (L.o w A) y', ?_⟩
  intro x y h X _ r z z' g e
  have lower := g.dist_le r u.high (limit B u h.left hy)
    (e.trans (by linarith only [B.effects.aligned_v h]))
  have upper := second_sub_le B u D left h (B.effects.aligned_o w 1 A).left hy
  linarith only [lower,upper]

end OAI.NumberTheory.BSD.C02.Extremal
