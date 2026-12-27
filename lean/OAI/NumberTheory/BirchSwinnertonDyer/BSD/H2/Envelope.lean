module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Indicators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Grid
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bi-affine averaging of rectangles

This supplies geometry for an alternative proof of the rectangle formulas.
On a pair of independent cylinders `X,Y` with values in [0,1], define
`cross X Y` by pointwise product on the grid. We also need the or-version
`X+Y−XY`. They naturally interpolate intersection and union for indicators.

They actually preserve midpoints separately in each argument. This follows
by presenting as **envelopes** over `a∈[0,1]`, respectively:
`min(X,a)−a + aY`, `min(X,a) + (1−a)Y`.
Indeed the LUB dominates these lower bounds, which are affine in Y; thus
the midpoint dominates the same envelope at midpoint Y; then compare
volumes.

We give the specific statement we need: doubling the right cylinder and
averaging the two copies, in a tensor power. This also needs naturality for
padding and permuting, handled by transporting lower bounds the same way.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory _root_.Filter Filter MeasureTheory Set

namespace BSD.H2
open CAT Raw P2

variable {G : Rig} {A B : G}

/-- A generic point in the unit interval. -/
structure Chance (X : Raw G) (A : G) where
  val : X.pt A
  nonneg : 0 ≤ val
  le : val ≤ shift 1 0

namespace Chance

variable {X : Raw G}

theorem rank_mem (x : Chance X A) : vol x.val ∈ Icc 0 1 :=
  ⟨by simpa using vol_mono x.nonneg, by simpa using vol_mono x.le⟩

/-- Standard deviation. -/
@[expose] def sd (x : Chance X A) : ℝ :=
  dist x.val (shift (vol x.val) 0)

theorem sd_nonneg (x : Chance X A) : 0 ≤ x.sd := dist_nonneg

@[expose] def ofInd (x : Inds (X.pt A)) : Chance X A :=
  ⟨x.val,x.nonneg,x.le⟩

@[simp] theorem val_ofInd (x : Inds (X.pt A)) : (ofInd x).val = x.val := rfl

variable [X.Geo] [X.Conical]

/-- Two independent copies averaged. -/
@[expose] def twice (x : Chance X A) : Chance X (A ⊗ A) where
  val := scale (1/2) (x.val ⊗ₛ x.val)
  nonneg := scale_nonneg _ (by simpa using ten_mono x.nonneg x.nonneg)
  le := by
    apply (scale_mono _ (ten_mono x.le x.le)).trans
    rw [shift_ten,ten_shift,ten_zero_zero,shift_shift,scale_shift (by norm_num)]
    norm_num

@[simp] theorem vol_twice (x : Chance X A) : vol x.twice.val = vol x.val := by
  unfold twice
  rw [vol_scale (by norm_num),vol_ten]
  ring

section
variable [X.Factor]

theorem sd_twice (x : Chance X A) : x.twice.sd ^ 2 = x.sd ^ 2 / 2 := by
  let z : X.pt A := shift (vol x.val) 0
  have k : shift (vol x.twice.val) 0 = scale (1/2) (z ⊗ₛ z) := by
    unfold z
    rw [shift_ten,ten_shift,ten_zero_zero,shift_shift,vol_twice,scale_shift (by norm_num),
      show (1/2:ℝ)*(_+_) = vol x.val by ring]
    simp
  have h : vol z = vol x.val := by simp [z]
  rw [sd,k,twice,dist_scale_scale (by norm_num),mul_pow,dist_ten_sq,Factor.eq,h]
  change _ = dist _ z ^ 2 / 2
  ring

theorem sd_mul_twice (x : Chance X A) (y : Chance X B) :
    x.twice.sd * y.twice.sd = x.sd * y.sd / 2 := by
  apply (sq_eq_sq₀ (mul_nonneg x.twice.sd_nonneg y.twice.sd_nonneg)
    (div_nonneg (mul_nonneg x.sd_nonneg y.sd_nonneg) (by norm_num))).mp
  rw [mul_pow,sd_twice,sd_twice]
  ring

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.score_pair_cyl (x : X.pt A) (y : X.pt B) :
    (score (x ⊗ₛ 0)).pair (score (0 ⊗ₛ y)) = (score x).law.prod (score y).law := by
  apply Score.ext_real_rect
  intro a b
  rw [Score.pair_rect,level_score,level_score,threshold_ten_zero,threshold_zero_ten,
    ← indRect,size_indRect,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  rw [← level_score,← level_score,← Score.law_Ici,← Score.law_Ici]
  rfl

end
variable [X.AllTight]

/-- First cylinder score. -/
private def row (x : Chance X A) (B : G) :=
  score (x.val ⊗ₛ (0 : X.pt B))

private def col (A : G) (y : Chance X B) :=
  score ((0 : X.pt A) ⊗ₛ y.val)

private theorem support (x : Chance X A) (y : Chance X B) :
    ∀ᵐ z ∂(row x B).pair (col A y), z ∈ (Icc 0 1 ×ˢ Icc 0 1) := by
  have h := @Score.Grid.fst _ _ _ _ _ (row x B) (col A y)
  have k := @Score.Grid.snd _ _ _ _ _ (row x B) (col A y)
  have x0 : 0 ≤ row x B :=
    score_nonneg.mpr (by simpa using ten_mono x.nonneg (le_refl (0:X.pt B)))
  have y0 : 0 ≤ col A y :=
    score_nonneg.mpr (by simpa using ten_mono (le_refl (0:X.pt A)) y.nonneg)
  have x1 : row x B ≤ Score.const 1 :=
    score_le_const.mpr (by simpa [shift_ten] using ten_mono x.le (le_refl (0:X.pt B)))
  have y1 : col A y ≤ Score.const 1 :=
    score_le_const.mpr (by simpa [ten_shift] using ten_mono (le_refl (0:X.pt A)) y.le)
  filter_upwards [(Score.Grid.zero.le_iff h).mp x0,(Score.Grid.zero.le_iff k).mp y0,
      (h.le_iff (.const _)).mp x1,(k.le_iff (.const _)).mp y1]
    with z hx hy hx' hy' using ⟨⟨hx,hx'⟩,hy,hy'⟩

/-! ## Scalars

False: and. True: or. -/

@[expose] def win (b : Bool) (p q : ℝ) : ℝ :=
  if b then p + q - p*q else p*q

@[expose] def slope (b : Bool) (p : ℝ) : ℝ :=
  if b then 1 - p else p

@[expose] def intercept (b : Bool) (p q : ℝ) : ℝ :=
  if b then p*q else -(p*q)

variable (b : Bool)

theorem win_comm (p q : ℝ) : win b p q = win b q p := by
  simp [win,mul_comm,add_comm]

theorem slope_mem {p : ℝ} (hp : p ∈ Icc 0 1) : slope b p ∈ Icc 0 1 := by
  unfold slope
  split
  · exact CAT.in_flip hp
  · exact hp

omit [X.Geo] [X.Conical] [X.AllTight] in
theorem slope_nonneg (x : Chance X A) : 0 ≤ slope b (vol x.val) :=
  (slope_mem b x.rank_mem).1

private theorem win_mono_left {p p' q : ℝ} (h : p ≤ p') (k : q ∈ Icc 0 1) :
    win b p q ≤ win b p' q := by
  have e : win b p' q - win b p q = (p'-p)*slope b q := by
    unfold win slope; split <;> ring
  rw [← sub_nonneg,e]
  exact mul_nonneg (sub_nonneg.mpr h) (slope_mem b k).1

private theorem win_mono :
    MonotoneOn (fun z => win b z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨p,q⟩ ⟨-,hq⟩ ⟨p',q'⟩ ⟨hp',-⟩ ⟨h,k⟩
  refine (win_mono_left b h hq).trans ?_
  dsimp only
  rw [win_comm,win_comm b p' q']
  exact win_mono_left b k hp'

private theorem win_mem {z} (hz : z ∈ (Icc 0 1 ×ˢ Icc 0 1)) :
    win b z.1 z.2 ∈ Icc 0 1 := by
  have h₀ : ((0,0) : ℝ × ℝ) ∈ (Icc 0 1 ×ˢ Icc 0 1) := by simp
  have h₁ : ((1,1) : ℝ × ℝ) ∈ (Icc 0 1 ×ˢ Icc 0 1) := by simp
  constructor
  · simpa [win] using win_mono b h₀ hz ⟨hz.1.1,hz.2.1⟩
  · simpa [win] using win_mono b hz h₁ ⟨hz.1.2,hz.2.2⟩

private def offset (b : Bool) (a : ℝ) : ℝ :=
  if b then 0 else -a

private theorem offer_le {q : ℝ} (hq : q ∈ Icc 0 1) (a p : ℝ) :
    min p a + offset b a + slope b a * q ≤ win b p q := by
  let t := min p a
  have h := (slope_mem b hq)
  have h₁ := mul_le_mul_of_nonneg_right (show t ≤ p from min_le_left ..) h.1
  have h₂ := mul_le_mul_of_nonneg_right (show t ≤ a from min_le_right ..) (sub_nonneg.mpr h.2)
  change t + _ + _ ≤ _
  unfold offset slope win
  unfold slope at h₁ h₂
  split <;> rename_i k <;> simp [k] at h₁ h₂ <;> linarith only [h₁,h₂]

private theorem win_lub {z} (hz : z ∈ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) :
    IsLUB (range fun a : Icc (0:ℝ) 1 => min z.1 (a:ℝ) + offset b a + slope b a * z.2)
      (win b z.1 z.2) := by
  constructor
  · rintro _ ⟨a,rfl⟩
    exact offer_le b hz.2 ..
  · intro t ht
    apply le_trans _ (ht (mem_range_self (⟨z.1,hz.1⟩ : Icc (0:ℝ) 1)))
    simp only [offset,slope,win,min_self]
    split <;> exact le_of_eq (by ring)

/-! ## Cross on two cylinders -/

variable (x : Chance X A) (y : Chance X B)

private theorem grid_exists :
    ∃ z : X.pt (A ⊗ B),
      (row x B).Grid (col A y) (score z) (fun p => win b p.1 p.2) := by
  have m : Continuous (fun p : ℝ × ℝ => win b p.1 p.2) := by
    cases b <;> simp [win] <;> fun_prop
  obtain ⟨f,h⟩ := Score.Grid.exists_of_monotoneOn m.aemeasurable (support x y) (win_mono b)
  have fb : f.Bounded :=
    ⟨0,1, ((Score.Grid.const _).le_iff h).mpr
        ((support x y).mono fun _ hp => (win_mem b hp).1),
      (h.le_iff (.const _)).mpr
        ((support x y).mono fun _ hp => (win_mem b hp).2)⟩
  obtain ⟨z,rfl⟩ := exists_score fb.l2
  exact ⟨_,h⟩

def cross : X.pt (A ⊗ B) :=
  (grid_exists b x y).choose

private theorem grid_cross :
    (row x B).Grid (col A y) (score (cross b x y)) (fun p => win b p.1 p.2) :=
  (grid_exists b x y).choose_spec

private theorem score_ten (x : X.pt A) (y : X.pt B) :
    score (x ⊗ₛ y) = score (x ⊗ₛ 0) + score (0 ⊗ₛ y) := by
  rw [← score_plus,plus_cyl]

omit [X.AllTight] in
private theorem score_left_scale (a : ℝ) :
    score (scale a x.val ⊗ₛ (0:X.pt B)) = (row x B).scale a := by
  rw [row,← score_scale,← ten_scale]
  simp

omit [X.AllTight] in
private theorem score_right_scale (a : ℝ) :
    score ((0:X.pt A) ⊗ₛ scale a y.val) = (col A y).scale a := by
  rw [col,← score_scale,← ten_scale]
  simp

section Envelope

private def base (a : ℝ) : X.pt A :=
  shift (offset b a) (x.val ⊓ shift a 0)

private def offer (a : Icc (0:ℝ) 1) : X.pt (A ⊗ B) :=
  base b x a ⊗ₛ scale (slope b a) y.val

private theorem grid_offer (a : Icc (0:ℝ) 1) :
    (row x B).Grid (col A y) (score (offer b x y a))
      (fun z => min z.1 (a:ℝ) + offset b a + slope b a * z.2) := by
  rw [offer,base,score_ten,score_right_scale,shift_ten,inf_ten,shift_ten,ten_zero_zero,
    score_shift,score_inf,score_scalar]
  exact ((Score.Grid.fst.inf (.const _)).shift _).add (.scale .snd (slope_mem b a.property).1)

private theorem score_lub :
    IsLUB (range fun a => score (offer b x y a)) (score (cross b x y)) := by
  refine (grid_cross b x y).isLUB (grid_offer b x y) ?_
    ((support x y).mono fun _ hz => win_lub b hz)
  refine Eventually.of_forall fun z => ?_
  cases b <;> simp [offset,slope] <;> fun_prop

private theorem offer_le_cross (a : Icc (0:ℝ) 1) :
    offer b x y a ≤ cross b x y :=
  score_le_score.mp ((score_lub b x y).1 (mem_range_self a))

private theorem cross_le {z} (h : ∀ a, offer b x y a ≤ z) :
    cross b x y ≤ z := by
  apply score_le_score.mp
  apply (score_lub b x y).2
  rintro _ ⟨a,rfl⟩
  exact score_mono (h a)

private theorem offer_braid (a : Icc (0:ℝ) 1) :
    (β_ B A) ◃ offer b y x a ≤ cross b x y := by
  have g : (row x B).Grid (col A y) (score (β_ B A ◃ offer b y x a))
      (fun z => slope b a * z.1 + (min z.2 (a:ℝ) + offset b a)) := by
    rw [offer,Device.act_braid,base,score_ten,score_left_scale,ten_shift,ten_inf,
      ten_shift,ten_zero_zero,score_shift,score_inf,score_scalar]
    exact (Score.Grid.fst.scale (slope_mem b a.property).1).add
      ((Score.Grid.snd.inf (.const _)).shift _)
  apply score_le_score.mp
  apply (g.le_iff (grid_cross b x y)).mpr
  filter_upwards [support x y] with z hz
  rw [add_comm,win_comm]
  exact offer_le b hz.1 ..

omit [X.Geo] [X.Conical] [X.AllTight] in
private theorem undo (z : X.pt (A ⊗ B)) : (β_ B A) ◃ (β_ A B) ◃ z = z := by
  have h : β_ B A = (β_ A B).symm :=
    Iso.ext (SymmetricCategory.braiding_swap_eq_inv_braiding A B)
  rw [h,Device.symm_act_act]

private theorem cross_le_braid :
    cross b x y ≤ (β_ B A) ◃ cross b y x :=
  cross_le _ _ _ fun a => by
    simpa only [undo] using X.act_mono (β_ B A) (offer_braid b y x a)

theorem cross_braid :
    (β_ A B) ◃ cross b x y = cross b y x :=
  le_antisymm
    (by simpa only [undo] using X.act_mono (β_ A B) (cross_le_braid b x y))
    (cross_le_braid b y x)

end Envelope

variable [X.Factor]

theorem vol_cross : vol (cross b x y) = win b (vol x.val) (vol y.val) := by
  rw [← trace_score,(grid_cross b x y).trace,row,col]
  have f := score_l2 (x.val ⊗ₛ (0:X.pt B))
  have g := score_l2 ((0:X.pt A) ⊗ₛ y.val)
  cases b
  · simp only [win,Bool.false_eq_true,↓reduceIte]
    rw [← Score.inner,inner_score,pair_ten]
    simp
  · simp only [win,↓reduceIte]
    rw [integral_sub (f := fun p : ℝ × ℝ => p.1 + p.2)
        ((f.l1.fst _).add (g.l1.snd _)) (f.integrable_mul g),
      integral_add (f.l1.fst _) (g.l1.snd _),
      ← Score.Grid.fst.trace,← Score.Grid.snd.trace,
      ← Score.inner,trace_score,trace_score,inner_score,pair_ten]
    simp

/-- Bi-midpoint identity (doubling the second array). -/
theorem cross_twice :
    let c := (α_ A B B) ◃ (cross b x y ⊗ₛ 0)
    cross b x y.twice = mid c ((A ◁ᵢ (β_ B B)) ◃ c) := by
  dsimp only
  suffices h : cross b x y.twice ≤ mid ((α_ A B B) ◃ (cross b x y ⊗ₛ 0))
      ((A ◁ᵢ (β_ B B)) ◃ ((α_ A B B) ◃ (cross b x y ⊗ₛ 0))) by
    rcases h.eq_or_lt with h|h
    · exact h
    have v := vol_strictMono h
    simp [vol_mid,vol_cross] at v
  apply cross_le
  intro a
  have lo := X.act_mono (α_ A B B) (ten_mono (offer_le_cross b x y a)
    (le_refl (0:X.pt B)))
  apply le_trans _ (mid_mono lo (X.act_mono (A ◁ᵢ (β_ B B)) lo))
  have t : y.twice.val = mid (y.val ⊗ₛ 0) (0 ⊗ₛ y.val) := by
    rw [← ten_mid,mid_comm y.val 0,mid,mix_zero_eq_scale in_half,ten_scale]
    rfl
  rw [offer,offer,Device.act_assoc,Device.act_whiskerLeft,Device.act_braid,
    ← ten_mid,mid_self,t,scale_mid,← ten_scale,← ten_scale]
  simp

/-- First order approximation at barycenters. -/
@[expose] def linear : X.pt (A ⊗ B) :=
  shift (intercept b (vol x.val) (vol y.val))
    (scale (slope b (vol y.val)) x.val ⊗ₛ scale (slope b (vol x.val)) y.val)

omit [X.Factor] in
theorem variance :
    (∫ t, (t-vol x.val)^2 ∂(score x.val).law) = x.sd ^ 2 := by
  rw [sd,← d₂_score,score_scalar,
    ← Score.pair_fst (score x.val) (score x.val),integral_map (by fun_prop) (by fun_prop),
    (Score.Grid.fst (g:=score x.val)).d₂ (.const _),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

/-- Error is exactly the product of standard deviations. -/
theorem dist_linear :
    dist (cross b x y) (linear b x y) = x.sd * y.sd := by
  let p := vol x.val
  let q := vol y.val
  have g : (row x B).Grid (col A y) (score (linear b x y))
      (fun z => slope b q * z.1 + slope b p * z.2 + intercept b p q) := by
    rw [linear,score_shift,score_ten,score_left_scale,score_right_scale]
    exact ((Score.Grid.fst.scale (slope_nonneg b y)).add
      (.scale .snd (slope_nonneg b x))).shift _
  have e (u v : ℝ) :
      (win b u v - (slope b q * u + slope b p * v + intercept b p q))^2 =
        (u-p)^2 * (v-q)^2 := by
    unfold win slope intercept; split <;> ring
  rw [← d₂_score,(grid_cross b x y).d₂ g,row,col,score_pair_cyl]
  simp only [e]
  rw [integral_prod_mul (fun u => (u-vol x.val)^2) (fun v => (v-vol y.val)^2),
    variance,variance,← mul_pow,Real.sqrt_sq (mul_nonneg x.sd_nonneg y.sd_nonneg)]

omit [X.Factor] in
theorem cross_and_le :
    cross false x y ≤ x.val ⊗ₛ 0 ⊓ 0 ⊗ₛ y.val := by
  rw [← score_le_score,score_inf]
  apply ((grid_cross false x y).le_iff (Score.Grid.fst.inf .snd)).mpr
  filter_upwards [support x y] with z hz
  exact le_min (mul_le_of_le_one_right hz.1.1 hz.2.2)
    (mul_le_of_le_one_left hz.2.1 hz.1.2)

omit [X.Factor] in
theorem le_cross_or :
    x.val ⊗ₛ 0 ⊔ 0 ⊗ₛ y.val ≤ cross true x y := by
  rw [← score_le_score,score_sup]
  apply ((Score.Grid.fst.sup .snd).le_iff (grid_cross true x y)).mpr
  filter_upwards [support x y] with z hz
  change max z.1 z.2 ≤ z.1 + z.2 - z.1*z.2
  apply max_le
  · linarith only [mul_le_of_le_one_left hz.2.1 hz.1.2]
  · linarith only [mul_le_of_le_one_right hz.1.1 hz.2.2]

theorem cross_ind_and (x : Inds (X.pt A)) (y : Inds (X.pt B)) :
    cross false (ofInd x) (ofInd y) = x.val ⊗ₛ 0 ⊓ 0 ⊗ₛ y.val := by
  refine (near _ _).eq_of_vol (cross_and_le ..) ?_
  rw [vol_cross]
  exact (size_indRect x y).symm

theorem cross_ind_or (x : Inds (X.pt A)) (y : Inds (X.pt B)) :
    cross true (ofInd x) (ofInd y) = x.val ⊗ₛ 0 ⊔ 0 ⊗ₛ y.val := by
  symm
  refine (near _ _).eq_of_vol (le_cross_or (ofInd x) (ofInd y)) ?_
  have h := vol_modular (x.val ⊗ₛ 0) (0 ⊗ₛ y.val)
  rw [← cross_ind_and] at h
  simp [vol_cross,win] at h ⊢
  linarith only [h]

end Chance
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
