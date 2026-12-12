import OAI.Geometry.Skein.SignedDisk.Generators.Collars

/-!
A smooth fold of the time and space coordinates sends three edges of the movie square to the
boundary of a half strip.
-/

/-! A smooth scalar fold from the `(t,x)` square to the half strip. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

def cut (t : ℝ) := Real.smoothTransition (4*t-1)

def clampTime (t : ℝ) := t + cut t * (1-t) - cut (-t) * (1+t)

lemma cut_left {t} (h : t ≤ 1/4) : cut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cut_right {t} (h : 1/2 ≤ t) : cut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cut_mono : Monotone cut :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

lemma clampTime_cd : ContDiff ℝ ∞ clampTime := by
  have : ContDiff ℝ ∞ cut :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold clampTime
  fun_prop

lemma clampTime_neg (t : ℝ) : clampTime (-t) = -clampTime t := by
  unfold clampTime; rw [neg_neg]; ring

lemma clampTime_ge {t} (p : 0 ≤ t) (l : t ≤ 1) : t ≤ clampTime t := by
  unfold clampTime; rw [cut_left (t := -t) (by linarith)]
  nlinarith [show 0 ≤ cut t from Real.smoothTransition.nonneg _]

lemma clampTime_le {t} (p : t ≤ 0) (l : -1 ≤ t) : clampTime t ≤ t := by

  rw [← neg_le_neg_iff, ← clampTime_neg]
  exact clampTime_ge (by linarith) (by linarith)

lemma clampTime_top {t} (h : 1/2 ≤ t) : clampTime t = 1 := by
  unfold clampTime; rw [cut_right h, cut_left (by linarith)]
  ring

lemma clampTime_bot {t} (h : t ≤ -1/2) : clampTime t = -1 := by
  have := clampTime_top (t := -t) (by linarith)
  rw [clampTime_neg] at this
  linarith

lemma clampTime_mono : Monotone clampTime := by
  have p {x y} (a : 0 ≤ x) (b : x ≤ y) : clampTime x ≤ clampTime y := by
    by_cases h : 1/2 ≤ x
    · rw [clampTime_top h, clampTime_top (h.trans b)]
    unfold clampTime
    rw [cut_left (t := -x) (by linarith),cut_left (t := -y) (by linarith)]
    have n : cut y ≤ 1 := Real.smoothTransition.le_one _
    nlinarith [mul_nonneg (sub_nonneg.mpr (cut_mono b))
      (show 0 ≤ 1 - x by linarith)]
  have q {x y} (a : y ≤ 0) (b : x ≤ y) : clampTime x ≤ clampTime y := by
    rw [← neg_le_neg_iff,← clampTime_neg,← clampTime_neg]
    exact p (by linarith) (by linarith)
  intro x y e
  rcases le_total 0 x with h|h
  · exact p h e
  rcases le_total y 0 with k|k
  · exact q k e
  exact (q le_rfl h).trans (p le_rfl k)

lemma clampTime_near_zero : clampTime =ᶠ[𝓝 0] id := by
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ)/4 < 0 by norm_num)
    (show (0:ℝ) < 1/4 by norm_num)] with t ht
  simp [clampTime, cut_left ht.2.le,cut_left (t := -t) (by linarith [ht.1])]

structure FoldingMap where
  bar : ℝ
  lo : -1 < bar
  hi : bar < 1

def depth (t x : ℝ) := (1-x)*(1-t^2)

namespace FoldingMap

variable (i : FoldingMap)

def transition (x : ℝ) := Real.smoothTransition ((x - i.bar)/(1 - i.bar))

lemma transition_mem (x) : i.transition x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma transition_left {x} (e : x ≤ i.bar) : i.transition x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [i.hi]))

lemma transition_one : i.transition 1 = 1 :=
  Real.smoothTransition.one_of_one_le
    (by rw [div_self (by linarith [i.hi])])

lemma transition_mono : Monotone i.transition :=
  fun _ _ e => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith [i.hi]))

lemma transition_cd : ContDiff ℝ ∞ i.transition :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

def width (t x : ℝ) :=
  (2-x-i.transition x)*clampTime t + i.transition x*t

def fold (z : TransversePlane) : TransversePlane := (depth z.1 z.2, i.width z.1 z.2)

lemma fold_cd : ContDiff ℝ ∞ i.fold := by
  have := i.transition_cd; have := clampTime_cd
  unfold fold depth FoldingMap.width; fun_prop

lemma fold_top (x) : i.fold (1,x) = (0,2-x) := by
  simp [fold,depth,FoldingMap.width,clampTime_top (t := 1) (by norm_num)]; try ring

lemma fold_bot (x) : i.fold (-1,x) = (0,x-2) := by
  simp [fold,depth,FoldingMap.width,clampTime_bot (t := -1) (by norm_num)]; try ring

lemma fold_right (t) : i.fold (t,1) = (0,t) := by
  norm_num [fold,depth,FoldingMap.width,i.transition_one]

lemma fold_left (t) : i.fold (t,-1) = (2*(1-t^2), 3*clampTime t) := by
  norm_num [fold,depth,FoldingMap.width,i.transition_left i.lo.le]

lemma collar_top {t x} (p : x ≤ i.bar) (h : 1/2 ≤ t) : i.width t x = 2-x := by
  simp [FoldingMap.width, clampTime_top h,i.transition_left p]

lemma collar_bot {t x} (p : x ≤ i.bar) (h : t ≤ -1/2) : i.width t x = x-2 := by
  rw [FoldingMap.width,clampTime_bot h,i.transition_left p]
  ring

lemma width_neg (t x) : i.width (-t) x = -i.width t x := by
  rw [FoldingMap.width,FoldingMap.width,clampTime_neg]
  ring

lemma mono_t {x} (h : x ≤ 1) : Monotone fun t => i.width t x :=
  fun _ _ e => add_le_add
    (mul_le_mul_of_nonneg_left (clampTime_mono e) (by linarith [(i.transition_mem x).2]))
    (mul_le_mul_of_nonneg_left e (i.transition_mem x).1)

lemma slope_x (t) : i.width t = fun x => (2 - x)*clampTime t + i.transition x*(t - clampTime t) := by
  funext x; rw [FoldingMap.width]; ring

lemma anti_x {t} (p : 0 < t) (q : t ≤ 1) : StrictAnti (i.width t) := by
  rw [slope_x]
  intro x y h
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_right (by linarith) (p.trans_le (clampTime_ge p.le q)))
    (mul_le_mul_of_nonpos_right (i.transition_mono h.le) (sub_nonpos.mpr (clampTime_ge p.le q)))

lemma pos_width {t x} (p : 0 < t) (q : t ≤ 1) (h : x ≤ 1) :
    0 < i.width t x :=
  lt_of_lt_of_le p ((congrArg Prod.snd (i.fold_right t)).ge.trans
    ((i.anti_x p q).antitone h))

private lemma lt_width {t x u y} (p : 0 ≤ t) (q : t < u) (r : u ≤ 1)
    (h : x ≤ 1) (k : y ≤ 1) (e : depth t x = depth u y) :
    i.width t x < i.width u y := by
  by_cases hx : x = 1
  · subst x
    calc
      i.width t 1 = t := congrArg Prod.snd (i.fold_right _)
      _ < u := q
      _ ≤ i.width u y := (congrArg Prod.snd (i.fold_right _)).ge.trans
        ((i.anti_x (p.trans_lt q) r).antitone k)
  have l : y < x := by
    by_contra! s
    apply e.not_gt

    unfold depth
    calc
      _ ≤ (1-x)*(1-u^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
      _ < _ := mul_lt_mul_of_pos_left (by nlinarith) (by apply sub_pos.mpr; exact h.lt_of_ne hx)
  exact (i.mono_t h q.le).trans_lt (i.anti_x (p.trans_lt q) r l)

private lemma width_cmp {t x u y} (p : -1 ≤ t) (q : t < u) (r : u ≤ 1)
    (h : x ≤ 1) (k : y ≤ 1) (e : depth t x = depth u y) :
    i.width t x < i.width u y := by
  rcases le_or_gt 0 t with l|l
  · exact i.lt_width l q r h k e
  rcases le_or_gt u 0 with m|m
  · rw [← neg_lt_neg_iff,← width_neg,← width_neg]
    exact i.lt_width (by linarith) (by linarith) (by linarith) k h (by simpa [depth] using e.symm)
  have n := i.pos_width (t := -t) (by linarith) (by linarith) h
  rw [width_neg,neg_pos] at n
  exact n.trans (i.pos_width m r k)

lemma fold_inj : InjOn i.fold (band ×ˢ band) := by
  rintro ⟨t,x⟩ ⟨⟨a,b⟩,⟨_,h⟩⟩ ⟨u,y⟩ ⟨⟨c,d⟩,⟨_,k⟩⟩ e
  have p : depth t x = depth u y := congrArg Prod.fst e
  have w : i.width t x = i.width u y := congrArg Prod.snd e

  dsimp only at a b c d h k
  obtain rfl : t = u := le_antisymm
    (le_of_not_gt fun lt => (i.width_cmp c lt b k h p.symm).ne w.symm)
    (le_of_not_gt fun lt => (i.width_cmp a lt d h k p).ne w)
  congr 1
  rcases lt_trichotomy t 0 with l|rfl|l
  · exact (i.anti_x (neg_pos.mpr l) (by linarith)).injective
      (by rw [width_neg,width_neg,w])
  · unfold depth at p; linarith
  exact (i.anti_x l b).injective w

lemma covers_zero {w : ℝ} (a : -3 ≤ w) (b : w ≤ 3) :
    (0,w) ∈ i.fold '' (band ×ˢ band) := by
  rcases le_total w (-1) with l|l
  · exact ⟨(-1,w+2), ⟨⟨le_rfl,by norm_num⟩,
      show w+2 ∈ band from ⟨by linarith,by linarith⟩⟩, by rw [fold_bot]; congr 1; ring⟩
  rcases le_total 1 w with r|r
  · exact ⟨(1,2-w), ⟨⟨by norm_num,le_rfl⟩,
      show 2-w ∈ band from ⟨by linarith,by linarith⟩⟩, by rw [fold_top]; congr 1; ring⟩
  exact ⟨(w,1), ⟨⟨l,r⟩,⟨by norm_num,le_rfl⟩⟩, i.fold_right _⟩

lemma covers {r w : ℝ} (p : r ∈ Icc (0:ℝ) 1) (q : w ∈ Icc (-3:ℝ) 3) :
    (r,w) ∈ i.fold '' (band ×ˢ band) := by
  rcases p with ⟨r0,r1⟩
  rcases r0.eq_or_lt with e | hr
  · subst r; exact i.covers_zero q.1 q.2
  let c := Real.sqrt (1-r/2)
  have c2 : c^2 = 1-r/2 := Real.sq_sqrt (by linarith)
  have cp : 0 ≤ c := Real.sqrt_nonneg _
  have c1 : c < 1 := by nlinarith
  have ch : (1:ℝ)/2 ≤ c := by nlinarith

  let x (t : ℝ) := 1 - r/(1-t^2)
  have lo (t : ℝ) (h : t ∈ Icc (-c) c) : r/2 ≤ 1 - t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
  have nz (t : ℝ) (h : t ∈ Icc (-c) c) : 0 < 1 - t^2 := (half_pos hr).trans_le (lo t h)
  have b (t) (h : t ∈ Icc (-c) c) : (t,x t) ∈ band ×ˢ band :=
    ⟨⟨neg_le_neg c1.le |>.trans h.1, h.2.trans c1.le⟩, by
      have : r/(1-t^2) ≤ 2 := (div_le_iff₀ (nz t h)).mpr (by linarith [lo t h])
      change -1 ≤ 1 - r/(1-t^2) ∧ _
      exact ⟨by linarith, sub_le_self _ (div_nonneg r0 (nz t h).le)⟩⟩
  have cont : ContinuousOn x (Icc (-c) c) :=
    continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_id.pow 2)) (fun t ht => (nz t ht).ne'))
  let f (t) := (i.fold (t,x t)).2
  have cf : ContinuousOn f (Icc (-c) c) :=
    ((i.fold_cd.continuous.comp_continuousOn (continuousOn_id.prodMk cont))).snd
  have xc : x c = -1 := by
    unfold x; rw [c2]
    have : 1 - (1 - r/2) = r/2 := by ring
    rw [this]
    field_simp; ring

  have fl : f (-c) = -3 := by
    unfold f; rw [show x (-c) = -1 by simpa [x] using xc, fold_left,clampTime_neg,clampTime_top ch]
    norm_num
  have fr : f c = 3 := by
    unfold f; rw [xc,fold_left,clampTime_top ch]
    norm_num
  obtain ⟨t,m,e⟩ := intermediate_value_Icc (by linarith : -c ≤ c) cf
    (show w ∈ Icc (f (-c)) (f c) from by rw [fl,fr]; exact q)
  refine ⟨_,b t m,Prod.ext ?_ e⟩
  change (1-x t)*(1-t^2) = r
  unfold x
  rw [sub_sub_cancel,div_mul_cancel₀ _ (nz t m).ne']

lemma jac_left (t x : ℝ) :
    fderiv ℝ i.fold (t,x) (1,0) =
      ((1-x)*(-(2*t)), deriv (i.width · x) t) := by
  have w : DifferentiableAt ℝ (i.width · x) t :=
    ((i.fold_cd.comp (contDiff_id.prodMk (contDiff_const (c := x)))).snd.differentiable (by simp)) _
  have d : HasDerivAt (fun u => depth u x) ((1-x)*(-(2*t))) t := by
    simpa [depth] using (((hasDerivAt_id' t).pow 2).const_sub 1).const_mul (1-x)
  have := ((i.fold_cd.differentiable (by simp)) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact this.unique (d.prodMk w.hasDerivAt)

lemma jac_right (t x : ℝ) :
    fderiv ℝ i.fold (t,x) (0,1) =
      (-(1-t^2), -clampTime t + deriv i.transition x * (t-clampTime t)) := by
  have w : HasDerivAt (i.width t) (-clampTime t + deriv i.transition x * (t-clampTime t)) x := by
    rw [slope_x]
    have l : HasDerivAt (fun x => (2-x)*clampTime t) (-clampTime t) x := by
      simpa using ((hasDerivAt_id' x).const_sub 2).mul_const (clampTime t)
    exact l.add (((i.transition_cd.differentiable (by simp)) x).hasDerivAt.mul_const _)
  have d : HasDerivAt (depth t) (-(1-t^2)) x := by
    have h := ((hasDerivAt_id' x).const_sub 1).mul_const (1-t^2)
    rw [neg_mul,one_mul] at h
    exact h

  have := ((i.fold_cd.differentiable (by simp)) (t,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  exact this.unique (d.prodMk w)

lemma rank (t x : ℝ) (ht : t ∈ basin) (hx : x < 1) :
    Surjective (fderiv ℝ i.fold (t,x)) := by
  refine frameEnd_surj.mp (ne_of_gt ?_)
  rw [ContinuousLinearMap.det,det_plane]
  change 0 < det
    (fderiv ℝ i.fold (t,x) (1,0)) (fderiv ℝ i.fold (t,x) (0,1))
  rw [jac_left,jac_right]
  change 0 < ((1-x)*(-(2*t))) * (-clampTime t + deriv i.transition x * (t-clampTime t)) -
    deriv (i.width · x) t * (-(1-t^2))
  rw [mul_neg (deriv _ t),sub_neg_eq_add]
  obtain ⟨a,b⟩ := ht
  have m : 0 < 1-t^2 := by nlinarith
  have n : 0 < 1-x := by linarith
  have k := mul_nonneg ((i.mono_t hx.le).deriv_nonneg (x := t)) m.le
  have l := i.transition_mono.deriv_nonneg (x := x)
  rcases lt_trichotomy t 0 with p|rfl|p
  · have c := clampTime_le p.le a.le
    exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos n (by linarith)) (by nlinarith)) k
  · have e : (i.width · x) =ᶠ[𝓝 0] (fun t => (2-x)*t) := by
      filter_upwards [clampTime_near_zero] with t h
      rw [FoldingMap.width,h,id_eq]
      ring

    rw [e.deriv_eq, ((hasDerivAt_id' _).const_mul (2-x)).deriv]
    nlinarith
  · have c := clampTime_ge p.le b.le
    exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg n (by linarith)) (by nlinarith)) k

end FoldingMap

end

end OAI.Geometry.Skein.SignedDisk.Generators
