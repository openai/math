module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver.ReducedResponse

/-!
# Belt: Converting estimates on the belt to and from global slots
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
section

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced Filter

variable {α : Exp} {h : Width}

namespace Belt
open SmoothBranching.Extensions

abbrev I (α : Exp) := Slot outer α

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

def modGap (i : I α) := (dist i.y i.x / i.l) ^ (α:ℝ)

/-- One test. -/
structure Test (i : I α) (C : ℝ) (f : V 4 → E) : Prop where
  val : ‖f i.x‖ ≤ C
  diff : ‖f i.y - f i.x‖ ≤ C * modGap i

variable {i : I α} {C D : ℝ} {f : V 4 → E} {g : V 4 → F}

lemma dist_gap (i : I α) : dist i.y i.x / i.l ≤ modGap i := by
  by_cases e : i.y = i.x
  · unfold modGap; rw [e,dist_self,zero_div]; positivity
  simpa only [Real.rpow_one] using! Real.rpow_le_rpow_of_exponent_ge
    (div_pos (dist_pos.mpr e) i.lp) ((div_le_one i.lp).mpr
      (i.near.trans (div_le_self i.lp.le (by norm_num))))
    (α.property.2.trans (by norm_num : (0.01:ℝ) ≤ 1))

lemma gap_nonneg (i : I α) : 0 ≤ modGap i :=
  (div_nonneg dist_nonneg i.lp.le).trans (dist_gap i)

namespace Test

lemma nonneg (t : Test i C f) : 0 ≤ C := (norm_nonneg _).trans t.val

lemma mono (t : Test i C f) (l : C ≤ D) : Test i D f :=
  ⟨t.val.trans l,t.diff.trans (mul_le_mul_of_nonneg_right l (gap_nonneg i))⟩

lemma pair (t : Test i C f) (s : Test i C g) : Test i C (fun x => (f x,g x)) :=
  ⟨max_le t.val s.val,max_le t.diff s.diff⟩

lemma pi {f : V 4 → Fin 4 → E} (t : ∀ j, Test i C (fun x => f x j)) :
    Test i C f :=
  ⟨(pi_norm_le_iff_of_nonneg (t 0).nonneg).mpr (fun j => (t j).val),
   (pi_norm_le_iff_of_nonneg (mul_nonneg (t 0).nonneg (gap_nonneg i))).mpr fun j => (t j).diff⟩

lemma fst {f : V 4 → E × F} (t : Test i C f) : Test i C (fun x => (f x).1) :=
  ⟨(norm_fst_le _).trans t.val,(norm_fst_le _).trans t.diff⟩

lemma snd {f : V 4 → E × F} (t : Test i C f) : Test i C (fun x => (f x).2) :=
  ⟨(norm_snd_le _).trans t.val,(norm_snd_le _).trans t.diff⟩

lemma get {f : V 4 → Fin 4 → E} (t : Test i C f) (j) : Test i C (fun x => f x j) :=
  ⟨(norm_le_pi_norm _ _).trans t.val,(norm_le_pi_norm (f i.y-f i.x) j).trans t.diff⟩

lemma zero (d : 0 ≤ D) (x : f i.x = 0) (y : f i.y = 0) : Test i D f := by
  refine ⟨by rwa [x,norm_zero],?_⟩
  rw [x,y,sub_self,norm_zero]
  exact mul_nonneg d (gap_nonneg i)

lemma mul [NormedSpace ℝ E] (t : Test i C f) {c : ℝ} (l : |c| * C ≤ D) :
    Test i D (fun x => c • f x) := by
  refine mono ⟨?_,?_⟩ l
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left t.val (abs_nonneg c)
  · rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left t.diff (abs_nonneg c)

end Test

lemma bound {f : V 4 → V 4 → E}
    (m : ∀ i : I α, i.h = h → Test i C (f i.x)) :
    (outer.zone h).Bound α C f :=
  ⟨fun x hx => (m (.diag outer α h x hx) rfl).val,
    fun x hx y hy d => (m ⟨h,x,y,hx,hy,d⟩ rfl).diff⟩

lemma test_of_bound {f : V 4 → V 4 → E} (b : i.z.Bound α C f) :
    Test i C (f i.x) := ⟨b.bound _ i.hx, b.holder _ i.hx _ i.hy i.near⟩

lemma test_of_array [NormedSpace ℝ E] (x : outer.Array α E)
    (e : ∀ b, read i b x = f (i.pt b)) : Test i ‖x‖ f := by
  have eq := congrArg ((outer.grid α).pack i) (funext e)
  have n : ‖(outer.grid α).pack i (fun t => f (i.pt t))‖ ≤ ‖x‖ :=
    eq ▸ ((outer.grid α).pack_test x i).symm ▸ InjectiveBox.norm_apply_le ..
  rw [GapGrid.norm_pack_le] at n
  refine ⟨n.1,?_⟩

  by_cases d : i.y = i.x
  · rw [d,sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg _) (gap_nonneg _)
  · rw [show (outer.grid α).gap i = modGap i from ite_eq_right d] at n
    exact n.2

/-! ## Elementary comparisons -/

variable (i)

lemma rad_pos (h : Width) (z) : 0 < radius h z := by
  have := h.property.1; unfold radius; positivity

lemma rad_le : radius i.h i.x ≤ 4 * i.l := by
  have hz : 2.1 ≤ srad i.x := i.hx.1
  have hp := Real.rpow_le_one i.h.property.1.le i.h.property.2 (by norm_num : (0:ℝ) ≤ 0.9)
  have c : |i.x 3| ≤ srad i.x := (norm_le_pi_norm (sp i.x) 2).trans (norm_le_rad _)
  change _ ≤ _ * min _ _
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  refine le_min ?_ (by linarith only [rad_pos i.h i.x])
  unfold radius
  linarith [show |srad i.x - 3| ≤ srad i.x from abs_le.mpr ⟨by linarith, by linarith⟩]

lemma len_le (z : V 4) (d : dist z i.x ≤ i.l / 64) :
    i.l ≤ 8 * radius i.h z := by
  have t : i.z.l z ≤ 4 * radius i.h z := min_le_right ..
  exact (i.ok.l_near d).trans ((mul_le_mul_of_nonneg_left t (by norm_num)).trans
    (by rw [← mul_assoc]; norm_num))

lemma top : i.top = (i.w * i.r * √i.r) * √i.l := by
  rw [Slot.top,Zone.top_eq i.ok i.hx,Real.sqrt_mul (i.ok.rpos i.hx).le, mul_assoc (_ * _) _ _]; rfl

lemma top_ge : √(radius i.h i.x) ≤ i.top := by
  refine (Real.sqrt_le_sqrt (rad_le i)).trans ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),top]

  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h : 2.1 ≤ i.r := i.hx.1
  exact le_trans (by rw [Real.sqrt_le_iff]; norm_num : √4 ≤ (1:ℝ) * 2.1 * 1)
    (mul_le_mul (mul_le_mul i.one_w h (by norm_num) i.wp.le)
      (Real.one_le_sqrt.mpr i.one_r) zero_le_one (mul_nonneg i.wp.le i.rp.le))

lemma w_lt (r : i.r ≤ 10) : i.w ≤ 10 :=
  (Real.rpow_le_rpow_of_exponent_le i.one_r (by norm_num : (0.8:ℝ) ≤ 1)).trans
    ((Real.rpow_one _).le.trans r)

lemma top_small (r : i.r ≤ 10) : i.top ≤ 400 * √i.l := by
  rw [top]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have j : √i.r ≤ 4 := (Real.sqrt_le_sqrt r).trans (by rw [Real.sqrt_le_iff]; norm_num)
  exact (mul_le_mul (mul_le_mul (w_lt i r) r i.rp.le (by norm_num)) j
    (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)

lemma len_lt (r : i.r ≤ 10) : i.l ≤ 10 := (i.ok.le i.hx).trans r

lemma top_lt (r : i.r ≤ 10) : i.top ≤ 2000 :=
  (top_small i r).trans ((mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (len_lt i r)).trans
    (by rw [Real.sqrt_le_iff]; norm_num : √10 ≤ 4))
    (by norm_num)).trans (by norm_num))

lemma top_factor (r : i.r ≤ 10) {q t : ℝ} (hq : i.l ≤ 8 * q) (ht : 0 ≤ t) (ht' : t ≤ 0.5) :
    i.top * i.l ^ t ≤ 3200 * q ^ (0.5 + t) := by
  refine (mul_le_mul_of_nonneg_right (top_small i r) (Real.rpow_nonneg i.lp.le _)).trans ?_
  rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add i.lp, show (1:ℝ)/2 = 0.5 by norm_num]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow i.lp.le hq (by linarith : 0 ≤ 0.5+t))
    (by norm_num : (0:ℝ) ≤ 400)).trans ?_
  have qp : 0 ≤ q := by linarith [i.lp]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) qp,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg qp _)
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 8) (by linarith : 0.5+t ≤ 1)) (by norm_num)).trans (by norm_num)

def Hits := i.x ∈ sourceAnn ∨ i.y ∈ sourceAnn

lemma hits_belt (h : Hits i) : i.x ∈ belt ∧ i.y ∈ belt := by
  have l := abs_le.mp (belt_srad_lip i.y i.x)
  have d : dist i.y i.x ≤ srad i.x / 64 :=
    i.near.trans (div_le_div_of_nonneg_right (i.ok.le i.hx) (by norm_num))
  rcases h with ⟨_,_⟩|⟨_,_⟩ <;> constructor <;> constructor <;> linarith

lemma small_hits (h : Hits i) : i.r ≤ 10 := (hits_belt i h).1.2.trans (by norm_num)

variable [NormedSpace ℝ E]

lemma here_pd (s : Here f) (j) : Here (pd j f) :=
  here_of_off (fun _ hx => by rw [pd, (near_off s hx).fderiv_eq]; simp)

lemma y_test (s : Here f) (y : Y α i.h C f) :
    Test i (3200*C) (fun z => i.top • f z) := by
  by_cases h : Hits i
  · obtain ⟨x,z⟩ := hits_belt i h
    have q := len_le i i.x (by rw [dist_self]; exact div_nonneg i.lp.le (by norm_num))
    have t : i.top ≤ 3200 * √(radius i.h i.x) := by
      rw [Real.sqrt_eq_rpow,show (1:ℝ)/2 = 0.5 by norm_num]
      simpa only [Real.rpow_zero,mul_one,add_zero] using
        top_factor i (small_hits i h) q (le_refl 0) (by norm_num)
    constructor
    · rw [norm_smul, Real.norm_of_nonneg i.tp.le]
      refine (mul_le_mul_of_nonneg_right t (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (y.bound _ x) (by norm_num)
    · rw [← smul_sub,norm_smul,Real.norm_of_nonneg i.tp.le,modGap,
        Real.div_rpow dist_nonneg i.lp.le, ← mul_div_assoc,
        le_div_iff₀ (Real.rpow_pos_of_pos i.lp _),mul_right_comm]
      have k : i.l ≤ 8 * min (radius i.h i.y) (radius i.h i.x) := by
        rw [mul_min_of_nonneg _ _ (by norm_num)]
        exact le_min (len_le i i.y i.near) q

      refine (mul_le_mul_of_nonneg_right
        (top_factor i (small_hits i h) k α.property.1.le (α.property.2.trans (by norm_num)))
        (norm_nonneg _)).trans ?_
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (y.holder _ z _ x) (by norm_num)
  · exact .zero (mul_nonneg (by norm_num) y.nonneg)
      (by rw [off s (mt .inl h),smul_zero])
      (by rw [off s (mt .inr h),smul_zero])

def OKmul (c : ℝ) := Hits i → |c| ≤ 2000

lemma low_test (s : Here f) (df : Differentiable ℝ f) (n : 0 ≤ C)
    (b : ∀ x ∈ belt, ‖f x‖ ≤ C)
    (g : Hits i → ∀ z ∈ belt, dist z i.x ≤ i.l / 64 → ∀ j, i.l * ‖pd j f z‖ ≤ 10*C)
    {c} (k : OKmul i c) :
    Test i (80000*C) (fun z => c • f z) := by
  by_cases h : Hits i
  · have u : Test i (40*C) f := by
      constructor
      · exact (b _ (hits_belt i h).1).trans (le_mul_of_one_le_left n (by norm_num))
      · have r := i.lp
        have m (z) (hz : z ∈ Metric.closedBall i.x (i.l/64)) (j) :
            ‖pd j f z‖ ≤ 10*C/i.l := by
          by_cases t : z ∈ sourceAnn
          · exact (le_div_iff₀' r).mpr (g h z (on_belt t) hz j)
          · rw [off (here_pd s j) t,norm_zero]; positivity
        refine ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => df z) (fun z hz => Reg.norm_clm_le _ (m z hz))
          (Metric.mem_closedBall_self (by positivity)) i.near).trans ?_
        rw [← dist_eq_norm]
        push_cast
        convert mul_le_mul_of_nonneg_left (dist_gap i) (show 0 ≤ 40*C by positivity) using 1
        ring
    apply u.mul
    exact (mul_le_mul_of_nonneg_right (k h) (by positivity)).trans (by ring_nf; exact le_rfl)

  · exact .zero (by positivity)
      (by rw [off s (mt .inl h),smul_zero])
      (by rw [off s (mt .inr h),smul_zero])

lemma y1_test (s : Here f) (df : Differentiable ℝ f) (y : Y1 α i.h C f)
    {c} (k : OKmul i c) : Test i (80000*C) (fun z => c • f z) := by
  refine low_test i s df y.nonneg y.bound ?_ k
  intro h z hz d j
  have m : i.l ≤ 10 * √(radius i.h z) := by
    apply (sq_le_sq₀ i.lp.le (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (rad_pos _ _).le, sq]
    refine (mul_le_mul (len_lt i (small_hits i h)) (len_le i z d) i.lp.le
      (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (rad_pos _ _).le
  refine (mul_le_mul_of_nonneg_right m (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((y.der j).bound _ hz) (by norm_num)

lemma x_test (s : Here f) (df : ContDiff ℝ ∞ f) (x : X α i.h C f) :
    Test i (80000*C) (i.z.xQty f i.x) := by
  have w : OKmul i i.w := by
    intro h
    rw [abs_of_pos i.wp]
    exact (w_lt i (small_hits i h)).trans (by norm_num)
  have j : OKmul i (i.w*i.r) := by
    intro h
    have r := small_hits i h
    rw [abs_of_pos (mul_pos i.wp i.rp)]
    exact (mul_le_mul (w_lt i r) r i.rp.le (by norm_num)).trans (by norm_num)
  unfold Zone.xQty Zone.scaled
  refine Test.pair (low_test i s (df.differentiable (by decide)) x.nonneg x.bound
    (fun h z hz _ l => mul_le_mul (len_lt i (small_hits i h))
      ((x.der l).bound _ hz) (norm_nonneg _) (by norm_num)) w) (Test.pair ?_ ?_)
  · exact Test.pi fun l => y1_test i (here_pd s l)
      ((df.pd (m := ∞) l le_rfl).differentiable (by decide)) (x.der l) j
  · exact Test.pi fun l => Test.pi fun p =>
      (y_test i (here_pd (here_pd s p) l) ((x.der p).der l)).mono
        (mul_le_mul_of_nonneg_right (by norm_num) x.nonneg)

variable {i}

lemma x_here {f} (s : SourceM f) (x : X α h C f) :
    BBdX α h 0 (80000*C) (k := .m) (f,0) := by
  refine ⟨bound (by rintro j rfl; exact x_test j s.support s.cd x),?_⟩
  exact (BBdX.zero (k := .m) (α := α) (h := h) (R := 0)).snd.mono
    (mul_nonneg (by norm_num) x.nonneg)

private lemma cover_test (α : Exp) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : I α, Test i K (fun z => i.top • cover (srad z)) := by
  obtain ⟨M,m⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 11)).exists_bound_of_continuousOn
    cd_cover.continuous.continuousOn
  obtain ⟨L,g⟩ := cd_cover.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc 0 11) isCompact_Icc
  let K := max M (L*20)
  have n : 0 ≤ K := le_max_of_le_right (by positivity)
  refine ⟨2000*K, by positivity, fun i => ?_⟩
  have d : dist i.y i.x ≤ srad i.x / 64 :=
    i.near.trans (div_le_div_of_nonneg_right (i.ok.le i.hx) (by norm_num))
  have j := abs_le.mp (belt_srad_lip i.y i.x)
  rcases le_total 10 (srad i.x) with h|h
  · exact .zero (by positivity)
      (by rw [cover_zero (by linarith),smul_zero])
      (by rw [cover_zero (by linarith),smul_zero])
  have x : srad i.x ∈ Set.Icc (0:ℝ) 11 := ⟨srad_nonneg _,by linarith⟩
  have y : srad i.y ∈ Set.Icc (0:ℝ) 11 := ⟨srad_nonneg _,by linarith⟩
  apply Test.mul (C := K) (f := fun z => cover (srad z))
  · refine ⟨(m _ x).trans (le_max_left ..),?_⟩
    rw [← dist_eq_norm]
    refine (g.dist_le_mul _ y _ x).trans ?_

    rw [Real.dist_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (gap_nonneg i))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ L.2
    have u := ((div_le_iff₀ i.lp).mp (dist_gap i)).trans
      (mul_le_mul_of_nonneg_left (len_lt i h) (gap_nonneg i))
    exact (belt_srad_lip _ _).trans (by linarith only [u])
  · rw [abs_of_pos i.tp]
    exact mul_le_mul_of_nonneg_right (top_lt i h) n

end Belt

/-- Permissions in record form. -/
abbrev Small (α : Exp) (h : Width) (C : ℝ) (d : Seed) :=
  Allowed α C h d.a d.Λ d.s d.h

namespace Belt

private lemma feed_bound (α : Exp) :
    ∃ K, 1 ≤ K ∧ ∀ {h C d J}, Small α h C d → Here J → Y α h C J →
      (outer.zone h).BdY α (K*C) (feed d J) := by
  obtain ⟨m,n,b⟩ := cover_test α
  let K := max m 80000
  have l : 80000 ≤ K := le_max_right ..
  refine ⟨K, by linarith only [l], ?_⟩
  intro h C d J s a y
  have c := s.nonneg
  have p := mul_le_mul_of_nonneg_right l c
  have q := mul_le_mul_of_nonneg_right (by linarith only [l] : 3200 ≤ K) c
  apply bound
  rintro i rfl
  change Test i _ (fun z => i.top • feed d J z)
  refine Test.pair ?_ (Test.pair ((y_test i s.sourceS.support s.boundS).mono q)
    (Test.pair (Test.pair ?_ ?_) ((y_test i a y).mono q)))
  · change Test i _ (fun z => i.top • (d.Λ • cover (srad z)))
    simp only [smul_comm i.top d.Λ]
    apply (b i).mul
    rw [mul_comm]
    exact mul_le_mul (le_max_left ..) s.cosmo (abs_nonneg _) (n.trans (le_max_left ..))

  · refine (y1_test i s.sourceH.support (s.sourceH.cd.differentiable (by decide))
      s.boundH (c := i.top) ?_).mono p
    intro hit
    rw [abs_of_pos i.tp]
    exact top_lt i (small_hits i hit)
  · exact Test.pi (fun j =>
      (y_test i (here_pd s.sourceH.support j) (s.boundH.der j)).mono q)

end Belt

def Budget (α : Exp) (K : ℝ) :=
  ∀ {h C d J}, Small α h C d → Here J → Y α h C J →
    ∃ p : Params α, RP h p d J ∧ ‖p‖ ≤ K*C

theorem budget (α : Exp) : ∃ K > 0, Budget α K := by
  obtain ⟨K,l,b⟩ := Belt.feed_bound α
  refine ⟨K, zero_lt_one.trans_le l,?_⟩
  intro h C d J s a y
  have n := s.nonneg
  have q := b s a y
  obtain ⟨x,m,t⟩ := exists_Thin q
  have r : (inner.zone h).BdY α C (fun _ => d.Λ) := by
    constructor
    · intro _ _
      simpa [inner,wickZ,Zone.yQty,Zone.top,Zone.w,Zone.σ] using s.cosmo
    · intro _ _ _ _ _
      rw [Zone.yQty, Zone.yQty, sub_self,norm_zero]
      change 0 ≤ C * (_ / 1)^_
      positivity
  obtain ⟨z,w,v⟩ := exists_Thin r
  have c := le_mul_of_one_le_left n l
  exact ⟨(d.a,x,z),⟨rfl,m,w⟩,
    max_le (s.spin.trans c) (max_le (m.tight t (n.trans c) q) ((w.tight v n r).trans c))⟩

namespace Belt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : ℝ} {f : V 4 → E}

/-- Reverse direction tests can use just slots within the belt. -/
def Inside (h : Width) (i : I α) :=
  i.h = h ∧ i.x ∈ belt ∧ i.y ∈ belt

def diag (α : Exp) (h : Width) (x) (hx : x ∈ belt) : I α :=
  .diag _ _ h x (belt_trim hx)

lemma diag_in (x) (hx : x ∈ belt) : Inside h (diag α h x hx) :=
  ⟨rfl,hx,hx⟩

def tax (α : Exp) : ℝ := (256:ℝ) ^ (α:ℝ) * 8

lemma tax_ge (α : Exp) : 1 ≤ tax α :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) α.property.1.le) (by norm_num)

lemma top_high (i : I α) :
    (radius i.h i.x) ^ (0.5+(α:ℝ)) ≤ 4 * i.top * i.l ^ (α:ℝ) := by
  have b : (4:ℝ) ^ (α:ℝ) ≤ 4 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (α.property.2.trans (by norm_num : (0.01 : ℝ) ≤ 1))).trans (Real.rpow_one _).le
  rw [Real.rpow_add (rad_pos _ _),show (0.5:ℝ) = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow, mul_comm 4, mul_assoc]
  refine mul_le_mul (top_ge i) ?_ (Real.rpow_nonneg (rad_pos _ _).le _) i.tp.le

  refine (Real.rpow_le_rpow (rad_pos _ _).le (rad_le i) α.property.1.le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) i.lp.le]
  exact mul_le_mul_of_nonneg_right b (Real.rpow_nonneg i.lp.le _)

lemma y_of_test (m : ∀ i : I α, Inside h i → Test i C (fun z => i.top • f z)) :
    Y α h (tax α * C) f := by
  rw [tax,mul_assoc,show 8*C = 4*C + 4*C by ring]
  apply Y.of_bound_holder_small α.property.1.le h.property.1 (by norm_num)
  · intro x hx
    let i := diag α h x hx
    have n := m i (diag_in _ _)
    have v := n.val
    rw [norm_smul,Real.norm_of_nonneg i.tp.le] at v
    exact (mul_le_mul_of_nonneg_right (top_ge i) (norm_nonneg _)).trans
      (v.trans (le_mul_of_one_le_left n.nonneg (by norm_num)))
  · intro x hx y hy _ d
    have e : radius h x ≤ 4 * (outer.zone h).l x := rad_le (diag α h x hx)
    have j : dist y x ≤ (outer.zone h).l x / 64 := by rw [dist_comm]; linarith
    let i : I α := ⟨h,x,y,belt_trim hx,belt_trim hy,j⟩
    have n := (m i ⟨rfl,hx,hy⟩).diff
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg i.tp.le,modGap,
      Real.div_rpow dist_nonneg i.lp.le, ← mul_div_assoc,
      le_div_iff₀ (Real.rpow_pos_of_pos i.lp _),mul_right_comm] at n
    rw [norm_sub_rev,dist_comm]
    refine (mul_le_mul_of_nonneg_right (top_high i) (norm_nonneg _)).trans ?_
    rw [mul_assoc 4,mul_assoc 4,mul_assoc 4]
    exact mul_le_mul_of_nonneg_left n (by norm_num)

lemma x_of_test (m : ∀ i : I α, Inside h i → Test i C (i.z.xQty f i.x)) :
    X α h (tax α * C) f where
  bound x hx := by
    let i := diag α h x hx
    have t := m i (diag_in _ _)
    have b : ‖i.w • f x‖ ≤ C := t.fst.val
    rw [norm_smul,Real.norm_of_nonneg i.wp.le] at b
    exact (le_mul_of_one_le_left (norm_nonneg _) i.one_w).trans
      (b.trans (le_mul_of_one_le_left t.nonneg (tax_ge _)))
  der j := by
    constructor
    · intro x hx
      let i := diag α h x hx
      have t := m i (diag_in _ _)
      have b : ‖(i.w*i.r) • pd j f x‖ ≤ C := (t.snd.fst.get j).val
      have l := one_le_mul_of_one_le_of_one_le i.one_w i.one_r
      rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans l)] at b
      exact (le_mul_of_one_le_left (norm_nonneg _) l).trans
        (b.trans (le_mul_of_one_le_left t.nonneg (tax_ge _)))
    · intro k
      exact y_of_test (fun i hi => ((m i hi).snd.snd.get k).get j)

lemma x_of_bound (b : (outer.zone h).BdX α C f) : X α h (tax α * C) f :=
  x_of_test (by rintro i ⟨rfl,-⟩; exact test_of_bound b)

end Belt

lemma Budget.seed {K : ℝ} (b : Budget α K) {d : Seed} {C}
    (s : Small α h C d) : ∃ p : Params α, RP h p d 0 ∧ ‖p‖ ≤ K*C :=
  b s (here_of_off (fun _ _ => rfl)) (Y.zero.mono s.nonneg)

end

/-!
# Uniform: Uniform response estimates
-/

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced Filter

attribute [local instance] respond

/-! ## Reading the output on the belt -/

variable {α : Exp} {h : Width} {d e : Seed} {C : ℝ}

open Belt

abbrev Image (α : Exp) := outer.Array α (MJ ℝ)

namespace Image

def get (h : Width) (x : V 4) (hx : x ∈ belt) : Image α →L[ℝ] M₄ :=
  ((diag α h x hx).w)⁻¹ •
    (.comp (.fst ..) (read (diag α h x hx) false) : Image α →L[ℝ] M₄)

lemma get_le (h : Width) (x) (hx : x ∈ belt) (r : Image α) :
    ‖get h x hx r‖ ≤ ‖r‖ := by
  let i := diag α h x hx
  change ‖i.w⁻¹ • (r i).1.1‖ ≤ _
  rw [norm_smul,norm_inv,Real.norm_of_nonneg i.wp.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ i.one_w)).trans
    ((norm_fst_le _).trans ((norm_fst_le _).trans (InjectiveBox.norm_apply_le ..)))

structure Shows (h : Width) (r : Image α) (f : FieldM) : Prop where
  cd : ∀ x ∈ belt, ContDiffAt ℝ 2 f x
  read_eq : ∀ (i : I α), Inside h i → ∀ b, read i b r = i.z.xQty f i.x (i.pt b)

variable {r s : Image α} {f g : FieldM}

lemma ibelt {i : I α} (hi : Inside h i) : ∀ b, i.pt b ∈ belt
  | false => hi.2.1
  | true => hi.2.2

lemma Shows.sub (m : Shows h r f) (n : Shows h s g) : Shows h (r-s) (f-g) := by
  refine ⟨fun x hx => (m.cd x hx).sub (n.cd x hx),fun i hi b => ?_⟩
  have t := ibelt hi b
  simp only [map_sub,m.read_eq i hi,n.read_eq i hi,Zone.xQty,
    jetTwo_sub (m.cd _ t) (n.cd _ t),Zone.scaled_sub]

lemma Shows.get (m : Shows h r f) (x) (hx : x ∈ belt) : get h x hx r = f x := by
  let i := diag α h x hx
  change i.w⁻¹ • (read i false r).1 = _
  rw [m.read_eq i (diag_in _ _)]
  exact inv_smul_smul₀ i.wp.ne' _

lemma Shows.x (m : Shows h r f) : X α h (tax α * ‖r‖) f :=
  x_of_test (fun i hi => test_of_array r (m.read_eq i hi))

lemma belt_eq (a) (u) {x} (hx : x ∈ belt) :
    realField a u =ᶠ[𝓝 x] base a + u.1 := by
  have b := lt_of_lt_of_le (by norm_num : (2.25:ℝ) < 2.35) hx.1
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds b)] with y hy
  rw [realField,Pi.add_apply,out_far _ _ hy.le]; rfl

lemma shows_full [Kerr.BLTheory] {x : MIn α} (s : Solves d (answer d))
    (m : RX h x (answer d))
    (b : ∀ i : I α, i.x ∈ belt → ∀ t, read i t r = i.z.xQty (base d.a) i.x (i.pt t)) :
    Shows h (r+x.1) (fullField d) := by
  have g (y) (hy : y ∈ belt) : ContDiffAt ℝ 2 (base d.a) y :=
    (metric_base s.spin (on_ext hy)).contDiffAt.of_le (by decide)
  have k (y) (hy : y ∈ belt) : ContDiffAt ℝ 2 (answer d).1 y :=
    s.ok.weak.cd _ (boltTrim_sub (belt_trim hy))
  refine ⟨fun y hy => ((g y hy).add (k y hy)).congr_of_eventuallyEq (belt_eq _ _ hy),?_⟩
  intro i hi t
  have z := ibelt hi t
  obtain ⟨rfl,u,-⟩ := hi
  rw [map_add,b i u,m.fst i rfl]
  simp only [fullField,Zone.xQty,jetTwo_congr (belt_eq _ _ z),
    jetTwo_add (g _ z) (k _ z),Zone.scaled_add]
  rfl

end Image

lemma planted (s : Small α h C d) : Planted d := ⟨s.sourceS,s.sourceH⟩

structure Story (α : Exp) (K δ L : ℝ) (f : Params α → Image α) : Prop where
  kp : 0 < K
  dp : 0 < δ
  lp : 0 < L
  budget : Budget α K
  smooth : ContDiffAt ℝ ∞ f 0
  lip {p q} : ‖p‖ ≤ K*δ → ‖q‖ ≤ K*δ → ‖f p - f q‖ ≤ L * ‖p-q‖
  works {p h d} : ‖p‖ ≤ K*δ → Planted d → RP h p d 0 →
    Solves d (answer d) ∧ BBdX α h 0 (L * ‖p‖) (answer d) ∧
      Image.Shows h (f p) (fullField d)

section
open scoped Hot FastInstances.Normed InjectiveBox.Fast
set_option synthInstance.maxSize 512

variable [GaugeTheory] [ReductionTheory] [RegTheory]
variable [Kerr.BLTheory] [Kerr.BLExtraTheory] [ChartTheory] [CurvatureAPI]

lemma story (P : Inputs) (α : Exp) : ∃ K δ L f, Story α K δ L f := by
  obtain ⟨x,t⟩ := track P α
  obtain ⟨g,c,e⟩ := belt_background α
  let f (p : Params α) := g p.1 + (x p).1
  have cf : ContDiffAt ℝ ∞ f 0 :=
    (ContDiffAt.comp (f := Prod.fst) _ c contDiffAt_fst).add t.smooth.fst
  obtain ⟨K,k,B⟩ := budget α
  obtain ⟨r,rp,L,l,w⟩ := smooth_lip (cf.prodMk t.smooth)
  obtain ⟨s,sp,F⟩ := small_of_eventually
    (((small_nhds rp).and t.works).and (continuousAt_fst.eventually e))

  refine ⟨K,s/K,L,f,k,div_pos sp k,l,B,cf,?_,?_⟩
  · intro p q hp hq
    rw [mul_div_cancel₀ _ k.ne'] at hp hq
    exact (max_le_iff.mp (w _ _ (F p hp).1.1 (F q hq).1.1)).1
  · intro p h d hp pd r
    rw [mul_div_cancel₀ _ k.ne'] at hp
    obtain ⟨⟨n,b⟩,u⟩ := F p hp
    obtain ⟨S,m⟩ := b pd r
    have a : ‖x p - x 0‖ ≤ L * ‖p-0‖ :=
      (max_le_iff.mp (w p 0 n (by simpa using rp.le))).2
    rw [t.zero,sub_zero,sub_zero] at a
    rw [r.spin] at u
    exact ⟨S,m.bound.mono a, show Image.Shows h (g p.1 + (x p).1) _ by
      rw [r.spin]
      exact Image.shows_full S m u⟩

end

abbrev Code (h : Width) (p : Params α) (d : Seed) :=
  Planted d ∧ RP h p d 0

variable {p q : Params α}

lemma code_zero : Code h (0 : Params α) 0 := ⟨.zero,.zero⟩

lemma code_add (s : Code h p d) (t : Code h q e) : Code h (p+q) (d+e) :=
  ⟨s.1.add t.1,by simpa using s.2.add t.2 s.1 t.1⟩

lemma code_sub (s : Code h p d) (t : Code h q e) : Code h (p-q) (d-e) :=
  ⟨s.1.sub t.1,by simpa using s.2.sub t.2 s.1 t.1⟩

lemma code_smul (s : Code h p d) (c : ℝ) : Code h (c • p) (c • d) :=
  ⟨s.1.smul c,by simpa using s.2.smul c⟩

lemma small_sub {C'} (s : Small α h C d) (t : Small α h C' e) :
    Small α h (C+C') (d-e) := s.sub t

variable {K δ L : ℝ} {f : Params α → Image α}

namespace Story
variable (S : Story α K δ L f)
include S

lemma encode (s : Small α h C d) : ∃ p : Params α, Code h p d ∧ ‖p‖ ≤ K*C :=
  let ⟨p,m,n⟩ := Budget.seed S.budget s
  ⟨p,⟨planted s,m⟩,n⟩

lemma solution (s : Small α h C d) (l : C ≤ δ) :
    Solves d (answer d) ∧ BBdX α h 0 ((L*K)*C) (answer d) := by
  obtain ⟨p,m,n⟩ := S.encode s

  obtain ⟨a,b,-⟩ := S.works (n.trans (mul_le_mul_of_nonneg_left l S.kp.le)) m.1 m.2
  rw [mul_assoc]
  exact ⟨a,b.mono (mul_le_mul_of_nonneg_left n S.lp.le)⟩

lemma difference (s : Small α h (δ/2) d) (t : Small α h C (d-e)) (l : C ≤ δ/2) :
    X α h ((tax α * L * K)*C) (fullField d - fullField e) := by
  obtain ⟨p,m,n⟩ := S.encode s
  obtain ⟨q,g,b⟩ := S.encode t
  have g' := code_sub m g
  rw [sub_sub_cancel] at g'
  have u := n.trans (mul_le_mul_of_nonneg_left (half_le_self S.dp.le) S.kp.le)
  have v : ‖p-q‖ ≤ K*δ :=
    (norm_sub_le ..).trans <| (add_le_add n b).trans (by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((add_le_add_right l _).trans (add_halves _).le) S.kp.le)
  have z := ((S.works u m.1 m.2).2.2.sub (S.works v g'.1 g'.2).2.2).x
  have a := S.lip u v
  rw [sub_sub_cancel] at a
  rw [mul_assoc _ K,mul_assoc]
  exact z.mono (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left b S.lp.le))
    (zero_le_one.trans (tax_ge α)))

lemma mixed (h : Width) : Mixed α (δ/2) (tax α * L * K) h := by
  intro a Λ s v b C c a' Λ' s' v' m n r t u y
  exact S.difference (d := (a,Λ,s,v)) (e := (a',Λ',s',v')) b
    ⟨b.sourceS.sub m,b.sourceH.sub n,r,t,u,y⟩ c

lemma positive : 0 < tax α * L * K :=
  mul_pos (mul_pos (zero_lt_one.trans_le (tax_ge α)) S.lp) S.kp

lemma lip_all (s : Small α h (δ/4) d) (t : Small α h (δ/4) e)
    (u : Small α h C (d-e)) :
    X α h ((tax α * L * K)*C) (fullField d - fullField e) := by
  have d' := S.dp
  have s' : Small α h (δ/2) d := s.mono (by linarith only [d'])
  rcases le_total C (δ/2) with l|l
  · exact S.difference s' u l
  · have v := small_sub s t
    rw [show δ/4 + δ/4 = δ/2 by ring] at v
    exact (S.difference s' v le_rfl).mono (mul_le_mul_of_nonneg_left l S.positive.le)

end Story

/-! ## Polynomial tests -/

lemma code_sum {p : ℕ → Params α} {d : ℕ → Seed} (n : ℕ)
    (c : ∀ i < n, Code h (p i) (d i)) :
    Code h (∑ i ∈ Finset.range n, p i) (∑ i ∈ Finset.range n, d i) := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; exact code_zero
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact code_add (ih (fun i hi => c i (Nat.lt_succ_of_lt hi))) (c n n.lt_succ_self)

lemma code_poly {p : ℕ → Params α} {d : ℕ → Seed} {n : ℕ}
    (c : ∀ i ≤ n, Code h (p i) (d i)) (t : ℝ) :
    Code h (crPoly n p t) (crPoly n d t) :=
  code_sum _ (fun i hi => code_smul (c i (Nat.le_of_lt_succ hi)) _)

lemma seed_poly (a Λ : ℕ → ℝ) (s : ℕ → FieldM) (v : ℕ → FieldV) (n) (t) :
    crPoly n (fun i => ((a i,Λ i,s i,v i) : Seed)) t =
      (crPoly n a t,crPoly n Λ t,crPoly n s t,crPoly n v t) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [crPoly,Prod.fst_sum,
    Prod.snd_sum,Prod.smul_mk]

private lemma poly_small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {p : ℕ → E} {c : ℝ} (m : ∀ i ≤ n, ‖p i‖ ≤ c) {t} (ht : |t| ≤ 1) :
    ‖crPoly n p t‖ ≤ ((n:ℝ)+1) * c := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ c ?_).trans (by simp)
  intro i hi
  rw [norm_smul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans
    (m i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

lemma Story.taylor (S : Story α K δ L f) (n : ℕ) :
    ∃ ε > 0, ∃ C > 0, ∀ h : Width, TaylorBelt n α ε C h := by
  classical
  let C := max (‖f 0‖ + 1) (L*K)
  have j : ‖f 0‖ < C := lt_max_of_lt_left (lt_add_one _)
  obtain ⟨r,rp,T⟩ := smooth_poly n S.smooth j
  have t : ∀ᶠ ε in 𝓝[>] (0:ℝ), K*ε ≤ r :=
    (continuousAt_const.mul continuousAt_id).continuousWithinAt.eventually (ge_mem_nhds (by simpa))
  have z : Tendsto (fun ε => ((n:ℝ)+1)*(K*ε) + K*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have e : Tendsto (fun ε => K*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using ((continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Set.Ioi _)).tendsto.const_mul K
    simpa using (e.const_mul ((n:ℝ)+1)).add e
  obtain ⟨ε,ep,l,q⟩ := (eventually_mem_nhdsWithin.and
    (t.and (z.eventually (ge_mem_nhds (mul_pos S.kp S.dp))))).exists
  refine ⟨ε,ep,C,(norm_nonneg _).trans_lt j,?_⟩
  intro h a Λ s v m
  let d (i) : Seed := (a i, Λ i, s i, v i)
  have b (i) (hi : i ≤ n) := S.encode (d := d i) (h := h) (m i hi)
  choose! p pm pn using b
  obtain ⟨w,wc,Tw⟩ := T p (fun i hi => (pn i hi).trans l)

  let g (i) (x) := if hx : x ∈ belt then Image.get h x hx (w i) else 0
  refine ⟨g,fun i hi x hx => ?_,?_⟩
  · rw [show g i x = _ from dite_eq_left hx]
    exact (Image.get_le ..).trans (wc i hi)
  intro t D ht hd a' Λ' s' v' ms mv ea eb es ev x hx
  let pt := crPoly n p t
  let dt : Seed := (crPoly n a t,crPoly n Λ t, crPoly n s t,crPoly n v t)
  let d' : Seed := (a',Λ',s',v')
  have M : Code h pt dt := by unfold dt; rw [← seed_poly]; exact code_poly pm t
  obtain ⟨e,B,N⟩ := S.encode (d := d' - dt) (h := h)
    ⟨ms.sub M.1.s,mv.sub M.1.h,ea,eb,es,ev⟩
  have p' := code_add M B
  rw [add_sub_cancel] at p'
  have b' : ‖pt‖ + ‖e‖ ≤ K*δ :=
    (add_le_add (poly_small pn ht) (N.trans (mul_le_mul_of_nonneg_left hd S.kp.le))).trans q
  have n₀ := (le_add_of_nonneg_right (norm_nonneg e)).trans b'
  have n₁ := (norm_add_le pt e).trans b'
  have G := (S.works n₁ p'.1 p'.2).2.2
  change ‖fullField d' x - _‖ ≤ _
  have w₀ : Image.get h x hx (crPoly n w t) = crPoly n g t x := by
    simp only [crPoly,map_sum,map_smul,g,Finset.sum_apply,Pi.smul_apply,dite_eq_left hx]
  rw [← w₀, ← G.get x hx, ← map_sub]
  refine (Image.get_le ..).trans ((norm_sub_le_norm_sub_add_norm_sub _ (f pt) _).trans ?_)
  have E := S.lip n₁ n₀
  rw [add_sub_cancel_left] at E
  have Dp := (abs_nonneg _).trans ea
  rw [add_comm _ D,mul_add]
  refine add_le_add (E.trans ((mul_le_mul_of_nonneg_left N S.lp.le).trans ?_)) (Tw t ht)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) Dp

/-! ## Including the gauge estimate -/

def DriftFinite :=
  ∀ (α : Exp) {d u}, Solves d u → FinX α u → FinX α (drift d u)

structure Report (α : Exp) (ε L : ℝ) : Prop where
  pos : 0 < L
  solution (h : Width) {D d} : D ≤ ε → Small α h D d →
    Solves d (answer d) ∧ BBdX α h 0 (L*D) (answer d)
  gauge (h : Width) {D d} : Small α h ε d → Y α h D (current d (answer d)) →
    BBdX α h 0 (L*D) (drift d (answer d))

lemma empty_small {a} (s : |a| ≤ C) : Small α h C (empty a) :=
  let n := (abs_nonneg _).trans s
  ⟨.zero,.zero,s,(abs_zero).le.trans n,Y.zero.mono n,Y1.zero.mono n⟩

section

variable [GaugeTheory] [ReductionTheory] [EE.Theory] [Kerr.BLTheory] [ChartTheory]

lemma gauge_bound (df : DriftFinite) {ε} (S : Story α K δ L f)
    {T} (t : 0 < T) (est : VectorEst α ε T)
    {u} (g : Solves d u) (b : BBdX α h 0 ε u) (ha : |d.a| ≤ ε)
    {D} (y : Y α h D (current d u)) :
    BBdX α h 0 ((T*K)*D) (drift d u) := by
  obtain ⟨q,m,n⟩ := S.budget (empty_small (a := 0) (by simpa using y.nonneg))
    g.current_here y

  rw [mul_assoc]
  exact (est h ha m g.ok.weak b g.ok_drift
    (df α g (b.to_one α.property.1.le h.property)) g.vector).mono
      (mul_le_mul_of_nonneg_left n t.le)

omit [EE.Theory]
lemma Report.conserve {ε} (R : Report α ε L) (s : Small α h ε d)
    (m : Set.EqOn (current d (answer d)) 0 belt) :
    Set.EqOn (DeT.w (fullField d) (base d.a)) d.h extDom := by
  have b := R.gauge h s (Y.zero.congr m.symm)
  rw [mul_zero] at b
  have g := (R.solution h le_rfl s).1
  have Z := zero_estimate g.ok_drift.linked (Linked.zero) (by rwa [sub_zero])
  intro x hx
  have j := g.drift_eq hx
  rw [out, Z.real hx] at j
  rw [Prod.fst_zero,Pi.zero_apply,Rank.pull_zero] at j
  exact sub_eq_zero.mp j.symm

omit [ReductionTheory]
lemma Report.gauge_x {ε D} (R : Report α ε L) (s : Small α h ε d)
    (y : Y α h D (current d (answer d))) :
    X α h ((tax α * L)*D) (DeT.w (fullField d) (Kerr.bl d.a) - d.h) := by
  have b := R.gauge h s y
  have g := (R.solution h le_rfl s).1
  rw [mul_assoc]
  apply x_of_test
  rintro i ⟨rfl,x,z⟩
  have t := test_of_bound (i := i) b.fst
  constructor
  · rw [Zone.xQty,fullField,← jetTwo_congr (g.drift_belt x)]
    exact t.val
  · rw [Zone.xQty,Zone.xQty,fullField,← jetTwo_congr (g.drift_belt z), ← jetTwo_congr (g.drift_belt x)]
    exact t.diff

end

lemma same_full {u : Pair .m} (z : Same (answer d) u) :
    Set.EqOn (fullField d) (realField d.a u) belt :=
  fun _ hx => congrArg (fun v => _ + Rank.m.pull _ v) (z.real (on_ext hx))

private lemma shrink {A b : ℝ} (hb : 0 < b) : ∀ᶠ t in 𝓝[>] (0:ℝ), A*t ≤ b :=
  (continuousAt_const.mul continuousAt_id).continuousWithinAt.eventually (ge_mem_nhds (by simpa))

private lemma tiny {b : ℝ} (hb : 0 < b) : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ b :=
  mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hb)

variable [GaugeTheory] [ReductionTheory] [RegTheory]
variable [Kerr.BLTheory] [Kerr.BLExtraTheory] [ChartTheory] [CurvatureAPI]

theorem report [EE.Theory] (P : Inputs) (df : DriftFinite) (α : Exp) :
    ∃ ε > 0, ∃ L, Report α ε L := by
  obtain ⟨K,δ,L,f,S⟩ := story P α
  obtain ⟨v,vp,T,t,est⟩ := vector_estimate (P.linear .v) α
  obtain ⟨ε,e,l,n,m⟩ := (eventually_mem_nhdsWithin.and
    ((tiny S.dp).and ((tiny vp).and (shrink (A := L*K) vp)))).exists
  refine ⟨ε,e,max (L*K) (T*K), lt_max_of_lt_left (mul_pos S.lp S.kp), ?_,?_⟩
  · intro h D d a s
    obtain ⟨g,b⟩ := S.solution s (a.trans l)
    exact ⟨g,b.mono (mul_le_mul_of_nonneg_right (le_max_left ..) s.nonneg)⟩

  · intro h D d s y
    obtain ⟨g,b⟩ := S.solution s l
    exact (gauge_bound df S t est g (b.mono m) (s.spin.trans n) y).mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) y.nonneg)

private structure Edits (α : Exp) (ε : ℝ) : Prop where
  zero (h : Width) {a} : |a| ≤ ε → Set.EqOn (fullField (empty a)) (Kerr.bl a) belt
  edit (h : Width) {d d' : Seed} {k : FieldM} :
    Small α h ε d → Small α h ε d' →
    d'.a = d.a → d'.Λ = d.Λ → SourceM k → X α h ε k →
    solves d'.a d'.Λ d'.s d'.h (fullField d + k) →
    Set.EqOn (fullField d') (fullField d + k) belt

private theorem edits (P : Inputs) (α : Exp) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Edits α ε := by
  obtain ⟨K,δ,L,f,S⟩ := story P α
  obtain ⟨r,rp,C,est⟩ := comparison (P.linear .m) α
  obtain ⟨v,vp,V⟩ := readiness α.property
  have t := lt_min rp vp
  filter_upwards [tiny S.dp,tiny vp,shrink (A := K) rp, shrink (A := L*K) rp,
    shrink (A := L*K+80000) t] with ε l n m b j
  have unique (h : Width) (d u) (s : Small α h ε d) (ok : BOK .m 0 u)
      (w : BBdX α h 0 r u) (e : Solution d u) :
      Set.EqOn (fullField d) (realField d.a u) belt := by

    obtain ⟨g,b'⟩ := S.solution s l
    obtain ⟨p,c,a⟩ := S.encode s
    exact same_full (est.unique c.2 (a.trans m) g.ok ok (b'.mono b) w g.toSolution e)
  constructor
  · intro h a ha
    have s : Small α h ε (empty a) := empty_small ha
    have g := (S.solution s l).1
    have z := unique h _ 0 s .zero (.mono .zero rp.le) (solution_empty g.spin)
    rw [real_zero] at z
    exact fun _ hx => (z hx).trans (base_far a
      (lt_of_lt_of_le (by norm_num) hx.1)).eq_of_nhds
  · intro h d d' k s s' a lam src x solve
    obtain ⟨g,b'⟩ := S.solution s l
    have ko := ok_plant src
    have ok := g.ok.add ko
    have w := b'.add (x_here src x) g.ok.weak ko.weak
    rw [add_mul,le_min_iff] at j
    have z := V (s'.spin.trans n) ok.linked (w.mono j.2)
    have sol := replant g a lam src.support solve
      ⟨planted s',z.toSoundField,z.spin,ok⟩
    have e := unique h d' _ s' ok (w.mono j.1) sol.toSolution
    rw [a,real_add_here src.support] at e
    exact e

theorem raw [EE.Theory] (P : Inputs) (df : DriftFinite) (α : Exp) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ C', C ≤ C' → ∀ h : Width, RawWorks α ε C' h := by
  obtain ⟨K,δ,L,f,S⟩ := story P α
  obtain ⟨r,rp,M,R⟩ := report P df α
  refine ⟨max (tax α * L * K) (tax α * M),lt_max_of_lt_left S.positive,?_⟩
  filter_upwards [tiny rp,tiny (show 0 < δ/4 from div_pos S.dp (by norm_num)), edits P α]
    with ε l n e C m h
  constructor
  · exact fun _ a => e.zero h a
  · intro a Λ s v d
    exact (R.solution h (d := (a,Λ,s,v)) l d).1.raw
  · intro a Λ Λ' D s s' v v' d d' c y z
    exact (S.lip_all (d := (a,Λ,s,v)) (e := (a,Λ',s',v')) (d.mono n) (d'.mono n)
      ⟨d.sourceS.sub d'.sourceS,d.sourceH.sub d'.sourceH,
        show |a-a| ≤ D by simpa using y.nonneg,c,y,z⟩).mono
        (mul_le_mul_of_nonneg_right ((le_max_left ..).trans m) y.nonneg)
  · intro a Λ D s v d _ y
    exact (R.gauge_x (d := (a,Λ,s,v)) (d.mono l) y).mono
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans m) y.nonneg)
  · intro a Λ s s' k v v' d d'
    exact e.edit h (d := (a,Λ,s,v)) (d' := (a,Λ,s',v')) d d' rfl rfl

def standard : Exp := ⟨0.01, by norm_num, le_rfl⟩

theorem raw_theory [EE.Theory] (P : Inputs) (df : DriftFinite) : RawTheory where
  eventually_ok := by
    obtain ⟨C,c,e⟩ := raw P df standard
    have t : Tendsto (fun h => h ^ (0.01:ℝ)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono
        (fun _ hp => Real.rpow_pos_of_pos hp _)⟩
      have k : ContinuousWithinAt (fun h : ℝ => h ^ (0.01:ℝ)) (Set.Ioi 0) 0 :=
        (continuousAt_id.rpow_const (.inr (by norm_num))).continuousWithinAt
      simpa only [Real.zero_rpow (by norm_num : (0.01:ℝ) ≠ 0)] using k.tendsto
    have l := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-0.001:ℝ) < 0)).eventually
      (eventually_ge_atTop C)
    filter_upwards [t.eventually e,l,Ioo_mem_nhdsGT zero_lt_one] with h g m hp
    exact ⟨g _ m ⟨h,hp.1,hp.2.le⟩,hp.1,hp.2⟩
  uniform a b := by
    obtain ⟨C,c,e⟩ := raw P df ⟨_,a,b⟩
    obtain ⟨ε,l,m⟩ := (eventually_mem_nhdsWithin.and e).exists
    exact ⟨ε,l,C,c,(eventually_mem_nhdsWithin.and (tiny zero_lt_one)).mono
      (fun h hp => m C le_rfl ⟨h,hp⟩)⟩

theorem more_theory (P : Inputs) : MoreTheory where
  same _ _ := rfl
  mixed a b := by
    obtain ⟨K,δ,L,f,S⟩ := story P ⟨_,a,b⟩
    exact ⟨_,half_pos S.dp,_,S.positive,fun h hp => S.mixed ⟨h,hp⟩⟩
  taylor n _ a b := by
    obtain ⟨K,δ,L,f,S⟩ := story P ⟨_,a,b⟩
    obtain ⟨ε,e,C,c,m⟩ := S.taylor n
    exact ⟨ε,e,C,c,fun h hp => m ⟨h,hp⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver
