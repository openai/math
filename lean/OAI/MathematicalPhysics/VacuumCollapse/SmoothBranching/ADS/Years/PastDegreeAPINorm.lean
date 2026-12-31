module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPISize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastDegreeAPIHigh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathAtomic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI

/-!
# Pair-norm estimates

Tools for the reversal bounds (ADS Y). The norm
uses X for the wave and L² for the elliptic part;
for wave fields in the cone, temporal regularity suffices to control it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

open scoped FilterAll

open Micro Ultra RM Action Front

/-! ## Norm basics -/

section
variable [Period] [KitPt] {x y : RunField}

theorem DNorm_nonneg (x : RunField) : 0 ≤ DNorm x :=
  add_nonneg (Xr_nonneg ..) (wnorm_nonneg ..)

theorem X_le_DNorm (x : RunField) : X opPath (wavePart x) ≤ DNorm x :=
  le_add_of_nonneg_right (wnorm_nonneg ..)

theorem ell_le_DNorm (x : RunField) : wnorm 1 (ellPart x) ≤ DNorm x :=
  le_add_of_nonneg_left (Xr_nonneg ..)

@[simp] theorem DNorm_zero : DNorm 0 = 0 := by
  rw [DNorm, map_zero, map_zero, wnorm_zero, add_zero]
  exact Xr_zero ..

theorem DNorm_smul (a : ℂ) (x : RunField) : DNorm (a • x) = ‖a‖ * DNorm x := by
  simp only [DNorm, map_smul, X, Xr_smul, mul_add]
  exact congrArg (_ + ·) (gauge_norm_smul (wg_valid 1)
    (fun a _ _ hx => Ball.smul hx a) a (ellPart x))

theorem DNorm_rsmul (a : ℝ) (x : RunField) : DNorm (a • x) = |a| * DNorm x := by
  simpa only [Complex.coe_smul, Complex.norm_real, Real.norm_eq_abs] using DNorm_smul (a : ℂ) x

@[simp] theorem DNorm_neg (x : RunField) : DNorm (-x) = DNorm x := by
  simpa using DNorm_smul (-1) x

theorem DNorm_add_le (hx : Drawable x) (hy : Drawable y) :
    DNorm (x + y) ≤ DNorm x + DNorm y := by
  rw [DNorm, DNorm, DNorm, map_add, map_add]
  rw [add_add_add_comm (X _ _) (wnorm _ _)]
  exact add_le_add (Xr_add_le _ _ hx.1 hy.1) ((hx.2.self.add hy.2.self).wnorm_le)

theorem DNorm_sub_le (hx : Drawable x) (hy : Drawable y) :
    DNorm (x - y) ≤ DNorm x + DNorm y := by
  simpa only [sub_eq_add_neg, DNorm_neg] using DNorm_add_le hx hy.neg

theorem DNorm_sum_le {ι : Type*} {s : Finset ι} {x : ι → RunField}
    (h : ∀ i ∈ s, Drawable (x i)) :
    DNorm (∑ i ∈ s, x i) ≤ ∑ i ∈ s, DNorm (x i) := by
  simp only [DNorm, map_sum, Finset.sum_add_distrib]
  exact add_le_add (Xr_sum_le _ _ fun i hi => (h i hi).1)
    (Ball.sum fun i hi => (h i hi).2.self).wnorm_le

theorem DGauge_valid : DGauge.Valid where
  nonneg _ _ h := (DNorm_nonneg _).trans h.2
  mono _ _ _ h h' := ⟨h.1, h.2.trans h'⟩
  closed _ r h := ⟨(h (r + 1) (lt_add_one _)).1,
    le_of_forall_gt_imp_ge_of_dense fun s hs => (h s hs).2⟩
  zero := ⟨.zero, DNorm_zero.le⟩
  add _ _ _ _ h g := ⟨h.1.add g.1, (DNorm_add_le h.1 g.1).trans (add_le_add h.2 g.2)⟩
  smul a _ _ h := ⟨h.1.rsmul a, (DNorm_rsmul ..).le.trans
    (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))⟩

end

/-! ## Control by one derivative -/

variable {b : Budget} {A B : Hy ℝ} {w : ℝ}

theorem oball_full_of_cone [JointAPI] [HPeriod] {x : Hy Wave} (hw : w < 1)
    (hc : Ev (InCone w x)) {r : ℝ} (hx : OBall b (temp r) x A) :
    OBall b (full r) x A := by
  have hc' : OMB b (temp r) (full r) (coneCut w) 1 :=
    (RMB.of_mbd (.of_forall (mbd_coneCut_temp_full hw r))).trans (.const _)
  simpa only [one_mul] using (hc'.ap hx).congr hc

private theorem L2_of_sob {I : Type} {s : Hy (SobWt I)} {x : Hy (Arr I)}
    (hx : OBall b (s 1) x A) : OBall b 1 x A :=
  hx.wmono fun i => .of_le (.of_forall zero_le_one) (.of_forall (s.one_le zero_le_one i))

section
variable [Request] [Design] [Scene] [Kit] [GraphAPI] {x : Hy Wave}

theorem graph_le_full (hx : OBall b (full 1) x A) :
    Xgraph opPath 1 x ≲[b] A := by
  have hm : OMB b (full 1) 1 opPath 1 := by
    simpa only [zero_add, Lane.wt_F, SobWt.zero] using
      (shift_path.bound 0).mono b.base_le
  have hop : wnorm 1 (opPath x) ≲[b] A := by
    simpa only [one_mul] using (hm.ap hx).norm
  simp only [Xgraph, pathMass_one, one_mul]
  exact (L2_of_sob hx).norm.add hop

theorem X_le_full (hx : OBall b (full 1) x A) : X opPath x ≲[b] A :=
  .trans (.of_le (.of_forall (Xr_nonneg ..))
    (filter_all _ => Xr_le_graph _ _ ¡(hx.fits))) (graph_le_full hx)

theorem X_sq_le (hx : OBall b (full 1) x A) (h : wnorm 1 x ≲[b] B) :
    X opPath x ^ 2 ≲[b] B * A := by
  refine .trans (.of_le (.of_forall (sq_nonneg _)) ?_) (h.mul (graph_le_full hx))
  filter_upwards [hx.fits] with i hi
  exact (pow_le_pow_left₀ (Xr_nonneg ..) (Xr_le_atom _ _ hi) _).trans
    (Real.sq_sqrt (mul_nonneg (wnorm_nonneg ..) (Xgraph_nonneg ..))).le

theorem X_small (hx : OBall b (full 1) x 1) (h : wnorm 1 x ≺[b] 1) :
    X opPath x ≺[b] 1 :=
  fun g => h (by simpa only [one_pow, mul_one] using (g.pow 2).trans (X_sq_le hx .rfl))

end

/-! ## Acting on pairs -/

theorem Drawable.of_parts [Period] {x y : RunField} (hx : Drawable x)
    {T : COp WaveIx WaveIx} {S : COp EllIx EllIx}
    (hy₁ : wavePart y = T (wavePart x)) (hy₂ : ellPart y = S (ellPart x))
    (hT : MMaps (full 1) (full 1) T) (hS : MMaps 1 1 S) :
    Drawable y :=
  ⟨hy₁.symm ▸ hT.ap hx.1, hy₂.symm ▸ hS.ap hx.2⟩

theorem DNorm_of_parts [Request] [Design] [Scene] [Kit] [GraphAPI]
    {x y : Hy RunField} (hx : Ev (Drawable x))
    {T : Hy (COp WaveIx WaveIx)} {S : Hy (COp EllIx EllIx)}
    (hy₁ : Ev (wavePart y = T (wavePart x))) (hy₂ : Ev (ellPart y = S (ellPart x)))
    (hT : Steady b A T) (hS : OMB b 1 1 S A) :
    DNorm y ≲[b] A * DNorm x := by
  have hw : X opPath (wavePart x) ≲[b] DNorm x :=
    .of_le (.of_forall (Xr_nonneg ..)) (.of_forall (X_le_DNorm _))
  have he : OBall b 1 (ellPart x) (DNorm x) :=
    .of_ball (filter_all _ => (¡hx).2.self.mono (ell_le_DNorm _))
  unfold DNorm
  refine .add ?_ ((hS.ap he).congr (filter_all _ => (¡hy₂).symm)).norm
  exact .trans (.of_ev_eq (filter_all _ => congrArg (X opPath) ¡hy₁))
    ((hT.bound 1 (filter_all _ => (¡hx).1)).trans (.mul .rfl hw))

section
variable [Period]

theorem sumLeft_hicut {I J : Type} (r) (x : CField (I ⊕ J)) :
    sumLeft (hicut r x) = hicut r (sumLeft x) := by
  funext k
  rw [sumLeft, MatOp.reindex_ap, hicut_apply, hicut_apply, MatOp.reindex_ap]

theorem sumRight_hicut {I J : Type} (r) (x : CField (I ⊕ J)) :
    sumRight (hicut r x) = hicut r (sumRight x) := by
  funext k
  rw [sumRight, MatOp.reindex_ap, hicut_apply, hicut_apply, MatOp.reindex_ap]

theorem Drawable.map_hicut {x} (hx : Drawable x) (r) : Drawable (hicut r x) :=
  hx.of_parts (sumLeft_hicut ..) (sumRight_hicut ..) (mbd_hicut ..).maps (mbd_hicut ..).maps

end

theorem DNorm_hicut [Request] [Design] [Scene] [Kit] [GraphAPI] [SpectralAPI]
    {r : Hy ℝ} (hr : Ev (0 < r)) {x : Hy RunField} (hx : Ev (Drawable x)) :
    DNorm (hicut r x) ≲[.base] DNorm x := by
  simpa only [one_mul] using DNorm_of_parts hx (.of_forall (sumLeft_hicut ..))
    (.of_forall (sumRight_hicut ..)) (steady_hicut hr) (.of_mbd (.of_forall (mbd_hicut ..)))

/-! ## Bounds using splitting -/

private theorem ap_one {I J : Type} {u : Wt I} {v : Wt J} {T : MatOp I J}
    {x : Arr I} {r : ℝ} (h : MBd u v T 1) (hx : Ball u x r) : Ball v (T x) r := by
  simpa only [one_mul] using h.ap hx

theorem Drawable.l2 [Period] [KitPt] {x} (hx : Drawable x) : Ball 1 x (DNorm x) := by
  have hw := (path_l2 hx.1).self.mono (wnorm_le_Xr opPath 1 hx.1)
  nth_rw 1 [← sumPair_parts x]
  exact (ap_one (mbd_sumLeft_dag 1) hw).add (ap_one (mbd_sumRight_dag 1) hx.2.self)

theorem Drawable.of_cone [Period] [JointAPI] {x} (hw : w < 1)
    (hc : InCone w (wavePart x)) (hx : Fits (temp 1) x) : Drawable x :=
  ⟨(hc.to_full hw (ap_one (mbd_sumLeft (tempFreq 1)) hx.self)).fits,
   (mbd_sumRight 1).maps.ap (hx.wmono (temp.one_le zero_le_one))⟩

section
variable {R : Hy ℝ → Hy ℝ → Prop} (v : Hy (Wt CIdx)) {x : Hy RunField}

theorem rball_wave (hx : RBall R v.fiber x A) : RBall R v.fiber (wavePart x) A := by
  obtain ⟨r, hb, hr⟩ := hx
  exact ⟨r, filter_all _ => ap_one (mbd_sumLeft _) ¡hb, hr⟩

theorem rball_ell (hx : RBall R v.fiber x A) : RBall R v.fiber (ellPart x) A := by
  obtain ⟨r, hb, hr⟩ := hx
  exact ⟨r, filter_all _ => ap_one (mbd_sumRight _) ¡hb, hr⟩

end

theorem strict_of_little_one (h : A ≺₀[b] 1) : A ≺[b] 1 := by
  rcases h with hz | h
  · intro hn
    obtain ⟨_, he, hn⟩ := (hz.and (hn.nz (.of_forall one_ne_zero))).exists
    exact hn he
  exact h

section
variable [Request] [Design] [Scene] [Kit] [GraphAPI] [JointAPI]
    {x : Hy RunField}

theorem DNorm_le_temp (hw : w < 1) (hc : Ev (InCone w (wavePart x)))
    (hx : OBall b (temp 1) x A) : DNorm x ≲[b] A :=
  (X_le_full (oball_full_of_cone hw hc (rball_wave (tempFreq 1) hx))).add
    (rball_ell 1 (L2_of_sob hx)).norm

theorem DNorm_moot (hw : w < 1) (hc : Ev (InCone w (wavePart x)))
    (hx : OBall coarse (temp 1) x 1) (hm : Moot x) : DNorm x ≺[coarse] 1 := by
  have hw' := X_small (oball_full_of_cone hw hc (rball_wave (tempFreq 1) hx))
    (strict_of_little_one (rball_wave 1 hm).norm)
  exact strict_of_little_one (GRel.add hw'.little (rball_ell 1 hm).norm)

end

/-! ## Taking windows -/

variable [SplitAPI] [GalaxyAPI]

theorem Drawable.map_film [Period] {x} (hx : Drawable x) (i) :
    Drawable (film i x) :=
  hx.of_parts (sumLeft_film ..) (sumRight_film ..)
    ((film_narrow i).full_maps _) (film_narrow i).mbd.maps

theorem Drawable.map_pane [Period] {x} (hx : Drawable x) (i) :
    Drawable (pane i x) :=
  hx.of_parts (sumLeft_pane ..) (sumRight_pane ..)
    ((pane_narrow i).full_maps _) (pane_narrow i).mbd.maps

theorem Drawable.map_Wide [Request] [Design] [Moment] {x} (hx : Drawable x) (i) :
    Drawable (Wide i x) :=
  hx.of_parts (sumLeft_Wide ..) (sumRight_Wide ..)
    ((Wide_narrow i).full_maps _) (Wide_narrow i).mbd.maps

variable [Request] [Design] [Scene] [Kit] [GraphAPI] {x : Hy RunField}

theorem DNorm_film (hx : Ev (Drawable x)) (i : HPane) :
    DNorm (film i x) ≲[.base] DNorm x := by
  simpa only [one_mul] using DNorm_of_parts hx (.of_forall (sumLeft_film ..))
    (.of_forall (sumRight_film ..)) (steady_film i)
    (.of_mbd (.of_forall (film_narrow i).mbd))

theorem DNorm_pane (hx : Ev (Drawable x)) (i : HPane) :
    DNorm (pane i x) ≲[.base] DNorm x := by
  simpa only [one_mul] using DNorm_of_parts hx (.of_forall (sumLeft_pane ..))
    (.of_forall (sumRight_pane ..)) (steady_pane i)
    (.of_mbd (.of_forall (pane_narrow i).mbd))

theorem DNorm_Wide (hx : Ev (Drawable x)) (i : HPane) :
    DNorm (Wide i x) ≲[.base] DNorm x := by
  simpa only [one_mul] using DNorm_of_parts hx (.of_forall (sumLeft_Wide ..))
    (.of_forall (sumRight_Wide ..)) (steady_Wide i)
    (.of_mbd (.of_forall (Wide_narrow i).mbd))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
