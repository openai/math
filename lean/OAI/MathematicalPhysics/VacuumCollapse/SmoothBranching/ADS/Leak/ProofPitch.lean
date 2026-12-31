module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsPitch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Frequency floors and ceilings

Temporal power bookkeeping for the work seams.
For weighted interpolation we use a median in temporal frequency.
Specifically, for any target Sobolev weight we can pick a threshold
with fixed fractions of the energy on both sides of the threshold.
The target norm transfers at that frequency cost against *any* source
regularity. This works well with the external ceilings and floors: if
the threshold were on the wrong side, we could directly use the
corresponding tail estimate. (On the ceiling side we also interpolate
the tiny L² tail with some spare regularity.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

section
open scoped Ultra.Auction

open Ultra RM Micro

section Median

variable {I : Type}

/-- If every i of a set sees little projected energy at or below i,
the projection onto the set also has little energy. -/
private theorem little (v : I → ℝ) (w : Wt I) (x : Arr I) {a : ℝ}
    (ha : 0 ≤ a) (s : Set I)
    (h : ∀ i ∈ s, Ball w (projOp {j | v j ≤ v i} x) a) :
    Ball w (projOp s x) a := by
  classical
  rw [ball_iff_proj]
  intro t
  rw [projOp_projOp]
  let u := t.filter (· ∈ s)
  have hu : (u : Set I) = (t : Set I) ∩ s := by ext; simp [u]
  rw [← hu]
  rcases u.eq_empty_or_nonempty with e | hne
  · have ez : projOp u x = 0 := by ext; simp [e, projOp_apply]
    rw [ez]
    exact Ball.zero.mono ha
  obtain ⟨i, hi, hmax⟩ := u.exists_max_image v hne
  have hg := (h i (Finset.mem_filter.mp hi).2).proj u
  have hsub : (u : Set I) ⊆ {j | v j ≤ v i} := fun j hj => hmax j hj
  rw [projOp_projOp, Set.inter_eq_self_of_subset_left hsub] at hg
  exact hg

private theorem median (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    {w : Wt I} {x : Arr I} (hx : Fits w x) :
    ∃ r : ℝ, 0 ≤ r ∧
      wnorm w x ≤ 3 * wnorm w (projOp {j | v j ≤ r} x) ∧
      wnorm w x ≤ 3 * wnorm w (projOp {j | r ≤ v j} x) := by
  rcases (wnorm_nonneg w x).eq_or_lt with hz | hp
  · rw [← hz]
    exact ⟨0, le_rfl, mul_nonneg (by norm_num) (wnorm_nonneg ..),
      mul_nonneg (by norm_num) (wnorm_nonneg ..)⟩
  by_contra! bad
  let s := {i | 3 * wnorm w (projOp {j | v j ≤ v i} x) < wnorm w x}
  have ha : 0 ≤ wnorm w x / 3 := by positivity
  have hl := little v w x ha s fun i hi => (hx.proj _).self.mono (by
    unfold s at hi
    simp only [Set.mem_ofPred_eq] at hi
    linarith only [hi])
  have hh := little (-v) w x ha sᶜ fun i hi => (hx.proj _).self.mono (by
    simp only [Pi.neg_apply, neg_le_neg_iff]
    linarith only [bad (v i) (hv i) (le_of_not_gt hi)])
  have he := (hl.add hh).wnorm_le
  rw [projOp_add_compl] at he
  linarith only [hp, he]

end Median

variable {I : Type}

section
variable [Period]

private theorem shift {s t : ℝ} {x : CField I} {r A : ℝ} (hx : Ball (temp s) x A)
    (u : Set (CIdx × I))
    (h : ∀ i ∈ u, tlam i.1.1 ^ (t - s) ≤ br r ^ (t - s)) :
    Ball (temp t) (projOp u x) (br r ^ (t - s) * A) := by
  have hbr : 0 < br r := by unfold br; positivity
  refine hx.dom_mul (by positivity) ?_
  intro i
  classical
  rw [projOp_apply, temp_apply, temp_apply, ← mul_assoc]
  have htl := lt_of_lt_of_le zero_lt_one (one_le_tlam i.1.1)
  split
  next hi =>
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      _ = tlam i.1.1 ^ (t - s) * tlam i.1.1 ^ s := by rw [← Real.rpow_add htl, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h i hi) (by positivity)
  · rw [norm_zero, mul_zero]; positivity

private theorem high_shift {s t : ℝ} {x : CField I} {r A : ℝ}
    (hx : Ball (temp s) x A) (ht : t ≤ s) :
    Ball (temp t) (projOp {i | |r| ≤ |tau i.1.1|} x) (br r ^ (t - s) * A) := by
  refine shift hx _ fun _ h => Real.rpow_le_rpow_of_nonpos (by unfold br; positivity) ?_
    (sub_nonpos.mpr ht)
  simp only [Set.mem_ofPred_eq] at h
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (sq_le_sq.mpr h))

private structure Center (x : CField I) (t r : ℝ) : Prop where
  lo : wnorm (temp t) x ≤ 3 * wnorm (temp t) (projOp {i | |tau i.1.1| ≤ |r|} x)
  hi : wnorm (temp t) x ≤ 3 * wnorm (temp t) (projOp {i | |r| ≤ |tau i.1.1|} x)

private theorem Center.transfer {s t : ℝ} {x : CField I} {r : ℝ} (hc : Center x t r)
    (hx : Fits (temp s) x) :
    wnorm (temp t) x ≤ 3 * (br r ^ (t - s) * wnorm (temp s) x) := by
  rcases le_total t s with h | h
  · exact hc.hi.trans (mul_le_mul_of_nonneg_left (high_shift hx.self h).wnorm_le (by norm_num))
  · refine hc.lo.trans (mul_le_mul_of_nonneg_left (shift hx.self _ ?_).wnorm_le (by norm_num))
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    exact Real.rpow_le_rpow (by unfold tlam br; positivity)
      (Real.sqrt_le_sqrt (add_le_add le_rfl (sq_le_sq.mpr hi))) (sub_nonneg.mpr h)

end

variable [Request] [Design] [Scene]
variable {x : Hy (CField I)} {s t : ℝ}

private theorem center (hx : Ev (Fits (temp t) x)) :
    ∃ r : Hy ℝ, Ev (Center x t r) := by
  rw [← ev_exists]
  filter_upwards [hx] with i h
  obtain ⟨r, hr, h₁, h₂⟩ := median (fun p => |tau p.1.1|) (fun _ => abs_nonneg _) h
  refine ⟨r, ⟨?_, ?_⟩⟩ <;> rw [abs_of_nonneg hr] <;> assumption

private theorem transfer {r : Hy ℝ} (hc : Ev (Center x t r))
    (hs : Ev (Fits (temp s) x)) :
    wnorm (temp t) x ≲[.base] br r ^ (t - s) * wnorm (temp s) x := by
  have ho := (hc.and hs).mono fun i => i.1.transfer i.2
  refine Budget.of_at _ (Budget.const _ 3) ?_
  exact ho.mono fun h => by
    rw [abs_of_nonneg (wnorm_nonneg ..)]
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

private theorem interpolate (hx : Moot x) {u : ℝ} (hu : t < u)
    (hb : OBall coarse (temp u) x 1) :
    wnorm (temp t) x ≺[coarse] 1 := by
  have ht : Ev (Fits (temp t) x) := hb.fits.mono fun h => h.wmono (temp.mono hu.le)
  obtain ⟨r, hr⟩ := center ht
  have h₀ := transfer (s := 0) hr (by simpa only [SobWt.zero] using hx.fits)
  simp only [SobWt.zero, sub_zero] at h₀
  have h₁ := transfer hr hb.fits
  have hbr : Ev (1 ≤ br r) := .of_forall (one_le_br _)
  aprice [hbr, h₀, h₁, hx.norm, hb.norm, hu]

omit [Request] [Design] [Scene] in
private theorem rimBr (r : Hy ℝ) : br r ≐[.base] max 1 |r| := by
  unfold br
  aprice []

private theorem ceiling {p A : Hy ℝ} {u : ℝ}
    (hx : Dim p x) (hp : 1 ≲[faint] p)
    (ax : OBall faint (temp s) x A) (ha : 1 ≲[coarse] A)
    (hs : s ≤ t) (hu : t < u) (hu' : OBall coarse (temp u) x 1) :
    OBall faint (temp t) x (|p| ^ (t - s) * A) := by
  have ht : Ev (Fits (temp t) x) := hu'.fits.mono fun h => h.wmono (temp.mono hu.le)
  obtain ⟨r, hr⟩ := center ht
  refine RBall.iff.mpr ⟨ht, ?_⟩
  by_cases h : r ≲[faint] p
  · have br_le : br r ^ (t - s) ≲[faint] |p| ^ (t - s) := by
      have : Ev (0 ≤ br r) := .of_forall (br_pos _).le
      aprice [this, hp, rimBr r, hs, h]
    exact ((transfer hr ax.fits).mono (Budget.base_le _)).trans (br_le.mul ax.norm)
  have hneg := interpolate (hx r h) hu (by
    obtain ⟨B, hb, hB⟩ := hu'
    exact ⟨B, hb.mono (fun g => g.proj _), hB⟩)
  have hf : faint ≤ coarse := Budget.subpow_le_poly ..
  have ht' : 1 ≲[coarse] |p| ^ (t - s) := by aprice [hp, hf, hs]
  have hhi := hr.mono Center.hi
  have hn : Ev (0 ≤ wnorm (temp t) x) := .of_forall (wnorm_nonneg ..)
  aprice [hn, hneg, hhi, ha, ht', hf]

private theorem low_moot {r : Hy ℝ}
    (hx : Moot (projOp {i | |tau i.1.1| ≤ |r|} x))
    (hr : r ≲[coarse] 1)
    (hc : Ev (Center x t r)) :
    wnorm (temp t) x ≺[coarse] 1 := by
  let y : Hy (CField I) := projOp {i | |tau i.1.1| ≤ |r|} x
  have hb : Ev (wnorm (temp t) x ≤ 3 * (br r ^ max t 0 * wnorm 1 y)) := by
    filter_upwards [hx.fits, hc] with i hy hc
    refine hc.lo.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have b := br_pos r
    refine (hy.self.dom_mul (by positivity) ?_).wnorm_le
    intro j
    classical
    rw [Wt.one_apply, one_mul, projOp_apply, temp_apply]
    split
    next h =>
      simp only [Set.mem_ofPred_eq] at h
      refine mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (one_le_tlam _) (le_max_left t 0)).trans ?_)
        (norm_nonneg _)
      exact Real.rpow_le_rpow (by unfold tlam br; positivity)
        (Real.sqrt_le_sqrt (add_le_add le_rfl (sq_le_sq.mpr h))) (le_max_right ..)
    · simp
  have hp : br r ^ max t 0 ≲[coarse] 1 := by
    have : Ev (1 ≤ br r) := .of_forall (one_le_br _)
    aprice [hr, rimBr r, this]
  have hn : Ev (0 ≤ wnorm (temp t) x) := .of_forall (wnorm_nonneg ..)
  dsimp [y] at hb
  aprice [hn, hb, hp, hx.norm]

private theorem floor_shift {p A : Hy ℝ}
    (hx : Loud p x) (hp : 1 ≲[faint] p) (hp' : p ≲[coarse] 1)
    (ax : OBall faint (temp s) x A) (ha : 1 ≲[coarse] A)
    (hs : t ≤ s) :
    OBall faint (temp t) x (|p| ^ (t - s) * A) := by
  have ht : Ev (Fits (temp t) x) := ax.fits.mono fun h => h.wmono (temp.mono hs)
  obtain ⟨r, hr⟩ := center ht
  refine RBall.iff.mpr ⟨ht, ?_⟩
  by_cases h : p ≲[faint] r
  · have br_le : br r ^ (t - s) ≲[faint] |p| ^ (t - s) := by
      have : Ev (0 ≤ br r) := .of_forall (br_pos _).le
      aprice [this, hp, rimBr r, hs, h]
    exact ((transfer hr ax.fits).mono (Budget.base_le _)).trans (br_le.mul ax.norm)
  have hf : faint ≤ coarse := Budget.subpow_le_poly ..
  have hneg := low_moot (hx r h) (by aprice [h, hp', hf]) hr
  have hu : 1 ≲[coarse] |p| ^ (t - s) := by aprice [hp, hp', hf]
  aprice [hu, ha, hneg, hf]

-- Bandwidths imply ceilings.

private theorem of_bw [BandAPI] [Fintype I] {l p : Hy ℝ} (hx : Bw l p x) :
    Dim p x := by
  intro s hs
  refine RBall.iff.mpr ⟨hx.fits.mono fun h => h.proj _, Or.inr ?_⟩
  have hd : p / br s ≺[faint] 1 := by aprice [hs, rimBr s]
  let A : Hy ℝ := max 1 (wnorm 1 x)
  have hA : A ≲[coarse] 1 := by unfold A; aprice [hx.oball.norm]
  apply Budget.decay hd hA
  intro n
  have hb : OBall faint 1 x A :=
    RBall.iff.mpr ⟨hx.fits, .of_le (.of_forall (wnorm_nonneg ..)) (.of_forall (le_max_right ..))⟩
  obtain ⟨B, hball, hB⟩ := hx.temp_ball hb (by unfold A; aprice []) n
  refine RBall.norm (R := faint.Bound) ?_
  refine ⟨br s ^ (0 - (n : ℝ)) * B, hball.mono ?_, ?_⟩
  · intro i h
    rw [← temp.zero]
    exact high_shift h (by positivity)
  · refine (Budget.Bound.mul .rfl hB).trans (.of_ev_eq (.of_forall ?_))
    intro i
    rw [div_pow, zero_sub, Real.rpow_neg (br_pos _).le, Real.rpow_natCast, div_eq_mul_inv]
    rw [← mul_assoc, mul_comm (_⁻¹)]

-- Closure and separation.

private theorem proj_cbar [Swap I] (P : Hy (ℝ → Prop))
    (hx : Moot (projOp {i | P |tau i.1.1|} x)) :
    Moot (projOp {i | P |tau i.1.1|} (cbar x)) := by
  classical
  have hb : Moot (cbar (projOp {i | P |tau i.1.1|} x)) := by
    obtain ⟨A, hA, a⟩ := hx
    rw [cbar]
    exact ⟨A, hA.mono fun h => cbarSigned.bar_ball (fun _ => rfl) h, a⟩
  refine hb.congr (.of_forall ?_)
  intro n
  funext i
  rw [cbar, Signed.bar_apply, projOp_apply, projOp_apply, Signed.bar_apply]
  simp only [Set.mem_ofPred_eq, cbarSigned, tau_neg, abs_neg]
  split <;> simp

private theorem proj_op {J : Type} {T : Hy (COp I J)}
    (hb : OMB coarse 1 1 T 1)
    (ht : Ev (∀ j i, T.get j i ≠ 0 → |tau j.1.1| = |tau i.1.1|))
    (P : Hy (ℝ → Prop)) (hx : Moot (projOp {i | P |tau i.1.1|} x)) :
    Moot (projOp {i | P |tau i.1.1|} (T x)) := by
  classical
  have hm := RBd.ap_right hb hx
  simp only [one_mul] at hm
  refine hm.congr ?_
  filter_upwards [ht] with n h
  funext j
  rw [projOp_apply, MatOp.run, liftK, liftWith_apply, liftWith_apply]
  simp only [Set.mem_ofPred_eq]
  split
  next hj =>
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : T.get j i = 0
    · simp [hi]
    · simp [projOp_apply, ← h j i hi, hj]
  next hj =>
    refine (congrArg _ (funext fun i => ?_)).trans (map_zero hsum)
    by_cases hi : T.get j i = 0
    · simp [hi]
    · simp [projOp_apply, ← h j i hi, hj]

private theorem gap {p r : Hy ℝ} {y : Hy (CField I)}
    (hx : Dim p x) (hy : Loud r y) (h : p ≺[faint] r)
    (ax : OBall coarse 1 x 1) (ay : OBall coarse 1 y 1) :
    ‖pair x y‖ ≺[coarse] 1 := by
  obtain ⟨s, h₁, h₂⟩ := h.between
  let u : Hy (Set (CIdx × I)) := {i | |s| ≤ |tau i.1.1|}
  obtain ⟨X, b₁, hX⟩ := ax
  obtain ⟨Y, b₂, hY⟩ := ay
  obtain ⟨a, b₃, ha⟩ := hx s h₁
  obtain ⟨b, b₄, hb⟩ := hy s h₂
  have hp : Ev (‖pair x y‖ ≤ a * Y + X * b) := by
    filter_upwards [b₁, b₂, b₃, b₄] with n hX hY hx hy
    rw [← projOp_add_compl u x, pair_add_left, pair_projOp x y uᶜ]
    refine (norm_add_le ..).trans (add_le_add (hx.pair_le_one hY) (hX.pair_le_one ?_))
    have hs : uᶜ ⊆ {i | |tau i.1.1| ≤ |s|} := fun i h => le_of_not_ge (show ¬ |s| ≤ |tau i.1.1| from h)
    simpa only [projOp_projOp, Set.inter_eq_self_of_subset_left hs] using hy.proj uᶜ
  aprice [hp, hX, hY, ha, hb]

public theorem makeDimAPI [BandAPI] : DimAPI where
  gap := gap
  of_bw := of_bw
  dim_temp hx hp _ := ceiling hx hp
  loud_temp := floor_shift
  dim_cbar hx s h := proj_cbar (fun z => |s| ≤ z) (hx s h)
  loud_cbar hx s h := proj_cbar (fun z => z ≤ |s|) (hx s h)
  dim_op hx _ _ hb ht s h := proj_op hb ht (fun z => |s| ≤ z) (hx s h)
  loud_op hx _ _ hb ht s h := proj_op hb ht (fun z => z ≤ |s|) (hx s h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.makeDimAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
