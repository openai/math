module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail.Material
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus

/-!
# Escape tail: freezing at the halo center

At the center of a `Halo`, freeze the operators of a `Deck`.
Ignore the bridge, evaluate all coefficients on the center side, and
freeze smooth symbols at the center position. Now both operators
are Fourier multipliers.

* `Halo.band_freeze`: incurs errors when centered on the wall,
  quantified by jump size.
* `Orbiting.freeze`, `Orbiting.freeze_bridge`: for smooth symbols,
  errors negligible using locality and Hadamard's lemma.
* The bridge term in the pairing: off the wall, absent by support.
  At the wall use the estimate on the frozen bridge and the jump.
* `pay_deficit`: add positivity estimates across Fourier modes;
  allow an error term charged to an ℓ² residual.
* `Bright`: to use for the frozen operators. Project away
  low temporal frequencies so we don't have to give refined estimates
  there.
* `Deck.Valid`: hypotheses needed at the halo center. While
  coarse-calculus errors are negligible absolutely, additional jumps
  have to be paid for, so ask for a positive margin. This need not
  be homogeneous across all space. We work pointwise after halo
  selection.
* `Deck.Valid.compare_pipe`: each pipe (product of a multiplier and
  a smooth ΨDO) is estimated in bilinear form. A possibly large
  scale in the absolute jump error doesn't multiply errors in
  freezing the ΨDO; order the expansion so it only multiplies an
  error-free frozen-symbol bound after frequency projection.
* `Deck.Valid.excludes`: using `Valid` excludes the halo sum
  being significantly negative on an approximate nullvector, as needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix RM.Matcalc Ultra.Auction

open RM Micro Ultra
open Filter Topology
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I : Type} [Fintype I]

/-- Squared Euclidean length, to express the exact Hilbert pairing. -/
def mag (v : I → ℂ) := ∑ i, ‖v i‖ ^ 2

lemma norm_le_mag (v : I → ℂ) : ‖v‖^2 ≤ mag v := by
  have h : 0 ≤ mag v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) h]
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (Real.le_sqrt (norm_nonneg _) h).mpr
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))

lemma mag_nonneg (v : I → ℂ) : 0 ≤ mag v := (sq_nonneg _).trans (norm_le_mag v)

lemma mag_le (v : I → ℂ) : mag v ≤ Fintype.card I * ‖v‖^2 := by
  simpa using! Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2)

lemma norm_vec (A : Matrix I I ℂ) (v : I → ℂ) :
    ‖A *ᵥ v‖ ≤ Fintype.card I * ‖A‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (norm_sum_le ..).trans ?_
  rw [mul_assoc]
  simpa only [norm_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using!
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun k => A k) i))
        (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _))

private def fee (I : Type) [Fintype I] := Real.sqrt (Fintype.card I) * Fintype.card I

private lemma mag_vec {c : ℝ} {A : Matrix I I ℂ} (ha : ‖A‖ ≤ c) (v : I → ℂ) :
    mag (A *ᵥ v) ≤ (fee I * c)^2 * mag v := by
  calc
    _ ≤ _ := mag_le _
    _ ≤ Fintype.card I * (Fintype.card I * c * ‖v‖)^2 := by
      have h := norm_vec A v
      gcongr; exact h.trans (by gcongr)
    _ = (fee I * c)^2 * ‖v‖^2 := by
      rw [fee, mul_assoc (Real.sqrt _) _ c, mul_pow (Real.sqrt _),
        Real.sq_sqrt (by positivity), mul_pow (_ * c)]
      ring
    _ ≤ _ := by gcongr; exact norm_le_mag v

/-! ## Testing a position multiplier on a localized field -/

private lemma paint_small [LocalGeoAPI] [LocalSobAPI] {u : FSeq 4 I} {p : V 4 → Prop}
    (h : Lives u p) (hn : wnorm 1 u = 1) {g : Pot I I} (hg : Film g)
    {c : ℝ} (hc : 0 ≤ c) (he : ∀ x, p x → ‖g x‖ ≤ c) :
    Ball 1 (paint g u) (fee I * c) := by
  obtain ⟨f,hf,hp⟩ := h
  have hk : TorRep (paint g u) (fun x => g x *ᵥ f x) :=
    torMatrixOp_rep hf hg.per hg.mem
  have hb : Ball 1 (vanalyze f) 1 := by
    rw [hf.vanalyze_eq, hf.fits.ball_iff, hn]
  rw [← hk.vanalyze_eq, ← mul_one (fee I * c)]
  refine ball_vanalyze_le hk.memLp hf.memLp (by unfold fee; positivity) (.of_forall ?_) hb
  intro x
  by_cases hx : f x = 0
  · simp [hx]
  exact mag_vec ((per_cube hg.per x) ▸ he _ (hp x hx)) _

section
variable [Request] [Design] [Scene]

section
variable {R : Hy ℝ} {y : Hy (V 4)} {u : Hy (FSeq 4 I)}

lemma Halo.test [LocalGeoAPI] [LocalSobAPI] (h : Halo (rim 2) R y u)
    {b : Budget} {s : Hy ℝ} {g : Hy (Pot I I)} (hg : Ev (Film g))
    (he : ∀ x : Hy (V 4), Ev (Zone (rim 2) R y x) → ‖g x‖ ≺₀[b] s) :
    RBall b.Little 1 (paint g u) s := by
  obtain ⟨C,hC,hp,hu⟩ := b.uniform_little (Zone (rim 2) R y) (fun x => ‖g x‖) (fun _ => s) he
  refine ⟨fee I * (C * |s|), ?_, ?_⟩
  · filter_upwards [hg, hp, hu, h.lives, h.norm] with _ hg hp hu hl hn
    exact paint_small hl hn hg (by positivity) (by simpa only [abs_norm] using hu)
  · have : fee I ≲[b] 1 := .const _
    aprice [this, hC]

lemma Halo.close (h : Halo (rim 2) R y u) {x : Hy (V 4)} (hx : Ev (Zone (rim 2) R y x)) :
    ‖x-y‖ ≺[coarse] 1 := by
  have hp := hx.mono fun h => h.2
  have hn : Ev (0 ≤ ‖x-y‖) := .of_forall (norm_nonneg _)
  aprice [hp, hn, h.small]

end

private lemma slow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Hy (V 4 → E)} (hg : ∀ x : Hy (V 4), JetAt coarse 1 1 g x)
    {x y : Hy (V 4)} (h : ‖x-y‖ ≺[coarse] 1) :
    ‖g x - g y‖ ≺[coarse] 1 := by
  have hd : Ev (∀ z, DifferentiableAt ℝ g z) :=
    ev_forall.mpr fun z => (hg z).cd.mono fun hz => hz.differentiableAt (by simp)
  obtain ⟨C,hC,_,hu⟩ := coarse.uniform (fun _ => True) (fun z => ‖fderiv ℝ g z‖)
    (fun _ => 1) (fun z _ => ((hg z).fderiv (k := 0)).val)
  have he : ‖g x - g y‖ ≲[coarse] C * ‖x-y‖ := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hd, hu] with _ hd hu
    exact (convex_univ).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z)
      (fun z _ => by simpa using hu z trivial) (Set.mem_univ y) (Set.mem_univ x)
  aprice [he,h,coarse.bound_one.mpr hC]

/-! ## Jump errors when freezing a multiplier -/

section
variable {b : Budget} {s : Hy ℝ}

lemma to_fine {a : Hy ℝ} (ha : a ≺[coarse] 1) (hb : b ≤ coarse) (hs : Lit s) :
    a ≺₀[b] s := by
  aprice [hb, ha, hs]

omit [Fintype I] in
lemma dust_fine {v : Hy (FSeq 4 I)}
    (hv : Dust 0 v) (hb : b ≤ coarse) (hs : Lit s) :
    RBall b.Little 1 v s := by
  obtain ⟨f, hn⟩ := RBall.iff.mp (dust0.mp hv)
  exact RBall.iff.mpr ⟨f, by aprice [hn, hb, hs]⟩

variable [LocalGeoAPI]
variable {R : Hy ℝ} {y : Hy (V 4)} {u : Hy (FSeq 4 I)}

lemma Halo.same (h : Halo (rim 2) R y u) (hw : ¬Ev (y 3 = 0)) :
    Ev (∀ x, Zone (rim 2) R y x → watch x = watch y) := by
  filter_upwards [h.gap, ev_not.mpr hw, h.center] with _ g hw hy x hx
  have d : |x 3 - y 3| < |y 3| :=
    ((norm_le_pi_norm (x-y) 3).trans hx.2).trans_lt (g.resolve_left hw)
  simp only [watch, bar_eq _ (hy.trans (rim_sixth _).le), bar_eq _ (hx.1.trans (rim_sixth _).le)]
  rcases lt_or_gt_of_ne hw with hj | hj
  · rw [abs_of_neg hj] at d
    rw [decide_eq_false (not_le.mpr hj), decide_eq_false (not_le.mpr (by
      linarith [(abs_lt.mp d).2]))]
  · rw [abs_of_pos hj] at d
    rw [decide_eq_true hj.le, decide_eq_true (by linarith [(abs_lt.mp d).1])]

variable [LocalSobAPI] {g : Hy (Bool → Pot I I)} {k : ℕ}

lemma Halo.delta_small (h : Halo (rim 2) R y u) (hg : Ladder (k+1) g)
    (hb : b ≤ coarse) (hs : Lit s) (hj : ‖diffSide g y‖ ≺₀[b] s) :
    RBall b.Little 1 (delta g u) s := by
  refine h.test hg.diff.film fun x hx => ?_
  have t := to_fine (slow (hg.diff.of_le (by omega)).jet (h.close hx)) hb hs
  have e : Ev (‖diffSide g x‖ ≤ ‖diffSide g x - diffSide g y‖ + ‖diffSide g y‖) :=
    .of_forall (norm_le_norm_sub_add ..)
  have n : Ev (0 ≤ ‖diffSide g x‖) := .of_forall (norm_nonneg _)
  aprice [e,n,t,hj]

lemma Halo.band_freeze (h : Halo (rim 2) R y u) (hg : Ladder (k+1) g)
    (hb : b ≤ coarse) (hs : Lit s) (hj : Ev (y 3 = 0) → ‖diffSide g y‖ ≺₀[b] s) :
    RBall b.Little 1 (bands g u - paint (fun _ => blend g y) u) s := by
  have hf : Ev (Film (blend g - fun _ => blend g y)) :=
    hg.film.mono fun hg => hg.sub ⟨fun _ _ => rfl, memLp_tvol continuous_const _⟩
  refine (h.test hf ?_).congr (.of_forall (by intro; rw [paint_sub, bands]; matcalc))
  intro x hx
  obtain ⟨i, hi⟩ := ev_choice (watch x)
  have t := to_fine (slow ((hg i).of_le (by omega)).jet (h.close hx)) hb hs
  have k₁ : ‖g i y - blend g y‖ ≺₀[b] s := by
    by_cases hw : Ev (y 3 = 0)
    · have e : ‖g i y - blend g y‖ ≲[b] ‖diffSide g y‖ := by
        refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
        intro
        change ‖g i y - g (watch y) y‖ ≤ ‖g false y - g true y‖
        cases i <;> cases watch y <;> simp [norm_sub_rev]
      aprice [e, hj hw]
    · left
      filter_upwards [h.same hw, hx, hi] with _ hh hx hi
      rw [blend, ← hh _ hx, hi, sub_self, norm_zero]
  have e : ‖blend g x - blend g y‖ ≲[b] ‖g i x - g i y‖ + ‖g i y - blend g y‖ := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hi] with _ hi
    rw [blend, hi]
    exact norm_sub_le_norm_sub_add_norm_sub ..
  change ‖blend g x - blend g y‖ ≺₀[b] s
  aprice [e,t,k₁]

lemma Halo.dag_freeze (h : Halo (rim 2) R y u) (hg : Ladder (k+1) g)
    (hb : b ≤ coarse) (hs : Lit s) (hj : Ev (y 3 = 0) → ‖diffSide g y‖ ≺₀[b] s) :
    RBall b.Little 1 ((bands g)† u - (paint (fun _ => blend g y))† u) s := by
  have hd : Ladder (k+1) (fun i x => (g i x)ᴴ) := fun i => (hg i).dag
  have hdj : Ev (y 3 = 0) → ‖diffSide (fun i x => (g i x)ᴴ) y‖ ≺₀[b] s := by
    simp only [diffSide, Pi.sub_apply, ← Matrix.conjTranspose_sub, Matrix.norm_conjTranspose]
    exact hj
  have k := h.band_freeze hd hb hs hdj
  unfold bands blend at k ⊢
  simpa only [paint_dag] using k

end

/-! ## Abstract support property -/

structure Orbiting (y : Hy (V 4)) (u : Hy (FSeq 4 I)) : Prop extends Drift u where
  center : Ev (‖y‖ ≤ rim 2)
  view_zero {f : Hy (V 4 → ℝ)} (hf : TorCoeff coarse 1 f) (hz : Ev (f y = 0)) :
    Dust 0 (view f u)

variable {y : Hy (V 4)} {u : Hy (FSeq 4 I)}

lemma Halo.orbiting [LocalGeoAPI] [LocalSobAPI] {R : Hy ℝ} (h : Halo (rim 2) R y u) :
    Orbiting y u := by
  classical
  refine ⟨h.toDrift, h.center, ?_⟩
  intro f hf hz
  simp only [view_matrix]
  exact dust0.mpr (h.test (g := fun x => (f x : ℂ) • 1)
    ((screen_of hf).mono fun k => ⟨k.matPer, k.matMem⟩) (by
      intro x hx
      have t := slow (fun z => hf.jet z 1) (h.close hx)
      have e : Ev (‖f x - f y‖ = ‖f x‖) := by
        filter_upwards [hz] with _ h; rw [h, sub_zero]
      simp only [norm_smul, Complex.norm_real]
      have : ‖(1 : Matrix I I ℂ)‖ ≲[coarse] 1 := .const _
      aprice [t,e,this]))

lemma Orbiting.ap (h : Orbiting y u) {A : Hy (TM I I)} (ha : Local A) :
    Orbiting y (A u) :=
  ⟨h.toDrift.ap ha.flight, h.center, fun hf hz =>
    (((h.view_zero hf hz).ap (ha.flight.basic (by norm_num))).sub
      (ha.swipe h.toDrift hf)).congr (.of_forall (sub_sub_cancel ..))⟩

/-! ## Freezing a smooth symbol or bridge -/

private def Silent (u : Hy (FSeq 4 I)) (a : Hy (MSym 4 I I)) :=
  Dust 0 (torLeft a u) ∧ Dust 0 (bridge (torLeft a) u)

namespace Silent

variable {a d : Hy (MSym 4 I I)}

section
omit [Fintype I]

private lemma congr (h : Silent u a) (e : Ev (a = d)) : Silent u d :=
  ⟨h.1.congr (by filter_upwards [e] with _ h; rw [h]),
    h.2.congr (by filter_upwards [e] with _ h; rw [h])⟩

private lemma zero : Silent u 0 := by
  simp only [Silent, map_zero]
  exact ⟨Dust.zero.congr (by matcalc),
    Dust.zero.congr (by unfold bridge crossing spill; matcalc)⟩

private lemma add (h : Silent u a) (k : Silent u d) : Silent u (a + d) := by
  simp only [Silent, left_add]
  exact ⟨(h.1.add k.1).congr (by matcalc),
    (h.2.add k.2).congr (by unfold bridge crossing spill; matcalc)⟩

private lemma sum {ι : Type} {l : Finset ι} {f : Hy (ι → MSym 4 I I)}
    (h : ∀ i ∈ l, Silent u (f i)) : Silent u (∑ i ∈ l, f i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i l hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end

private lemma factor [LocalGeoAPI] [LocalSobAPI] (h : Orbiting y u)
    {f : Hy (V 4 → ℝ)} (hf : TorCoeff coarse 1 f) (hz : Ev (f y = 0))
    (ha : Silk coarse 0 a) :
    Silent u (fun z => f z.1 • a z) := by
  have e : Ev (torLeft (fun z => f z.1 • a z) = view f ⊚ torLeft a) := by
    filter_upwards [screen_of hf, ha.per, ha.cd 1] with _ hf hp hc
    exact (hf.left hp (fun _ => memLp_tvol
      (hc.continuous.comp (continuous_id.prodMk continuous_const)) _)).symm
  refine ⟨((h.ap (local_left ha)).view_zero hf hz).congr ?_,
    ((h.ap (local_bridge ha)).view_zero hf hz).congr ?_⟩
  · matcalc [e] using [(local_left ha).flight.swift, (flight_view (I := I) hf).swift, h.nimble]
  · have es : Ev (shutter (I := I) ⊚ view f = view f ⊚ shutter) :=
      (screen_of hf).mono fun h => curtain_half.toScreen.comm h
    have eb : Ev (view (I := I) (bar 3) ⊚ view f = view f ⊚ view (bar 3)) :=
      (screen_of hf).mono fun h => (screen_bar _).comm h
    unfold bridge crossing spill
    matcalc [e, es, eb] using
      [(local_left ha).flight.swift, (flight_view (I := I) hf).swift, h.nimble,
       (flight_view (I := I) (coeff_bar 3)).swift, (flight_shutter (I := I)).swift,
       (flight_drum (I := I)).swift]

end Silent

section
variable [LocalGeoAPI] [LocalSobAPI]
variable {a : Hy (MSym 4 I I)}

/-- Symbols vanishing on the core: multiply on the left
by another cutoff exposing the vanishing. -/
private lemma silent_away (h : Orbiting y u) (ha : Silk coarse 0 a)
    (he : Ev (∀ z, ‖z.1‖ ≤ lip 5 → a z = 0)) : Silent u a := by
  have ct := coeff_tent 4 coarse
  have hf : TorCoeff coarse 1 (fun x => 1 - tent 4 x) :=
    ⟨ct.per.mono fun hp x k => congrArg (1 - ·) (hp x k),
      fun x => AllJetAt.sub (.const (.const _)) (ct.jet x)⟩
  have hz : Ev (1 - tent 4 y = 0) := by
    filter_upwards [h.center] with _ hy
    rw [tent_eq _ (hy.trans (rim_sixth 2).le),
      (lease_term _).inner (hy.trans (rim_lip (by decide)).le), sub_self]
  refine (Silent.factor h hf hz ha).congr ?_
  filter_upwards [ha.per,he] with _ hp he
  funext z
  by_cases hx : tent 4 z.1 = 0
  · rw [hx, sub_zero, one_smul]
  · have ec : a (intoCube z.1,z.2) = a z := per_cube (hp z.2) _
    rw [← ec, he (intoCube z.1,z.2) ((lease_small hx).trans (rim_lip (by decide))).le, smul_zero]

private lemma silent_gap (h : Orbiting y u) (ha : Silk coarse 0 a) :
    Silent u (a - fun z => a (y,z.2)) := by
  let v : Hy (V 4 → V 4) := fun x => wrap x - y
  have hy : ‖y‖ ≲[coarse] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) h.center) (.const _)
  have hv : TorCoeff coarse 1 v :=
    ⟨(coeff_wrap coarse).per.mono fun hp x k => congrArg (· - y) (hp x k),
      fun x => ((coeff_wrap coarse).jet x).sub (.const hy)⟩
  have hc (i) : TorCoeff coarse 1 (fun x => v x i) :=
    ⟨hv.per.mono fun hp x k => congrFun (hp x k) i, fun x => (hv.jet x).apply i⟩
  have hz (i) : Ev (v y i = 0) := by
    filter_upwards [h.center] with _ hy
    rw [show v y = 0 from sub_eq_zero.mpr (wrap_eq (hy.trans (rim_lip (by decide)).le))]
    rfl
  let t : Hy (MSym 4 I I) := fun z => ∑ i, v z.1 i • rail i v a z
  have ht : Silk coarse 0 t :=
    .sum fun i _ => by
      simpa only [zero_add] using (Silk.posOnly (hc i)).smul (ha.rail hv i)
  have st : Silent u t := by
    refine (Silent.sum (l := Finset.univ) (fun i _ =>
      Silent.factor h (hc i) (hz i) (ha.rail hv i))).congr ?_
    exact .of_forall (funext fun _ => Finset.sum_apply ..)
  have sr : Silent u ((a - fun z => a (y,z.2)) - t) := by
    refine silent_away h ((ha.sub (ha.freeze y)).sub ht) ?_
    filter_upwards [ha.cd 1] with _ ha z hx
    simp only [Pi.sub_apply, t, ← slide_gap v (by simpa using ha : ContDiff ℝ 1 a) z]
    simp only [slide, v, wrap_eq hx, sub_sub_cancel, sub_self]
  exact (sr.add st).congr (.of_forall (sub_add_cancel ..))

lemma Orbiting.freeze (h : Orbiting y u) (ha : Silk coarse 0 a) :
    Dust 0 (torLeft a u - torLeft (fun z => a (y,z.2)) u) := by
  refine (silent_gap h ha).1.congr ?_
  simp only [left_sub]
  matcalc

lemma Orbiting.freeze_bridge (h : Orbiting y u) (ha : Silk coarse 0 a) :
    Dust 0 (bridge (torLeft a) u - bridge (torLeft (fun z => a (y,z.2))) u) := by
  refine (silent_gap h ha).2.congr ?_
  simp only [left_sub]
  unfold bridge crossing spill
  matcalc

end

/-! ## The bridge off the wall -/

section

variable [LocalGeoAPI] [LocalSobAPI]

omit [Fintype I] [Request] [Design] [Scene] in
lemma shutter_drum : shutter (I := I) ⊚ drum = drum ⊚ shutter := by
  ext j i
  simp only [drum_diag, MatOp.mul_smul, MatOp.smul_mul, MatOp.smul_get,
    MatOp.mul_diag_get, MatOp.diag_mul_get]
  by_cases h : (shutter (I := I)).get j i = 0
  · rw [h, zero_mul, mul_zero]
  · rw [curtain_half.support h 0 (by decide), mul_comm]

variable {R : Hy ℝ}

lemma Halo.shut (h : Halo (rim 2) R y u) (hw : ¬Ev (y 3 = 0)) :
    Ev (shutter u = (negHalf y : ℂ) • u) := by
  filter_upwards [h.lives, h.same hw] with _ hl he
  obtain ⟨f,hf,hl⟩ := hl
  have k := (curtain_half.toScreen.rep hf).vanalyze_eq
  have e : (fun x => (negHalf x : ℂ) • f x) = (negHalf y : ℂ) • f := by
    funext x
    by_cases hx : f x = 0
    · simp [hx]
    · have hw := he _ (hl x hx)
      have a (z) : negHalf z = if watch z then 0 else 1 := by
        simp only [negHalf, watch, decide_eq_true_eq, ← not_lt, ite_not]
      rw [← per_cube curtain_half.per x, Pi.smul_apply, a (intoCube x), a y, hw]
  rw [e, map_smul, hf.vanalyze_eq] at k
  exact k.symm

lemma Halo.spill_zero (h : Halo (rim 2) R y u) (hw : ¬Ev (y 3 = 0))
    {A : Hy (TM I I)} (ha : Swift A) :
    Ev (pair u (spill A u) = 0) := by
  have hs := (flight_shutter (I := I)).swift
  have v : Ev (spill A u = (negHalf y : ℂ) • A u - shutter (A u)) := by
    unfold spill
    matcalc [h.shut hw] using [hs, ha, h.nimble]
  have d : (shutter (I := I))† = shutter := view_dag _
  filter_upwards [v, h.shut hw, hs.law h.nimble (ha.ap h.nimble)] with _ v e k
  rw [d, e] at k
  rw [v, pair_sub_right, ← k, pair_smul_left, pair_smul_right]
  simp

lemma Halo.bridge_zero (h : Halo (rim 2) R y u) (hw : ¬Ev (y 3 = 0))
    {A : Hy (TM I I)} (ha : Swift A)
    {g : Hy (Bool → Pot I I)} (hg : Ladder 24 g) :
    Ev (pair u (bridge A (delta g u)) = 0) := by
  have hb := (flight_view (I := I) (coeff_bar 3)).swift
  have hd := (flight_drum (I := I)).swift
  have hv := (hg.local_delta (by decide)).flight.swift
  have hs := (flight_shutter (I := I)).swift
  have eb : shutter (I := I) ⊚ view (bar 3) = view (bar 3) ⊚ shutter :=
    curtain_half.comm (screen_bar _)
  have ev : Ev (shutter ⊚ delta g = delta g ⊚ shutter) :=
    hg.diff.film.mono fun hf => (hf.comm curtain_half.toScreen).symm
  have e : Ev (bridge A (delta g u) =
      spill (view (bar 3) ⊚ A ⊚ drum ⊚ delta g) u) := by
    unfold bridge crossing spill
    matcalc [eb, shutter_drum (I := I), ev] using [ha,hb,hd,hv,hs,h.nimble]
  filter_upwards [e, h.spill_zero hw (hb.mul (ha.mul (hd.mul hv)))] with _ e k
  rw [e, k]

end

end

/-! ## Momentum-only symbols and estimates by modes -/

omit [Fintype I] in
lemma left_freq (f : V 4 → Matrix I I ℂ) :
    torLeft (fun z => f z.2) = MatOp.mmul (fun k => f (freq k)) := by
  classical
  refine MatOp.ext ?_
  rintro ⟨k,j⟩ ⟨l,i⟩
  simp only [torLeft_get, MatOp.mmul_get, analyze_const, unit_apply, sub_eq_zero]
  split
  · subst l; rw [one_mul, mul_one]
  · rw [zero_mul, mul_zero]

lemma left_mode (f : V 4 → Matrix I I ℂ) (x : FSeq 4 I) (k) :
    vecAt k (torLeft (fun z => f z.2) x) = f (freq k) *ᵥ vecAt k x := by
  rw [left_freq, MatOp.vecAt_mmul]

lemma quill_mode [DecidableEq I] (f : V 4 → ℝ) (x : FSeq 4 I) (k) :
    vecAt k (quill (fun z => f z.2) x) = f (freq k) • vecAt k x := by
  simpa only [Matrix.smul_mulVec, Matrix.one_mulVec] using!
    left_mode (fun p => f p • 1) x k

lemma paint_mode (a : Matrix I I ℂ) (x : FSeq 4 I) (k) :
    vecAt k (paint (fun _ => a) x) = a *ᵥ vecAt k x := by
  rw [paint_left]; exact left_mode (fun _ => a) x k

def tone (v w : I → ℂ) := (star v ⬝ᵥ w).re

section
variable {x v z : FSeq 4 I}

private lemma mag_sum (hx : Fits 1 x) :
    HasSum (fun k => mag (vecAt k x)) (wnorm 1 x ^ 2) := by
  have h : HasSum (fun p => ‖x p‖ ^ 2) (wnorm 1 x ^ 2) := by simpa using hx.energy
  exact h.prod_fiberwise (fun _ => hasSum_fintype _)

private lemma tone_sum (hx : Fits 1 x) (hv : Fits 1 v) :
    HasSum (fun k => tone (vecAt k x) (vecAt k v)) (pair x v).re := by
  have h : HasSum (fun k => star (vecAt k x) ⬝ᵥ vecAt k v) (pair x v) :=
    (hx.hasSum_pair_one hv).prod_fiberwise (fun _ => hasSum_fintype _)
  exact Complex.reCLM.hasSum h

private lemma mode_sq (hx : Fits 1 x) (s : Finset (Λ 4)) :
    ∑ k ∈ s, ‖vecAt k x‖ ^ 2 ≤ wnorm 1 x ^ 2 :=
  (Finset.sum_le_sum (fun _ _ => norm_le_mag _)).trans
    (sum_le_hasSum s (fun _ _ => mag_nonneg _) (mag_sum hx))

private lemma deficit_sum (hx : Fits 1 x) (hv : Fits 1 v) (hz : Fits 1 z)
    {c d : ℝ} (hd : 0 ≤ d)
    (h : ∀ k, c * mag (vecAt k x) - tone (vecAt k x) (vecAt k v) ≤
      d * (‖vecAt k x‖ * ‖vecAt k z‖)) :
    c * wnorm 1 x ^ 2 - (pair x v).re ≤ d * (wnorm 1 x * wnorm 1 z) := by
  refine le_of_tendsto (((mag_sum hx).mul_left c).sub (tone_sum hx hv)) (.of_forall fun s => ?_)
  refine (Finset.sum_le_sum (fun k _ => h k)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_
    (mul_nonneg (wnorm_nonneg ..) (wnorm_nonneg ..))) hd
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul (mode_sq hx s) (mode_sq hz s) (by positivity) (sq_nonneg _))

end

lemma pay_deficit {b : Budget} {c d : Hy ℝ} (hd : Ev (0 ≤ d))
    {x v z : Hy (FSeq 4 I)}
    (hx : Ev (Fits 1 x)) (hv : Ev (Fits 1 v)) (hz : Ev (Fits 1 z))
    (h : ∀ k : Hy (Λ 4),
      max (c * mag (vecAt k x) - tone (vecAt k x) (vecAt k v)) 0
        ≲[b] d * (‖vecAt k x‖ * ‖vecAt k z‖)) :
    max (c * wnorm 1 x ^ 2 - (pair x v).re) 0
      ≲[b] d * (wnorm 1 x * wnorm 1 z) := by
  obtain ⟨C,hC,hp,he⟩ := b.uniform (fun _ => True)
    (fun k => max (c * mag (vecAt k x) - tone (vecAt k x) (vecAt k v)) 0)
    (fun k => d * (‖vecAt k x‖ * ‖vecAt k z‖)) (fun k _ => h k)
  refine ⟨C,hC,hp,?_⟩
  filter_upwards [hx,hv,hz,hd,hp,he] with _ hx hv hz hd hp he
  have hw : 0 ≤ wnorm 1 x * wnorm 1 z := mul_nonneg (wnorm_nonneg ..) (wnorm_nonneg ..)
  rw [abs_of_nonneg (le_max_right ..), abs_of_nonneg (mul_nonneg hd hw), ← mul_assoc]
  refine max_le (deficit_sum hx hv hz (mul_nonneg hp.le hd) fun k => ?_)
    (mul_nonneg (mul_nonneg hp.le hd) hw)
  specialize he k trivial
  rw [abs_of_nonneg (le_max_right ..), abs_of_nonneg (mul_nonneg hd (by positivity)),
    ← mul_assoc] at he
  exact (max_le_iff.mp he).1

/-! ## Dropping low temporal frequencies -/

section
variable [Request] [Design] [Scene]

section
omit [Fintype I]

open Classical in
private def dimmer : TM I I := MatOp.diag (fun i => if High (freq i.1) then 0 else 1)

private lemma dimmer_flight : Flight (-1) 0 (dimmer (I := I)) := by
  refine .of_all le_rfl (by norm_num) fun s => ?_
  have h : MBd (torTemp (s + -1)) (torTemp s) (dimmer (I := I)) 40 := by
    refine MBd.diag (by norm_num) (fun i => ?_)
    change ρ (freq i.1) ^ s * ‖_‖ ≤ 40 * ρ (freq i.1) ^ (s + -1)
    split
    · simp only [norm_zero, mul_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (ρ_pos _).le _)
    · rename_i hn
      have hx := abs_le.mp (le_of_not_gt hn)
      unfold tick at hx
      have h : ρ (freq i.1) ≤ 40 := by
        rw [ρ]
        apply le_of_sq_le_sq _ (by norm_num)
        rw [br_sq]
        nlinarith [mul_nonneg
          (show 0 ≤ 32 - freq i.1 0 by linarith)
          (show 0 ≤ 32 + freq i.1 0 by linarith)]
      rw [norm_one, mul_one]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (ρ_pos _).le _))
      rw [mul_comm, ← Real.rpow_add_one (ρ_pos _).ne']
      simp
  exact ⟨40, .of_forall h, .const _⟩

structure Bright (u v : Hy (FSeq 4 I)) : Prop where
  nimble : Nimble v
  close : Dust 0 (u - v)
  mass : Ev (wnorm 1 v ∈ Set.Icc (1/2) 2)
  high : Ev (∀ k, ¬ High (freq k) → vecAt k v = 0)

variable {u v : Hy (FSeq 4 I)}

lemma Bright.ball (h : Bright u v) (b) : OBall b 1 v 1 := by
  refine RBall.iff.mpr ⟨h.nimble.fits, ?_⟩
  exact .trans (.of_le (.of_forall (wnorm_nonneg ..)) (h.mass.mono (fun g => g.2))) (.const _)

lemma Bright.tier (h : Bright u v) : Tier 0 v := tier0.mpr (h.ball _)

private lemma bright_mass (hn : Ev (wnorm 1 u = 1)) (hv : Nimble v) (hd : Dust 0 (u-v)) :
    Ev (wnorm 1 v ∈ Set.Icc (1/2) 2) := by
  obtain ⟨hf,hw⟩ := RBall.iff.mp (dust0.mp hd)
  have he : Ev (wnorm 1 (u-v) ≤ 1/2) := by aprice [hw]
  filter_upwards [hn,hv.fits,hf,he] with _ hn hv hf he
  have hu : Fits 1 u := by simpa using hf.add hv
  have h := (hf.self.add hv.self).wnorm_le
  have k := (hu.self.sub hf.self).wnorm_le
  rw [sub_add_cancel] at h
  rw [sub_sub_cancel] at k
  constructor <;> linarith

lemma Drift.bright (h : Drift u) (hn : Ev (wnorm 1 u = 1)) :
    ∃ v : Hy (FSeq 4 I), Bright u v := by
  have hv := h.nimble.sub (dimmer_flight.swift.ap h.nimble)
  have ht := (dimmer_flight (I := I)).cost (s := 0) (by norm_num)
  rw [zero_add] at ht
  have hd : Dust 0 (u - (u - dimmer u)) := by
    simpa only [sub_sub_cancel] using h.dust.ap ht
  refine ⟨_, hv, hd, bright_mass hn hv hd, .of_forall ?_⟩
  intro _ k hk
  funext i
  change u (k,i) - dimmer u (k,i) = 0
  rw [dimmer, MatOp.diag_ap, ite_eq_right hk, one_mul, sub_self]

end

variable {u v : Hy (FSeq 4 I)}

lemma Bright.quill_bound [DecidableEq I] (h : Bright u v)
    {q : Hy (V 4 → ℝ)} {b : Budget} {c : Hy ℝ}
    (hq : ∀ p : Hy (V 4), Ev (High p) → q p ≲[b] c) :
    OBall b 1 (quill (fun z => q z.2) v) c := by
  classical
  let f : Hy (Arr (Modes I)) := fun i => if High (freq i.1) then q (freq i.1) else 0
  have he : Ev (MatOp.diag f v = quill (fun z => q z.2) v) := by
    filter_upwards [h.high] with _ hv
    funext ⟨k,i⟩
    change _ = vecAt k (quill (fun z => q z.2) v) i
    rw [MatOp.diag_ap, quill_mode]
    change (if High (freq k) then _ else _) * _ = _
    split
    · rw [Pi.smul_apply, Complex.real_smul]; rfl
    · rename_i hn; rw [hv k hn, smul_zero, zero_mul]; rfl
  have hf : OMB b 1 1 (MatOp.diag f) c := by
    refine RMB.diag (fun i => ?_)
    change 1 * ‖f i‖ ≲[b] c * 1
    simp only [one_mul, mul_one]
    by_cases hi : Ev (High (freq i.1))
    · refine .trans (.of_abs_le ?_) (hq _ hi)
      filter_upwards [hi] with _ hk
      simp [f,hk]
    · refine .trans (.of_ev_eq ?_) .zero
      filter_upwards [ev_not.mpr hi] with _ hk
      simp [f,hk]
  have hg := RMB.ap hf (h.ball _)
  simp only [mul_one] at hg
  exact hg.congr he

end

/-! ## The frozen Deck -/

def inkstone (y : V 4) (a : MSym 4 I I) := torLeft (fun z => a (y,z.2))
def pointdrop (y : V 4) (g : Bool → Pot I I) := paint (fun _ => blend g y)

namespace Deck

variable [DecidableEq I]

def root (d : Deck I) (y p : V 4) :=
  d.kernel (y,p) + blend d.sides y

def push (d : Deck I) (y p : V 4) :=
  d.essay (y,p) + ∑ i, d.gust i (y,p) • blend (d.wing i) y

def rudder (d : Deck I) (y : V 4) :=
  inkstone y d.kernel + pointdrop y d.sides

def pipe (d : Deck I) (y : V 4) (i) :=
  pointdrop y (d.wing i) ⊚ inkstone y (scalar (d.gust i))

def blade (d : Deck I) (y : V 4) :=
  inkstone y d.essay + ∑ i, d.pipe y i

variable [Request] [Design] [Scene]

/-- At a given center, sufficient criteria for positivity via freezing.

* `b`: pointwise cost budget (particularly stringent for wall
  centers).
* `β`: small positive non-negligible parameter.
* `P`: pointwise potential (can be negligible, even zero).
* `r`: large factor in some jump errors.
* `q`: finer scale limiting how much that large factor can affect
  the final estimate.

Specifically, additional costs are at most nonstandard little-oh
of `β*P`. The mode inequality `deficit` pays these costs: it asks
for positivity with margin `β*P` at the expense of a term controlled
by the frozen residual (which will be little-oh of `β`).
-/
structure Valid (d : Hy (Deck I)) (y : Hy (V 4)) (b : Budget)
    (β P r q : Hy ℝ) : Prop where
  le : b ≤ coarse
  lit : Lit β
  nonneg : Ev (0 ≤ P)
  large : Ev (1 ≤ r)
  scale : r*q ≲[b] P
  jump : Ev (y 3 = 0) → ‖diffSide d.sides y‖ ≺₀[b] β
  shift : Ev (y 3 = 0) → ∀ i, ‖diffSide (d.wing i) y‖ ≺₀[b] r*β
  cross : Ev (y 3 = 0) → OMB b 1 1 (bridge (inkstone y (scalar (I := I) d.cut))) P
  gust (i) (p : Hy (V 4)) (hp : Ev (High p)) : d.gust i (y,p) ≲[b] q
  deficit (p : Hy (V 4)) (hp : Ev (High p)) (w : Hy (I → ℂ)) :
    max (β*P * mag w - tone w (d.push y p *ᵥ w)) 0
      ≲[b] P * (‖w‖ * ‖d.root y p *ᵥ w‖)

end Deck

variable [Request] [Design] [Scene]
variable {R : Hy ℝ} {y : Hy (V 4)} {u v : Hy (FSeq 4 I)}

lemma flight_ink {a : Hy (MSym 4 I I)} (ha : Silk coarse 0 a) (y : Hy (V 4)) :
    Flight 0 0 (inkstone y a) :=
  (ha.freeze y).elev.flight le_rfl

lemma flight_pointdrop {k : ℕ} {g : Hy (Bool → Pot I I)}
    (h : Ladder k g) (y : Hy (V 4)) :
    Flight 0 0 (pointdrop y g) := by
  obtain ⟨i, hi⟩ := ev_choice (watch y)
  have hg : Layer 12 (fun _ => g i y) :=
    ⟨.of_forall (fun _ _ => rfl), fun _ => .of_forall contDiff_const,
      fun _ => (AllJetAt.const ((h i).jet y).val) 12⟩
  refine (hg.flight le_rfl).congr ?_
  filter_upwards [hi] with _ hi
  simp only [pointdrop, blend, hi]

namespace Deck
variable [DecidableEq I]

section
omit [Request] [Design] [Scene]
variable (d : Deck I) (y : V 4) (v : FSeq 4 I) (k : Λ 4)

omit [DecidableEq I] in
lemma rudder_mode :
    vecAt k (d.rudder y v) = d.root y (freq k) *ᵥ vecAt k v := by
  rw [rudder, MatOp.add_ap, map_add, pointdrop, paint_mode, root, Matrix.add_mulVec,
    inkstone, left_mode (fun p => d.kernel (y,p))]

lemma pipe_mode (i) : vecAt k (d.pipe y i v) =
    (d.gust i (y,freq k) • blend (d.wing i) y) *ᵥ vecAt k v := by
  have f : (pointdrop y (d.wing i)).RowFin := by
    rw [pointdrop, paint_left, left_freq (fun _ => _)]
    exact .mmul _
  rw [pipe, f.mul_ap, pointdrop, paint_mode]
  change _ *ᵥ vecAt k (quill (fun z => d.gust i (y,z.2)) v) = _
  rw [quill_mode (fun p => d.gust i (y,p)), Matrix.mulVec_smul, Matrix.smul_mulVec]

lemma blade_mode :
    vecAt k (d.blade y v) = d.push y (freq k) *ᵥ vecAt k v := by
  rw [blade, MatOp.add_ap, MatOp.sum_ap, map_add, map_sum, inkstone,
    left_mode (fun p => d.essay (y,p))]
  simp only [push, Matrix.add_mulVec, Matrix.sum_mulVec, pipe_mode]

end

variable {d : Hy (Deck I)}

lemma Good.blade_flight (h : Good d) (y : Hy (V 4)) :
    Flight 0 0 (d.blade y) :=
  (flight_ink h.essay _).add (.sum (fun i _ => by
    simpa only [pipe, add_zero] using (flight_pointdrop (h.wing i) y).mul
      (flight_ink (h.gust i).scalar y)) le_rfl)

end Deck

/-! ## Comparing with the frozen operators -/

variable {b : Budget} {T : Hy ℝ}

section
omit [Request] [Design] [Scene]

private lemma little_add {x y : Hy ℝ} (h : x ≺₀[b] T) (k : y ≺₀[b] T) :
    x + y ≺₀[b] T := by aprice [h,k]

private lemma little_eq {x y : Hy ℝ} (h : x ≺₀[b] T) (e : Ev (x = y)) :
    y ≺₀[b] T := by aprice [h,e]

private lemma little_sum {κ : Type} {s : Finset κ} {f : Hy (κ → ℝ)}
    (h : ∀ i, f i ≺₀[b] T) : (∑ i ∈ s, f i) ≺₀[b] T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; left; exact .of_forall rfl
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact little_add (h i) ih

end

section
omit [Fintype I]
variable {x x' w w' : Hy (FSeq 4 I)}

private lemma two_step (hb : b ≤ coarse) (ht : Lit T) (hx : Tier 0 x) (hd : Dust 0 (w - w'))
    (ha : ‖pair (x - x') w'‖ ≺₀[b] T) :
    (pair x w).re - (pair x' w').re ≺₀[b] T := by
  have k := to_fine (pair_dust hx hd) hb ht
  have he : (pair (x - x') w').re ≲[b] ‖pair (x - x') w'‖ :=
    .of_abs_le (.of_forall (by intro; rw [abs_norm]; exact Complex.abs_re_le_norm _))
  have g : (pair (x - x') w').re ≺₀[b] T := by aprice [he, ha]
  simp only [pair_sub_right, pair_sub_left, Complex.sub_re] at k g
  simpa only [sub_add_sub_cancel] using little_add k g

private lemma two_coarse (hb : b ≤ coarse) (ht : Lit T) (hx : Tier 0 x)
    (hd : Dust 0 (w - w')) (hp : Dust 0 (x - x')) (hw : Tier 0 w') :
    (pair x w).re - (pair x' w').re ≺₀[b] T :=
  two_step hb ht hx hd (to_fine
    (Dust.pair (by simpa only [neg_zero] using hp) hw) hb ht)

private lemma two_fine {p q : Hy ℝ} (hb : b ≤ coarse) (ht : Lit T)
    (hx : Tier 0 x) (hd : Dust 0 (w - w'))
    (hp : RBall b.Little 1 (x - x') p)
    (hw : OBall b 1 w' q) (he : p*q ≲[b] T) :
    (pair x w).re - (pair x' w').re ≺₀[b] T := by
  have hk : ‖pair (x - x') w'‖ ≺₀[b] p*q := RBall.pair (by simpa using hp) hw
  exact two_step hb ht hx hd (by aprice [hk,he])

lemma Bright.change (hv : Bright u v) {A : Hy (TM I I)} (ha : Flight 0 0 A) :
    Dust 0 (A u - A v) := by
  simpa only [map_sub] using hv.close.ap (ha.basic (by norm_num : |(0 : ℝ)| ≤ 6))

end

variable [LocalGeoAPI] [LocalSobAPI]

lemma Halo.alt (h : Halo (rim 2) R y u) (hv : Bright u v)
    {a : Hy (MSym 4 I I)} (ha : Silk coarse 0 a) :
    Dust 0 (torLeft a u - inkstone y a v) :=
  ((h.orbiting.freeze ha).add (hv.change (flight_ink ha y))).congr
    (.of_forall (sub_add_sub_cancel ..))

namespace Deck.Valid

variable [DecidableEq I] {d : Hy (Deck I)} {β P r q : Hy ℝ}

lemma rudder_error (h : Valid d y b β P r q) (g : Good d)
    (hu : Halo (rim 2) R y u) (hv : Bright u v) (hd : Dust 0 (d.hub u)) :
    RBall b.Little 1 (d.rudder y v) β := by
  have hk := dust_fine (hu.alt hv g.kernel) h.le h.lit
  have ha := hu.band_freeze g.sides h.le h.lit h.jump
  have hd' := dust_fine (hv.change (flight_pointdrop g.sides y)) h.le h.lit
  refine ((((dust_fine hd h.le h.lit).sub hk).sub ha).sub hd').congr ?_
  unfold hub rudder pointdrop
  matcalc

omit [Fintype I] [Request] [Design] [Scene] [LocalGeoAPI] [LocalSobAPI] [DecidableEq I] in
private lemma form_mul {A B : Hy (TM I I)}
    (ha : Swift A) (hb : Swift B) (hu : Nimble u) :
    Ev ((pair (A† u) (B u)).re = form (A ⊚ B) u) := by
  filter_upwards [ha.dag.law hu (hb.ap hu), ha.mul_ap hb hu] with _ e f
  rw [form, f, e, MatOp.dag_dag]

lemma compare_pipe (h : Valid d y b β P r q) (g : Good d)
    (hu : Halo (rim 2) R y u) (hv : Bright u v) (ht : Lit T) (he : β*P ≲[b] T) (i) :
    form (bands (d.wing i) ⊚ quill (d.gust i)) u - form (d.pipe y i) v ≺₀[b] T := by
  have hs : Lit (r*β) := by aprice [h.lit, h.large]
  have h1 := hu.dag_freeze (g.wing i) h.le hs (fun hw => h.shift hw i)
  have fa := flight_pointdrop (g.wing i) y
  have h2 := dust_fine (hv.change fa.dag) h.le hs
  have hm : RBall b.Little 1 ((bands (d.wing i))† u - (pointdrop y (d.wing i))† v) (r*β) :=
    (h1.add h2).congr (.of_forall (sub_add_sub_cancel ..))
  have fb := flight_ink ((g.gust i).scalar (I := I)) y
  have fa' := (g.wing i).flight (by decide)
  have fb' := flight_quill (I := I) (g.gust i)
  have hd : Dust 0 (quill (d.gust i) u - inkstone y (scalar (d.gust i)) v) :=
    hu.alt hv (g.gust i).scalar
  have hw : OBall b 1 (inkstone y (scalar (d.gust i)) v) q :=
    hv.quill_bound (q := fun p => d.gust i (y,p)) (h.gust i)
  have e : r*β*q ≲[b] T :=
    .trans (.of_ev_eq (.of_forall (by intro; ring))) ((Budget.Bound.mul (.refl β) h.scale).trans he)
  refine little_eq (two_fine h.le ht (hu.toDrift.ap fa'.dag).tier hd hm hw e) ?_
  filter_upwards [form_mul fa'.swift fb'.swift hu.nimble, form_mul fa.swift fb.swift hv.nimble]
    with _ k k'
  rw [k, k', pipe]

lemma compare_cross (h : Valid d y b β P r q) (g : Good d)
    (hu : Halo (rim 2) R y u) (ht : Lit T) (he : β*P ≲[b] T) :
    form (bridge (quill d.cut) ⊚ delta d.sides) u ≺₀[b] T := by
  have fg := g.sides.local_delta (by decide)
  have fb : Local (bridge (quill (I := I) d.cut)) := local_bridge g.cut.scalar
  have k := fb.flight.swift.mul_ap fg.flight.swift hu.nimble
  by_cases hw : Ev (y 3 = 0)
  · have hx := hu.delta_small g.sides h.le h.lit (h.jump hw)
    have hz := RBd.ap_right (h.cross hw) hx
    have ht₁ : (pair u (bridge (inkstone y (scalar d.cut)) (delta d.sides u))).re ≺₀[b] T := by
      have ub : OBall b 1 u 1 := RBall.iff.mpr ⟨hu.nimble.fits, .of_ev_eq hu.norm⟩
      let z : Hy ℂ := pair u (bridge (inkstone y (scalar d.cut)) (delta d.sides u))
      have hq : ‖z‖ ≺₀[b] 1 * (P*β) := RBall.pair_right (by simpa using ub) hz
      have e : Ev (|z.re| ≤ ‖z‖) := .of_forall (Complex.abs_re_le_norm _)
      change z.re ≺₀[b] T
      aprice [e,hq,he]
    have hd : Dust 0 (bridge (quill d.cut) (delta d.sides u) -
        bridge (inkstone y (scalar d.cut)) (delta d.sides u)) :=
      (hu.orbiting.ap fg).freeze_bridge g.cut.scalar
    refine little_eq (little_add (to_fine (pair_dust hu.tier hd) h.le ht) ht₁) ?_
    filter_upwards [k] with _ k
    rw [form, k, pair_sub_right, Complex.sub_re, sub_add_cancel]
  · left
    filter_upwards [k, hu.bridge_zero hw (flight_quill g.cut).swift g.sides] with _ k e
    rw [form, k, e, Complex.zero_re]

/-- To account also for absolutely negligible errors, we compare
using a non-negligible scale T at least as big as `β*P`. -/
lemma compare (h : Valid d y b β P r q) (g : Good d)
    (hu : Halo (rim 2) R y u) (hv : Bright u v) (ht : Lit T) (he : β*P ≲[b] T) :
    form d.strike u - form (d.blade y) v ≺₀[b] T := by
  have a := two_coarse h.le ht hu.tier (hu.alt hv g.essay) hv.close
    (hv.tier.ap ((flight_ink g.essay y).basic (by norm_num)))
  have c := h.compare_cross g hu ht he
  have s := little_sum (s := Finset.univ) (h.compare_pipe g hu hv ht he)
  refine little_eq (little_add (little_add a s) c) (.of_forall ?_)
  intro
  simp only [form, strike, blade, MatOp.add_ap, MatOp.sum_ap,
    pair_add_right, pair_sum_right, Complex.add_re, Complex.re_sum, Finset.sum_sub_distrib]
  abel

lemma frozen (h : Valid d y b β P r q) (g : Good d)
    (hu : Halo (rim 2) R y u) (hv : Bright u v) (hd : Dust 0 (d.hub u)) :
    max (β*P * wnorm 1 v ^ 2 - form (d.blade y) v) 0 ≺₀[b] β*P := by
  have hz := h.rudder_error g hu hv hd
  have hx := hv.ball b
  have he : max (β*P * wnorm 1 v ^ 2 - form (d.blade y) v) 0 ≲[b]
      P * (wnorm 1 v * wnorm 1 (d.rudder y v)) := by
    refine pay_deficit h.nonneg hx.fits ((g.blade_flight y).swift.ap hv.nimble).fits hz.fits ?_
    simp only [rudder_mode, blade_mode]
    intro k
    by_cases hk : Ev (High (freq k))
    · exact h.deficit _ hk _
    · refine .trans (.of_ev_eq ?_) .zero
      filter_upwards [ev_not.mpr hk, hv.high] with _ hk hv
      simp [hv k hk, mag, tone]
  aprice [he,hx.norm,hz.norm]

lemma excludes (h : Valid d y b β P r q) (g : Good d)
    (hu : Halo (rim 2) R y u) (hd : Dust 0 (d.hub u)) :
    ¬ Lit (-form d.strike u) := by
  intro hl
  obtain ⟨v,hv⟩ := hu.toDrift.bright hu.norm
  let t : Hy ℝ := β*P * wnorm 1 v ^ 2 - form d.strike u
  have hn : Ev (0 ≤ β*P) := by aprice [h.lit,h.nonneg]
  have hh : Ev (-form d.strike u ≤ t ∧ β*P ≤ 4*t) := by
    filter_upwards [hv.mass,hn,hl.1] with _ hm hn hl
    have e := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hm.1 2) hn
    unfold t
    constructor <;> linarith
  have ht : Lit t := by aprice [hh,hl]
  have he : β*P ≲[b] t := by aprice [hn,hh]
  have s := h.compare g hu hv ht he
  have f := h.frozen g hu hv hd
  have e : Ev (t ≤ max (β*P * wnorm 1 v ^ 2 - form (d.blade y) v) 0 -
      (form d.strike u - form (d.blade y) v)) := by
    refine .of_forall ?_
    intro; unfold t
    exact le_sub_iff_add_le.mpr (by rw [sub_add_sub_cancel]; exact le_max_left ..)
  aprice [e,s,f,he,ht]

end Deck.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Tail
