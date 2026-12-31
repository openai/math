module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build.Wide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesCylAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build.FocusAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build

/-!
# Seam costs, preliminary and correction

* Costs in the cylinder Spaces through every standard boost index;
  seam estimates for both the regular-source and error levels.
* Launching the focus and estimating its costs.
* Solve on a lot family, once we have a suitable patch through the
  cap. See `solve_strong` (macro correction, fed in before the
  strong array), `correct_strong` and `correct_weak` (after building
  the patch; in weak include a preliminary).
* Optical remainder bounds from these costs.
* Macro-input paths: error estimates for the pinned seam variation,
  and how this leads to low lifts.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render SmoothBranching.Cyl Solve SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Filter Dome
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
  SmoothBranching.FastInstances.Normed ContDiff Topology Solve.Quick Shortcut

sb_fix_matrix

section

open SmoothBranching.Rig.Spaces

/-! ## Costs -/

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {A : Hy ℝ}

section

variable [Zoom] [Depth]

namespace Test

def x (g : Hy Tensor) : Test (V 4 → E) where
  g n := Spaces.X (met g) (tw r n)
  ok _ := x_ok

def y (g : Hy Tensor) : Test (V 4 → E) where
  g n := Y (met g) (tw r n)
  ok _ := y_ok

def h (s : ℝ) : Test (V 4 → E) where
  g n := H s (tw r n)
  ok _ := h_ok

abbrev control (g : Hy Tensor) : Test Pack :=
  (x g).prod ((h (-1/2)).prod (h (-1/2)))

abbrev target (g : Hy Tensor) : Test Force :=
  (y g).prod (h (-3/2))

abbrev strongControl : Test Pack :=
  (h (3/2)).prod ((h (1/2)).prod (h (3/2)))

abbrev strongTarget : Test Force :=
  (h (1/2)).prod (h (-1/2))

end Test

/- The strongControl/Target tests are the "regular" levels in Solve,
for our use on weak arrays. -/

abbrev XCost (g : Hy Tensor) := Cost poly (Test.x (E := E) g)

abbrev YCost (g : Hy Tensor) := Cost poly (Test.y (E := E) g)

abbrev HCost (s : ℝ) := Cost poly (Test.h (E := E) s)

abbrev Control (g : Hy Tensor) := Cost poly (Test.control g)

abbrev Target (g : Hy Tensor) := Cost poly (Test.target g)

abbrev RegControl := Cost poly Test.strongControl

abbrev RegTarget := Cost poly Test.strongTarget

variable {u : Hy (V 4 → E)} {v : Hy (V 4 → F)}
  {s t : ℝ} {g : Hy Tensor}

namespace Cost

lemma xb (h : XCost g u A) (n : ℕ) : u ≲g[poly, Spaces.X (met g) (tw r n)] A := h.bound n

lemma yb (h : YCost g u A) (n : ℕ) : u ≲g[poly, Y (met g) (tw r n)] A := h.bound n

lemma hb (h : HCost s u A) (n : ℕ) : u ≲g[poly, H s (tw r n)] A := h.bound n

lemma x_half (h : XCost g u A) : HCost (1/2) u A :=
  ⟨h.slick, fun n => (h.xb n).xH⟩

lemma h_to_y (h : HCost (-1/2) u A) : YCost g u A := by
  rw [neg_div] at h
  exact ⟨h.slick, fun n => (h.hb n).hToY⟩

omit [Depth] in
private lemma shift (e : t ≤ s) {k : Hy ℝ} (hk : Ev (1 ≤ k)) : k^t ≲[poly] k^s := by
  refine poly.of_bound (.of_abs_le ?_)
  filter_upwards [hk] with _ h
  simp only [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h) _)]
  exact Real.rpow_le_rpow_of_exponent_le h e

lemma lower (h : HCost s u A) (e : t ≤ s) : HCost t u A := by
  refine ⟨h.slick, fun n => ?_⟩
  change u ≲g[poly, H t (tw r n)] A
  simpa only [one_mul] using (h.hb n).hCompare (t := t) (d := 1) (v := tw r n)
    (fun _ hk => by simpa only [one_mul] using (shift e hk).mul (.refl _))

end Cost

lemma moderate [Early] (s : ℝ) : Moderate (tw r s) := .tw (r_pos.mono le_of_lt) s

variable [Early] [Slow] [CylAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

namespace Cost

lemma y_down (h : YCost g u A) (hg : Firm g) : HCost (-3/2) u A :=
  have q : HCost (-1) u A := ⟨h.slick, fun n =>
    (spaces subp_poly).y_h hg.metric (moderate n) (h.yb n)⟩
  q.lower (by norm_num)

lemma h_to_x (h : HCost 1 u A) (hg : Firm g) : XCost g u A :=
  ⟨h.slick, fun n => (spaces subp_poly).h_x hg.metric (moderate n) (h.hb n) (h.slick.isCd 2)⟩

lemma reg_control {u : Hy Pack} (h : RegControl u A) (hg : Firm g) : Control g u A :=
  ((h.fst.lower (by norm_num)).h_to_x hg).prod
    ((h.snd.fst.lower (by norm_num)).prod (h.snd.snd.lower (by norm_num)))

omit [CylAPI] in
private lemma tau_est (n : ℕ) {k : Hy ℝ} (hk : Ev (1 ≤ k)) :
    tw r n k ≲[poly] k^n := by
  simp only [tw, tau, Real.rpow_natCast]
  exact Budget.Bound.pow (by ugrow [hk, r_lt, r_pos]) n

lemma wide_h (h : Wide poly u A) (s : ℝ) : HCost s u A := by
  obtain ⟨m, hm⟩ := exists_nat_ge s
  refine lower ⟨h.slick, fun n => ?_⟩ hm
  change u ≲g[poly, H m (tw r n)] A
  simpa only [one_mul] using
    (spaces subp_poly).cd_to_h (s := m) (w := tw r n) (D := 1)
      (h.bounds (m+n)) (fun k hk => by
        simpa only [one_mul, Real.rpow_natCast, pow_add] using
          (Budget.Bound.refl (k^m)).mul (tau_est n hk))

lemma wide_x (h : Wide poly u A) (hg : Firm g) : XCost g u A :=
  (h.wide_h _).h_to_x hg

lemma wide_y (h : Wide poly u A) : YCost g u A :=
  (h.wide_h _).h_to_y

lemma wide_control {u : Hy Pack} (h : Wide poly u A) (hg : Firm g) : Control g u A :=
  (h.first.wide_x hg).prod ((h.second.first.wide_h _).prod (h.second.second.wide_h _))

lemma wide_target {u : Hy Force} (h : Wide poly u A) : Target g u A :=
  h.first.wide_y.prod (h.second.wide_h _)

/-! ## Multipliers and derivatives -/

lemma x_pass (h : XCost g u A) (hg : Firm g) (e : Pass u v) : XCost g v A := by
  obtain ⟨_, hl, he⟩ := e
  exact Cost.congr ⟨hl.slick.bilinear h.slick (.id ..), fun n =>
    (spaces subp_poly).x_mul hg.metric (moderate n) (h.xb n) hl.to_subp.bounds⟩ he

lemma y_pass (h : YCost g u A) (hg : Firm g) (e : Pass u v) : YCost g v A := by
  obtain ⟨_, hl, he⟩ := e
  exact Cost.congr ⟨hl.slick.bilinear h.slick (.id ..), fun n =>
    (spaces subp_poly).y_mul hg.metric (moderate n) (h.yb n) hl.to_subp.bounds⟩ he

lemma h_pass (h : HCost s u A) (e : Pass u v) : HCost s v A := by
  obtain ⟨_, hl, he⟩ := e
  exact Cost.congr ⟨hl.slick.bilinear h.slick (.id ..), fun n =>
    (spaces subp_poly).h_mul (moderate n) (h.hb n) hl.to_subp.bounds⟩ he

private lemma h_deriv (h : HCost s u A) (i : Fin 4) : HCost (s-1) (rpd i u) A :=
  ⟨h.slick.rpd i, fun n =>
    (spaces subp_poly).h_rpd (moderate n) (h.hb n) (h.slick.isCd 1) i⟩

lemma h_map (h : HCost s u A) (L : E →L[ℝ] F) : HCost s (L ∘ u) A := by
  have w : Wide mac (puncture (fun _ => L)) 1 :=
    dir_wide.smooth_all (φ := fun _ => L) (fun _ => contDiffAt_const)
  refine h.h_pass ⟨_, w, ?_⟩
  filter_upwards [h.at_zero] with _ he
  funext x
  simp only [Function.comp_apply]
  by_cases hx : x = 0
  · simp only [hx, he, map_zero]
  rw [puncture_eq _ hx]

lemma h_pair (h : HCost s u A) (hv : HCost s v A) :
    HCost s (fun x => (u x, v x)) A := by
  refine ((h.h_map (.inl ℝ E F)).add (hv.h_map (.inr ..))).congr (.of_forall ?_)
  intro
  exact funext fun x => Prod.ext (add_zero _) (zero_add _)

lemma h_jet (h : HCost s u A) : HCost (s-1) (rj1 u) A := by
  have h' : HCost (s-1) (fun x i => rpd i u x) A := by
    let L := ContinuousLinearMap.single ℝ (fun _ : Fin 4 => E)
    have f : HCost (s-1) (∑ i, L i ∘ rpd i u) A :=
      .sum fun i _ => (h.h_deriv i).h_map (L i)
    refine f.congr (.of_forall ?_)
    intro
    funext x
    simp only [L, Finset.sum_apply, Function.comp_apply,
      ContinuousLinearMap.single_apply]
    exact Finset.univ_sum_single _
  exact (h.lower (sub_le_self _ zero_le_one)).h_pair h'

lemma jet_half (h : HCost (1/2) u A) : HCost (-1/2) (rj1 u) A :=
  h.h_jet.lower (by norm_num)

/-- Use wool-type bounds on the value and each ordinary derivative. -/
lemma wool (h : HCost (-1/2) u A)
    (hd : ∀ i : Fin 4, HCost (-1/2) (rpd i u) A) : HCost (1/2) u A := by
  rw [show (1/2 : ℝ) = -1/2+1 by norm_num]
  exact ⟨h.slick, fun n =>
    (spaces subp_poly).h_raise (moderate n) (h.hb n) (h.slick.isCd 1)
      (fun i => (hd i).hb n)⟩

omit [CylAPI] in
lemma of_layer [LayerAPI] [Deep] (h : Layer u A) (hu : Slick u) : HCost (-1/2) u (A*r) :=
  ⟨hu, fun n => LayerAPI.layer h hu n⟩

/-! ## Seam estimates -/

variable {B : Hy BlockField} {χ : Hy Scalar} {f : Hy Tensor} {z : Hy VField}

lemma reg_seam (hf : HCost (1/2) f A) (hz : HCost (1/2) z A)
    (hb : Wide mac B 1) (hc : Wide mac χ 1) :
    RegTarget (seam B χ f z) A :=
  ((hf.sub (hf.h_pass (.mask hc))).sub (hz.h_pass (.act (zWide hb hc)))).prod <|
    ((hf.lower (by norm_num)).sub (hz.jet_half.h_pass (passZ hb))).h_pass (.act (dWide hc))

lemma err_seam (hf : YCost g f A) (hz : HCost (-1/2) z A)
    (hg : Firm g) (hb : Wide mac B 1) (hc : Wide mac χ 1) :
    Target g (seam B χ f z) A := by
  have hZ : HCost (-3/2) (gaugeZ B z) A :=
    (hz.h_jet.h_pass (passZ hb)).lower (by norm_num)
  exact ((hf.sub (hf.y_pass hg (.mask hc))).sub (hz.h_pass (.act (zWide hb hc))).h_to_y).prod <|
    ((hf.y_down hg).sub hZ).h_pass (.act (dWide hc))

end Cost

/-! ## The focused summand -/

section

variable {B : Hy BlockField} {χ : Hy Scalar} {h : Hy Tensor}

lemma Cost.beam (hh : XCost g h A) (hg : Firm g)
    (hb : Wide mac B 1) (hc : Wide mac χ 1) :
    Control g (beamPack B χ g h) A := by
  have k := hh.x_pass hg (.mask hc)
  refine k.prod (Cost.prod ?_ (k.x_half.jet_half.h_pass (passC hb)))
  have e := (hh.x_half.jet_half.h_pass (.cross hc)).h_pass (.einDer hg)
  refine e.congr ?_
  filter_upwards [hc.slick.isCd 2, hh.slick.isCd 2] with _ hc hh using (bracket_eq g hc hh).symm

lemma Cost.lin_beam [Gravity.API] (hg : Firm g)
    (hc : Wide mac χ 1) (hh : Slick h) (hw : Wide poly (χ • gravLin g h) A) :
    Target g (lin B (whole B g) (beamPack B χ g h)) A := by
  refine (hw.product (hw.jet1.pass (mac_subp.trans subp_poly) (passD hg)).neg).wide_target.congr ?_
  filter_upwards [hc.slick.isCd 3, hg.good, hg.wide.slick.isCd 3, hh.isCd 3]
    with _ c e g' h' using (lin_beamPack _ c e g' h').symm

end

end

/-! ## Windows

It suffices to estimate the uncut field where the switch function has
nonzero germ.
-/

def Lit (χ : Hy Scalar) (x : Hy (V 4)) : Prop := ¬ Ev (χ =ᶠ[𝓝 x] 0)

section

variable {β : Budget} {s : Hy ℝ} {x : Hy (V 4)} {χ : Hy Scalar}

lemma joint_mask {u : Hy (Nil E)} (hc : Solo β 1 s χ x)
    (h : Lit χ x → Joint β A s u x) : Joint β A s (fun t => χ • u t) x := by
  by_cases e : Ev (χ =ᶠ[𝓝 x] 0)
  · refine Joint.zero.congr ?_
    filter_upwards [e] with _ e
    filter_upwards [continuousAt_snd.eventually e] with p hp
    rw [Pi.smul_apply', hp, Pi.zero_apply, zero_smul]
  simpa only [one_mul] using! hc.joint.smul (h e)

lemma solo_mask {u : Hy (V 4 → E)} (hc : Solo β 1 s χ x)
    (h : Lit χ x → Solo β A s u x) : Solo β A s (χ • u) x :=
  (joint_mask hc (fun e => (h e).joint)).solo

lemma wide_mask {u : Hy (V 4 → E)} (hc : Wide β χ 1)
    (h : ∀ {x : Hy (V 4)}, Ev (x ≠ 0) → Lit χ x → Solo β A (rad x) u x) :
    Wide β (χ • u) A :=
  Cost.of_solo (hc.at_zero.mono fun e => by rw [Pi.smul_apply', e, zero_smul])
    (fun hx => solo_mask (hc.solo hx) (h hx))

variable [Bench] [Brief]

lemma lit_cmd (hx : Ev (x ≠ 0)) (hc : Lit veil.cmd x) : Ev (cap < lat x) := by
  by_contra h
  apply hc
  filter_upwards [banded, hx, ev_not.mpr h] with _ b hx h using (b.before hx (not_lt.mp h)).1

lemma lit_low (hx : Ev (x ≠ 0)) (hc : Lit veil.low x) : Ev (lat x < upper) := by
  by_contra h
  apply hc
  filter_upwards [banded, hx, ev_not.mpr h] with _ b hx h using (b.after hx (not_lt.mp h)).2.1

lemma lit_lip (hx : Ev (x ≠ 0)) (hc : Lit veil.lip x) :
    Ev (cap < lat x ∧ lat x < upper) := by
  by_contra h
  apply hc
  filter_upwards [banded, hx, ev_not.mpr h] with _ b hx h
  rcases le_or_gt (lat x) cap with v|v
  · exact (b.before hx v).2.2
  · exact (b.after hx (not_lt.mp fun f => h ⟨v,f⟩)).2.2

lemma lit_tail (hx : Ev (x ≠ 0)) (hc : Lit veil.tail x) : Ev (lower < lat x) := by
  by_contra h
  apply hc
  filter_upwards [banded, hx, ev_not.mpr h] with _ b hx h using b.tail_zero hx (not_lt.mp h)

end

/-! ## Launching the focus -/

variable [Zoom] [Depth]

section

variable [Bench] {d : Hy Kit}

def flashSize (δ : ℝ) (d : Kit) := δ ^ (1.468 : ℝ) * d.ramp

structure Light (d : Hy Kit) (q : Hy Pack) : Prop where
  cost : Control d.g q (r ^ (2.465 : ℝ))
  tiny : Target d.g (lin (panelField d) (whole (panelField d) d.g) q) (r ^ 3)
  cap : Ev (Cap cap q.2.1)
  anchor : Ev (d.zero → q = 0)
  focused : Ev (Bench.cap < 1) → ∃ u : Hy Tensor, Focused d u ∧
    Ev (q.1 = flashSize r d • (veil.low • u))

section

variable [Early] [Slow] [Brief]

omit [Slow] [Brief] in
lemma flash_size (hd : Post d) : flashSize r d ≲[poly] r ^ (1.468 : ℝ) := by
  unfold flashSize
  simpa only [mul_one] using (Budget.Bound.refl (r ^ (1.468 : ℝ))).mul
    (hd.ramp.mono (mac_subp.trans subp_poly))

omit [Slow] in
private lemma focus_wide {u : Hy Tensor} (hu : Focused d u) :
    Wide poly (veil.low • gravLin d.g u) (r ^ 3) := by
  refine wide_mask low_ok.wide.to_subp.to_poly (fun {x} hx hl => ?_)
  have hp : Ev (x ∈ region protect) := filter_all _ =>
    ⟨¡hx, (¡(lit_low hx hl)).trans (¡band_order).2.2.1⟩
  simpa only [one_mul] using
    (show Solo poly (r ^ 3) (1 * rad x) (gravLin d.g u) x from hu.tiny 3 hp)

variable [Gravity.API] [CylAPI]

private lemma light {u : Hy Tensor} (hd : Post d) (hu : Focused d u) (hs : Slick u) :
    Light d (flashSize r d • beamPack (panelField d) veil.low d.g u) where
  cost := by
    have h : XCost d.g u (r ^ (0.997 : ℝ)) := ⟨hs, hu.cost⟩
    exact ((h.beam (firm hd) (panel_ok hd).wide low_ok.wide).scale _).trans
      (by ugrow [flash_size hd, r_pos])
  tiny := by
    simp only [lin_smul]
    exact ((Cost.lin_beam (firm hd) low_ok.wide hs (focus_wide hu)).scale _).trans
      (by ugrow [flash_size hd, r_pos, r_lt])
  cap := banded.mono fun b => (beamPack_cap b _ _ _).smul _
  anchor := .of_forall fun hz => by rw [flashSize, hz.2, mul_zero, zero_smul]
  focused := fun _ => ⟨_, hu, .of_forall rfl⟩

lemma launch [Deep] [FocusAPI] {a : Hy Lot} (hw : weak = true) (ha : Sweep a) :
    ∃ q : Hy (Param → Pack), Tune a.K q ∧
      ∀ t : Hy Param, Ev (t ∈ a.K) → Light (a.d t) (q t) := by
  by_cases hc : Ev (cap < 1)
  swap
  · refine ⟨0, .zero, fun t _ => ?_⟩
    change Light _ 0
    exact ⟨.zero, by simp only [lin_zero]; exact Cost.zero,
      .of_forall Cap.zero, .of_forall (fun _ => rfl), fun h => (hc h).elim⟩
  obtain ⟨u, hs, hu⟩ := FocusAPI.focus hw hc ha
  have ht := Tune.of_tracks hs
    (ev_forall.mpr fun t => ev_imp.mpr fun h => (hu t h).echo)
    (ev_forall.mpr fun t => ev_imp.mpr fun h => (hu t h).zero)
  have hc : Ev (ContinuousOn (fun t => flashSize r (a.d t)) a.K) :=
    (ha.steady 0).mono fun h => continuousOn_const.mul h.ramp
  exact ⟨_, ((tune_panel ha).beamPack (tune_base ha) (sound_base ha) low_ok.tune ht).smul hc,
    fun t h => light (ha.spot h).toPost (hu t h) (ht.slick h)⟩

end

/-! ## The last solves, in compact families

`solve_strong`: the regular forcing is identified in advance. Solve
on the smooth scale for the macro addition, to use when constructing
the strong array.

`correct_strong`, `correct_weak`: once we have a suitable patch
through the cap, apply final correction. In strong we require the
patch residual already small. In weak it may still have a regular
piece; we must first solve for a preliminary refinement (including
the focus).
-/

variable {a : Hy Lot}

/-- Background. -/
def base : Hy (Kit → Pack) := fun d => whole (panelField d) d.g

abbrev Floor (a : Hy Lot) :=
  Ground period cap a.K (fun t => (a.d t).g) (fun t => panelField (a.d t))

/-- Regular forcing f (before negation). -/
structure Start (d : Hy Kit) (f : Hy Force) : Prop where
  cap : Ev (Cap cap f.2)
  anchor : Ev (d.zero → f = 0)

structure Promise (d : Hy Kit) (f : Hy Force) (p : Hy Pack) : Prop where
  cap : Ev (Cap cap p.2.1)
  anchor : Ev (d.zero → p = 0)
  lin : Ev (lin (panelField d) (base d) p = -f)

section

variable {f : Hy (Param → Force)}

omit [Zoom] [Depth] in
private lemma source (ht : Tune a.K f)
    (hs : ∀ t : Hy Param, Ev (t ∈ a.K) → Start (a.d t) (f t)) :
    Source period cap a.K (fun t => -f t) where
  cont := ht.neg.cont
  loops := ht.neg.loops
  cap := ev_forall.mpr fun t => ev_imp.mpr fun h => (hs t h).cap.mono fun c => c.neg

omit [Zoom] [Depth] in
private lemma promise {p : Hy (Param → Pack)}
    (hr : Response period cap a.K (fun t => (a.d t).g)
      (fun t => panelField (a.d t)) (fun t => -f t) p)
    {t : Hy Param} (ht : Ev (t ∈ a.K)) (hs : Start (a.d t) (f t)) :
    Promise (a.d t) (f t) (p t) where
  cap := filter_all _ => (¡(hr.cap)) t ¡ht
  anchor := filter_all _ => fun z => (¡(hr.anchor)) t ¡ht (neg_eq_zero.mpr ((¡(hs.anchor)) z))
  lin := filter_all _ => (¡(hr.solves)) t ¡ht

variable [Early] [Slow] [Deep] [MacroAPI]

lemma solve_strong (ha : Floor a) (ht : Tune a.K f)
    (h : ∀ t : Hy Param, Ev (t ∈ a.K) → Start (a.d t) (f t) ∧ Wide subp (f t) r) :
    ∃ p : Hy (Param → Pack), Tune a.K p ∧
      ∀ t : Hy Param, Ev (t ∈ a.K) → Promise (a.d t) (f t) (p t) ∧ Wide subp (p t) r := by
  obtain ⟨p, hr, hb⟩ := MacroAPI.smooth ha (source ht fun t ht => (h t ht).1)
    (fun t ht => (h t ht).2.neg.bounds)
  exact ⟨p, ⟨hr.cont, hr.loops⟩, fun t ht =>
    ⟨promise hr ht (h t ht).1, .wide (hb t ht)⟩⟩

private lemma solve_weak (ha : Floor a) (ht : Tune a.K f)
    (h : ∀ t : Hy Param, Ev (t ∈ a.K) → Start (a.d t) (f t) ∧ RegTarget (f t) (r^2)) :
    ∃ p : Hy (Param → Pack), Tune a.K p ∧
      ∀ t : Hy Param, Ev (t ∈ a.K) → Promise (a.d t) (f t) (p t) ∧ RegControl (p t) (r^2) := by
  obtain ⟨p, hr, hb⟩ := MacroAPI.regular ha (source ht fun t ht => (h t ht).1)
    (fun t ht => (h t ht).2.neg.bound)
  exact ⟨p, ⟨hr.cont, hr.loops⟩, fun t ht =>
    ⟨promise hr ht (h t ht).1, hr.cont.slick ht, hb t ht⟩⟩

end

/-- The pack x charting a patch through the cap is ready for correction,
up to preliminary. -/
structure Prepared (d : Hy Kit) (g : Hy Tensor) (x : Hy Pack) : Prop where
  ready : Solve.Ready period cap d.g g (panelField d) x
  anchor : Ev (d.zero → x = base d)

structure WeakPrepared (d : Hy Kit) (x : Hy Pack) (f : Hy Force) : Prop
    extends Prepared d d.g x where
  weakProfile : WeakProfile period cap d.g (panelField d) x
  start : Start d f
  budget : RegTarget f (r^2)
  error : Target d.g (res (panelField d) x - f) (r ^ (2.5 : ℝ))

/-- Initial station tests after the solve. -/
structure Exact (d : Hy Kit) (G : Hy Tensor) : Prop where
  reg : Ev (Render.Reg cap period G)
  damped : Ev (Damping.Ma (1.0001 / (S : ℝ)) G)
  small : Ev (Placement.Small (b ^ (0.001 : ℝ)) (G - d.g))
  anchor : Ev (d.zero → G = d.g)

private structure Trial (d : Hy Kit) (g : Hy Tensor) (x u : Hy Pack) (ρ : Hy ℝ) : Prop
    extends Prepared d g x where
  zero : Ev (d.zero → u = 0)
  cap : Ev (Cap cap u.2.1)
  control : Control g u (r^2)
  error (n : ℕ) : res (panelField d) (x + u) ≲g[poly, forceG g (tw r n)] ρ

section

variable {g : Hy (Param → Tensor)} {x u : Hy (Param → Pack)} {ρ : Hy ℝ}

private lemma isApprox [Early] [Slow] (ha : Floor a)
    (hr : Ev (ρ ∈ Set.Icc (r^3) (r ^ (1.89 : ℝ))))
    (hg : Tune a.K g) (hx : Tune a.K x) (hu : Tune a.K u)
    (ht : ∀ t : Hy Param, Ev (t ∈ a.K) → Trial (a.d t) (g t) (x t) (u t) ρ) :
    Approx period cap ρ a.K (fun t => (a.d t).g) g (fun t => panelField (a.d t)) x u where
  size := hr
  ground := ha
  ref_cont := hg.cont
  a_cont := hx.cont
  u_cont := hu.cont
  ready h := (ht _ h).ready
  loops := ev_forall.mpr fun _ => ev_imp.mpr fun h => (hu.loop h).and (ht _ h).cap
  prelim h := ((ht _ h).control.trans (by ugrow [r_pos, r_lt])).bound
  error h := (ht _ h).error

private lemma isExact [Gravity.API] {v : Hy (Param → Pack)}
    (hc : Corrects period cap ρ a.K (fun t => (a.d t).g) g (fun t => panelField (a.d t)) x u v)
    {t : Hy Param} (ht : Ev (t ∈ a.K)) (hd : Post (a.d t))
    (h : Trial (a.d t) (g t) (x t) (u t) ρ) :
    Exact (a.d t) (x t + u t + v t).1 where
  reg := filter_all _ => ((¡(hc.returns)) t ¡ht).reg
  damped := filter_all _ => ((¡(hc.returns)) t ¡ht).damped
  small := filter_all _ =>
    let r := (¡(hc.returns)) t ¡ht
    ⟨r.bound, r.w14⟩
  anchor := by
    filter_upwards [h.anchor, h.zero, hc.anchor, ht, (firm hd).good,
      (firm hd).wide.slick.isCd 3] with _ f z b h gd hg hz
    rw [b t h ?_, add_zero, z hz, add_zero, f hz]
    · rfl
    rw [z hz, add_zero, f hz]
    exact res_whole _ gd hg

variable [Early] [Slow] [Deep] [Gravity.API] [CorrectionAPI]

private lemma correct (ha : Sweep a) (hf : Floor a)
    (hr : Ev (ρ ∈ Set.Icc (r^3) (r ^ (1.89 : ℝ))))
    (hg : Tune a.K g) (hx : Tune a.K x) (hu : Tune a.K u)
    (ht : ∀ t : Hy Param, Ev (t ∈ a.K) → Trial (a.d t) (g t) (x t) (u t) ρ) :
    ∃ G : Hy (Param → Tensor), Tune a.K G ∧ ∀ t : Hy Param, Ev (t ∈ a.K) →
      Exact (a.d t) (G t) ∧ Cost far (Test.x (g t)) (G t - (x t + u t).1) ρ := by
  obtain ⟨v, hc⟩ := CorrectionAPI.correct (isApprox hf hr hg hx hu ht)
  have hv : Tune a.K v :=
    ⟨hc.cont, hc.loops.mono fun e t h => (e t h).1⟩
  refine ⟨_, ((hx.add hu).add hv).fst, fun t h =>
    ⟨isExact hc h (ha.spot h).toPost (ht _ h), ?_⟩⟩
  have c : Cost far (Test.control (g t)) (v t) ρ := ⟨hv.slick h, hc.bound h⟩
  exact c.fst.congr (.of_forall (add_sub_cancel_left ..).symm)

lemma correct_strong (ha : Sweep a) (hf : Floor a)
    (hg : Tune a.K g) (hx : Tune a.K x)
    (ht : ∀ t : Hy Param, Ev (t ∈ a.K) → Prepared (a.d t) (g t) (x t) ∧
      Target (g t) (res (panelField (a.d t)) (x t)) (r^2)) :
    ∃ G : Hy (Param → Tensor), Tune a.K G ∧ ∀ t : Hy Param, Ev (t ∈ a.K) →
      Exact (a.d t) (G t) ∧ Cost far (Test.x (g t)) (G t - (x t).1) (r^2) := by
  have tr : ∀ t : Hy Param, Ev (t ∈ a.K) → Trial (a.d t) (g t) (x t) 0 (r^2) :=
    fun t h => ⟨(ht t h).1, .of_forall (fun _ => rfl), .of_forall Cap.zero, .zero,
      by simpa only [add_zero] using! (ht t h).2.bound⟩
  have e : Ev (r^2 ∈ Set.Icc (r^3) (r ^ (1.89 : ℝ))) := by
    simp only [Set.mem_Icc]
    ugrow [r_pos, r_lt]
  simpa only [Pi.zero_apply, add_zero] using correct ha hf e hg hx .zero tr

end

variable [Early] [Slow] [Deep]

omit [Deep] in
/-- Linear residual after accounting for preliminary p+q. -/
private lemma weak_sum {x p q : Hy Pack} {f : Hy Force}
    (hd : Post d) (hx : WeakPrepared d x f) (hp : Promise d f p)
    (hs : Slick p) (hq : Light d q) :
    Target d.g (res (panelField d) x + lin (panelField d) (base d) (p + q)) (r ^ (2.48 : ℝ)) := by
  refine ((hx.error.trans ?_).add (hq.tiny.trans ?_)).congr ?_
  · ugrow [r_pos, r_lt]
  · ugrow [r_pos, r_lt]
  filter_upwards [(panel_ok hd).wide.slick.isCd 2, hs.canAdd, hq.cost.slick.canAdd, hp.lin]
    with _ b cp cq l
  rw [lin_add b cp cq, l, ← add_assoc, sub_eq_add_neg]
  rfl

variable [WeakAPI] [CylAPI]

private lemma weak_trial {x p q : Hy Pack} {f : Hy Force}
    (hd : Post d) (hx : WeakPrepared d x f) (hp : Promise d f p)
    (hr : RegControl p (r^2)) (hq : Light d q) :
    Trial d d.g x (p+q) (r ^ (2.48 : ℝ)) := by
  have hc : Ev (Cap cap (p+q).2.1) := filter_all _ => (¡(hp.cap)).add ¡(hq.cap)
  have hb := (hr.reg_control (firm hd)).add (hq.cost.trans (by ugrow [r_pos, r_lt]))
  refine ⟨hx.toPrepared, ?_, hc, hb, fun n => ?_⟩
  · filter_upwards [hp.anchor, hq.anchor] with _ e f h
    rw [e h, f h, add_zero]
  have h := WeakAPI.compare hx.weakProfile hb.slick hc (hb.mono poly_far).bound n
  exact (force_ok.add h ((weak_sum hd hx hp hr.slick hq).bound n)).congr
    (.of_forall (by intro; rw [← sub_add_eq_sub_sub, ← base, sub_add_cancel]))

/-- How the difference from x is split for optical purposes:
the more regular response, the focus probe and a solver correction. -/
def Split (d : Hy Kit) (w : Hy Tensor) : Prop :=
  ∃ (p c : Hy Tensor) (q : Hy Pack), Ev (w = p + q.1 + c) ∧
    HCost (3/2) p (r^2) ∧ Light d q ∧ Cost far (Test.x d.g) c (r ^ (2.48 : ℝ))

variable [Brief] [Gravity.API] [CorrectionAPI] [FocusAPI] [MacroAPI]

lemma correct_weak {x : Hy (Param → Pack)} {f : Hy (Param → Force)}
    (hw : weak = true) (ha : Sweep a) (hg : Floor a)
    (hx : Tune a.K x) (hf : Tune a.K f)
    (ht : ∀ t : Hy Param, Ev (t ∈ a.K) → WeakPrepared (a.d t) (x t) (f t)) :
    ∃ G : Hy (Param → Tensor), Tune a.K G ∧ ∀ t : Hy Param, Ev (t ∈ a.K) →
      Exact (a.d t) (G t) ∧ Split (a.d t) (G t - (x t).1) := by
  obtain ⟨p, p₁, p₂⟩ := solve_weak hg hf fun t h => ⟨(ht t h).start, (ht t h).budget⟩
  obtain ⟨q, q₁, q₂⟩ := launch hw ha
  have e : Ev (r ^ (2.48 : ℝ) ∈ Set.Icc (r^3) (r ^ (1.89 : ℝ))) := by
    simp only [Set.mem_Icc]
    ugrow [r_pos, r_lt]
  obtain ⟨G, g₁, g₂⟩ := correct ha hg e (tune_base ha) hx (p₁.add q₁) fun t h =>
    weak_trial (ha.spot h).toPost (ht t h) (p₂ t h).1 (p₂ t h).2 (q₂ t h)
  refine ⟨G, g₁, fun t h =>
    ⟨(g₂ t h).1, _, _, _, .of_forall ?_, (p₂ t h).2.fst, q₂ t h, (g₂ t h).2⟩⟩
  intro
  simp only [Prod.fst_add]
  rw [sub_add_eq_sub_sub, add_sub_cancel]

end

/-! ## From correction costs to optical remainders -/

open Optic

variable {β : Budget} {g w : Hy Tensor}

omit [Zoom] [Depth] in
lemma raw_recenter (j : ℤ) (δ : ℝ) (w : Tensor) (x : V 4) :
    Raw δ (recenter j w) x = Raw δ w (dy j x) := by
  funext y
  change w (dy j (x + _)) = w (dy j x + _)
  rw [rad_dy, dy, dy, smul_add, smul_smul, mul_left_comm]

variable [Early]

private lemma boost_ring {x : Hy (V 4)} (hw : Slick w)
    (hb : ∀ n, Boost β n w A) (hx : Ev (x ∈ ringSet)) :
    RawJet β A r w x := by
  have s : Solo β A r w x := by
    refine fun n => ⟨?_, (hb n).sup hx⟩
    filter_upwards [hw.isCd n, hx] with _ hw hx
    refine (hw.contDiffAt (x := x + r • 0) ?_).comp (f := fun z => x + r • z) _ (by fun_prop)
    rw [smul_zero, add_zero]
    exact ring_ne hx
  have lo := hx.mono fun h => h.1
  have hi := hx.mono fun h => h.2
  have h : r * rad x ≲[β] r := by ugrow [lo, hi]
  exact (s.joint.narrow (r_pos.mono ne_of_gt) h).solo

lemma boost_remainder (hw : Slick w)
    (hb : ∀ n (j : Hy ℤ), Boost β n (recenter j w) A) :
    Remainder β A (A * √r) w where
  jet x hx := by
    obtain ⟨j, hj⟩ := ev_exists.mp (hx.mono fun hx => exists_spotSeed_one hx)
    have hy : Ev (dy (-j) x ∈ ringSet) := hj.mono fun h =>
      interior_subset (spot_subset (support_spotSeed (h.trans_ne one_ne_zero)))
    simpa only [RawJet, raw_recenter, dy_dy_neg] using
      boost_ring (hw.recenter j) (fun n => hb n j) hy
  load n j :=
    let ⟨_, c, e, a⟩ := (hb n j).str
    ⟨_, c.and a, e.lrestrict⟩

variable [Slow] [CylAPI]

namespace Cost

lemma x_error (h : Cost β (Test.x g) w A) (hβ : subp ≤ β) (hg : Firm g) :
    Remainder β (A/r) ((A/r) * √r) w := by
  refine boost_remainder h.slick fun n j =>
    (spaces hβ).x_boost hg.metric n ?_ ?_ j
  · simpa using h.slick.isCd (n+2)
  · have b : w ≲g[β, Spaces.X (met g) (tw r ↑(n+2))] A := h.bound (n+2)
    simpa using b

lemma h_error (h : HCost (3/2) w A) :
    Remainder poly (A / √r) ((A / √r) * √r) w :=
  boost_remainder h.slick fun n j =>
    (spaces subp_poly).h_boost n (h.slick.isCd n) (by simpa using h.hb (n+2)) j

lemma strong_error (h : Cost far (Test.x g) w (r^2)) (hg : Firm g) :
    Remainder far r (r ^ (1.5 : ℝ)) w :=
  (h.x_error (subp_poly.trans poly_far) hg).mono (by ugrow [r_pos]) (by ugrow [r_pos])

lemma weak_error [Deep] (h : Cost far (Test.x g) w (r ^ (2.48 : ℝ))) (hg : Firm g) :
    Remainder poly (r ^ (1.47 : ℝ)) (r ^ (1.97 : ℝ)) w :=
  have q : XCost g w (r ^ (2.47 : ℝ)) := h.trade fun _ e => by ugrow [e, r_small, r_pos]
  (q.x_error subp_poly hg).mono (by ugrow [r_pos]) (by ugrow [r_pos])

end Cost

omit [Early] [Slow] [CylAPI] in
lemma remainder_congr {B : Hy ℝ} {v : Hy Tensor} (h : Remainder β A B w)
    (e : Ev (v = w)) : Remainder β A B v where
  jet x hx := (h.jet x hx).congr (e.mono fun f => by dsimp only; rw [f])
  load n := (h.load n).of_le (e.mono fun f => by dsimp only; rw [f]; exact fun _ _ _ => le_rfl)

variable [Bench] {d : Hy Kit}

abbrev LightError (v : Hy Tensor) :=
  Remainder poly (r ^ (1.465 : ℝ)) (r ^ (1.965 : ℝ)) v

abbrev DarkError (v : Hy Tensor) :=
  Remainder poly (r ^ (1.47 : ℝ)) (r ^ (1.97 : ℝ)) v

lemma Light.error {q : Hy Pack} (h : Light d q) (hd : Post d) : LightError q.1 :=
  (h.cost.fst.x_error subp_poly (firm hd)).mono (by ugrow [r_pos]) (by ugrow [r_pos])

variable [Deep]

lemma Split.strip (h : Split d w) (hd : Post d) :
    ∃ q : Hy Pack, Light d q ∧ DarkError (w - q.1) := by
  obtain ⟨p, _, q, e, hp, hq, hc⟩ := h
  have a : DarkError p :=
    hp.h_error.mono (by ugrow [r_pos, r_lt]) (by ugrow [r_pos, r_lt])
  exact ⟨q, hq, remainder_congr (a.add (hc.weak_error (firm hd)))
    (e.mono fun e => by dsimp only at e ⊢; rw [e, add_right_comm, add_sub_cancel_right])⟩

lemma Split.error (h : Split d w) (hd : Post d) : LightError w := by
  obtain ⟨q, hq, h⟩ := h.strip hd
  have a : LightError (w - q.1) :=
    h.mono (by ugrow [r_pos, r_lt]) (by ugrow [r_pos, r_lt])
  simpa only [LightError, sub_add_cancel] using a.add (hq.error hd)

end

/-!
# Macro nonlinear errors and the connection leak

For the pinned seam calculation. Work
jointly in space and variation variables to simultaneously prove the
estimates needed for accuracy and for low lifts.

* Second-order Taylor estimate via chord twice.
* Quadratic error for a macro increment.
* Connection leak on the crown.

For the last error, the connection difference has to retain
concentration rather than just a sup bound. We can afford only the
first-order jet cost of the wave in this factor.
-/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {β : Budget} {A : Hy ℝ}

/-! ## Taylor estimate -/

section

private lemma subSeg {x y : E} {p : E × E} (hp : p ∈ segment ℝ (x,y) (y,y)) :
    segment ℝ p.1 p.2 ⊆ segment ℝ x y := by
  have s : Convex ℝ _ := convex_segment x y
  have hy : y ∈ segment ℝ x y := right_mem_segment ..
  have h := (s.prod s).segment_subset ⟨left_mem_segment .., hy⟩ ⟨hy,hy⟩ hp
  exact s.segment_subset h.1 h.2

lemma taylor_all [CompleteSpace F] {u v : Hy (G → E)} {f : Hy (E → F)} {x : Hy G}
    (hu : AllJetAt β 1 u x) (hv : AllJetAt β A v x) (hA : A ≲[β] 1)
    (hf : ∀ z : Hy E, Ev (z ∈ segment ℝ (u x + v x) (u x)) → AllJetAt β 1 f z) :
    AllJetAt β (A^2) (fun y => taylor f (u y) (v y)) x := by
  have p := (hu.add (hv.mono hA)).prodMk hu
  have d : AllJetAt β A (fun y => (u y + v y, u y) - (u y, u y)) x :=
    (hv.prodMk (AllJetAt.zero (F := E))).congr (.of_forall (.of_forall fun _ =>
      Prod.ext (add_sub_cancel_left ..) (sub_self _)))
  have g := d.comp_sub p (hu.prodMk hu) (h := chord f) (fun z hz =>
    AllJetAt.chord fun _ hw => hf _ (filter_all _ => subSeg ¡hz ¡hw))
  refine ((g.clm_apply hv).mono (by simp only [sq, one_mul]; exact .refl _)).congr ?_
  have hc : Ev (∀ z ∈ segment ℝ (u x + v x) (u x), ContDiffAt ℝ 1 f z) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hz => by simpa using (hf _ hz 1).cd
  filter_upwards [hc, (p 0).cd] with _ h p
  filter_upwards [p.continuousAt.eventually (eventually_chord_apply_sub h)] with y e
  rw [taylor, sub_apply, chord_diag]
  simpa only [add_sub_cancel_left] using congrArg (· - fderiv ℝ f (u y) (v y)) e.symm

end

variable {s : Hy ℝ} {x : Hy (V 4)}

/-- A base in the interior of a region where we are composing,
plus a small step. -/
structure Step (β : Budget) (A s : Hy ℝ) (u v : Hy (Nil E)) (x : Hy (V 4))
    (U : Set E) : Prop where
  coeff : mac ≤ β
  start : Joint β 1 s u x
  inside : Inside U (u 0 x)
  change : Joint β A s v x
  small : A ≺[β] 1

namespace Step

variable {u v : Hy (Nil E)} {U : Set E} (h : Step β A s u v x U)

include h

lemma size : A ≲[β] 1 := by ugrow [h.small]

lemma finish : Joint β 1 s (fun t y => u t y + v t y) x :=
  h.start.add (h.change.mono h.size)

variable [FiniteDimensional ℝ E]

lemma segment (ho : IsOpen U) {y : Hy E} (hy : Ev (y ∈ segment ℝ (u 0 x + v 0 x) (u 0 x))) :
    Inside U y := by
  have e : Ev (‖y - u 0 x‖ ≤ ‖v 0 x‖) := by
    filter_upwards [hy] with _ hy
    rw [← dist_eq_norm]
    exact (convex_closedBall (u 0 x) ‖v 0 x‖).segment_subset
      (by simp [dist_eq_norm]) (by simp) hy
  exact h.inside.near ho (by ugrow [e, h.change.val, h.coeff, h.small])

lemma finish_inside (ho : IsOpen U) : Inside U (u 0 x + v 0 x) :=
  h.segment ho (.of_forall (left_mem_segment ..))

variable {f : E → F} (ho : IsOpen U) (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ f y)

include ho hf

private lemma along (z : Hy E) (hz : Ev (z ∈ _root_.segment ℝ
    (u 0 (x + s • 0) + v 0 (x + s • 0)) (u 0 (x + s • 0)))) :
    AllJetAt β 1 f z :=
  ((h.segment ho (by simpa using hz)).all hf).mono_budget h.coeff

variable [CompleteSpace F]

lemma taylor_joint : Joint β (A^2) s (fun t y => taylor f (u t y) (v t y)) x :=
  taylor_all h.start h.change h.size (h.along ho hf)

lemma diff : Joint β A s (fun t y => f (u t y + v t y) - f (u t y)) x := by
  have e : Joint β A s (fun t y => (u t y + v t y) - u t y) x := by simpa using h.change
  simpa only [one_mul] using! AllJetAt.comp_sub e h.finish h.start (h.along ho hf)

end Step

/-! ## Connection estimates -/

open SmoothBranching.WJ SmoothBranching.EAlg Matrix

lemma joint_action {m n : ℕ} {u : Hy (Nil (Mat m n))} {v : Hy (Nil (V n))}
    {B : Hy ℝ} (hu : Joint β A s u x) (hv : Joint β B s v x) :
    Joint β (A*B) s (fun t y => u t y *ᵥ v t y) x :=
  hu.bilinear mulVecB hv

/-- Conservation quadratic error. The stress input also changes by A. -/
lemma Step.dErr {u v : Hy (Nil (Jet1 (V 10)))} (h : Step β A s u v x cone1)
    {g w : Hy (Nil (V 10))} (hg : Joint β 1 s g x) (hw : Joint β A s w x) :
    Joint β (A^2) s (fun t y => Gravity.dError (u t y) (g t y) (v t y) (w t y)) x := by
  have h₁ := joint_action (h.taylor_joint open1 chr_smooth) hg
  have h₂ := joint_action (h.diff open1 chr_smooth) hw
  refine ((h₁.mono ?_).add (h₂.mono ?_)).congr ?_
  · simp only [mul_one]; exact .refl _
  · simp only [sq]; exact .refl _
  · refine .of_forall (.of_forall fun _ => ?_)
    rw [Gravity.dError, mulVec_add, add_sub_right_comm, taylor, ← sub_mulVec]

/-- As a function of the metric value, the linear map sending gradient
to connection is smooth. -/
private def send (g : V 10) : (Fin 4 → V 10) →L[ℝ] Mat 4 10 :=
  LinearMap.toContinuousLinearMap {
    toFun d := chr (g,d)
    map_add' := chr_add g
    map_smul' := chr_smul g
  }

private lemma send_smooth (g) (hg : g ∈ cone) : ContDiffAt ℝ ∞ send g := by
  have e : send = fun g => fderiv ℝ (fun y => chr (g,y)) 0 :=
    funext fun g => (send g).hasFDerivAt.fderiv.symm
  rw [e]
  exact (chr_smooth _ ⟨hg, trivial⟩).fderiv (g := fun _ => 0) contDiffAt_const (by simp)

private lemma send_eq (g : V 10) (d) : send g d = chr (g,d) := rfl

private lemma joint_apply {L : Hy (Nil (E →L[ℝ] F))} {u : Hy (Nil E)}
    {B : Hy ℝ} (h : Joint β A s L x) (hu : Joint β B s u x) :
    Joint β (A*B) s (fun t y => L t y (u t y)) x :=
  AllJetAt.clm_apply h hu

/-- The metric step alone must be small to avoid leaving the good
region. Its gradient cost B need not be small. -/
private lemma chr_change {u v : Hy (Nil (Jet1 (V 10)))}
    (h : Step β A s (fun t y => (u t y).1) (fun t y => (v t y).1) x cone)
    {B : Hy ℝ} (hu : Joint β 1 s u x) (hv : Joint β B s v x) (he : A ≲[β] B) :
    Joint β B s (fun t y => chr (u t y + v t y) - chr (u t y)) x := by
  have h₁ := joint_apply (h.diff cone_open send_smooth) hu.snd
  have h₂ := joint_apply (h.finish.then_left
    (((h.finish_inside cone_open).all send_smooth).mono_budget h.coeff)) hv.snd
  refine ((h₁.mono ?_).add (h₂.mono ?_)).congr ?_
  · simpa only [mul_one] using he
  · simp only [one_mul]; exact .refl _
  · refine .of_forall (.of_forall fun _ => ?_)
    rw [_root_.sub_apply, sub_add_eq_add_sub, ← map_add, send_eq, send_eq]
    rfl

lemma connection_change {m h : Hy (Nil (V 10))} (hx : Ev (x ≠ 0))
    (hm : Step β A s m h x cone)
    {B : Hy ℝ} (hu : Joint β 1 s (fun t => rj1 (m t)) x)
    (hv : Joint β B s (fun t => rj1 (h t)) x)
    (he : A ≲[β] B)
    (cu : Ev (∀ᶠ t in 𝓝 0, IsCd 1 (m t))) (cv : Ev (∀ᶠ t in 𝓝 0, IsCd 1 (h t))) :
    Joint β B s (fun t => connection (m t + h t) - connection (m t)) x := by
  refine (chr_change ?_ hu hv he).congr ?_
  · exact hm
  filter_upwards [cu, cv, hx] with _ cu cv hx
  filter_upwards [continuousAt_fst.eventually (cu.and cv),
    continuousAt_snd.eventually (eventually_ne_nhds hx)] with _ c hz
  rw [Pi.sub_apply, connection, connection, puncture_eq _ hz, puncture_eq _ hz,
    rj1_linear.add c.1 c.2, Pi.add_apply]

lemma jump_change {g v : Hy (Nil (V 10))} (hx : Ev (x ≠ 0))
    (h : Step β A s (fun t => rj2 (g t)) (fun t => rj2 (v t)) x cone2)
    (cu : Ev (∀ᶠ t in 𝓝 0, IsCd 2 (g t))) (cv : Ev (∀ᶠ t in 𝓝 0, IsCd 2 (v t))) :
    Joint β A s (fun t => jump (g t) (v t)) x := by
  refine (h.diff open2 ein_smooth).congr ?_
  filter_upwards [cu, cv, hx] with _ cu cv hx
  filter_upwards [continuousAt_fst.eventually (cu.and cv),
    continuousAt_snd.eventually (eventually_ne_nhds hx)] with _ c hz
  rw [jump, Pi.sub_apply, grav, grav, puncture_eq _ hz, puncture_eq _ hz,
    rj2_linear.add c.1 c.2, Pi.add_apply]

/-! ## Packs on tilted paths -/

variable [Bench] {z : Hy Circle} {u v : Hy (V 2 → Pack)}

structure DriftPack (z : Hy Circle) (u : Hy (V 2 → Pack)) : Prop where
  met : Drift z (fun t => (u t).1)
  stress : Drift z (fun t => (u t).2.1)
  command : Drift z (fun t => (u t).2.2)

structure SpanPack (β : Budget) (z : Hy Circle) (u : Hy (V 2 → Pack)) (A : Hy ℝ) : Prop where
  met : Span β z (fun t => (u t).1) A
  stress : Span β z (fun t => (u t).2.1) A
  command : Span β z (fun t => (u t).2.2) A

namespace DriftPack

lemma add (hu : DriftPack z u) (hv : DriftPack z v) : DriftPack z (fun t => u t + v t) :=
  ⟨hu.met.add hv.met, hu.stress.add hv.stress, hu.command.add hv.command⟩

lemma twist (hu : DriftPack z u) :
    Ev (LoopTwist period z (fun i => pinPack (some i) u)) :=
  filter_all _ => (¡(hu.met.twist)).prod ((¡(hu.stress.twist)).prod ¡(hu.command.twist))

lemma cd (hu : DriftPack z u) (n : ℕ) : Ev (NilPack n u) :=
  filter_all _ => ⟨¡(hu.met.cd n), ¡(hu.stress.cd n), ¡(hu.command.cd n)⟩

lemma pin_add (hu : DriftPack z u) (hv : DriftPack z v) (σ : Pin) :
    Ev (pinPack σ (fun t => u t + v t) = pinPack σ u + pinPack σ v) :=
  filter_all _ => Prod.ext ¡(hu.met.pin_add hv.met σ)
    (Prod.ext ¡(hu.stress.pin_add hv.stress σ) ¡(hu.command.pin_add hv.command σ))

end DriftPack

namespace SpanPack

lemma const {p : Hy Pack} (hw : Wide β p A) (he : Ev (Loops period p)) :
    SpanPack β z (fun _ => p) A :=
  ⟨.const hw.first (he.mono fun e => e.fst.echo),
    .const hw.second.first (he.mono fun e => e.snd.fst.echo),
    .const hw.second.second (he.mono fun e => e.snd.snd.echo)⟩

lemma drift (hu : SpanPack β z u A) : DriftPack z u :=
  ⟨hu.met.drift, hu.stress.drift, hu.command.drift⟩

lemma wide [Brief] (hu : SpanPack β z u A) (σ : Pin) : Wide β (pinPack σ u) A :=
  (hu.met.wide σ).product ((hu.stress.wide σ).product (hu.command.wide σ))

lemma add (hu : SpanPack β z u A) (hv : SpanPack β z v A) :
    SpanPack β z (fun t => u t + v t) A :=
  ⟨hu.met.add hv.met, hu.stress.add hv.stress, hu.command.add hv.command⟩

lemma trans {B : Hy ℝ} (hu : SpanPack β z u A) (h : A ≲[β] B) :
    SpanPack β z u B :=
  ⟨hu.met.trans h, hu.stress.trans h, hu.command.trans h⟩

end SpanPack

/-! ## Macro input -/

variable [Zoom] [Depth] {d : Hy Kit}

/-- Size budget for macro increments. In the weak case we will take
increment zero; an extra half power here has the benefit of handling
macro and leak errors uniformly. -/
def width : Hy ℝ := if weak then r ^ (1.5 : ℝ) else r

/-- Target residual error scale. -/
def rate : Hy ℝ := width * r

structure Input (z : Hy Circle) (v : Hy (V 2 → Pack)) : Prop where
  span : SpanPack subp z v width
  cap_all : Ev (∀ t, Cap cap (v t).2.1)

lemma width_strong [UIdx] (hw : weak = false) : width = r := by
  unfold width
  simp [hw]

lemma rate_strong [UIdx] (hw : weak = false) : rate = r^2 := by
  rw [rate, width_strong hw, sq]

lemma rate_weak [Early] (hw : weak = true) : rate ≐[poly] r ^ (2.5 : ℝ) := by
  simp only [rate, width, hw, ite_true]
  ugrow [r_pos]

lemma width_r [Early] [Slow] : width ≲ r := by
  cases h : weak <;> simp only [width, h, Bool.false_eq_true, ↓reduceIte] <;> ugrow [r_pos, r_lt]

lemma width_small [Early] [Slow] [Deep] : width ≺[poly] 1 := by
  ugrow [width_r, r_small, poly_far]

lemma width_sq [Early] [Slow] : width ^ 2 ≲[poly] rate := by
  unfold rate; ugrow [width_r]

lemma Input.const {p : Hy Pack} (hw : Wide subp p width)
    (he : Ev (Loops period p)) (hc : Ev (Cap cap p.2.1)) :
    Input z (fun _ => p) :=
  ⟨.const hw he, hc.mono fun e _ => e⟩

protected lemma Input.zero : Input z (fun _ => 0) :=
  .const .zero (.of_forall Loops.zero) (.of_forall Cap.zero)

lemma base_loop (hd : Post d) : Ev (Loops period (base d)) :=
  filter_all _ => whole_loops ((loops_field _).mpr ¡((panel_ok hd).echo))
    ((loops_field _).mpr ¡((g_ok hd).echo))

lemma base_span [Early] (hd : Post d) : SpanPack subp z (fun _ => base d) 1 :=
  .const ((firm hd).whole_wide (panel_ok hd).wide).to_subp (base_loop hd)

lemma base_upper [Brief] (hd : Post d) : Ev (Cap upper (grav d.g)) :=
  filter_all _ => (¡(hd.reg)).vac.mono ((¡band_order).2.2.1.trans (¡band_order).2.2.2).le

namespace Input

lemma plus_cap [Brief] (hv : Input z v) (hd : Post d) :
    Ev (∀ t, Cap cap (base d + v t).2.1) :=
  filter_all _ => fun t =>
    ((¡(base_upper hd)).mono (¡band_order).2.1.le).add ((¡(hv.cap_all)) t)

variable [Early] [Slow]

lemma radial (hv : Input z v) : SpanPack subp z v r := hv.span.trans (by ugrow [width_r])

lemma plus (hv : Input z v) (hd : Post d) :
    SpanPack subp z (fun t => base d + v t) 1 :=
  (base_span hd).add (hv.radial.trans (by ugrow [r_pos, r_lt]))

variable [Deep]

lemma fixed [Brief] (hv : Input z v) (hd : Post d) : Firm (d.g + (v 0).1) :=
  (firm hd).plus_poly hv.radial.met.fixed.to_poly

lemma step1 (hv : Input z v) (hd : Post d) (hx : Ev (x ≠ 0)) :
    Step poly width (rad x) (fun _ => rj1 d.g) (fun t => rj1 (v t).1) x cone1 :=
  ⟨mac_subp.trans subp_poly, (firm hd).wide.jet1.to_subp.to_poly.joint hx,
    (firm hd).inside1 hx,
    (joint_rj1 hx (hv.span.met.joint hx)).mono_budget subp_poly, width_small⟩

lemma step2 (hv : Input z v) (hd : Post d) (hx : Ev (x ≠ 0)) :
    Step poly width (rad x) (fun _ => rj2 d.g) (fun t => rj2 (v t).1) x cone2 :=
  ⟨mac_subp.trans subp_poly, (firm hd).wide.jet2.to_subp.to_poly.joint hx,
    (firm hd).inside2 hx,
    (joint_rj2 hx (hv.span.met.joint hx)).mono_budget subp_poly, width_small⟩

lemma quad₁ (hv : Input z v) (hd : Post d) :
    Span poly z (fun t => (quadratic d.g (v t)).1) rate where
  inc := filter_all _ => Inclined.quad₁ ¡((g_ok hd).inc) ¡(hv.span.met.inc)
  joint hx := joint_puncture hx (((hv.step2 hd hx).taylor_joint open2 ein_smooth).mono width_sq)

lemma quad₂ (hv : Input z v) (hd : Post d) :
    Span poly z (fun t => (quadratic d.g (v t)).2) rate where
  inc := filter_all _ =>
    Inclined.quad₂ ¡((g_ok hd).inc) ¡(hv.span.met.inc) ¡(hv.span.stress.inc)
  joint hx := joint_puncture hx (((hv.step1 hd hx).dErr
    ((firm hd).grav.to_subp.to_poly.joint hx)
    ((hv.span.stress.joint hx).mono_budget subp_poly)).mono width_sq)

variable [Brief]

lemma quad (hv : Input z v) (hd : Post d) (σ : Pin) :
    Wide poly (pinForce σ (fun t => quadratic d.g (v t))) rate :=
  ((hv.quad₁ hd).wide σ).product ((hv.quad₂ hd).wide σ)

lemma excess_joint (hv : Input z v) (hd : Post d) (hx : Ev (x ≠ 0)) :
    Joint poly width (rad x) (fun t => excess veil.cmd (base d + v t)) x := by
  have j := jump_change hx (hv.step2 hd hx)
    ((base_span (z := z) hd).met.drift.near 2) (hv.span.met.drift.near 2)
  have k := (hv.span.stress.joint hx).mono_budget subp_poly
  refine (k.sub (joint_mask (cmd_ok.wide.to_subp.to_poly.solo hx) (fun _ => j))).congr ?_
  filter_upwards [banded, base_upper hd] with _ b h
  exact .of_forall fun _ => congrFun (excess_eq b (panelField d) h _) _

/-- On the crown, if the metric shell has gain r and its first jet
pays a local fee F, then the leak is covered by the residual rate
times the fee. Below cap, the leak vanishes by stress support.
-/
lemma leak_joint (hv : Input z v) (hd : Post d) (hx : Ev (x ≠ 0))
    {h : Hy (Nil (V 10))} (hh : Drift z h) {F : Hy ℝ}
    (hp : Ev (cap ≤ lat x) →
      Joint poly r (r*rad x) h x ∧ Joint poly (r*F) (r*rad x) (fun t => rj1 (h t)) x ∧
      1 ≲[poly] F) :
    Joint poly (rate * F) (r*rad x) (fun t => leak veil.cmd (base d + v t) (h t)) x := by
  by_cases hl : Ev (cap ≤ lat x)
  · obtain ⟨hc, hj, hf⟩ := hp hl
    have e : r*rad x ≲[poly] rad x := by ugrow [r_pos, r_lt]
    have m := (hv.plus hd).met
    have a := (m.joint hx).mono_budget subp_poly
    have b := connection_change hx
      ⟨mac_subp.trans subp_poly, a.narrow (rad_ne hx) e, (hv.fixed hd).inside hx,
        hc, by ugrow [r_small, poly_far]⟩
      ((joint_rj1 hx a).narrow (rad_ne hx) e) hj (by ugrow [hf])
      (m.drift.near 1) (hh.near 1)
    have p := joint_action b ((hv.excess_joint hd hx).narrow (rad_ne hx) e)
    exact p.mono (by unfold rate; ugrow [])
  · refine Joint.zero.congr ?_
    filter_upwards [hx, ev_not.mpr hl, banded, hv.plus_cap hd] with _ hx hl b c
    have s : region cap ∈ 𝓝 x := isOpen_region.mem_nhds ⟨hx, not_le.mp hl⟩
    filter_upwards [continuousAt_snd.eventually s] with p hp
    rw [leak, action, excess_cap b (c p.1) p.2 hp, mulVec_zero]

end Input

/-! ## Lifting nil variations

Here is why the pinned estimates (response to varying the macro input
around p) give the lift hypothesis in the strong case.
-/

private def line (p : V 4 → E) (d : Fin 2 → V 4 → E) : Nil E :=
  fun t x => p x + ∑ j, t j • d j x

private def path (p : Pack) (d : Fin 2 → Pack) (t : V 2) : Pack :=
  (line p.1 (fun i => (d i).1) t, line p.2.1 (fun i => (d i).2.1) t,
    line p.2.2 (fun i => (d i).2.2) t)

omit [Zoom] [Depth] [Bench] in
private lemma path_initial (p : Pack) (d : Fin 2 → Pack) : path p d 0 = p := by
  unfold path line
  simp

omit [Zoom] [Depth] [Bench] in
private lemma pin_path (p : Pack) (d : Fin 2 → Pack) (i : Fin 2) :
    pinPack (some i) (path p d) = d i :=
  Prod.ext (vari_affine ..) (Prod.ext (vari_affine ..) (vari_affine ..))

omit [Zoom] [Depth] in
private lemma span_line {p : Hy (V 4 → E)} {w : Hy (Fin 2 → V 4 → E)}
    (hp : Wide β p A) (hw : ∀ i : Fin 2, Wide β (w i) A)
    (he : Ev (Loops period p)) (ht : Ev (LoopTwist period z w)) :
    Span β z (line p w) A where
  inc := by
    have hz : Ev (∀ i, w i 0 = 0) := eventually_all.mpr fun i => (hw i).at_zero
    filter_upwards [he, ht, hp.at_zero, hz] with _ he ht hp hz
    exact ⟨tilt_affine he.echo ht, fun t => by simp [line, hp, hz]⟩
  joint hx := (hp.joint hx).add (.sum fun i _ =>
    ((Joint.time.apply i).smul ((hw i).joint hx)).mono (by ugrow []))

private lemma path_input {p : Hy Pack} {w : Hy (Fin 2 → Pack)}
    (hp : Wide subp p width) (hw : ∀ i : Fin 2, Wide subp (w i) width)
    (he : Ev (Loops period p)) (ht : Ev (LoopTwist period z w))
    (hc : Ev (Cap cap p.2.1)) (h : Ev (∀ i, Cap cap (w i).2.1)) :
    Input z (path p w) where
  span := {
    met := span_line hp.first (fun i => (hw i).first)
      (he.mono fun e => e.fst) (ht.mono fun e => e.fst)
    stress := span_line hp.second.first (fun i => (hw i).second.first)
      (he.mono fun e => e.snd.fst) (ht.mono fun e => e.snd.fst)
    command := span_line hp.second.second (fun i => (hw i).second.second)
      (he.mono fun e => e.snd.snd) (ht.mono fun e => e.snd.snd)
  }
  cap_all := by
    filter_upwards [hc, h] with _ hc h t x hx
    simp [path, line, hc x hx, show ∀ i, (w i).2.1 x = 0 from fun i => h i x hx]

/-- Estimates for one tilted path over an input. -/
structure Roll (d : Hy Kit) (g : Hy Tensor) (f : Hy Force)
    (z : Hy Circle) (v a : Hy (V 2 → Pack)) : Prop where
  drift : DriftPack z a
  cap_all : Ev (∀ t, Cap cap (a t).2.1)
  speed (i : Fin 2) : Control g (pinPack (some i) a) r
  error (σ : Pin) :
    Target g (defect σ (panelField d) (base d) f v a) rate

variable {g : Hy Tensor} {f : Hy Force} {p a : Hy Pack}

lemma Roll.zero {path' : Hy (V 2 → Pack)}
    (h : Roll d g f z v path') :
    Target g (res (panelField d) (path' 0) - lin (panelField d) (base d) (v 0) - f) rate :=
  h.error none

/-- Variations of the input p can be tried through nil paths; without
altering the value a. -/
def Rolls (d : Hy Kit) (g : Hy Tensor) (f : Hy Force) (p a : Hy Pack) : Prop :=
  ∀ (z : Hy Circle) (v : Hy (V 2 → Pack)), Input z v → (∀ [UIdx], v 0 = p) →
    ∃ path' : Hy (V 2 → Pack), Roll d g f z v path' ∧ Ev (path' 0 = a)

lemma Rolls.zero (h : Rolls d g f p a)
    (hp : Wide subp p width) (he : Ev (Loops period p)) (hc : Ev (Cap cap p.2.1)) :
    Target g (res (panelField d) a - lin (panelField d) (base d) p - f) rate := by
  obtain ⟨_, hr, eq⟩ := h 1 _ (.const hp he hc) (by intro; rfl)
  exact hr.zero.congr (eq.mono fun e => by dsimp only at e ⊢; rw [e])

lemma Rolls.cancel (h : Rolls d g f p a) (hw : weak = false)
    (hp : Wide subp p r) (he : Ev (Loops period p)) (hs : Promise d f p) :
    Target g (res (panelField d) a) (r^2) := by
  have t := h.zero (by simpa only [width, hw, Bool.false_eq_true, ↓reduceIte] using hp) he hs.cap
  simp only [rate, width, hw, Bool.false_eq_true, ↓reduceIte, ← sq] at t
  exact t.congr (hs.lin.mono fun e => by rw [e, sub_neg_eq_add, add_sub_cancel_right])

private lemma speed_error [Early] [Slow] {w : Hy (Fin 2 → Pack)} {path' : Hy (V 2 → Pack)}
    (hw : weak = false) (h : Roll d g f z (path p (r • w)) path') (e : Ev (path' 0 = a))
    (i : Fin 2) :
    Target g (lin (panelField d) a (r⁻¹ • pinPack (some i) path') -
      lin (panelField d) (base d) (w i)) (r ^ (0.001 : ℝ)) := by
  refine (((h.error (some i)).scale r⁻¹).trans ?_).congr ?_
  · simp only [rate, width, hw, Bool.false_eq_true, ↓reduceIte, ← sq]; ugrow [r_pos, r_lt]
  filter_upwards [e, r_pos] with _ e hr
  rw [defect, e, pin_path, Pi.smul_apply, smul_sub, lin_smul, lin_smul,
    inv_smul_smul₀ hr.ne']

lemma Rolls.lifts [Early] [Slow] (h : Rolls d g f p a) (hw : weak = false)
    (hp : Wide subp p r) (he : Ev (Loops period p)) (hc : Ev (Cap cap p.2.1)) :
    Lifts period cap d.g g (panelField d) a := by
  intro z w ht hs hb
  have hi : Input z (path p (r • w)) := by
    apply path_input _ _ he (ht.mono fun h => h.smul _) hc (hs.mono fun h i => (h i).smul _)
    · simpa only [width, hw, Bool.false_eq_true, ↓reduceIte] using hp
    · intro i
      have wide : Wide subp w 1 := .wide (fun n => .of_ball (hb n))
      simpa only [width, hw, Bool.false_eq_true, ↓reduceIte, mul_one] using! (wide.sheet i).scale r
  obtain ⟨y, hr, e⟩ := h _ _ hi (by intro; exact path_initial ..)
  have b (i : Fin 2) : Control g (r⁻¹ • pinPack (some i) y) 1 :=
    ((hr.speed i).scale _).trans (by ugrow [])
  exact ⟨_, slick_two.mpr (fun i => (b i).slick), hr.drift.twist.mono (fun h => h.smul _),
    hr.cap_all.mono (fun h i => (pin_cap (some i) h).smul r⁻¹), fun n i => (b i).bound n,
    fun n i => (speed_error hw hr e i).bound n⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build
