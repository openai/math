module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Kiln
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Pot

/-!
# Integrals through transverse crossings

Auxiliary for estimates of raw primitives on rays (Mm1). Integrating a
cost `W` such as one inverse foreign thickness is cheap, provided that
on tiny intervals a big cost is necessarily localized around one point
(`Spaced`). More singular integrands can be treated if locally we can
subtract an exact derivative.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Branching.Rig.Pulse SmoothBranching.Rig.Pulse SmoothBranching.EAlg Filter
open SmoothBranching.Cyl hiding back
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
  SmoothBranching.FastInstances.Elementwise Topology ContDiff

sb_fix_matrix

open Set intervalIntegral

abbrev Here (t : Hy ℝ) := Ev (0 ≤ t ∧ t ≤ 1)

variable {p : Budget} {W : Hy (ℝ → ℝ)} {u v t A : Hy ℝ}

lemma here0 : Here 0 := .of_forall ⟨le_rfl, zero_le_one⟩
lemma here1 : Here 1 := .of_forall ⟨zero_le_one, le_rfl⟩

/-- Tiny interval. -/
structure Short (p : Budget) (u v : Hy ℝ) : Prop where
  lo : Here u
  hi : Here v
  le : Ev (u ≤ v)
  tiny : v - u ≺[p] 1

lemma Short.mem (s : Short p u v) (ht : Ev (t ∈ Icc u v)) : Here t := by
  filter_upwards [s.lo, s.hi, ht] with _ hu hv h using ⟨hu.1.trans h.1, h.2.trans hv.2⟩

lemma Short.near (s : Short p u v) {z : Hy ℝ} (ht : Ev (t ∈ Icc u v)) (hz : Ev (z ∈ Icc u v)) :
    t - z ≺[p] 1 := by
  have h : Ev (|t - z| ≤ v - u) := (ht.and hz).mono fun h => abs_sub_le_iff.mpr
    ⟨sub_le_sub h.1.2 h.2.1, sub_le_sub h.2.2 h.1.1⟩
  ugrow [h, s.tiny]

structure Gap (p : Budget) (W : Hy (ℝ → ℝ)) : Prop where
  one {t : Hy ℝ} : Here t → Ev (1 ≤ W t)
  gap {u v : Hy ℝ} : Here u → Here v → (u - v ≺[p] 1) → u - v ≲[p] (W u)⁻¹ + (W v)⁻¹

lemma gap_const (p : Budget) : Gap p (fun _ => 1) :=
  ⟨fun _ => .of_forall le_rfl, fun _ _ h => by ugrow [h]⟩

/-- Upgrade estimates on tiny intervals to global ones by a
first-failure argument. The gap is used to pick a cheap intermediate
endpoint. -/
lemma Gap.patch (w : Gap p W) (g : Hy (ℝ → ℝ → ℝ)) (ha : Ev (0 < A))
    (hn : Ev (0 ≤ g 0 1))
    (tri : Ev (∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → g 0 y ≤ g 0 x + g x y))
    (short : ∀ {x y : Hy ℝ}, Short p x y → g x y ≲[p] A * (W x + W y)) :
    g 0 1 ≲[p] A * (W 0 + W 1) := by
  by_contra fail
  let B : Hy ℝ := √√√(g 0 1 / (A * (W 0 + W 1)))
  let bad : Hy (ℝ → Prop) := fun t => A * (B * (W 0 + W t) + B ^ 4 * t) < g 0 t
  have w0 := w.one here0
  have bh : Ev (0 < B) ∧ 1 ≺[p] B := by
    unfold B; ugrow [fail, w0, w.one here1, ha, hn]
  have b1 : Ev (bad 1) := by
    unfold bad B; ugrow [fail, w0, w.one here1, ha, hn]

  -- A first bad point (to within B⁻¹).
  have et : Ev (∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ bad t ∧
      ∀ u ∈ Icc (0 : ℝ) 1, B⁻¹ ≤ t - u → ¬bad u) := by
    filter_upwards [b1, bh.1] with _ b1 bp
    let S := {u : ℝ | u ∈ Icc 0 1 ∧ bad u}
    have ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, b1⟩
    obtain ⟨t, h, e⟩ := exists_lt_of_csInf_lt ne ((lt_add_iff_pos_right _).mpr (inv_pos.mpr bp))
    refine ⟨t, h.1, h.2, fun u hu g bu => ?_⟩
    have : sInf S ≤ u := csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨hu, bu⟩
    linarith
  obtain ⟨t, ht⟩ := ev_exists.mp et
  have it : Ev (0 ≤ t ∧ t ≤ 1) := ht.mono And.left
  have wt := w.one it
  have bt : Ev (bad t) := ht.mono (·.2.1)
  have ot : 1 ≲[p] t := by
    by_contra h
    have e := short (x := 0) (y := t) ⟨here0, it, it.mono And.left, by ugrow [h]⟩
    unfold bad at bt
    change False; ugrow [e, ha, bh, it, wt, w0, bt]

  -- Any point a couple steps (B⁻¹) earlier has to have very
  -- expensive W; otherwise triangle forces failure there too.
  have earlier (c : ℝ) (hc : 1 ≤ c) :
      Here (t - c * B⁻¹) ∧ (W (t - c * B⁻¹))⁻¹ ≺[p] B⁻¹ := by
    let x : Hy ℝ := t - c * B⁻¹
    have e : Ev (t - x = c * B⁻¹ ∧ 1 ≤ c) := .of_forall ⟨sub_sub_cancel .., hc⟩
    have e' : Ev (B⁻¹ ≤ t - x) := (e.and bh.1).mono fun h => h.1.1.symm ▸
      le_mul_of_one_le_left (inv_pos.mpr h.2).le h.1.2
    have ix : Here x := by unfold Here; ugrow [it, ot, bh, e]
    have s : Short p x t := ⟨ix, it, by ugrow [bh, e], by ugrow [bh, e]⟩
    have k : Ev (A * (B * W t + B ^ 4 * (t - x)) ≤ g x t + A * B * W x) := by
      filter_upwards [ht, ix, s.le, e', tri] with _ ht ix le ee tri
      have bx := ht.2.2 x ix ee
      have bt := ht.2.1
      unfold bad at bx bt
      linarith only [bx, bt, tri x t ix.1 le ht.1.2]
    exact ⟨ix, by ugrow [k, ha, bh, e', short s, w.one ix, wt]⟩
  have e := earlier 1 le_rfl
  have f := earlier 2 (by norm_num)
  have d : Ev ((t - 1 * B⁻¹) - (t - 2 * B⁻¹) = B⁻¹) := .of_forall (by intro; ring)
  change False; ugrow [d, e.2, f.2, bh, w.gap e.1 f.1 (by ugrow [d, bh])]

lemma Here.ev (h : Here t) : Ev (0 ≤ t ∧ t ≤ 1) := h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
section
variable
  {f : Hy (ℝ → E)}

lemma Gap.integral (w : Gap p W) (ha : Ev (0 < A))
    (cf : Ev (ContinuousOn f (Icc 0 1)))
    (h : ∀ {u v : Hy ℝ}, Short p u v → ‖∫ t in u..v, f t‖ ≲[p] A * (W u + W v)) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ≲[p] A * (W 0 + W 1) := by
  refine w.patch (fun u v => ‖∫ t in u..v, f t‖) ha (.of_forall (norm_nonneg _)) ?_ h
  filter_upwards [cf] with _ cf
  intro x y hx le hy
  have i : ∀ u v, u ≤ v → 0 ≤ u → v ≤ 1 →
      IntervalIntegrable f MeasureTheory.volume u v := by
    intro u v uv hu hv
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le uv]; exact cf.mono (Icc_subset_Icc hu hv)
  rw [← integral_add_adjacent_intervals (i _ _ hx le_rfl (le.trans hy)) (i _ _ le hx hy)]
  apply norm_add_le

section
variable [Zoom] [Depth]

/-- Spacing of spikes. W need not be continuous or measurable. -/
structure Spaced (p : Budget) (W : Hy (ℝ → ℝ)) : Prop extends Gap p W where
  upper {t : Hy ℝ} : Here t → W t ≲[p] r⁻¹

variable [Early] [Slow]

namespace Spaced

variable (w : Spaced p W)
include w

omit [Slow] in
/-- A point of maximal cost up to budget. -/
lemma summit (s : Short p u v) :
    ∃ m : Hy ℝ, Ev (m ∈ Icc u v) ∧ ∀ {t : Hy ℝ}, Ev (t ∈ Icc u v) →
      (W t ≲[p] W m) ∧ t - m ≲[p] (W t)⁻¹ := by
  have one : Ev (∀ t ∈ Icc u v, 1 ≤ W t) := ev_forall.mpr fun _ =>
    ev_imp.mpr fun ht => w.one (s.mem ht)
  have e : Ev (∃ m ∈ Icc u v, ∀ t ∈ Icc u v, (W m)⁻¹ ≤ (W t)⁻¹ + r) := by
    filter_upwards [s.le, one, r_pos] with _ le one rp
    let D := (fun t => (W t)⁻¹) '' Icc u v
    have b : BddBelow D := ⟨0, by
      rintro _ ⟨t, h, rfl⟩
      exact inv_nonneg.mpr (zero_le_one.trans (one t h))⟩
    obtain ⟨_, ⟨m, hm, rfl⟩, e⟩ := exists_lt_of_csInf_lt (show D.Nonempty from
      (nonempty_Icc.mpr le).image _) ((lt_add_iff_pos_right _).mpr rp)
    exact ⟨m, hm, fun t ht => e.le.trans (by gcongr; exact csInf_le b ⟨t, ht, rfl⟩)⟩
  obtain ⟨m, e⟩ := ev_exists.mp e
  obtain ⟨hm, e⟩ := ev_and.mp e
  refine ⟨m, hm, fun {t} ht => ?_⟩
  have i := s.mem ht; have j := s.mem hm
  ugrow [ev_imp.mp (ev_forall.mp e t) ht, w.one i, w.one j, w.gap i j (s.near ht hm), w.upper i, r_pos]

lemma short (sp : subp ≤ p) (s : Short p u v) (ha : Ev (0 ≤ A))
    (h : ∀ {t : Hy ℝ}, Ev (t ∈ Icc u v) → ‖f t‖ ≲[p] A * W t) :
    ‖∫ t in u..v, f t‖ ≲[p] A := by
  obtain ⟨m, hm, k⟩ := w.summit s
  -- arsinh majorant
  let g : Hy (ℝ → ℝ) := fun t => (√(1 + ((t - m) / r) ^ 2))⁻¹ * (1 / r)
  obtain ⟨C, hC, L⟩ := p.uniform (fun t => t ∈ Icc u v) (fun t => ‖f t‖) (fun t => A * g t)
    (fun t ht => by
      unfold g
      ugrow [h ht, k ht, w.one (s.mem ht), w.upper (s.mem ht), r_pos])
  have val : Ev (‖∫ t in u..v, f t‖ ≤
      C * A * (Real.arsinh ((v - m) / r) - Real.arsinh ((u - m) / r))) := by
    filter_upwards [L.2, s.le, r_pos, ha] with _ L le rp ap
    have d (t : ℝ) : HasDerivAt (fun t => Real.arsinh ((t - m) / r)) (g t) t :=
      (Real.hasDerivAt_arsinh _).comp t (((hasDerivAt_id' t).sub_const m).div_const r)
    have c : Continuous g := by unfold g; fun_prop (disch := intros; positivity)
    rw [← integral_eq_sub_of_hasDerivAt (fun t _ => d t) (c.intervalIntegrable _ _),
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le le (.of_forall fun t ht => ?_)
      ((continuous_const.mul c).intervalIntegrable ..)
    have gn : 0 ≤ g t := by unfold g; positivity
    simpa only [abs_norm, abs_of_nonneg (mul_nonneg ap gn), ← mul_assoc] using
      L t (Ioc_subset_Icc_self ht)
  have val₁ := arsinh_cost (t := v - m) (by ugrow [s.hi.ev, (s.mem hm).ev])
  have val₂ := arsinh_cost (t := u - m) (by ugrow [s.lo.ev, (s.mem hm).ev])
  ugrow [sp, val₁, val₂, hC, val]

lemma integral (sp : subp ≤ p) (ha : Ev (0 < A)) (cf : Ev (ContinuousOn f (Icc 0 1)))
    (h : ∀ {t : Hy ℝ}, Here t → ‖f t‖ ≲[p] A * W t) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ≲[p] A := by
  have e := (gap_const p).integral ha cf fun s => by
    ugrow [w.short sp s (ha.mono le_of_lt) (fun ht => h (s.mem ht))]
  ugrow [e]

/-- Bound a more singular integral locally by subtracting a total
derivative. Combine with `Gap.integral`. -/
lemma corrected [CompleteSpace E] (sp : subp ≤ p) (s : Short p u v)
    (ha : Ev (0 < A)) (cf : Ev (ContinuousOn f (Icc 0 1)))
    (g k : Hy (ℝ → E))
    (ck : Ev (ContinuousOn k (Icc 0 1)))
    (dg : Ev (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (k t) t))
    (hg : ∀ {t : Hy ℝ}, Here t → ‖g t‖ ≲[p] A * W t)
    (h : ∀ {t : Hy ℝ}, Ev (t ∈ Icc u v) → ‖f t - k t‖ ≲[p] A * W t) :
    ‖∫ t in u..v, f t‖ ≲[p] A * (W u + W v) := by
  have b := w.short sp s (f := fun t => f t - k t) (ha.mono le_of_lt) h
  have e : Ev ((∫ t in u..v, f t) = (∫ t in u..v, f t - k t) + (g v - g u)) := by
    filter_upwards [cf, ck, dg, s.lo, s.hi, s.le] with _ cf ck dg hu hv le
    have i : uIcc u v ⊆ Icc (0 : ℝ) 1 := by rw [uIcc_of_le le]; exact Icc_subset_Icc hu.1 hv.2
    have j := (ck.mono i).intervalIntegrable (μ := MeasureTheory.volume)
    rw [integral_sub (cf.mono i).intervalIntegrable j,
      integral_eq_sub_of_hasDerivAt (fun t ht => dg t (i ht)) j, sub_add_cancel]
  vgrow [b, e, hg s.lo, hg s.hi, w.one s.lo, w.one s.hi]

end Spaced

end

end
/-! ## Differentiating in parameters -/

open MeasureTheory (volume)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def jar (F : Y × ℝ → E) (y : Y) := ∫ t in (0 : ℝ)..1, F (y, t)

abbrev hessian (G : Y → E) := fderiv ℝ (fderiv ℝ G)

lemma clm_test {L : Hy (Y →L[ℝ] E)}
    (h : ∀ v : Hy Y, Ev (‖v‖ ≤ 1) → ‖L v‖ ≲[p] A) :
    ‖L‖ ≲[p] A := by
  obtain ⟨C, c, pos, k⟩ := p.uniform (fun v => ‖v‖ ≤ 1) (fun v => ‖L v‖) (fun _ => A) h
  have e : Ev (‖L‖ ≤ C * |A|) := (k.and pos).mono fun h =>
    ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg h.2.le (abs_nonneg _)) fun v hv =>
      (le_abs_self _).trans (h.1 v hv.le)
  ugrow [e, c]

section
variable {F : Y × ℝ → E} {y : Y}

lemma d_cd {G : Y → E} (h : ContDiffAt ℝ 2 G y) : ContDiffAt ℝ 1 (fderiv ℝ G) y :=
  h.fderiv_right le_rfl

lemma d_apply {G : Y → E} (h : ContDiffAt ℝ 2 G y) (u v : Y) :
    fderiv ℝ (fun x => fderiv ℝ G x v) y u = hessian G y u v := by
  rw [fderiv_clm_apply ((d_cd h).differentiableAt (by simp)) (differentiableAt_const v)]
  simp [hessian]

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma jar_set (F : Y × ℝ → E) : jar F = fun y => ∫ t in Icc (0 : ℝ) 1, F (y, t) := by
  funext y
  simp only [jar, MeasureTheory.integral_Icc_eq_integral_Ioc, integral_of_le zero_le_one]

lemma jar_cd {n : ℕ∞ω} (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n F (y, t)) (hn : n ≠ ω) :
    ContDiffAt ℝ n (jar F) y := by
  rw [jar_set]
  exact contDiffAt_setIntegral_compact isCompact_Icc h hn

lemma jar_d (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 F (y, t)) (v : Y) :
    fderiv ℝ (jar F) y v = jar (fun p => fderiv ℝ F p (v, 0)) y := by
  rw [jar_set, jar_set,
    (hasFDerivAt_setIntegral_compact (f := fun z t => F (z, t)) isCompact_Icc h).fderiv,
    ContinuousLinearMap.integral_apply]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have d := ((h t ht).differentiableAt (by simp)).hasFDerivAt.comp (f := fun z => (z, t)) y
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))
    exact congrArg (fun L : Y →L[ℝ] E => L v) d.fderiv
  · refine ContinuousOn.integrableOn_compact isCompact_Icc fun t ht => ?_
    have c : ContDiffAt ℝ 0 (fun u => fderiv ℝ (fun z => F (z, u)) y) t :=
      ContDiffAt.fderiv ((h t ht).comp (t, y) (contDiffAt_snd.prodMk contDiffAt_fst))
        contDiffAt_const le_rfl
    exact c.continuousAt.continuousWithinAt

lemma jar_dd (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 F (y, t)) (u v : Y) :
    hessian (jar F) y u v = jar (fun p => hessian F p (u, 0) (v, 0)) y := by
  have hc : ∀ᶠ z in 𝓝 y, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 F (z, t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      ((h t ht).of_le (by decide)).eventually (by decide)
  have e : (fun z => fderiv ℝ (jar F) z v) =ᶠ[𝓝 y] jar (fun p => fderiv ℝ F p (v, 0)) :=
    hc.mono fun _ hz => jar_d hz v
  rw [← d_apply (jar_cd h (by decide)), e.fderiv_eq,
    jar_d (fun t ht => (d_cd (h t ht)).clm_apply contDiffAt_const), jar_set, jar_set]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => d_apply (h t ht) _ _

end

structure Well (F : Hy (Y × ℝ → E)) (y : Hy Y) : Prop where
  cd (n : ℕ) {t : Hy ℝ} : Here t → Ev (ContDiffAt ℝ n F (y, t))

namespace Well

variable {F : Hy (Y × ℝ → E)} {y : Hy Y} (j : Well F y)
include j

lemma fiber (n : ℕ) : Ev (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n F (y, t)) :=
  ev_forall.mpr fun _ => ev_imp.mpr (j.cd n)

lemma c2 : Ev (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 F (y, t)) := by
  simpa using j.fiber 2

lemma cont : Ev (ContinuousOn (fun t => F (y, t)) (Icc 0 1)) :=
  j.c2.mono fun h t ht =>
    ((h t ht).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma smooth (n : ℕ) : Ev (ContDiffAt ℝ n (jar F) y) :=
  (j.fiber n).mono fun h => jar_cd h (by simp)

lemma c1 (u : Hy (Y × ℝ)) :
    Ev (ContinuousOn (fun t => fderiv ℝ F (y, t) u) (Icc 0 1)) :=
  j.c2.mono fun h t ht => (((d_cd (h t ht)).clm_apply contDiffAt_const).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma ch (u v : Hy (Y × ℝ)) :
    Ev (ContinuousOn (fun t => hessian F (y, t) u v) (Icc 0 1)) :=
  j.c2.mono fun h t ht => (((((d_cd (h t ht)).fderiv_right (m := 0) le_rfl).clm_apply contDiffAt_const
    ).clm_apply contDiffAt_const).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma time (u : Hy (Y × ℝ)) : Ev (∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun z => fderiv ℝ F (y, z) u) (hessian F (y, t) (0, 1) u) t) := by
  filter_upwards [j.c2] with _ h
  intro t ht
  rw [← d_apply (h t ht)]
  have dy : HasDerivAt (fun z => (y, z)) (0, 1) t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id' t)
  exact (((d_cd (h t ht)).clm_apply contDiffAt_const).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t dy

lemma h2
    (h : ∀ u v : Hy Y, Ev (‖u‖ ≤ 1) → Ev (‖v‖ ≤ 1) →
      ‖jar (fun p => hessian F p (u, 0) (v, 0)) y‖ ≲[p] A) :
    ‖hessian (jar F) y‖ ≲[p] A := by
  refine clm_test fun u hu => clm_test fun v hv => ?_
  vgrow [j.c2.mono (fun h => jar_dd h u v), h u v hu hv]

variable [Zoom] [Depth] [Early] [Slow]

lemma grad (w : Spaced p W) (sp : subp ≤ p) (ha : Ev (0 < A))
    (h : ∀ {t : Hy ℝ}, Here t → ∀ v : Hy Y, Ev (‖v‖ ≤ 1) →
      ‖fderiv ℝ F (y, t) (v, 0)‖ ≲[p] A * W t) :
    ‖fderiv ℝ (jar F) y‖ ≲[p] A := by
  refine clm_test fun v hv => ?_
  have e : Ev (fderiv ℝ (jar F) y v = ∫ t in (0 : ℝ)..1, fderiv ℝ F (y, t) (v, 0)) :=
    j.c2.mono fun h => jar_d (fun t ht => (h t ht).of_le (by decide)) v
  vgrow [e, w.integral sp ha (j.c1 (v, 0)) (fun ht => h ht v hv)]

lemma hess (w : Spaced p W) (sp : subp ≤ p) (ha : Ev (0 < A))
    (h : ∀ {t : Hy ℝ}, Here t → ∀ u v : Hy Y, Ev (‖u‖ ≤ 1) → Ev (‖v‖ ≤ 1) →
      ‖hessian F (y, t) (u, 0) (v, 0)‖ ≲[p] A * W t) :
    ‖hessian (jar F) y‖ ≲[p] A :=
  j.h2 fun u v hu hv => w.integral sp ha (j.ch (u, 0) (v, 0)) fun ht => h ht u v hu hv

/-- Singular version. Locally a tangential direction can be obtained
by adding a cheaper ray direction `(0,a)`. This gives integration by
parts with a boundary cost. -/
lemma transverse [CompleteSpace E] (w : Spaced p W) (sp : subp ≤ p) (ha : Ev (0 < A))
    (g : ∀ {t : Hy ℝ}, Here t → ∀ v : Hy Y, Ev (‖v‖ ≤ 1) →
      ‖fderiv ℝ F (y, t) (v, 0)‖ ≲[p] A * W t)
    (tan : ∀ {m : Hy ℝ}, Here m → ∀ u v : Hy Y, Ev (‖u‖ ≤ 1) → Ev (‖v‖ ≤ 1) →
      ∃ a : Hy ℝ, a ≲[p] 1 ∧ ∀ {t : Hy ℝ}, Here t → (t - m ≺[p] 1) →
        (W t ≲[p] W m) → (t - m ≲[p] (W t)⁻¹) →
        ‖hessian F (y, t) (u, a) (v, 0)‖ ≲[p] A * W t) :
    ‖hessian (jar F) y‖ ≲[p] A * (W 0 + W 1) := by
  refine j.h2 fun u v hu hv => w.toGap.integral ha (j.ch (u, 0) (v, 0)) fun {x z} s => ?_
  obtain ⟨m, hm, max⟩ := w.summit s
  obtain ⟨a, small, k⟩ := tan (s.mem hm) u v hu hv
  refine w.corrected sp s ha (j.ch (u, 0) (v, 0))
    (fun t => (-a) • fderiv ℝ F (y, t) (v, 0)) (fun t => (-a) • hessian F (y, t) (0, 1) (v, 0))
    ((j.ch (0, 1) (v, 0)).mono fun h => continuousOn_const.smul h)
    ((j.time (v, 0)).mono fun h t ht => (h t ht).const_smul _)
    (fun ht => by vgrow [small, g ht v hv]) ?_
  intro t ht
  have e : Ev (hessian F (y, t) (u, 0) (v, 0) - (-a) • hessian F (y, t) (0, 1) (v, 0) =
      hessian F (y, t) (u, a) (v, 0)) := .of_forall (by
        intro; rw [show (u, a) = (u, 0) - (-a) • (0, 1) by ext <;> simp, map_sub, map_smul]; rfl)
  vgrow [e, k (s.mem ht) (s.near ht hm) (max ht).1 (max ht).2]

end Well

/-! ## Low-order calculus for estimates of the integrand -/

variable {F G : Hy (Y → E)} {y : Hy Y} {s B C : Hy ℝ}

/-- First two derivative costs. -/
structure Price (p : Budget) (A B : Hy ℝ) (F : Hy (Y → E)) (y : Hy Y) : Prop where
  cd : Ev (ContDiffAt ℝ 2 F y)
  grad : ‖fderiv ℝ F y‖ ≲[p] A
  hess : ‖hessian F y‖ ≲[p] B

namespace Price

lemma congr (g : Price p A B G y) (e : Ev (F =ᶠ[𝓝 y] G)) : Price p A B F y :=
  ⟨(g.cd.and e).mono fun h => h.1.congr_of_eventuallyEq h.2,
    by vgrow [e.mono (·.fderiv_eq (𝕜 := ℝ)), g.grad],
    by vgrow [e.mono (fun h => (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)), g.hess]⟩

lemma add (f : Price p A B F y) (g : Price p A B G y) :
    Price p A B (F + G) y := by
  have e : Ev (fderiv ℝ (F + G) =ᶠ[𝓝 y] fderiv ℝ F + fderiv ℝ G) := by
    filter_upwards [f.cd, g.cd] with _ f g
    filter_upwards [f.eventually (by decide), g.eventually (by decide)] with z f g
    exact fderiv_add (f.differentiableAt (by decide)) (g.differentiableAt (by decide))
  have v : Ev (fderiv ℝ (F + G) y = fderiv ℝ F y + fderiv ℝ G y) := e.mono fun h => h.self_of_nhds
  have h : Ev (hessian (F + G) y = hessian F y + hessian G y) := by
    filter_upwards [e, f.cd, g.cd] with _ e f g
    exact e.fderiv_eq.trans (fderiv_add ((d_cd f).differentiableAt (by simp))
      ((d_cd g).differentiableAt (by simp)))
  exact ⟨(f.cd.and g.cd).mono fun h => h.1.add h.2,
    by vgrow [v, f.grad, g.grad], by vgrow [h, f.hess, g.hess]⟩

private lemma slice₁ {F : Y × ℝ → E} {y : Y} {t : ℝ} (h : DifferentiableAt ℝ F (y, t)) (v : Y) :
    fderiv ℝ F (y, t) (v, 0) = fderiv ℝ (fun z => F (z, t)) y v :=
  congrArg (fun L : Y →L[ℝ] E => L v) (h.hasFDerivAt.comp (f := fun z => (z, t)) y
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))).fderiv.symm

private lemma slice₂ {F : Y × ℝ → E} {y : Y} {t : ℝ}
    (h : ContDiffAt ℝ 2 F (y, t)) (u v : Y) :
    hessian F (y, t) (u, 0) (v, 0) = hessian (fun z => F (z, t)) y u v := by
  have i : ContDiffAt ℝ 2 (fun z => (z, t)) y := by fun_prop
  have w : (fun z => fderiv ℝ F (z, t) (v, 0)) =ᶠ[𝓝 y]
      fun z => fderiv ℝ (fun p => F (p, t)) z v :=
    (i.continuousAt.eventually (h.eventually (by decide))).mono fun _ h =>
      slice₁ (h.differentiableAt (by decide)) _
  rw [← d_apply h, slice₁ (((d_cd h).clm_apply contDiffAt_const).differentiableAt (by simp)),
    w.fderiv_eq]
  exact d_apply (h.comp y i) _ _

lemma slope {F : Hy (Y × ℝ → E)} (f : Price p A B (fun z => F (z, t)) y)
    (c : Ev (ContDiffAt ℝ 2 F (y, t))) (v : Hy Y) (hv : Ev (‖v‖ ≤ 1)) :
    ‖fderiv ℝ F (y, t) (v, 0)‖ ≲[p] A := by
  vgrow [c.mono (fun h => slice₁ (h.differentiableAt (by decide)) v), hv, f.grad]

lemma bend {F : Hy (Y × ℝ → E)} (f : Price p A B (fun z => F (z, t)) y)
    (c : Ev (ContDiffAt ℝ 2 F (y, t))) (u v : Hy Y)
    (hu : Ev (‖u‖ ≤ 1)) (hv : Ev (‖v‖ ≤ 1)) :
    ‖hessian F (y, t) (u, 0) (v, 0)‖ ≲[p] B := by
  vgrow [c.mono (fun h => slice₂ h u v), hu, hv, f.hess]

end Price

/-- Like `Solo` with general domain. -/
abbrev Band (p : Budget) (A s : Hy ℝ) (F : Hy (Y → E)) (y : Hy Y) :=
  AllJetAt p A (fun z => F (y + s • z)) 0

namespace Band
open scoped SmoothBranching.Ultra.JGrow

variable (f : Band p A s F y)
include f

lemma val : ‖F y‖ ≲[p] A := by
  simpa only [smul_zero, add_zero] using AllJetAt.val f

lemma cd (hs : Ev (0 < s)) (n : ℕ) : Ev (ContDiffAt ℝ n F y) := by
  filter_upwards [(f n).cd, hs] with _ f hs
  have a : ContDiffAt ℝ n (fun z => s⁻¹ • (z - y)) y := by fun_prop
  rw [← show s⁻¹ • (y - y) = 0 by simp] at f
  simpa only [Function.comp_def, smul_inv_smul₀ hs.ne', add_sub_cancel] using f.comp y a

lemma mono (h : A ≲[p] B) : Band p B s F y := AllJetAt.mono f h

lemma narrow (hs : Ev (0 < s)) (ht : t ≲[p] s) : Band p A t F y := by
  have i : AllJetAt p 1 (fun z : Y => s⁻¹ • t • z) 0 := by jgrow [ht]
  exact (all_comp f i (.of_forall (by simp))).congr (hs.mono fun h =>
    .of_forall fun _ => by simp only [smul_inv_smul₀ h.ne'])

omit f in
private lemma d_s (s : ℝ) (F : Y → E) (y z : Y) :
    fderiv ℝ (fun z => F (y + s • z)) z = s • fderiv ℝ F (y + s • z) := by
  rw [fderiv_comp_smul (f := fun z => F (y + z)), fderiv_comp_add_left]

lemma derivative (hs : Ev (0 < s)) : Band p (A / s) s (fderiv ℝ F) y :=
  (((AllJetAt.fderiv f).const_smul (.refl s⁻¹)).mono (by ugrow [])).congr
    (hs.mono fun h => .of_forall fun _ => by dsimp only; rw [d_s, inv_smul_smul₀ h.ne'])

lemma price (hs : Ev (0 < s)) (hb : A / s ≲[p] B) (hc : A / s ^ 2 ≲[p] C) :
    Price p B C F y :=
  ⟨by simpa using f.cd hs 2, by ugrow [(f.derivative hs).val, hb],
    by ugrow [((f.derivative hs).derivative hs).val, hc, hs]⟩

lemma revise (hv : ‖F y‖ ≲[p] C)
    (d : Band p B s (fderiv ℝ F) y) (h : s * B ≲[p] C) :
    Band p C s F y := by
  have k : AllJetAt p C (fderiv ℝ (fun z => F (y + s • z))) 0 := by
    simp only [show ∀ (s : ℝ) (F : Y → E) (y : Y),
      fderiv ℝ (fun z => F (y + s • z)) = _ from fun s F y => funext (d_s s F y)]
    exact ((AllJetAt.const_smul d) (.refl _)).mono h
  intro n
  exact (JetAt.of_hasFDerivAt (k n) (by simpa using hv)
    ((all_diff f).mono fun h => h.mono fun _ g => g.hasFDerivAt)).of_le (.of_forall (Nat.le_succ _))

lemma sharpen (hs : Ev (0 < s)) (ht : t ≲[p] s)
    (hv : ‖F y‖ ≲[p] B)
    (h : A * t / s ≲[p] B) :
    Band p B t F y :=
  (f.narrow hs ht).revise hv ((f.derivative hs).narrow hs ht) (by ugrow [h])

lemma sharpen₂ (hs : Ev (0 < s)) (ht : t ≲[p] s) (ne : Ev (0 < t))
    (hv : ‖F y‖ ≲[p] B) (hd : ‖fderiv ℝ F y‖ * t ≲[p] B)
    (h : A * (t / s) ^ 2 ≲[p] B) :
    Band p B t F y :=
  (f.narrow hs ht).revise hv ((f.derivative hs).sharpen (B := B / t) hs ht
    (by ugrow [hd, ne]) (by ugrow [h, ne])) (by ugrow [])

end Band

/-- Mixed Hessian estimate with one tangential direction. Write
`F(y) = K(L(y))`, effectively using the foreign label divided by
thickness `s` as a coordinate of `L`. Any cheap direction for L
at a point remains cheap to thickness precision (in jets). -/
lemma mixed {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hs : Ev (0 < s)) (hs' : s ≲[p] 1)
    (L : Hy (Y → Z)) (K : Hy (Z → E))
    (l : Band p s⁻¹ 1 L y) (hl : ‖L y‖ ≲[p] 1) (k : AllJetAt p 1 K (L y))
    (hf : Ev (F =ᶠ[𝓝 y] K ∘ L)) (u v : Hy Y) (hu : ‖u‖ ≲[p] 1) (hv : ‖v‖ ≲[p] 1)
    (d : ‖fderiv ℝ L y u‖ ≲[p] 1) :
    ‖hessian F y u v‖ ≲[p] s⁻¹ := by
  have one : Ev (0 < (1 : ℝ)) := .of_forall one_pos
  have c : Ev (ContDiffAt ℝ 2 L y ∧ ContDiffAt ℝ 2 K (L y)) := by
    simpa using (l.cd one 2).and (k 2).cd
  have cf : Ev (ContDiffAt ℝ 2 F y) :=
    (c.and hf).mono fun h => (h.1.2.comp y h.1.1).congr_of_eventuallyEq h.2
  have j := l.sharpen one hs' hl (by ugrow [])
  have b : Band p s⁻¹ 1 (fun z => fderiv ℝ L z u) y :=
    ((l.derivative one).clm_apply_const hu).mono (by ugrow [])
  have g : Band p 1 s (fun z => fderiv ℝ F z u) y := by
    refine (((all_comp k.fderiv j (.of_forall (by simp))).clm_apply
      (b.sharpen one hs' d (by ugrow []))).mono (by ugrow [])).congr ?_
    filter_upwards [c, hf] with _ c hf
    have e : ∀ᶠ x in 𝓝 y, fderiv ℝ F x u = fderiv ℝ K (L x) (fderiv ℝ L x u) := by
      filter_upwards [c.1.eventually (by decide), c.1.continuousAt.eventually
        (c.2.eventually (by decide)), hf.fderiv (𝕜 := ℝ)] with x l k eq
      rw [eq, fderiv_comp x (k.differentiableAt (by decide)) (l.differentiableAt (by decide))]
      rfl
    have t : Tendsto (fun z => y + s • z) (𝓝 0) (𝓝 y) := by
      simpa using (show Continuous (fun z => y + s • z) by fun_prop).tendsto 0
    exact t.eventually e
  have e : Ev (hessian F y u v = fderiv ℝ (fun z => fderiv ℝ F z u) y v) :=
    cf.mono fun h => (h.isSymmSndFDerivAt (by simp) u v).trans (d_apply h _ _).symm
  vgrow [e, (g.derivative hs).val, hv]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Pot
