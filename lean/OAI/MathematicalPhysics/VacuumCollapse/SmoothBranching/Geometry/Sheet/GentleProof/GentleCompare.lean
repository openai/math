module

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof.GentleRegions

/-!
# Late comparisons

Continuing the argument of `Peak`, now with actual windows, starts, and
rolling comparisons of `Regions`.

* Weak comparison:
  - Separation by terminal angle or fast decay bound.
  - Lower bound on final spatial variation.
* Strong comparison:
  - Upper bounds for derivatives.
  - C¹ bounds with fast decay on difference between ray and companion
    estimated from terminal angle.
  - Upper and lower frequency. Full Jacobi bound, via momentum-normalized
    variation (an excessive growing component would be radial, but radial
    has controlled size upon propagation). Gap lower bound.

The results here don't yet give the full label conclusions, but contain
the core estimates. For example `Start.projection` constructs a candidate
mate for a ray in the initial model, via pulling back terminal angle at
infinite age. `Start.guess_link` constructs mated variations too; there
is at most one linked pair (mate + linear map into variations there).

Also includes some further calculus of joint first-jet limits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open Bichar _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Separation -/

variable {h : Hy Sheet} {g : Hy Met} {c : Hy Corr}
    {τ s T : Hy ℝ} {A : View h g c τ} {s₀ : ℝ}
    {w : Hy (ℝ → ℝ)}
    {e f : Hy Phase} {e₀ f₀ : Phase}

section

structure Separated (h : Hy Sheet) (c : Hy Corr) (w : Hy (ℝ → ℝ))
    (T : Hy ℝ) (a b : Hy Phase) : Prop where
  large : Near atTop (w T * ‖dir a - dir b‖)
  ratio : ∀ ε > (0 : ℝ),
    Ev (‖(h.corrected c).defect T a - (h.corrected c).defect T b‖ <
      ε * ‖dir a - dir b‖)

lemma Sep_detect {z : Hy (ℝ → Phase)} {p : Hy ℝ} (hp : Peak s T w z p)
    (B : View h g c p) (hw : Pace w p B.ξ)
    {a : Hy ℝ} {v : Phase} (hv : Near (𝓝 v) (a • z p)) (hv' : v ≠ 0)
    {u : ℝ} (hu : Near (𝓝 u) (T-p))
    {d : V 3} (hd : Near (𝓝 d) (a • (dir e - dir f))) (hne : d ≠ 0)
    (ho : Near (𝓝 0) (a • ((h.corrected c).defect T e - (h.corrected c).defect T f))) :
    Separated h c w T e f := by
  obtain ⟨_, hr, hrn⟩ := hw.ratio _ hu
  refine ⟨hp.transmit hv hv' hrn hr hd hne, fun ε hε => ?_⟩
  filter_upwards [ho.norm.ev_lt ((Near.const ε).mul hd.norm)
    (by rw [norm_zero]; exact mul_pos hε (norm_pos_iff.mpr hne))] with i hi
  rw [norm_smul, norm_smul, mul_left_comm ε] at hi
  exact lt_of_mul_lt_mul_left hi (norm_nonneg _)

end

variable [RayAPI] [BasinAPI] [WedgeAPI]

namespace Start
variable (S : Start A s s₀ e e₀)
include S

/-- Comparing two approaching rays at unlimited age. Either
their separation has the fast decay, or they are strongly
distinguishable by terminal angle. -/
lemma sep (Sf : Start A s s₀ f f₀)
    (hw : Usable A s w) (ht : Late s T) :
    Control s T w (fun t => run g c s e t - run g c s f t) ∨
    Separated h c w T (run g c s e T) (run g c s f T) := by
  refine or_iff_not_imp_left.mpr fun hc => ?_
  obtain ⟨p, hp⟩ := choose_peak hc ht.le hw.weight
    ((S.all_fine.and Sf.all_fine).mono fun h _ hm =>
      (h.1 _ hm.2).cont.sub (h.2 _ hm.2).cont)
    (by
      intro t hm u hu
      have hn := S.time.add hu
      have hl := hn.le S.time (Ev.mono hm fun h => h.2)
      exact ⟨_, (S.early hn hl).sub (Sf.early hn hl)⟩)
  obtain ⟨B, hw⟩ := hw.around p
  obtain ⟨y, hy, hn⟩ := S.focus_run hp.late B
  obtain ⟨y', hy', hn'⟩ := Sf.focus_run hp.late B
  by_cases he : y = y'
  · -- Blow up the difference.
    subst y'
    obtain ⟨v, hv, hvn⟩ := hp.unit
    obtain ⟨hh, u, hu⟩ := hp.line B.label hy hvn
      (fun u => S.carry_diff hp.late hy hn Sf hn' hvn (near_offset p u)) hv hw.toShape
    have h₁ := S.carry hp.late hy hn hu
    have h₂ := Sf.carry hp.late hy hn' hu
    have hd := S.carry_diff hp.late hy hn Sf hn' hvn hu
    have hh' := hy.hor hh u
    have hony := hy.push u
    refine Sep_detect hp B hw hvn hv hu
      (blow (cd_dir hony.ne).tendsCAt h₁ h₂ hd)
      (fun hz => hy.survives hh hv u (hony.detect hh' hz)) ?_
    unfold Horiz at hh'
    rw [← hh']
    exact blow (tends_defect B.win.tracks hu hony.ne) h₁ h₂ hd
  · -- Distinct points on the graph.
    obtain ⟨u, hu⟩ := hp.chord B.label hy hy'
      (fun u => (S.carry hp.late hy hn (near_offset p u)).sub
        (Sf.carry hp.late hy' hn' (near_offset p u))) he hw.toShape
    have h₁ := S.carry hp.late hy hn hu
    have h₂ := Sf.carry hp.late hy' hn' hu
    have on₁ := hy.push u
    have on₂ := hy'.push u
    refine Sep_detect hp B hw (a := 1) (v := y - y') ?_ (sub_ne_zero.mpr he) hu
      (d := dir (pRay B.G 0 y u) - dir (pRay B.G 0 y' u)) ?_ ?_ ?_
    · simpa only [one_smul] using hn.sub hn'
    · simpa only [one_smul] using (near_dir h₁ on₁.ne).sub (near_dir h₂ on₂.ne)
    · intro he'
      apply he
      rw [← hy.back u, ← hy'.back u, on₁.eq, on₂.eq, sub_eq_zero.mp he']
    · simpa only [one_smul, on₁.defect, on₂.defect, sub_zero] using
        (near_defect B.win.tracks hu on₁.ne h₁).sub (near_defect B.win.tracks hu on₂.ne h₂)

omit [BasinAPI] [WedgeAPI] [RayAPI] in
lemma parallel (Sf : Start A s s₀ f f₀)
    (hw : Usable A s w) (ht : Late s T)
    (hc : Control s T w (fun t => run g c s e t - run g c s f t)) :
    Parallel A.G A.ξ s₀ e₀ f₀ := by
  refine hc.quick ht hw.weight hw.pace.ahead (fun L hL => ?_)
  have hn : NearTime τ (s₀-L) (s-L) := by
    simp only [sub_eq_add_neg]
    exact S.time.offset _
  have hl := sub_le_self s₀ hL
  exact (S.early hn hl).sub (Sf.early hn hl)

/-- If terminal angle matches, control is automatic. -/
lemma control (Sf : Start A s s₀ f f₀)
    (hw : Usable A s w) (ht : Late s T)
    (he : Ev (dir (run g c s e T) = dir (run g c s f T))) :
    Control s T w (fun t => run g c s e t - run g c s f t) := by
  refine (S.sep Sf hw ht).resolve_right fun h => ?_
  obtain ⟨_, he, h⟩ := (he.and (h.large.ev (eventually_gt_atTop 0))).exists
  rw [he, sub_self, norm_zero, mul_zero] at h
  exact lt_irrefl _ h

end Start

/-- Finite-age projection, as a phase at the initial time. -/
def guess (h : Sheet) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :=
  h.phase s (h.project g s e t)

section
omit [WedgeAPI] [BasinAPI]
variable {h : Sheet} {g : Met} {s t : ℝ} {e : Phase}

omit [RayAPI] in
lemma dir_guess (hv : h.Valid g) : dir (guess h g s e t) = h.project g s e t :=
  (hv.angle_phase ..).trans (angle_eq (rad_step ..))

lemma guess_tracks (hv : h.Valid g) :
    pRay g s (guess h g s e t) t = h.phase t (dir (pRay g s e t)) := by
  rw [guess, project, hv.invariant, hv.raw.step_inv _ (rad_angle _)]
  rfl

lemma guess_matches (hv : h.Valid g) :
    dir (pRay g s e t) = dir (pRay g s (guess h g s e t) t) := by
  rw [guess_tracks hv, dir, dir, hv.angle_phase]
  exact (angle_eq (rad_angle _)).symm

lemma cd_guess (hv : h.Valid g) (ht : Lives g s e t) (hne : (pRay g s e t).1 ≠ 0) :
    ContDiffAt ℝ 1 (fun f => guess h g s f t) e := by
  have ha := (cd_dir hne).comp e (cd_p ht)
  have hb := (hv.raw.cd_step t (rad_dir (pRay g s e t)) s).comp e
    (contDiffAt_const.prodMk (ha.prodMk contDiffAt_const))
  exact (hv.raw.reg_one.phase s (rad_step h g t (dir (pRay g s e t)) s)).comp e
    (g := fun q => h.phase q.1 q.2) (f := fun f => (s, h.project g s f t))
    (contDiffAt_const.prodMk hb)
end

namespace Start
variable (S : Start A s s₀ e e₀)
include S

lemma projection (hw : Usable A s w) (ht : Late s T) :
    (∃ f₀, Mate A.H A.G A.ξ s₀ e₀ f₀ ∧ Start A s s₀ (guess h g s e T) f₀) ∧
    Control s T w (fun t => run g c s e t - run g c s (guess h g s e T) t) := by
  obtain ⟨f₀, hf, Sf⟩ := S.match_on (f := guess h g s e T)
    (S.valid.mono fun hv => on_phase hv ..)
  have hc := S.control Sf hw ht (S.valid.mono fun hv => guess_matches hv)
  exact ⟨⟨_, ⟨hf, S.parallel Sf hw ht hc⟩, Sf⟩, hc⟩

/-- In particular, `project` is close to the tracking angle in the model. -/
lemma project_near (ht : Late s T)
    (hm : Mate A.H A.G A.ξ s₀ e₀ f₀) :
    Near (𝓝 (dir f₀)) (h.project g s e T) := by
  obtain ⟨f₁, hf₁, Sf⟩ := (S.projection S.usable ht).1
  obtain rfl := hm.unique A.label hf₁
  exact (near_dir Sf.phase hm.on.ne).congr (S.valid.mono fun hv => dir_guess hv)

end Start

/-! ## Variation -/

omit [RayAPI] [BasinAPI] [WedgeAPI] in
lemma On.fst_ne {h : Sheet} {g : Met} {s : ℝ} {e v : Phase}
    (he : On h g s e) (hv : Horiz h s e v) (hne : v ≠ 0) : v.1 ≠ 0 := by
  intro hz
  apply hne
  apply he.detect hv
  unfold dir
  rw [chain (differentiableAt_fst)
    ((contDiffAt_angle (k := 1) he.ne).differentiableAt one_ne_zero), fderiv_fst]
  change fderiv ℝ angle e.1 v.1 = 0
  rw [hz, map_zero]

omit [RayAPI] [BasinAPI] [WedgeAPI] in
lemma Fine.fst {g : Met} {c : Corr} {s t : ℝ} {e : Phase} (ht : Fine g c s e t) (v : Phase) :
    (phaseD (run g c) s e t v).1 = (phaseD (ray g) s e t v).1 :=
  congrArg (fun A => A v)
    ((phaseD_deriv ht.cd).fst.unique (phaseD_deriv ht.lives.cd1).fst)

namespace Start

variable (S : Start A s s₀ e e₀)
    {v : Hy Phase} {v₀ : Phase}
    (hv : Near (𝓝 (fderiv ℝ normed e₀ v₀)) (fderiv ℝ (coat c s) e v))
include S hv

omit [BasinAPI] in
lemma peakD (hw : Weight s w) (ht : Late s T)
    (hn : ¬ Control s T w (fun t => phaseD (run g c) s e t v)) :
    ∃ p, Peak s T w (fun t => phaseD (run g c) s e t v) p := by
  refine choose_peak hn ht.le hw (S.all_fine.mono fun h _ hm => (h _ hm.2).contD _) ?_
  intro t hm u hu
  exact ⟨_, S.earlyD hv (S.time.add hu) (Ev.mono hm fun h => h.2)⟩

lemma grows (hw : Usable A s w) (ht : Late s T)
    (hne : ¬ Quick (0.001*A.ξ) (fun L => phaseD (pRay A.G) s₀ e₀ (s₀-L) v₀)) :
    Near atTop (w T * ‖(phaseD (Bichar.ray g) s e T v).1‖) := by
  have hn : ¬ Control s T w (fun t => phaseD (run g c) s e t v) := by
    intro hc
    apply hne
    apply hc.quick ht hw.weight hw.pace.ahead
    intro L hL
    simp only [sub_eq_add_neg]
    exact S.earlyD hv (S.time.offset _)
      (.of_forall (add_le_of_nonpos_right (neg_nonpos.mpr hL)))
  obtain ⟨p, hp⟩ := S.peakD hv hw.weight ht hn
  obtain ⟨B, hb⟩ := hw.around p
  obtain ⟨y, hy, hy₀⟩ := S.focus_run hp.late B
  obtain ⟨z, hz, hz₀⟩ := hp.unit
  obtain ⟨hh, u, hu⟩ := hp.line B.label hy hz₀
    (fun u => S.carryD hp.late hy hy₀ hz₀ (near_offset p u)) hz hb.toShape
  obtain ⟨r, hr, hrn⟩ := hb.ratio _ hu
  refine hp.transmit hz₀ hz hrn hr ?_ ((hy.push u).fst_ne (hy.hor hh u) (hy.survives hh hz u))
  refine (S.carryD hp.late hy hy₀ hz₀ hu).fst.congr ?_
  filter_upwards [S.fine ht.le] with i hi
  rw [← hi.fst]
  rfl

lemma slow_upper (ht : Late s T) {b : ℝ}
    (hf : ∀ p : Hy ℝ, ∃ B : View h g c p, b ≤ -(0.001*B.ξ)) :
    Control s T (rise b s) (fun t => phaseD (run g c) s e t v) := by
  by_contra hn
  obtain ⟨p, hp⟩ := S.peakD hv (rise_weight ..) ht hn
  obtain ⟨B, hb⟩ := hf p
  obtain ⟨y, hy, hy₀⟩ := S.focus_run hp.late B
  obtain ⟨z, hz, hz₀⟩ := hp.unit
  exact hz (hp.negative B.label hy hz₀
    (fun u => S.carryD hp.late hy hy₀ hz₀ (near_offset p u))
    (rise_back _ _ (by linarith only [hb, B.label.gentle.pos])) (rise_back _ _ hb))

end Start

/-! ## Strong windows -/

structure Rich (A : View h g Corr.unit τ) : Prop where
  full {s₀ t₀ : ℝ} {e₀ : Phase} {s t : Hy ℝ} :
    Through A.G A.U s₀ e₀ t₀ → NearTime τ s₀ s → NearTime τ t₀ t →
    TendsCAt 1 uf (fun _ f => ray g s f t) (fun f => ray A.G s₀ f t₀) e₀
  higher {y : Phase} {u : ℝ} {t : Hy ℝ} :
    On A.H A.G 0 y → Near (𝓝 u) (t-τ) →
    TendsCAt 2 uf (fun _ f => pRay g τ f t) (fun f => pRay A.G 0 f u) y

structure Strong (A : View h g Corr.unit τ) : Prop where
  rich : Rich A
  all : ∀ p : Hy ℝ, ∃ B : View h g Corr.unit p, B.ξ = A.ξ ∧ Rich B

section
omit [RayAPI] [BasinAPI] [WedgeAPI]

lemma Strong.usable {A : View h g Corr.unit τ} (H : Strong A) (s : Hy ℝ) {b : ℝ}
    (lo : 0.001*A.ξ ≤ b) (hi : b ≤ 0.89*A.ξ) :
    Usable A s (rise b s) := by
  refine ⟨rise_weight .., rise_pace _ _ lo hi, fun p => ?_⟩
  obtain ⟨B, hB, _⟩ := H.all p
  exact ⟨B, hB.symm ▸ rise_pace _ _ lo hi⟩

variable {E : Type*} [NormedAddCommGroup E] {d v z : Hy (ℝ → E)} {p t : Hy ℝ} {b : ℝ}

lemma Control.small (hc : Control s T (rise b s) d)
    (hm : Mid s T p) (hl : Late s p) (hb : 0 < b) :
    Near (𝓝 0) (d p) := by
  have hw : Near atTop (rise b s p) :=
    Real.tendsto_exp_atTop.comp
      ((show Near atTop (s-p) from hl).tendsto.const_mul_atTop hb)
  obtain ⟨C, _, hc⟩ := hc
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hw.tendsto)
  filter_upwards [hc, hm] with i hc hm
  exact (le_div_iff₀' (Real.exp_pos _)).mpr (hc _ hm)

lemma Peak.error (hp : Peak s T (rise b s) z p) {b₁ b₂ : ℝ}
    (hd : Control s T (rise b₁ s) d) (hv : Control s T (rise b₂ s) v) (he : b₁ + b₂ = b)
    (hm : Mid s T t) {u : ℝ} (hu : Near (𝓝 u) (t-p)) :
    Near (𝓝 0) (‖‖z p‖⁻¹‖ * ‖d t‖ * ‖v t‖) := by
  have hw : Near atTop (rise b s t * ‖z p‖) := by
    have hr : Near (𝓝 (Real.exp (-b*u))) (Real.exp (-b*(t-p))) :=
      ((Near.const (-b)).mul hu).tendsto.rexp
    refine (hp.large.tendsto.atTop_mul_pos (Real.exp_pos _) hr.tendsto).congr' ?_
    filter_upwards with i
    rw [mul_right_comm]
    unfold rise
    rw [← Real.exp_add]
    ring_nf
  obtain ⟨C, hC, hd⟩ := hd
  obtain ⟨D, _, hv⟩ := hv
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_
    ((tendsto_const_nhds (x := C*D)).div_atTop hw.tendsto)
  filter_upwards [hd, hv, hm, hp.pos] with i hd hv hm hp
  specialize hd _ hm
  specialize hv _ hm
  unfold rise at *
  rw [le_div_iff₀ (mul_pos (Real.exp_pos _) hp), ← he, add_mul, Real.exp_add,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  convert mul_le_mul hd hv (by positivity) hC.le using 1
  field_simp

end

namespace Start
variable {A : View h g Corr.unit τ} (S : Start A s s₀ e e₀)
    {v w : Hy Phase} {v₀ w₀ : Phase}
include S

omit [RayAPI] [BasinAPI] [WedgeAPI] in
lemma seed (hv : Near (𝓝 v₀) v) :
    Near (𝓝 (fderiv ℝ normed e₀ v₀)) (fderiv ℝ normed e v) :=
  (S.phase.map_nhds ((cd_normed (n := 1) (S.through le_rfl).lives.start.2).continuousAt_fderiv
    one_ne_zero)).clm_apply hv

lemma tame (H : Strong A) (hv : Near (𝓝 v₀) v) (ht : Late s T) :
    Control s T (rise (-(0.05*A.ξ)) s) (fun t => phaseD (pRay g) s e t v) := by
  refine S.slow_upper (S.seed hv) ht (fun p => ?_)
  obtain ⟨B, hB, _⟩ := H.all p
  exact ⟨B, by rw [hB]; linarith only [A.label.gentle.pos]⟩

/-- Matching terminal angle and its variation implies decay of
both differences — of the phases and their variations. -/
lemma controlD (Sf : Start A s s₀ f f₀) (H : Strong A) (ht : Late s T)
    (hv : Near (𝓝 v₀) v) (hw : Near (𝓝 w₀) w)
    (he : Ev (dir (pRay g s e T) = dir (pRay g s f T)))
    (hD : Ev (fderiv ℝ dir (pRay g s e T) (phaseD (pRay g) s e T v) =
      fderiv ℝ dir (pRay g s f T) (phaseD (pRay g) s f T w))) :
    Control s T (rise (0.8*A.ξ) s)
      (fun t => phaseD (pRay g) s e t v - phaseD (pRay g) s f t w) := by
  have hξ := A.label.gentle.pos
  have hd : Control s T (rise (0.85*A.ξ) s) (fun t => pRay g s e t - pRay g s f t) :=
    S.control Sf (H.usable s (by linarith only [hξ]) (by linarith only [hξ])) ht he
  have hupper := S.tame H hv ht
  by_contra hc
  obtain ⟨p, hp⟩ := choose_peak hc ht.le (rise_weight ..)
    ((S.all_fine.and Sf.all_fine).mono fun h _ hm =>
      ((h.1 _ hm.2).contD _).sub ((h.2 _ hm.2).contD _))
    (by
      intro t hm u hu
      have hn := S.time.add hu
      have hl := Ev.mono hm fun h => h.2
      exact ⟨_, (S.earlyD (S.seed hv) hn hl).sub (Sf.earlyD (Sf.seed hw) hn hl)⟩)
  obtain ⟨B, hB, hrich⟩ := H.all p
  have hpace : Pace (rise (0.8*A.ξ) s) p B.ξ := by
    rw [hB]
    exact rise_pace _ _ (by linarith only [hξ]) (by linarith only [hξ])
  obtain ⟨y, hy, hfn⟩ := Sf.focus hp.late B
  have hn : Near (𝓝 y) (pRay g s e p) :=
    (near_sub_zero hfn).mp (hd.small hp.mid hp.late (by positivity))
  let a : Hy ℝ := ‖phaseD (pRay g) s e p v - phaseD (pRay g) s f p w‖⁻¹
  obtain ⟨z, hz, hz₀⟩ := hp.unit
  have hab : 0.85*A.ξ + -(0.05*A.ξ) = 0.8*A.ξ := by ring
  have carry {u : ℝ} {t : Hy ℝ} (hu : Near (𝓝 u) (t-p)) :
      Near (𝓝 (phaseD (pRay B.G) 0 y u z))
        (a • (phaseD (pRay g) s e t v - phaseD (pRay g) s f t w)) := by
    have herr := hp.error hd hupper hab hp.mid (NearTime.center p)
    refine (blowD (hrich.higher hy hu) hn hfn hz₀ herr).congr ?_
    have hl := hp.late.offset hu
    filter_upwards [S.lives hp.late.le, S.lives hl.le, Sf.lives hp.late.le, Sf.lives hl.le]
      with i ha hb hfa hfb
    rw [← p_trans ha hb, ← p_trans hfa hfb]
    rfl
  obtain ⟨hh, u, hu⟩ := hp.line B.label hy hz₀
    (fun u => carry (near_offset p u)) hz hpace.toShape
  have hon := hy.push u
  apply hy.survives hh hz u
  apply hon.detect (hy.hor hh u)
  have h₁ : Near (𝓝 (pRay B.G 0 y u)) (pRay g s e T) := S.carry hp.late hy hn hu
  have h₂ : Near (𝓝 (pRay B.G 0 y u)) (pRay g s f T) := Sf.carry hp.late hy hfn hu
  have herr := hp.error hd hupper hab ht.to hu
  have last := blowD (f := dir) (a := a)
    (cd_dir hon.ne).tendsCAt h₁ h₂ (carry hu) herr
  exact last.eq_of_const (hD.mono fun h => by rw [h, sub_self, smul_zero])

end Start

section
omit [BasinAPI] [WedgeAPI]
variable {h : Sheet} {g : Met} {s t : ℝ} {e : Phase}

lemma guessD (hv : h.Valid g) (ht : Lives g s e t)
    (hne : (pRay g s e t).1 ≠ 0) (v : Phase) :
    let f := guess h g s e t
    let w := phaseD (guess h g) s e t v
    Horiz h s f w ∧
      fderiv ℝ dir (pRay g s e t) (phaseD (pRay g) s e t v) =
        fderiv ℝ dir (pRay g s f t) (phaseD (pRay g) s f t w) := by
  have hd := (cd_guess hv ht hne).differentiableAt one_ne_zero
  have hon : On h g s (guess h g s e t) := on_phase hv ..
  refine ⟨(d_exact (k := fun _ => 0) hd hon.diff_defect
    (Eventually.of_forall fun _ => hv.defect_phase ..) v).trans (by simp), ?_⟩
  unfold phaseD
  rw [← chain (diff_p ht) (diff_dir hne),
    ← chain (diff_p (hon.lives t)) (diff_dir (hon.push t).ne)]
  exact (d_exact (g := fun f => dir (pRay g s f t)) (k := fun e => dir (pRay g s e t))
    hd ((diff_dir (hon.push t).ne).comp _ (f := fun f => pRay g s f t) (diff_p (hon.lives t)))
    (Eventually.of_forall fun _ => (guess_matches hv).symm) v).symm

omit [RayAPI] in
lemma Mate.zero {ξ : ℝ} {f : Phase} (hm : Mate h g ξ s e f) :
    MateD h g ξ s e f 0 0 :=
  ⟨hm, map_zero _, 1, one_pos, Eventually.of_forall fun _ => by simp [Real.exp_nonneg]⟩

end

section
omit [BasinAPI] [WedgeAPI] [RayAPI]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Hy (E →L[ℝ] F)}

lemma exists_D (h : ∀ (v : Hy E) (w : F), Near (𝓝 0) v → Near (𝓝 w) (D v) → w = 0) :
    ∃ B, Near (𝓝 B) D := by
  by_contra hn
  have hinf : Near atTop ‖D‖ := near_atTop.mpr fun _ => by
    by_contra hh
    exact hn (exists_near_of_norm_le ((ev_not.mpr hh).mono fun h => le_of_not_ge h))
  obtain ⟨B, hB, hnear⟩ := extract_unit (hinf.ev (eventually_gt_atTop 0))
  have hz : Near (𝓝 0) ‖D‖⁻¹ := tendsto_inv_atTop_zero.comp hinf.tendsto
  refine hB (ContinuousLinearMap.ext fun v => h (‖D‖⁻¹ • v) _ ?_ ?_)
  · simpa only [zero_smul] using hz.smul (.const v)
  · simpa only [map_smul] using! hnear.clm_apply (.const v)

lemma near_D {B : E →L[ℝ] F}
    (h : ∀ (v : Hy E) (v₀ : E), Near (𝓝 v₀) v → Near (𝓝 (B v₀)) (D v)) :
    Near (𝓝 B) D := by
  obtain ⟨A, ha⟩ := exists_D fun v _ hv hw => (hw.unique (h v _ hv)).trans (map_zero B)
  obtain rfl : A = B := A.ext fun v => (ha.clm_apply (.const v)).unique (h _ _ (.const v))
  exact ha

end

structure Link (h : Sheet) (g : Met) (ξ s : ℝ) (e f : Phase) (D : Phase →L[ℝ] Phase) : Prop where
  mate : Mate h g ξ s e f
  deriv (v : Phase) : MateD h g ξ s e f v (D v)

omit [BasinAPI] [WedgeAPI] in
lemma Link.unique {h : Sheet} {g : Met} {P ξ s : ℝ} {e f f' : Phase} {D D' : Phase →L[ℝ] Phase}
    (hl : Link h g ξ s e f D) (H : h.Labeling g P ξ)
    (hl' : Link h g ξ s e f' D') : f = f' ∧ D = D' := by
  obtain rfl := hl.mate.unique H hl'.mate
  exact ⟨rfl, D.ext fun v => (hl.deriv v).unique H (hl'.deriv v)⟩

namespace Start
variable {A : View h g Corr.unit τ} (S : Start A s s₀ e e₀)
    (H : Strong A) (ht : Late s T)
include S

omit [BasinAPI] in
lemma regular_guess (ht : Late s T) :
    Ev (ContDiffAt ℝ 1 (fun f => guess h g s f T) e) := by
  filter_upwards [S.valid, S.lives ht.le, S.late_ne ht] with i
  exact cd_guess

include H ht

lemma lift_guess (hm : Mate A.H A.G A.ξ s₀ e₀ f₀) (Sf : Start A s s₀ (guess h g s e T) f₀)
    {v : Hy Phase} {v₀ w₀ : Phase}
    (hv : Near (𝓝 v₀) v) (hw : Near (𝓝 w₀) (phaseD (guess h g) s e T v)) :
    MateD A.H A.G A.ξ s₀ e₀ f₀ v₀ w₀ ∧
    Control s T (rise (0.8*A.ξ) s) (fun t => phaseD (pRay g) s e t v -
      phaseD (pRay g) s (guess h g s e T) t (phaseD (guess h g) s e T v)) := by
  have hc := S.controlD Sf H ht hv hw
    (S.valid.mono fun hv => guess_matches hv)
    (by
      filter_upwards [S.valid, S.lives ht.le, S.late_ne ht] with i ha hb hd
      exact (guessD ha hb hd v).2)
  refine ⟨⟨hm, ?_, ?_⟩, hc⟩
  · have hdef := tends_defect A.win.tracks S.time hm.on.ne
    apply (((hdef.fderiv_right (m := 0) (by simp)).uf_near Sf.phase).clm_apply hw).eq_of_const
    filter_upwards [S.valid, S.lives ht.le, S.late_ne ht] with i ha hb hd
    rw [ha.raw.corrected_unit]
    exact (guessD ha hb hd v).1
  · refine hc.quick ht (rise_weight ..)
      (rise_ahead _ _ (by linarith only [A.label.gentle.pos])) ?_
    intro L hL
    simp only [sub_eq_add_neg]
    have hn := S.time.offset (-L)
    have hl : Ev (s + -L ≤ s) := .of_forall (add_le_of_nonpos_right (neg_nonpos.mpr hL))
    exact (S.earlyD (S.seed hv) hn hl).sub (Sf.earlyD (Sf.seed hw) hn hl)

lemma guess_link :
    ∃ f₀ D, Link A.H A.G A.ξ s₀ e₀ f₀ D ∧ Start A s s₀ (guess h g s e T) f₀ ∧
      Near (𝓝 D) (phaseD (guess h g) s e T) := by
  obtain ⟨f₀, hm, Sf⟩ := (S.projection S.usable ht).1
  have hD : ∃ D, Near (𝓝 D) (phaseD (guess h g) s e T) :=
    exists_D fun _ _ hv hw => (S.lift_guess H ht hm Sf hv hw).1.unique A.label hm.zero
  obtain ⟨D, hD⟩ := hD
  exact ⟨_, _, ⟨hm, fun v =>
    (S.lift_guess H ht hm Sf (.const v) (hD.clm_apply (.const v))).1⟩, Sf, hD⟩

lemma guess_near {D : Phase →L[ℝ] Phase} (hl : Link A.H A.G A.ξ s₀ e₀ f₀ D) :
    Near (𝓝 f₀) (guess h g s e T) ∧ Near (𝓝 D) (phaseD (guess h g) s e T) := by
  obtain ⟨_, _, hl', Sf, hD⟩ := S.guess_link H ht
  obtain ⟨rfl, rfl⟩ := hl.unique A.label hl'
  exact ⟨Sf.phase, hD⟩

end Start

/-! ## First jets -/

section
omit [RayAPI] [BasinAPI] [WedgeAPI]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Jet (f : Hy (E → F)) (x : Hy E) (v : F) (D : E →L[ℝ] F) : Prop where
  cd : Ev (ContDiffAt ℝ 1 f x)
  val : Near (𝓝 v) (f x)
  der : Near (𝓝 D) (fderiv ℝ f x)

def Profile (f : Hy (E → F)) (o : E) (v : F) (D : E →L[ℝ] F) :=
  ∀ x : Hy E, Near (𝓝 o) x → Jet f x v D

namespace Profile
variable {f : Hy (E → F)} {o : E} {v : F} {D : E →L[ℝ] F} {g : E → F}

lemma cd (h : Profile f o v D) :
    ∀ᶠ z in (uf ×ˢ 𝓝 o), ContDiffAt ℝ 1 (@f z.1) z.2 :=
  (eventually_prod_near (fun x => ContDiffAt ℝ 1 f x)).mpr fun _ hx => (h _ hx).cd

lemma der (h : Profile f o v D) :
    Tendsto (fun z => fderiv ℝ (@f z.1) z.2) (uf ×ˢ 𝓝 o) (𝓝 D) :=
  (tendsto_prod_near (fderiv ℝ f) _).mpr fun _ hx => (h _ hx).der

lemma tends (hg : ContDiffAt ℝ 1 g o) (h : Profile f o (g o) (fderiv ℝ g o)) :
    TendsCAt 1 uf @f g o := by
  have he := hg.eventually (by simp)
  have hd := TendsCAt.zero (f := fun i => fderiv ℝ (@f i)) (f₀ := fderiv ℝ g) h.der
    (h.cd.mono fun _ h => h.continuousAt_fderiv one_ne_zero)
    (he.mono fun _ h => h.continuousAt_fderiv one_ne_zero)
  simpa using TendsCAt.succ (N := 0) (f := @f) (f₀ := g)
    ((tendsto_prod_near f _).mpr fun _ hx => (h _ hx).val)
    (h.cd.mono fun _ h => h.differentiableAt one_ne_zero)
    (he.mono fun _ h => h.differentiableAt one_ne_zero)
    (by simpa using hd)

lemma of_tends (hf : TendsCAt 1 uf @f g o) :
    Profile f o (g o) (fderiv ℝ g o) :=
  fun _ hx => ⟨hf.ev_contDiffAt hx (by simp), hf.uf_near hx,
    (hf.fderiv_right (m := 0) (by simp)).uf_near hx⟩

variable {G : E → E →L[ℝ] F}

lemma continuous (he : ∀ᶠ x in 𝓝 o, Profile f x (g x) (G x)) :
    ContinuousAt G o := by
  have hd := he.self_of_nhds.der.comp (tendsto_snd.prodMk tendsto_fst)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he, (Metric.tendsto_nhds.mp hd _ (half_pos hε)).curry] with x hx he
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact le_of_tendsto ((hx x (.const x)).der.tendsto.dist tendsto_const_nhds)
    (he.mono fun _ h => h.le)

lemma hasD (he : ∀ᶠ x in 𝓝 o, Profile f x (g x) (G x)) : HasFDerivAt g (G o) o :=
  let ho := he.self_of_nhds
  hasFDerivAt_of_tendstoUniformlyOnFilter (l := uf) (f := @f)
    (f' := fun i => fderiv ℝ (@f i))
    (tendstoUniformlyOnFilter_iff_tendsto.mpr
      ((((continuous he).tendsto.comp tendsto_snd).prodMk_nhds ho.der).mono_right
        (nhds_le_uniformity _)))
    (ho.cd.mono fun _ h => (h.differentiableAt one_ne_zero).hasFDerivAt)
    (he.mono fun x hx => (hx _ (.const x)).val.tendsto)

lemma regular (he : ∀ᶠ x in 𝓝 o, Profile f x (g x) (G x)) : ContDiffAt ℝ 1 g o :=
  contDiffAt_one_iff.mpr ⟨G, _, he.eventually_nhds,
    fun _ hx => (continuous hx).continuousWithinAt, fun _ hx => hasD hx⟩

end Profile

/-- After some internal threshold (toward the past). -/
def Deep (p : Hy ℝ → Prop) := ∃ b : Hy ℝ, ∀ T : Hy ℝ, Ev (T ≤ b) → p T

lemma deep_late (s : Hy ℝ) : Deep (Late s) := by
  obtain ⟨u, hu⟩ := exists_near (atTop : Filter ℝ)
  exact ⟨s-u, fun _ he => near_atTop.mpr fun a =>
    (he.and (near_atTop.mp hu a)).mono fun h => by rarith [h.1,h.2]⟩

lemma Deep.mono {p q : Hy ℝ → Prop} (h : Deep p) (h' : ∀ t, p t → q t) : Deep q := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun _ he => h' _ (hb _ he)⟩

lemma Deep.diag {X : Type*} [MetricSpace X] {y : Hy X} {z : X} {f : Hy (ℝ → X)}
    (h : Deep fun T => Near (𝓝 z) (f T)) (hy : Ev (Tendsto f atBot (𝓝 y))) :
    Near (𝓝 z) y := by
  obtain ⟨b, hb⟩ := h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have : Ev (∃ t ≤ b, dist (f t) y < ε/2) := hy.mono fun h =>
    ((eventually_le_atBot b).and (Metric.tendsto_nhds.mp h _ (half_pos hε))).exists
  obtain ⟨t, ht⟩ := ev_exists.mp this
  filter_upwards [ht,
    Metric.tendsto_nhds.mp (hb t (ht.mono And.left)).tendsto _ (half_pos hε)] with i ht hi
  apply (dist_triangle y (f t) z).trans_lt
  rw [dist_comm y]
  rarith [hi, ht.2]

lemma via_deep {f : Hy (ℝ → E → F)} {x : Hy E} {g : Hy (E → F)} {v : F} {D : E →L[ℝ] F}
    (hg : Ev (TendsCAt 1 atBot f g x))
    (h : Deep fun t => Jet (f t) x v D) : Jet g x v D where
  cd := hg.mono fun hf => hf.contDiffAt
  val := Deep.diag (f := fun t => f t x) (h.mono fun _ h => h.val)
    (hg.mono fun hf => hf.tendsto_apply tendsto_const_nhds)
  der := Deep.diag (f := fun t => fderiv ℝ (f t) x) (h.mono fun _ h => h.der)
    (hg.mono fun hf => (hf.fderiv_right (m := 0) (by simp)).tendsto_apply tendsto_const_nhds)

end

section
omit [RayAPI] [BasinAPI] [WedgeAPI]
variable {a b : ℝ} {t : Hy ℝ}

lemma late_bot (hs : Near (𝓝 s₀) s) : Late s t ↔ Near atBot t := by
  simpa only [sub_zero] using (NearTime.zero hs).late (t := t)

lemma NearTime.direct (hs : NearTime 0 s₀ s) : Near (𝓝 s₀) s := by
  simpa [NearTime] using hs

lemma from_rise {z : Hy ℝ} (hs : Near (𝓝 s₀) s) (hz : Near atTop (rise a s t * z)) :
    Near atTop (Real.exp (a*(-t)) * z) := by
  have hh := ((Near.const (-a)).mul hs).tendsto.rexp
  refine (hh.pos_mul_atTop (Real.exp_pos _) hz.tendsto).congr' ?_
  filter_upwards with i
  unfold rise
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

lemma Control.fall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Hy (ℝ → E)}
    (hc : Control s T (rise b s) z)
    (hs : Near (𝓝 s₀) s) (ht : Near atBot t) (hm : Mid s T t) (hab : a < b) :
    Near (𝓝 0) (Real.exp (a*(-t)) • z t) := by
  have hw : Near atTop (Real.exp (b*s+(b-a)*(-t))) :=
    Real.tendsto_exp_atTop.comp
      (((Near.const b).mul hs).tendsto.add_atTop
        ((tendsto_neg_atBot_atTop.comp ht.tendsto).const_mul_atTop (sub_pos.mpr hab)))
  obtain ⟨C, _, hc⟩ := hc
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hw.tendsto)
  filter_upwards [hc, hm] with i hc hm
  rw [le_div_iff₀' (Real.exp_pos _), norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← mul_assoc, ← Real.exp_add, show b*s+(b-a)*(-t)+a*(-t) = b*(s-t) by ring]
  exact hc _ hm

end

def residual (g : Met) (ξ s t : ℝ) (Y : Phase → Phase) (e : Phase) :=
  Real.exp (0.7*ξ*(-t)) • (pRay g s e t - pRay g s (Y e) t)

section
omit [BasinAPI] [WedgeAPI]
variable {g : Met} {ξ s t : ℝ} {Y : Phase → Phase} {e : Phase}
    (he : Lives g s e t) (hy : Lives g s (Y e) t)
include he hy

lemma tends_residual {ι : Type*} {l : Filter ι} {F : ι → Phase → Phase}
    (hf : TendsCAt 1 l F Y e) :
    TendsCAt 1 l (fun i => residual g ξ s t (F i)) (residual g ξ s t Y) e :=
  (tendsCAt_const tendsto_const_nhds).smul
    ((cd_p he).tendsCAt.sub (hf.andThen (cd_p hy).tendsCAt))

lemma residualD (h : ContDiffAt ℝ 1 Y e) (v : Phase) :
    fderiv ℝ (residual g ξ s t Y) e v =
      Real.exp (0.7*ξ*(-t)) •
        (phaseD (pRay g) s e t v - phaseD (pRay g) s (Y e) t (fderiv ℝ Y e v)) :=
  congrArg (fun A => A v)
    (((diff_p he).hasFDerivAt.sub
      ((diff_p hy).hasFDerivAt.comp _ (h.differentiableAt one_ne_zero).hasFDerivAt)).const_smul
      (Real.exp (0.7*ξ*(-t)))).fderiv

lemma cd_residual (h : ContDiffAt ℝ 1 Y e) :
    ContDiffAt ℝ 1 (residual g ξ s t Y) e :=
  (tends_residual (l := uf) he hy h.tendsCAt).contDiffAt

end

omit [RayAPI] [BasinAPI] [WedgeAPI] in
lemma Late.mono (h : Late s T) {u : Hy ℝ} (hu : Ev (u ≤ T)) : Late s u :=
  near_atTop.mpr fun b => ((h.big b).and hu).mono fun h => h.1.trans (sub_le_sub_left h.2 _)

lemma Start.residual_guess {A : View h g Corr.unit 0} (S : Start A s s₀ e e₀)
    (H : Strong A) {t : Hy ℝ} (ht : Near atBot t) :
    Deep fun T =>
      Jet (residual g A.ξ s t (fun f => guess h g s f T)) e 0 0 := by
  refine ⟨t, fun T hi => ?_⟩
  have hs := S.time.direct
  have hl := (late_bot hs).mpr ht
  have hT := hl.mono hi
  have hm : Mid s T t := hi.and hl.le
  have hξ := A.label.gentle.pos
  have hw := H.usable s (b := 0.8*A.ξ) (by linarith only [hξ]) (by linarith only [hξ])
  have h7 : 0.7*A.ξ < 0.8*A.ξ := by linarith only [hξ]
  obtain ⟨_, _, hk, Sf, hD⟩ := S.guess_link H hT
  refine ⟨?_, (S.projection hw hT).2.fall hs ht hm h7, near_D fun v _ hv => ?_⟩
  · filter_upwards [S.lives hl.le, Sf.lives hl.le, S.regular_guess hT] with i he hf hg
    exact cd_residual (Y := fun f => guess h g s f T) he hf hg
  · have hc := (S.lift_guess H hT hk.mate Sf hv (hD.clm_apply hv)).2
    refine (hc.fall hs ht hm h7).congr ?_
    filter_upwards [S.lives hl.le, Sf.lives hl.le, S.regular_guess hT] with i he hf hg
    exact (residualD (Y := fun f => guess h g s f T) he hf hg _).symm

/-! ## Frequency -/

omit [RayAPI] [WedgeAPI] [BasinAPI] in
lemma near_p_rad (he : Near (𝓝 e₀) e) : Near (𝓝 (rad e₀.2)) (rad e.2) :=
  he.snd.map_nhds continuous_rad.continuousAt

omit [RayAPI] [WedgeAPI] [BasinAPI] in
lemma View.near_mult (A : View h g c τ) (hs : NearTime τ s₀ s) (he : Near (𝓝 e₀) e)
    {t₀ : ℝ} (ht : NearTime τ t₀ T) (hh : Through A.G A.U s₀ e₀ t₀) :
    Near (𝓝 (mult A.G s₀ e₀ t₀)) (mult g s e T) :=
  (near_p_rad he).div (near_p_rad (near_ray A.win.toWindow hs he ht hh)) hh.lives.rad_pos.ne'

namespace Start
omit [BasinAPI]
variable {A : View h g Corr.unit 0} (S : Start A s s₀ e e₀)
    (H : Strong A) (ht : Near atBot T)
include S H ht

lemma rate (b : ℝ) (f : ℝ → ℝ)
    (hc : ∀ x, 0 < x → ContinuousAt f x)
    (hf : ∀ x y, f (x*y) = f x * f y)
    (hn : ∀ x, 0 < x → 0 < f x)
    (hd : ∀ {G : Met} {X : Sheet} {P : ℝ}, X.Labeling G P A.ξ →
      Decay (-1) (weight (-1) b * (fun s x t => f (X.m G s x t)))) :
    Near (𝓝 0) (Real.exp (b*(-T)) * f (mult g s e T)) := by
  have hl := (late_bot S.time.direct).mpr ht
  refine vanish (z := fun t => Real.exp (b*(-t)) * f (mult g s e t)) hl ?_ ?_ ?_
  · refine S.approaches.mono fun ha t ht => ?_
    have hr := ha.lives _ ht.2
    have hmr : ContinuousAt (mult g s e) t :=
      hr.mult_cd1.continuousAt.comp (f := fun t => (s,e,t)) (by fun_prop)
    exact (by fun_prop : ContinuousAt (fun t => Real.exp (b*(-t))) t).mul
      ((hc _ hr.mult_pos).comp hmr)
  · intro t hm u hu
    have htu := S.time.add hu
    have hh := S.through (htu.le S.time (Ev.mono hm fun h => h.2))
    have hm := A.near_mult S.time S.phase htu hh
    exact ⟨_, (htu.direct.map_nhds
      (f := fun t => Real.exp (b*(-t))) (by fun_prop)).mul
        (hm.map_nhds (hc _ hh.lives.mult_pos))⟩
  · intro p _ hp ε hε
    obtain ⟨B, hB, _⟩ := H.all p
    obtain ⟨y, hy, hy₀⟩ := S.focus hp B
    obtain ⟨L', hblock⟩ := hd (hB ▸ B.label) _ (half_pos hε)
    let L := max L' 0
    have hyL := hy.push L
    have hz := hblock L _ 0 (rad_dir (pRay B.G 0 y L)) (by simp [L])
    simp only [Pi.mul_apply, weight, zero_sub, neg_mul, one_mul, neg_neg, m, ← hyL.eq] at hz
    have hnear : Near (𝓝 (pRay B.G 0 y L)) (pRay g s e (p+L)) :=
      S.carry hp hy hy₀ (near_offset p L)
    have hh := B.through hyL 0
    have hm := B.near_mult (near_offset p L) hnear (.center _) hh
    have hstep := (Near.const (Real.exp (b*L))).mul
      (hm.map_nhds (hc _ hh.lives.mult_pos))
    refine ⟨L, le_max_right .., ?_⟩
    filter_upwards [hstep.ev_lt (.const ε) (hz.trans_lt (half_lt_self hε)),
      S.lives hp.le, S.lives (hp.offset (near_offset p L)).le] with i hi h₁ h₂
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (hn _ h₁.mult_pos)),
      Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (hn _ h₂.mult_pos))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi.le
      (mul_pos (Real.exp_pos _) (hn _ h₂.mult_pos)).le)
    rw [← h₂.mult_p_comp h₁, hf, show b*(-p) = b*L + b*-(p+L) by ring, Real.exp_add]
    exact le_of_eq (by ring)

lemma upper : Near (𝓝 0) (Real.exp (0.9*A.ξ*(-T)) * mult g s e T) :=
  S.rate H ht _ id (fun _ _ => continuousAt_id) (fun _ _ => rfl) (fun _ h => h)
    (fun h => h.gentle.m_hi)

lemma slower : Near (𝓝 0) (Real.exp (1.1*A.ξ*T) * (mult g s e T)⁻¹) := by
  simpa only [neg_mul, mul_neg, neg_neg] using
    S.rate H ht (-1.1*A.ξ) (fun x => x⁻¹) (fun _ h => continuousAt_inv₀ h.ne') mul_inv
      (fun _ h => inv_pos.mpr h) (fun h => h.gentle.m_lo)

lemma lower : Near atTop (Real.exp (1.1*A.ξ*(-T)) * mult g s e T) := by
  have hr := S.lives ((late_bot S.time.direct).mpr ht).le
  have hz : Near (𝓝[>] 0) (Real.exp (1.1*A.ξ*T) * (mult g s e T)⁻¹) :=
    tendsto_nhdsWithin_iff.mpr ⟨S.slower H ht,
      hr.mono fun h => mul_pos (Real.exp_pos _) (inv_pos.mpr h.mult_pos)⟩
  refine (tendsto_inv_nhdsGT_zero.comp hz.tendsto).congr' ?_
  filter_upwards with i
  rw [Function.comp_apply, mul_inv, inv_inv, mul_neg, Real.exp_neg]

lemma size : Near (𝓝 0) (Real.exp (1.1*A.ξ*T) * rad (Bichar.ray g s e T).2) := by
  have hh := (S.slower H ht).mul (near_p_rad S.phase)
  rw [zero_mul] at hh
  refine hh.congr ?_
  filter_upwards [S.approaches] with i ha
  rw [mult, inv_div, mul_assoc,
    div_mul_cancel₀ _ (rad_pos_iff.mpr (ha.lives _ le_rfl).start.2).ne']

end Start

/-! ## Full differential -/

/-- Full phase derivative put at the momentum scale where momentum
is unit at output. -/
def scaled (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Phase →L[ℝ] Phase :=
  (rescaleL (rad (ray g s e t).2)⁻¹).comp (phaseD (ray g) s e t)

section
omit [RayAPI] [WedgeAPI] [BasinAPI]
variable {g : Met} {s t u : ℝ} {e : Phase} (ht : Lives g s e t)
include ht

lemma scaled_proj (v : Phase) :
    fderiv ℝ normed (pRay g s e t) (scaled g s e t v) = phaseD (pRay g) s e t v := by
  rw [ht.p_phaseD_eq]
  exact fderiv_normed_rescale ht.finish.2 (inv_pos.mpr ht.rad_pos) _

lemma scaled_comp (hu : Lives g s e u) (v : Phase) :
    scaled g t (pRay g s e t) u (scaled g s e t v) = scaled g s e u v := by
  have hr := inv_pos.mpr ht.rad_pos
  simp only [pRay, normed, scaled, ContinuousLinearMap.comp_apply, rescaleL_apply]
  rw [(ht.changeStart hu).phaseD_rescale hr, ← ContinuousLinearMap.comp_apply, ht.comp_phaseD hu,
    ray_rescale hr, ht.comp hu, ← rescale_mul, rescale_snd, rad_smul,
    abs_of_pos hr, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

lemma scaled_radial :
    scaled g s e t (radial e) = radial (pRay g s e t) := by
  rw [scaled, ContinuousLinearMap.comp_apply, ht.phaseD_radial]; rfl

lemma scaled_cont (v : Phase) : ContinuousAt (fun t => scaled g s e t v) t :=
  let hf : ContinuousAt (fun u => (s,e,u)) t := by fun_prop
  let hr := (continuous_rad.continuousAt.comp
    (ht.cd1.continuousAt.comp (f := fun u => (s,e,u)) hf).snd).inv₀ ht.rad_pos.ne'
  let hd := ((continuous_phaseD ht.cd1).comp (f := fun u => (s,e,u)) hf).clm_apply
    (continuousAt_const (y := v))
  hd.fst.prodMk (hr.smul hd.snd)

lemma scaled_unscale (v : Phase) :
    rescale (rad (ray g s e t).2) (scaled g s e t v) = phaseD (ray g) s e t v := by
  rw [scaled, ContinuousLinearMap.comp_apply, rescaleL_apply, ← rescale_mul,
    mul_inv_cancel₀ ht.rad_pos.ne', rescale_one]

end

omit [RayAPI] [WedgeAPI] [BasinAPI] in
lemma Rich.near_scaled {A : View h g Corr.unit τ} (H : Rich A) (hs : NearTime τ s₀ s)
    (he : Near (𝓝 e₀) e) {t₀ : ℝ} (ht : NearTime τ t₀ T) (hh : Through A.G A.U s₀ e₀ t₀)
    {v₀ : Phase} {v : Hy Phase} (hv : Near (𝓝 v₀) v) :
    Near (𝓝 (scaled A.G s₀ e₀ t₀ v₀)) (scaled g s e T v) :=
  let hf := H.full hh hs ht
  let hr := (near_p_rad (hf.uf_near he)).inv hh.lives.rad_pos.ne'
  let hd := ((hf.fderiv_right (m := 0) (by simp)).uf_near he).clm_apply hv
  hd.fst.prodMk (hr.smul hd.snd)

omit [RayAPI] [WedgeAPI] [BasinAPI] in
lemma scaled_survives {h : Sheet} {g : Met} {e v : Phase} (he : On h g 0 e)
    (hz : fderiv ℝ normed e v = 0)
    (hd : Tendsto (fun u => scaled g 0 e u v) atTop (𝓝 0)) : v = 0 := by
  have hu : rad e.2 = 1 := by rw [← he.self]; exact (he.lives 0).rad_pRay
  rw [fderiv_normed_unit hu, sub_eq_zero] at hz
  rw [hz] at hd ⊢
  have ht := ((continuous_rad.comp continuous_snd).tendsto _).comp hd
  have hzero : |e.2 ⬝ᵥ v.2| = rad (0 : Phase).2 := by
    refine tendsto_nhds_unique tendsto_const_nhds (ht.congr fun u => ?_)
    rw [Function.comp_apply, Function.comp_apply, map_smul, scaled_radial (he.lives u), radial,
      Prod.smul_snd, rad_smul, (he.lives u).rad_pRay, mul_one]
  simp at hzero
  rw [hzero, zero_smul]

omit [RayAPI] [WedgeAPI] [BasinAPI] in
lemma Peak.negligible {p : Hy ℝ} {z y : Hy (ℝ → Phase)} (hp : Peak s T w z p)
    (hc : Control s T w y) :
    Near (𝓝 0) (‖z p‖⁻¹ • y p) := by
  obtain ⟨C, _, hc⟩ := hc
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hp.large.tendsto)
  filter_upwards [hp.pos, hp.weight.pos, hp.mid, hc] with i h hw hm hc
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
  specialize hw _ hm.2
  field_simp
  rw [mul_comm]
  exact hc _ hm

namespace Start
variable {A : View h g Corr.unit 0} (S : Start A s s₀ e e₀) (H : Strong A)
include S H

lemma full_tame {v : Hy Phase} {v₀ : Phase} (hv : Near (𝓝 v₀) v) (ht : Late s T) :
    Control s T (rise (-(0.05*A.ξ)) s) (fun t => scaled g s e t v) := by
  by_contra hn
  obtain ⟨p, hp⟩ := choose_peak hn ht.le (rise_weight ..)
    (S.approaches.mono fun ha _ hm => scaled_cont (ha.lives _ hm.2) _)
    (by
      intro t hm u hu
      have ht := S.time.add hu
      have hh := S.through (ht.le S.time (Ev.mono hm fun h => h.2))
      exact ⟨_, H.rich.near_scaled S.time S.phase ht hh hv⟩)
  obtain ⟨B, _, hB⟩ := H.all p
  obtain ⟨y, hy, hy₀⟩ := S.focus hp.late B
  obtain ⟨z, hz, hz₀⟩ := hp.unit
  apply hz
  refine scaled_survives hy ?_ (Quick.tends (β := 0.05*A.ξ) ?_
    (mul_pos (by norm_num) A.label.gentle.pos))
  · have hd := (cd_normed (n := 1) (hy.lives 0).start.2).continuousAt_fderiv one_ne_zero
    refine ((hy₀.map_nhds hd).clm_apply hz₀).unique
      ((hp.negligible (S.tame H hv ht)).congr ?_)
    filter_upwards [S.lives hp.late.le] with i hi
    rw [map_smul, scaled_proj hi]
  · refine hp.quick (hp.mid.after hp.late) (rise_back _ _ le_rfl) hz₀ ?_
    intro u _
    refine (hB.near_scaled (.center p) hy₀ (near_offset p u) (B.through hy u) hz₀).congr ?_
    have hl := hp.late.offset (near_offset p u)
    filter_upwards [S.lives hp.late.le, S.lives hl.le] with i h₁ h₂
    rw [map_smul, scaled_comp h₁ h₂]

lemma jacD (ht : Near atBot T) {b : ℝ} (hb : 1.5*A.ξ ≤ b) :
    Near (𝓝 0) (Real.exp (b*T) • phaseD (Bichar.ray g) s e T) := by
  have hξ := A.label.gentle.pos
  have hl := (late_bot S.time.direct).mpr ht
  refine near_D fun v _ hv => ?_
  have hd := (S.full_tame H hv hl).fall S.time.direct ht hl.to (a := 1.1*A.ξ - b)
    (by linarith only [hξ, hb])
  have he : Near (𝓝 0) (Real.exp (1.1*A.ξ*T)) :=
    Real.tendsto_exp_atBot.comp (ht.tendsto.const_mul_atBot (by positivity))
  have hh := (he.smul hd.fst).prodMk ((S.size H ht).smul hd.snd)
  rw [zero_smul, zero_smul] at hh
  refine hh.congr ?_
  filter_upwards [S.lives hl.le] with i hi
  rw [smul_apply, ← scaled_unscale hi,
    show b*T = 1.1*A.ξ*T + (1.1*A.ξ - b)*(-T) by ring, Real.exp_add]
  refine Prod.ext ?_ ?_ <;> simp only [rescale, Prod.smul_fst, Prod.smul_snd, smul_smul]
  rw [mul_right_comm]

lemma jac (ht : Near atBot T) :
    Near (𝓝 0) (Real.exp (2*A.ξ*T) * ‖phaseD (Bichar.ray g) s e T‖) := by
  simpa only [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    using (S.jacD H ht (b := 2*A.ξ) (by linarith only [A.label.gentle.pos])).norm

end Start

/-! ## Gap bound via a steepness test -/

section
omit [RayAPI] [WedgeAPI] [BasinAPI]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
open Metric

def Steep (f : E → ℝ) (x : E) :=
  f x < 0 ∧ ∃ D : E →L[ℝ] ℝ, HasFDerivAt f D x ∧ ∃ v, ‖v‖ < D v

lemma steep_test {f : E → ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hf : ∀ y ∈ closedBall x r, Steep f y) :
    f x ≤ -r := by
  by_contra! h
  have hx := mem_closedBall_self (x := x) hr.le
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨_, hx⟩
    (f := fun y => f y - dist y x) (fun y hy =>
      (((hf y hy).2.choose_spec.1).continuousAt.sub (by fun_prop)).continuousWithinAt)
  obtain ⟨hy', D, hd, v, hv⟩ := hf y hy
  change ∀ {z}, z ∈ closedBall x r → f z - dist z x ≤ f y - dist y x at hm
  have hi : dist y x < r := by
    have hh := hm hx
    rw [dist_self] at hh
    rarith [h, hy', hh]
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  have hl' : HasDerivAt (fun t : ℝ => f (y + t • v)) (D v) 0 := by
    exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using hd) hl
  have hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • v ∈ closedBall x r :=
    (hl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (eventually_mem_set.mpr (by simpa using closedBall_mem_nhds_of_mem hi))
  obtain ⟨t, ht, hw, hs⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and (hw.and
    ((hl'.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).eventually (lt_mem_nhds hv)))).exists
  have ht : 0 < t := ht
  have hh := dist_triangle (y + t • v) y x
  rw [dist_eq_norm (y + t • v) y, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht] at hh
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, lt_inv_mul_iff₀ ht] at hs
  rarith [hh, hm hw, hs]

lemma steep_near {f : Hy (E → ℝ)} {x : Hy E} {x₀ : E} (hx : Near (𝓝 x₀) x)
    (hf : ∀ y : Hy E, Near (𝓝 x₀) y → Ev (Steep f y)) :
    ∃ r > (0 : ℝ), Ev (f x ≤ -r) := by
  obtain ⟨_, hi, _, hv, h⟩ := eventually_prod_iff.mp
    ((eventually_prod_near (Steep f)).mpr hf)
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨_, half_pos hr, ?_⟩
  filter_upwards [hi, Metric.tendsto_nhds.mp hx.tendsto _ (half_pos hr)] with i hi hx
  refine steep_test (half_pos hr) (fun y hy => h hi (hh ?_))
  change dist y x ≤ r/2 at hy
  change dist y x₀ < r
  rarith [hy, hx, dist_triangle y x x₀]

end

section
omit [RayAPI] [WedgeAPI] [BasinAPI]

lemma ray_invD {g : Met} {s t : ℝ} {e : Phase} (ht : Lives g s e t) (w : Phase) :
    phaseD (ray g) s e t (phaseD (ray g) t (ray g s e t) s w) = w := by
  have h := DFunLike.congr_fun (ht.rev.comp_phaseD (lives_refl ht.finish)) w
  rw [ht.back, ContinuousLinearMap.comp_apply] at h
  simpa [phaseD] using h

lemma zero_of_dtaut {v : Hy Phase} (hv : ∀ w : Phase, Near (𝓝 0) (dtaut v w)) :
    Near (𝓝 0) v := by
  suffices Near (𝓝 0) v.1 ∧ Near (𝓝 0) v.2 from this.1.prodMk this.2
  refine ⟨tendsto_pi_nhds.mpr (fun i => ?_), tendsto_pi_nhds.mpr (fun i => ?_)⟩
  · simpa [dtaut, taut] using (hv (0, Pi.single i (-1))).tendsto
  · simpa [dtaut, taut] using (hv (Pi.single i 1, 0)).tendsto

lemma inv_near (ht : Ev (Lives g s e T)) {a : Hy ℝ}
    (hj : Near (𝓝 0) (a • phaseD (ray g) s e T)) {v : Hy Phase} {v₀ : Phase}
    (hv : Near (𝓝 v₀) v) :
    Near (𝓝 0) (a • phaseD (ray g) T (ray g s e T) s v) := by
  refine zero_of_dtaut fun w => ?_
  have h := (Near.const dtautB).clm_apply hv |>.clm_apply (hj.clm_apply (.const w))
  simp only [zero_apply, map_zero] at h
  refine h.congr ?_
  filter_upwards [ht] with i hi
  rw [← hi.symplectic, map_smul, ray_invD hi, dtaut_eq, map_smul, smul_apply,
    map_smul, smul_apply]

lemma gap_steep {h : Sheet} {g : Met} {s t a : ℝ} {e : Phase} (hv : h.Valid g)
    (ht : Lives g s e t) (hne : (ray g s e t).1 ≠ 0) (ha : 0 < a)
    (hg : h.gap (event g s e t) < 0)
    (hn : ‖a⁻¹ • phaseD (ray g) t (ray g s e t) s (dir (ray g s e t), 0)‖ < 1) :
    Steep (fun f => a * h.gap (event g s f t)) e := by
  let w := phaseD (ray g) t (ray g s e t) s (dir (ray g s e t), 0)
  have he : sp (event g s e t) ≠ 0 := by simpa [event] using hne
  have hd := (hv.radGraph_reg.cd_gap trivial he).differentiableAt (by decide)
  have hh := ((txCLE 3).hasFDerivAt.comp e (f := fun f => (t,(ray g s f t).1))
    ((hasFDerivAt_const t e).prodMk (phaseD_deriv ht.cd1).fst))
  refine ⟨mul_neg_of_pos_of_neg ha hg, _, (hd.hasFDerivAt.comp e
    (f := fun f => event g s f t) hh).const_mul a, w, ?_⟩
  change ‖w‖ < a * fderiv ℝ h.radGraph.gap (event g s e t)
    (tx 0 (phaseD (ray g) s e t w).1)
  have hh := RadGraph.fderiv_gap_ray he hd
  simp only [event, sp_tx] at hh
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_lt_iff₀ ha] at hn
  simpa only [w, ray_invD ht, dir, event, hh] using hn

end

namespace Start
variable [Graph.BarrierAPI] [Lor.PathTheory]
    {A : View h g Corr.unit 0} (S : Start A s s₀ e e₀) (H : Strong A)
    (ht : Near atBot T) (hx : A.H.gap (tx s₀ e₀.1) < 0) (hf : Ev (∀ u x, 0 < h.facing u x))
include S H ht hx hf

lemma steep :
    Ev (Steep (fun f => Real.exp (1.5*A.ξ*(-T)) * h.gap (event g s f T)) e) := by
  have hl := (late_bot S.time.direct).mpr ht
  have hh := (pass_gap A.win.ordinary S.time A.valid S.phase.fst).1 hx
  have hr := S.lives hl.le
  obtain ⟨x₀, _, hdir⟩ := near_angle (x := dir (Bichar.ray g s e T)) (.of_forall (rad_dir _))
  have hn := inv_near hr (S.jacD H ht le_rfl) (hdir.prodMk (.const 0))
  filter_upwards [S.valid, hr, S.late_ne hl, hh, hf, hl.le,
    hn.norm.ev_lt (.const 1) (by simp)] with i hv ht hne hh hf hle hn
  refine gap_steep hv ht hne (Real.exp_pos _) ?_ ?_
  · exact (gap_barrier hv hf (ray_past (through_univ.mpr ht) hle)).1 hh
  · rwa [mul_neg, Real.exp_neg, inv_inv]

lemma gap : Near atBot (Real.exp (2*A.ξ*(-T)) * h.gap (event g s e T)) := by
  obtain ⟨r, hr, hn⟩ := steep_near
    (f := fun f => Real.exp (1.5*A.ξ*(-T)) * h.gap (event g s f T))
    S.phase (fun _ he => Start.steep ⟨S.low, S.time, he, S.ray⟩ H ht hx hf)
  have hξ := A.label.gentle.pos
  have hu : Near atTop (Real.exp (0.5*A.ξ*(-T))) :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_neg_atBot_atTop.comp ht.tendsto).const_mul_atTop (by positivity))
  refine tendsto_atBot_mono' uf ?_ (hu.tendsto.atTop_mul_neg (neg_lt_zero.mpr hr)
    tendsto_const_nhds)
  filter_upwards [hn] with i hn
  rw [show 2*A.ξ*(-T) = 0.5*A.ξ*(-T) + 1.5*A.ξ*(-T) by ring, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le

end Start

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleProof
