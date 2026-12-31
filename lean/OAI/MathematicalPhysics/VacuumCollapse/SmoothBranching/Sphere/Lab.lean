module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Radial
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Launch data in energy and frame coordinates

Tools for the spherical steering construction (Ab and V.C6). For a `Stage`, we use
launch labels `s` (chart I similarity time), `g` (angular frame encoding position
and transverse angular covector direction), `e` (energy in chart I; thus minus
energy in chart E). These parametrize all the nonradial launch rays, at all
spatial positions except zero.

* `Stage.Valid` lemmas: injectivity of `lab`, installing data by `roll`,
  background brightness-root data `launch` at labels, the relationship with
  reduced brightness of both panels (`reducedI_lab`, `reducedE_lab`).
* `Stage.SmoothAt` lemmas: smoothness, in particular of `roll` even at
  radial rays (given bounded energy support).

The file starts with some general lemmas, in particular about angular frames and
uniqueness of meridian representations (with angular covector coordinates
`ax z` and `z > 0`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Render.Gas
open Real (exp)
open scoped Real

/-! ## Energy -/

variable {k : ℕ∞ω} {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]

open Radial (energy)

section

variable {q z : ℝ}

theorem zPlus_eq : zPlus = Radial.plus := rfl

theorem zPlus_of_pos (hq : 0 < q) (e : ℝ) : 0 < zPlus q e :=
  Radial.plus_pos_of_pos hq e

theorem energy_zPlus_of_pos (hq : 0 < q) (e : ℝ) : energy q (zPlus q e) = e :=
  Radial.energy_plus_of_pos hq e

theorem injective_zPlus_of_pos (hq : 0 < q) : Function.Injective (zPlus q) :=
  Function.LeftInverse.injective (energy_zPlus_of_pos hq)

theorem zPlus_energy_of_pos (hq : 0 < q) (hz : 0 < z) : zPlus q (energy q z) = z :=
  Radial.plus_energy hz.ne' (Radial.energy_lt hq.le hz).le

theorem zPlus_rev (hq : 0 < q) (e : ℝ) : 2*q / zPlus q e = zPlus q (-e) := by
  rw [zPlus_eq, Radial.rev_plus hq, Radial.plus_neg]

private theorem zPlus_bound {e M : ℝ} (hq' : q ≤ 20) (he : |e| ≤ M) :
    zPlus q e ≤ 2*M+10 := by
  have hm := (abs_nonneg e).trans he
  have hl := (abs_le.mp he).2
  have hs : e^2 ≤ M^2 := by
    rarith [mul_nonneg (show 0 ≤ M+e by rarith [(abs_le.mp he).1]) (sub_nonneg.mpr hl)]
  have hu : √(e^2 + 2*q) ≤ M+10 := Real.sqrt_le_iff.mpr
    ⟨by rarith [hm], by rarith [hs, hq', hm]⟩
  rw [zPlus]
  rarith [hu, hl]

theorem cd_zPlus_of_pos {q e : L → ℝ} {x : L}
    (dq : ContDiffAt ℝ k q x) (de : ContDiffAt ℝ k e x) (hq : 0 < q x) :
    ContDiffAt ℝ k (fun t => zPlus (q t) (e t)) x :=
  de.add <| ((de.pow 2).add (contDiffAt_const.mul dq)).sqrt
    (show e x ^ 2 + 2*q x ≠ 0 by positivity)

end

/-! ## Choosing angular frames -/

def polarArg (w : V 2) : ℝ := Complex.arg ⟨w 0, w 1⟩

private theorem norm_pair (w : V 2) : ‖(⟨w 0, w 1⟩ : ℂ)‖ = rad w := by
  rw [Complex.norm_def, Complex.normSq_apply, rad, dotProduct, Fin.sum_univ_two]

private theorem cos_arg (w : V 2) : Real.cos (polarArg w) * rad w = w 0 := by
  rw [_root_.mul_comm, ← norm_pair, polarArg, Complex.norm_mul_cos_arg]

private theorem sin_arg (w : V 2) : Real.sin (polarArg w) * rad w = w 1 := by
  rw [_root_.mul_comm, ← norm_pair, polarArg, Complex.norm_mul_sin_arg]

theorem polarW_arg (w : V 2) : polarW (polarArg w) (rad w) = w := by
  funext i
  fin_cases i
  · exact (polarW_zero_slot ..).trans (cos_arg w)
  · exact (polarW_one_slot ..).trans (sin_arg w)

theorem cd_phase_arg {w : V 2} (hw : w ≠ 0) :
    ContDiffAt ℝ k (fun w => (SO.phase (polarArg w)).1) w := by
  have hr := rad_eq_zero.not.mpr hw
  have h (f : ℝ → ℝ) (i : Fin 2) (hf : ∀ w, f (polarArg w) * rad w = w i) :
      ContDiffAt ℝ k (fun w => f (polarArg w)) w := by
    refine ((contDiff_apply ℝ ℝ i).contDiffAt.div (contDiffAt_rad hw) hr).congr_of_eventuallyEq ?_
    filter_upwards [continuous_rad.continuousAt.eventually_ne hr] with w hw
    exact (eq_div_iff hw).mpr (hf w)
  have hc := h _ _ cos_arg
  have hs := h _ _ sin_arg
  refine contDiffAt_matrix.mpr fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact hc
  · exact hs.neg
  · exact contDiffAt_const (c := (0 : ℝ))
  · exact hs
  · exact hc
  · exact contDiffAt_const (c := (0 : ℝ))
  · exact contDiffAt_const (c := (0 : ℝ))
  · exact contDiffAt_const (c := (0 : ℝ))
  · exact contDiffAt_const (c := (1 : ℝ))

theorem SO.exists_cd_ang {θ : L → V 3} {a : L} (dθ : ContDiffAt ℝ k θ a)
    (h : ∀ᶠ x in 𝓝 a, rad (θ x) = 1) :
    ∃ g : L → SO, ContDiffAt ℝ k (fun x => (g x).1) a ∧ ∀ᶠ x in 𝓝 a, ang (g x) = θ x := by
  obtain ⟨g, hg⟩ := exists_ang h.self_of_nhds
  have hd : 1 + ang g ⬝ᵥ θ a ≠ 0 := by rw [← hg, dot_ang]; norm_num
  refine ⟨fun x => g * r (proj g (θ x)),
    contDiffAt_const.matrix_mul ((contDiff_r.contDiffAt).comp a
      ((contDiffAt_proj g hd).comp a dθ)), ?_⟩
  have d : ContDiffAt ℝ k (fun x => 1 + ang g ⬝ᵥ θ x) a :=
    contDiffAt_const.add (contDiffAt_const.dotProduct dθ)
  filter_upwards [h, d.continuousAt.eventually_ne hd] with x hx hne
  exact param_proj g hx hne

namespace SO

private theorem of_columns (g : SO)
    (h₀ : g.1.col 0 = (1 : Mat 3 3).col 0)
    (h₂ : g.1.col 2 = (1 : Mat 3 3).col 2) : g = 1 := by
  have hr (j) (hj : g.1.col j = (1 : Mat 3 3).col j) :
      g.1.row j = (1 : Mat 3 3).col j := by
    rw [← mulVec_single_one, ← mulVec_single_one, one_mulVec] at hj
    change g.1ᵀ.col j = _
    rw [← mulVec_single_one, ← mulVec_single_one, one_mulVec]
    conv_lhs => rw [← hj, mulVec_mulVec, transpose_mul, one_mulVec]
  have hv : g.1 1 1 = 1 := by
    have h (i) : g.1 i 0 = (1 : Mat 3 3) i 0 := congrFun h₀ i
    have h' (i) : g.1 i 2 = (1 : Mat 3 3) i 2 := congrFun h₂ i
    simpa [det_fin_three, h, h'] using g.det
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases j
  · exact congrFun h₀ i
  · fin_cases i
    · exact congrFun (hr _ h₀) 1
    · exact hv
    · exact congrFun (hr _ h₂) 1
  · exact congrFun h₂ i

theorem eq_of_ang_col {g h : SO} (ha : ang g = ang h)
    (he : g.1.col 0 = h.1.col 0) : g = h := by
  have key (j) (hj : g.1.col j = h.1.col j) :
      (g⁻¹ * h).1.col j = (1 : Mat 3 3).col j := by
    change g.1ᵀ *ᵥ h.1.col j = _
    rw [← hj]
    change (g.1ᵀ * g.1).col j = _
    rw [transpose_mul]
  exact inv_mul_eq_one.mp (of_columns _ (key _ he) (key 2 ha))

theorem up_ax (g : SO) (z : ℝ) : up g *ᵥ ax z = z • g.1.col 0 := by
  rw [show ax z = z • ax 1 by rw [smul_ax, mul_one], mulVec_smul, ax, mulVec_single_one]
  rfl

theorem eq_of_rel_ax {g h : SO} (ha : ang g = ang h)
    {z : ℝ} (hz : z ≠ 0) (he : ax z = rel g h *ᵥ ax z) : g = h := by
  have hi := congrArg (mulVec (up g)) he
  rw [mulVec_mulVec, up_mul_rel ha, up_ax, up_ax] at hi
  exact eq_of_ang_col ha (smul_right_injective _ hz hi)

end SO

/-! ## Meridian momentum -/

namespace Panel.RegularAt

variable {P : Panel} {t : ℝ × ℝ} {g h : SO} {q r σ : ℝ} {G : Mat 4 4}
  (hp : P.RegularAt 1 t g)
include hp

theorem to_meridian (q σ : ℝ) (w : V 2) :
    momentum (P.frame t g) q σ w =
      momentum (P.frame t (g * SO.phase (polarArg w))) q σ (ax (rad w)) := by
  rw [hp.momentum_phase, polarW_arg]

variable (v : View G (P.frame t g) q r σ) (ha : SO.ang g = SO.ang h)
include v ha

theorem meridian_radius {w : V 2} {z : ℝ} (hz : 0 ≤ z)
    (he : dir (momentum (P.frame t g) q σ w) =
      dir (momentum (P.frame t h) q σ (ax z))) :
    rad w = z := by
  rw [momentum_rel _ _ _ hp ha] at he
  rw [v.dir_momentum_eq he, ortho_rad _ (SO.ortho_rel ha), rad_ax hz]

theorem meridian_inj {u z : ℝ} (hu : 0 < u) (hz : 0 ≤ z)
    (he : dir (momentum (P.frame t g) q σ (ax u)) =
      dir (momentum (P.frame t h) q σ (ax z))) :
    g = h ∧ u = z := by
  have e := hp.meridian_radius v ha hz he
  rw [rad_ax hu.le] at e
  subst z
  rw [momentum_rel _ _ _ hp ha] at he
  exact ⟨SO.eq_of_rel_ax ha hu.ne' (v.dir_momentum_eq he), rfl⟩

theorem dir_pole_ne (w : V 2) :
    dir (pole (P.frame t g) σ) ≠ dir (momentum (P.frame t h) q σ w) := by
  rw [momentum_rel _ _ _ hp ha]
  exact Ne.symm <| v.momentum_ne_pole
    (inv_pos.mpr <| rad_pos_iff.mpr (v.momentum_ne _))
    (inv_nonneg.mpr (rad_nonneg _)) _

end Panel.RegularAt

namespace Stage
variable {S : Stage} {n : ℕ} {s e : ℝ} {g : SO} {x p : V 3}

/-- Function on launch labels from a function on launch phase space. -/
def labeled (S : Stage) (U : V 3 → V 3 → ℝ) (s : ℝ) (g : SO) (e : ℝ) : ℝ :=
  U (S.lab s g e).1 (S.lab s g e).2

theorem lab_fst : (S.lab s g e).1 = sp (S.labX s g) := rfl

theorem lab_snd : (S.lab s g e).2 = dir (S.labP s g e) := rfl

theorem roll_zero (h : ¬S.OnBand univ x p) (f) : S.roll f x p = 0 := by
  rw [roll, labelExtend, dite_eq_right, mul_zero]
  rintro ⟨⟨s, g, e⟩, he⟩
  exact h ⟨s, g, e, mem_univ _, he⟩

namespace Dry

theorem labX_inj (h : S.Dry) {s' : ℝ} {g' : SO}
    (he : sp (S.labX s g) = sp (S.labX s' g')) :
    s = s' ∧ SO.ang g = SO.ang g' := by
  constructor
  · rw [← S.labTime_rad s, ← h.rad_sp_labX _ g, he, h.rad_sp_labX, S.labTime_rad]
  · rw [← h.dir_sp_labX s, he, h.dir_sp_labX]

theorem qI_mid_bound (h : S.Dry) : S.qI S.mid ≤ 20 := by
  have hl : -4 ≤ S.mid := by rarith [h.mid_lo, h.c_pos]
  exact (abs_le.mp (h.double.qI_bound _ hl h.mid_hi)).2

end Dry

namespace Valid

variable (h : S.Valid n)
include h

theorem viewLab (s g) :
    View (Cyl.met S.g (S.labX s g)) (S.I.frame (s, S.mid) g) (S.qI S.mid) (S.aI (s, S.mid)) 1 :=
  h.viewI h.mid_hi g

theorem regLab (s g) : S.I.RegularAt 1 (s, S.mid) g := h.regI h.mid_hi g

theorem labP_ne (s g e) : S.labP s g e ≠ 0 := (h.viewLab s g).momentum_ne _

theorem lab_fst_ne (s g e) : (S.lab s g e).1 ≠ 0 := h.sp_labX_ne s g

theorem rad_lab (s g e) : rad (S.lab s g e).2 = 1 := rad_dir (h.labP_ne s g e)

theorem dir_lab (s g e) : dir (S.lab s g e).2 = (S.lab s g e).2 := dir_eq (h.rad_lab s g e)

theorem lab_inj {s' e' : ℝ} {g' : SO} (he : S.lab s g e = S.lab s' g' e') :
    s = s' ∧ g = g' ∧ e = e' := by
  obtain ⟨rfl, ha⟩ := h.labX_inj (congrArg Prod.fst he)
  obtain ⟨rfl, hz⟩ := (h.regLab _ _).meridian_inj (h.viewLab s g) ha
    (zPlus_of_pos h.qI_mid e) (zPlus_of_pos h.qI_mid e').le (congrArg Prod.snd he)
  exact ⟨rfl, rfl, injective_zPlus_of_pos h.qI_mid hz⟩

theorem extend_lab (f s g e) :
    S.labelExtend f (S.lab s g e).1 (S.lab s g e).2 = f s g e := by
  have he : ∃ z : ℝ × SO × ℝ, S.lab z.1 z.2.1 z.2.2 = S.lab s g e := ⟨(s, g, e), rfl⟩
  obtain ⟨hs, hg, hv⟩ := h.lab_inj he.choose_spec
  rw [labelExtend, dite_eq_left he, hs, hg, hv]

theorem roll_lab (f s g e) :
    S.roll f (S.lab s g e).1 (S.lab s g e).2 = f s g e := by
  rw [roll, h.dir_lab, h.extend_lab, h.rad_lab, chi_one, one_mul]

theorem roll_labeled (f) : S.labeled (S.roll f) = f :=
  funext fun s => funext fun g => funext fun e => h.roll_lab f s g e

theorem onBand_lab (band s g e) :
    S.OnBand band (S.lab s g e).1 (S.lab s g e).2 ↔ e ∈ band := by
  simp only [OnBand, h.dir_lab]
  constructor
  · rintro ⟨_, _, _, he, eq⟩
    exact (h.lab_inj eq).2.2 ▸ he
  · exact fun he => ⟨s, g, e, he, rfl⟩

theorem roll_support {f} {band : Set ℝ} (hf : ∀ s g e, f s g e ≠ 0 → e ∈ band)
    (hn : S.roll f x p ≠ 0) : S.OnBand band x p := by
  obtain ⟨s, g, e, _, he⟩ : S.OnBand univ x p := by
    by_contra hh
    exact hn (roll_zero hh f)
  refine ⟨s, g, e, hf s g e ?_, he⟩
  rw [← h.extend_lab f s g e, he]
  exact right_ne_zero_of_mul hn

omit h in
private theorem dir_rotate (R : SO) (p : V 3) : dir (R.1 *ᵥ p) = R.1 *ᵥ dir p := by
  rw [dir, SO.rad_mulVec, ← mulVec_smul, dir]

private theorem onBand_spin' {band : Set ℝ} (he : S.OnBand band x p) (R : SO) :
    S.OnBand band (R.1 *ᵥ x) (R.1 *ᵥ p) := by
  obtain ⟨s, g, e, he, eq⟩ := he
  exact ⟨s, R*g, e, he, by rw [h.lab_spin, eq, dir_rotate]⟩

theorem onBand_spin (band : Set ℝ) (R : SO) (x p) :
    S.OnBand band (R.1 *ᵥ x) (R.1 *ᵥ p) ↔ S.OnBand band x p := by
  refine ⟨fun he => ?_, fun he => h.onBand_spin' he R⟩
  simpa only [mulVec_mulVec, SO.val_inv, SO.transpose_mul, one_mulVec] using
    h.onBand_spin' he R⁻¹

private theorem onBand_shift' {band : Set ℝ} (he : S.OnBand band x p) (a : ℝ) :
    S.OnBand band (exp (-a) • x) p := by
  obtain ⟨s, g, e, he, eq⟩ := he
  exact ⟨s+a, g, e, he, by rw [h.lab_shift, eq]⟩

theorem onBand_shift (band : Set ℝ) (a : ℝ) (x p) :
    S.OnBand band (exp (-a) • x) p ↔ S.OnBand band x p := by
  refine ⟨fun he => ?_, fun he => h.onBand_shift' he a⟩
  have hu := h.onBand_shift' he (-a)
  rwa [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hu

theorem roll_eq (f) (he : S.lab s g e = (x, dir p)) :
    S.roll f x p = chi (rad p) * f s g e := by
  rw [roll, ← h.extend_lab f s g e, he]

theorem roll_spin (R : SO) (f x p) :
    S.roll f (R.1 *ᵥ x) (R.1 *ᵥ p) =
      S.roll (fun s g => f s (R*g)) x p := by
  by_cases hn : S.OnBand univ x p
  · obtain ⟨s, g, e, _, he⟩ := hn
    have eq := h.lab_spin s g e R
    rw [he] at eq
    change _ = (_, R.1 *ᵥ dir p) at eq
    rw [← dir_rotate] at eq
    rw [h.roll_eq _ he, h.roll_eq _ eq, SO.rad_mulVec]
  · rw [roll_zero hn, roll_zero ((h.onBand_spin ..).not.mpr hn)]

theorem roll_shift (a : ℝ) (f x p) :
    S.roll f (exp (-a) • x) p =
      S.roll (fun s => f (s+a)) x p := by
  by_cases hn : S.OnBand univ x p
  · obtain ⟨s, g, e, _, he⟩ := hn
    have eq := h.lab_shift s g e a
    rw [he] at eq
    rw [h.roll_eq _ he, h.roll_eq _ eq]
  · rw [roll_zero hn, roll_zero ((h.onBand_shift ..).not.mpr hn)]

theorem roll_css (f : SO → ℝ → ℝ) {a : ℝ} (ha : 0 < a) (x) :
    S.roll (fun _ => f) (a • x) = S.roll (fun _ => f) x := by
  simpa only [neg_neg, Real.exp_log ha] using
    funext (h.roll_shift (-Real.log a) (fun _ => f) x)

/-! ## Radial and nonradial launch rays -/

private abbrev pm (S : Stage) (s : ℝ) (g : SO) (w : V 2) :=
  momentum (S.I.frame (s, S.mid) g) (S.qI S.mid) 1 w

theorem lab_polar {w : V 2} (hw : w ≠ 0) (s g) :
    S.lab s (g * SO.phase (polarArg w)) (energy (S.qI S.mid) (rad w)) =
      (sp (S.labX s g), dir (momentum (S.I.frame (s, S.mid) g) (S.qI S.mid) 1 w)) := by
  rw [lab, labP, zPlus_energy_of_pos h.qI_mid (rad_pos_iff.mpr hw),
    (h.regLab s g).momentum_phase, polarW_arg, labX, Panel.atFrame_phase, labX]

private theorem label_pm {w : V 2} (hw : w ≠ 0) {c : ℝ} (hc : 0 < c) (s g) :
    S.lab s (g * SO.phase (polarArg w)) (energy (S.qI S.mid) (rad w)) =
      (sp (S.labX s g), dir (c • pm S s g w)) := by
  rw [dir_smul hc, h.lab_polar hw]

theorem no_pole (band s g) {c : ℝ} (hc : 0 < c) :
    ¬S.OnBand band (sp (S.labX s g)) (c • pole (S.I.frame (s, S.mid) g) 1) := by
  rintro ⟨t, g', e, _, he⟩
  rw [dir_smul hc] at he
  obtain ⟨rfl, ha⟩ := h.labX_inj (congrArg Prod.fst he.symm)
  exact (h.regLab s g).dir_pole_ne (h.viewLab s g) ha _ (congrArg Prod.snd he.symm)

theorem onBand_pm (band s g w) {c : ℝ} (hc : 0 < c) :
    S.OnBand band (sp (S.labX s g))
        (c • momentum (S.I.frame (s, S.mid) g) (S.qI S.mid) 1 w) ↔
      w ≠ 0 ∧ energy (S.qI S.mid) (rad w) ∈ band := by
  constructor
  · rintro ⟨t, g', e, hb, he⟩
    rw [dir_smul hc] at he
    obtain ⟨rfl, ha⟩ := h.labX_inj (congrArg Prod.fst he.symm)
    have hz := zPlus_of_pos h.qI_mid e
    have er := (h.regLab s g).meridian_radius (h.viewLab s g) ha hz.le
      (congrArg Prod.snd he.symm)
    rw [← rad_pos_iff, er, energy_zPlus_of_pos h.qI_mid]
    exact ⟨hz, hb⟩
  · rintro ⟨hw, he⟩
    exact ⟨_, _, _, he, h.label_pm hw hc s g⟩

/-! ## Launch of the background -/
end Valid

def labBrightness (S : Stage) (e : ℝ) : ℝ :=
  S.labeled S.launch 0 1 e

namespace Valid
open scoped DecArith

variable (h : S.Valid n)
include h

omit h in
private theorem root_dir_pos (S : Stage) {x : V 4} {p : V 3} (hx : x ≠ 0) (hp : p ≠ 0) :
    0 < S.root x (dir p) ↔ 0 < S.B x p := by
  have hx := rad_pos_iff.mpr hx
  have hp := rad_pos_iff.mpr hp
  rw [B, promote, div_pos_iff_of_pos_right (by positivity)]

omit h in
private theorem root_ray_pos {P : Panel} {q : ℝ → ℝ} {σ : ℝ} {t : ℝ × ℝ} {f : ℝ → ℝ}
    {G : Bichar.Met} (hs : P.Station q σ G t.2)
    (ha : ArcRoot (P.frame t g) (q t.2) σ (S.B (P.atFrame t g))
      (fun z => exp (-t.1) * f z))
    {z : ℝ} (hz : 0 < z) :
    0 < S.root (P.atFrame t g) (P.rayDir q σ t g z) ↔ 0 < f z := by
  obtain ⟨_, hv⟩ := hs.view g
  rw [Panel.rayDir, root_dir_pos S (hs.ne _ _) (hv.momentum_ne _), ha.value_ax hz.le,
    div_pos_iff_of_pos_right (by positivity), div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (Real.exp_pos _)]

private theorem root_ray_zero {P : Panel} {q : ℝ → ℝ} {σ : ℝ} {t : ℝ × ℝ} {f : ℝ → ℝ}
    {G : Bichar.Met} (hs : P.Station q σ G t.2)
    (ha : ArcRoot (P.frame t g) (q t.2) σ (S.B (P.atFrame t g)) f) :
    S.root (P.atFrame t g) (P.rayDir q σ t g 0) = 0 := by
  symm
  apply (h.root_nonneg _ _).eq_or_lt.resolve_right
  obtain ⟨_, hv⟩ := hs.view g
  rw [Panel.rayDir, root_dir_pos S (hs.ne _ _) (hv.momentum_ne _), ha.value_ax le_rfl]
  simp

variable {t : ℝ × ℝ}

theorem rayI_pos (hy : t.2 < S.Y - S.h) (g : SO) {z : ℝ} (hz : 0 < z) :
    0 < S.root (S.I.atFrame t g) (S.I.rayDir S.qI 1 t g z) ↔ 0 < S.shot.I.f t.2 z :=
  root_ray_pos (h.stationI hy) (h.arcI hy g) hz

theorem rayI_zero (hy : t.2 < S.Y - S.h) (g : SO) :
    S.root (S.I.atFrame t g) (S.I.rayDir S.qI 1 t g 0) = 0 :=
  h.root_ray_zero (h.stationI hy) (h.arcI hy g)

theorem rayE_pos (hl : -1.5*S.b < t.2) (hx : t.2 < S.Y - S.c) (g : SO) {z : ℝ} (hz : 0 < z) :
    0 < S.root (S.E.atFrame t g) (S.E.rayDir S.qE (-1) t g z) ↔ 0 < S.shot.E.f t.2 z :=
  root_ray_pos (h.stationE hx) (h.arcE hl hx g) hz

theorem rayE_zero (hl : -1.5*S.b < t.2) (hx : t.2 < S.Y - S.c) (g : SO) :
    S.root (S.E.atFrame t g) (S.E.rayDir S.qE (-1) t g 0) = 0 :=
  h.root_ray_zero (h.stationE hx) (h.arcE hl hx g)

theorem labBrightness_nonneg (e) : 0 ≤ S.labBrightness e := h.root_nonneg _ _

theorem launch_lab (s g e) :
    S.launch (S.lab s g e).1 (S.lab s g e).2 = S.labBrightness e := by
  rw [launch, lab_fst, h.tx_labX, labBrightness, labeled, launch, lab_fst, h.tx_labX]
  conv_lhs =>
    rw [← zero_add s, S.labX_shift, h.lab_shift]
    change S.root _ (S.lab _ _ _).2
    rw [h.root_css (Real.exp_pos _), ← mul_one g, S.labX_spin, h.lab_spin]
  exact h.root_spin ..

theorem labBrightness_pos (e) :
    0 < S.labBrightness e ↔ e ∈ S.shot.prim ∨ -e ∈ S.shot.sec := by
  have hz := zPlus_of_pos h.qI_mid e
  rw [← h.launch_lab 0 1 e, launch, lab_fst, h.tx_labX]
  refine (h.rayI_pos (t := (0, S.mid)) h.mid_hi 1 hz).trans ?_
  refine (h.double.gasI _ h.mid_hi _ hz).trans ?_
  rw [energy_zPlus_of_pos h.qI_mid]

theorem launch_blank (he : S.OnBand (Ioo 0 0.1) x p) : S.launch x p = 0 := by
  obtain ⟨s, g, e, ⟨hl, hu⟩, he⟩ := he
  have hz : S.labBrightness e = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (h.labBrightness_nonneg _)
    rcases (h.labBrightness_pos e).mp hpos with hpos|hpos
    · darith [hu, (h.double.primary hpos).1]
    · darith [hl, (h.double.secondary hpos).1]
  rw [← h.launch_lab s g e, he] at hz
  have hp : Profile 1 (S.launch x) := h.root_profile _
  rw [hp p, hz, mul_zero]

/-! ## Reduced brightness -/

theorem labFactor_pos (e) : 0 < S.labFactor e := by
  have hz := zPlus_of_pos h.qI_mid e
  have hx := rad_pos_iff.mpr (S.labX_ne 0 1)
  have hp := rad_pos_iff.mpr (h.labP_ne 0 1 e)
  unfold labFactor
  positivity

theorem reducedI_lab (U g e) :
    S.reducedI U S.mid g (zPlus (S.qI S.mid) e) =
      S.labFactor e * S.labeled (fun x => U (tx 0 x)) 0 g e := by
  rw [labFactor, labeled, lab_fst, lab_snd, h.tx_labX]
  have hx : rad (S.labX 0 g) = rad (S.labX 0 1) := by
    rw [← mul_one g, S.labX_spin, SO.rad_spin]
  have hp : rad (S.labP 0 g e) = rad (S.labP 0 1 e) := by
    rw [← mul_one g, h.labP_spin, SO.rad_mulVec]
  rw [reducedI, Panel.reduced, phys, ← hx, ← hp]
  unfold labX labP
  ring

section overlap

variable {z : ℝ} (hl : S.c < t.2) (hu : t.2 < S.Y - S.h) (hz : 0 < z) (g : SO)
include hl hu hz

theorem momentum_match :
    momentum (S.E.frame (t.1 - S.shot.w t.2, S.Y - t.2) g)
        (S.qE (S.Y - t.2)) (-1) (ax (2*S.qI t.2/z)) =
      ((2*S.qI t.2/z)/z) • momentum (S.I.frame t (g * SO.phase π)) (S.qI t.2) 1 (ax z) := by
  have ef : S.E.frame (t.1 - S.shot.w t.2, S.Y - t.2) g = S.I.frame t g * swapFrame (S.qI t.2) := by
    rw [h.frame_match hl hu, Matrix.mul_assoc, swapFrame_mul, Matrix.mul_one]
  have hw : ax (-z) ≠ 0 := fun e => neg_ne_zero.mpr hz.ne' (congrFun e 0)
  have ew : ax (2*S.qI t.2/z) = swapW (S.qI t.2) (ax (-z)) := by
    rw [swapW_ax, div_neg, neg_neg]
  rw [ef, h.qE_match hl hu, ew, momentum_swap (h.double.qI_pos _ hl hu) hw,
    (h.regI hu g).momentum_phase, polarW_pi, swapScale, dot_ax, ax_zero, neg_mul_neg,
    div_div]

theorem ray_match :
    S.E.rayDir S.qE (-1) (t.1 - S.shot.w t.2, S.Y - t.2) g (2*S.qI t.2/z) =
      S.I.rayDir S.qI 1 t (g * SO.phase π) z := by
  have hp : 0 < S.qI t.2 := h.double.qI_pos _ hl hu
  rw [Panel.rayDir, h.momentum_match hl hu hz, dir_smul (by positivity), Panel.rayDir]

end overlap

variable {U : V 4 → V 3 → ℝ} (hc : ∀ (b : ℝ), 0 < b → ∀ x, x ≠ 0 → U (b • x) = U x)
include hc

theorem reduced_match {y z : ℝ} (hl : S.c < y) (hu : y < S.Y - S.h) (hz : 0 < z) (g : SO) :
    S.reducedE U (S.Y-y) g (2*S.qI y/z) =
      exp (-S.shot.w y) ^ 2 * S.reducedI U y (g * SO.phase π) z := by
  let v := (0 - S.shot.w y, S.Y-y)
  have hv : v.2 < S.Y - S.c := sub_lt_sub_left hl _
  have hq : 0 < S.qI y := h.double.qI_pos _ hl hu
  let z' := 2*S.qI y/z
  let g' := g * SO.phase π
  let x := S.I.atFrame (0, y) g'
  let k := momentum (S.I.frame (0, y) g') (S.qI y) 1 (ax z)
  have kn : k ≠ 0 := (h.viewI hu g').momentum_ne _
  have ex : x = S.E.atFrame v g :=
    (Panel.atFrame_phase _).trans (h.atFrame_match (t := (0, y)) hl hu g)
  have ek : momentum (S.E.frame v g) (S.qE v.2) (-1) (ax z') = (z'/z) • k :=
    h.momentum_match (t := (0, y)) hl hu hz g
  have hh : Homo (-4) (phys U x) := promote_homo 2 U x
  have hp : 0 < z' := by unfold z'; positivity
  refine (S.similarE.reduced (h.regE hv g) hc S.qE (-1) z').trans ?_
  rw [ek, ← ex, hh (div_pos hp hz) kn, show v.1 = _ from zero_sub _, _root_.zpow_neg, zpow_ofNat]
  change _ = _ * (z^4 * phys U x k)
  field_simp

theorem reducedE_lab (g e) :
    S.reducedE U (S.Y-S.mid) g (zPlus (S.qE (S.Y-S.mid)) e) =
      exp (-S.shot.w S.mid) ^ 2 * (S.labFactor (-e) *
        S.labeled (fun x => U (tx 0 x)) 0 (g * SO.phase π) (-e)) := by
  rw [← h.reducedI_lab, ← h.reduced_match hc h.mid_lo h.mid_hi (zPlus_of_pos h.qI_mid _),
    zPlus_rev h.qI_mid, neg_neg, h.qE_match h.mid_lo h.mid_hi]

end Valid

/-- Smooth launch data in families can be tested on any smooth variation,
in particular varying simultaneously the parameters, position, and momentum. -/
def SmoothLabels (k : ℕ∞ω) (f : L → ℝ → SO → ℝ → ℝ) (a : L) : Prop :=
  ∀ (s : L → ℝ) (g : L → SO) (e : L → ℝ),
    ContDiffAt ℝ k s a → ContDiffAt ℝ k (fun y => (g y).1) a → ContDiffAt ℝ k e a →
      ContDiffAt ℝ k (fun y => f y (s y) (g y) (e y)) a

/-! ## Smoothness -/

namespace SmoothAt

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {F : D → Stage} {a : L} {u : L → D}

private theorem level (le : k ≤ n) : k ≤ ((n+2 : ℕ) : ℕ∞ω) :=
  le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))

section

variable (h : SmoothAt n F (u a)) (hv : (F (u a)).Valid n)
  (le : k ≤ n) (du : ContDiffAt ℝ k u a)
include h le du

theorem cd_met {x : L → V 4} (dx : ContDiffAt ℝ k x a) (hx : x a ≠ 0) :
    ContDiffAt ℝ k (fun y => Cyl.met (F (u y)).g (x y)) a :=
  EAlg.mat.contDiff.contDiffAt.comp a (((h.g hx).of_le le).comp a (du.prodMk dx) :)

theorem cd_mid : ContDiffAt ℝ k (fun y => (F (u y)).mid) a :=
  (h.mid.of_le (level le)).comp a du

include hv

theorem cd_qMid : ContDiffAt ℝ k (fun y => (F (u y)).qI (F (u y)).mid) a :=
  (((h.qI hv.mid_hi).of_le (level le)).comp a (du.prodMk (h.cd_mid le du)) :)

theorem cd_labTime {r : L → ℝ} (dr : ContDiffAt ℝ k r a) (hr : 0 < r a) :
    ContDiffAt ℝ k (fun y => (F (u y)).labTime (r y)) a :=
  ((contDiffAt_const.mul dr).log (by change 8 * r a ≠ 0; positivity)).neg.sub
    (((h.lagI hv.mid_hi).of_le (level le)).comp a (du.prodMk (h.cd_mid le du)) :)

section
variable {s : L → ℝ} {g : L → SO}
  (ds : ContDiffAt ℝ k s a) (dg : ContDiffAt ℝ k (fun y => (g y).1) a)
include ds dg

theorem cd_labX : ContDiffAt ℝ k (fun y => (F (u y)).labX (s y) (g y)) a :=
  ((h.panelI (t := (s a, _)) hv.mid_hi _).of_le (level le)).atFrame
    (H := fun y => (F y).I) du (ds.prodMk (h.cd_mid le du)) dg

theorem cd_labFrame : ContDiffAt ℝ k
    (fun y => (F (u y)).I.frame (s y, (F (u y)).mid) (g y)) a := by
  have le' : k + 1 ≤ ((n+2 : ℕ) : ℕ∞ω) :=
    (add_le_add_left le 1).trans (by push_cast; exact add_le_add (le_refl _) (by decide))
  exact ((h.panelI (t := (s a, _)) hv.mid_hi _).of_le le').frame
    (H := fun y => (F y).I) du (ds.prodMk (h.cd_mid le du)) dg

variable {e : L → ℝ} (de : ContDiffAt ℝ k e a)
include de

theorem cd_labP : ContDiffAt ℝ k (fun y => (F (u y)).labP (s y) (g y) (e y)) a :=
  cd_momentum (h.cd_labFrame hv le du ds dg) (hv.viewLab _ _).det
    (h.cd_qMid hv le du) contDiffAt_const
    (contDiff_ax.contDiffAt.comp a
      (cd_zPlus_of_pos (h.cd_qMid hv le du) de hv.qI_mid))

theorem cd_lab : ContDiffAt ℝ k (fun y => (F (u y)).lab (s y) (g y) (e y)) a :=
  (h.cd_labX hv le du ds dg).sp.prodMk
    ((contDiffAt_dir (hv.labP_ne _ _ _)).comp a (h.cd_labP hv le du ds dg de) :)

end

theorem cd_labFactor {e : L → ℝ} (de : ContDiffAt ℝ k e a) :
    ContDiffAt ℝ k (fun y => (F (u y)).labFactor (e y)) a := by
  have dx := h.cd_labX (s := fun _ => 0) (g := fun _ => 1)
    hv le du contDiffAt_const contDiffAt_const
  have dp := h.cd_labP (s := fun _ => 0) (g := fun _ => 1)
    hv le du contDiffAt_const contDiffAt_const de
  have hx := (F (u a)).labX_ne 0 1
  have hp := hv.labP_ne 0 1 (e a)
  exact ((cd_zPlus_of_pos (h.cd_qMid hv le du) de hv.qI_mid).pow _).div
    ((((contDiffAt_rad hx).comp a dx).pow 2).mul
      (((contDiffAt_rad hp).comp a dp).pow 4))
    (mul_ne_zero (pow_ne_zero _ (rad_eq_zero.not.mpr hx))
      (pow_ne_zero _ (rad_eq_zero.not.mpr hp)))

omit hv in
theorem cd_launch {x p : L → V 3} (dx : ContDiffAt ℝ k x a) (dp : ContDiffAt ℝ k p a)
    (hx : x a ≠ 0) :
    ContDiffAt ℝ k (fun y => (F (u y)).launch (x y) (p y)) a := by
  have hn : tx 0 (x a) ≠ 0 := fun he => hx <| by rw [← sp_tx 0 (x a), he, sp_zero]
  exact (((h.root hn (p a)).of_le le).comp a
    (du.prodMk ((contDiffAt_const.tx dx).prodMk dp)) :)

theorem cd_labBrightness {e : L → ℝ} (de : ContDiffAt ℝ k e a) :
    ContDiffAt ℝ k (fun y => (F (u y)).labBrightness (e y)) a := by
  have dl := h.cd_lab (s := fun _ => 0) (g := fun _ => 1)
    hv le du contDiffAt_const contDiffAt_const de
  exact h.cd_launch le du dl.fst dl.snd (hv.lab_fst_ne _ _ _)

end
end SmoothAt

theorem Valid.cd_labFactor (h : S.Valid n) :
    ContDiff ℝ n S.labFactor :=
  contDiff_iff_contDiffAt.mpr fun e =>
    h.smooth.cd_labFactor (a := e) (u := fun _ => 0) h le_rfl contDiffAt_const contDiffAt_id

theorem Valid.cd_labBrightness (h : S.Valid n) :
    ContDiff ℝ n S.labBrightness :=
  contDiff_iff_contDiffAt.mpr fun e =>
    h.smooth.cd_labBrightness (a := e) (u := fun _ => 0) h le_rfl contDiffAt_const contDiffAt_id

theorem Valid.exists_lit_interval (h : S.Valid n) :
    ∃ e ∈ Ioo 1000 2000, ∀ᶠ e' in 𝓝 e, 0 < S.labBrightness (-e') := by
  obtain ⟨e, he⟩ := h.double.sec
  have hp : 0 < S.labBrightness (-e) := (h.labBrightness_pos _).mpr (.inr (by simpa))
  exact ⟨e, h.double.secondary he,
    (h.cd_labBrightness.continuous.comp continuous_neg).continuousAt.eventually (lt_mem_nhds hp)⟩

/-! ## Smooth installation of compact energy data -/

namespace Valid

private theorem extend_band {f} {M : ℝ} (hsupp : ∀ s g e, f s g e ≠ 0 → |e| ≤ M)
    (hne : S.labelExtend f x (dir p) ≠ 0) :
    S.OnBand {e | |e| ≤ M} x p := by
  unfold labelExtend at hne
  split at hne
  case isTrue he => exact ⟨_, _, _, hsupp _ _ _ hne, he.choose_spec⟩
  case isFalse => exact False.elim (hne rfl)

private theorem extend_bound (h : S.Valid n) {f} {M : ℝ}
    (hsupp : ∀ s g e, f s g e ≠ 0 → |e| ≤ M)
    (s g w) {c : ℝ} (hc : 0 < c)
    (hne : S.labelExtend f (sp (S.labX s g)) (dir (c • pm S s g w)) ≠ 0) :
    rad w ≤ 2*M+10 ∧ 2*S.qI S.mid ≤ (2*M+10) * rad w := by
  have hb := (h.onBand_pm _ s g w hc).mp (extend_band hsupp hne)
  let e := energy (S.qI S.mid) (rad w)
  have he : |e| ≤ M := hb.2
  have hz := rad_pos_iff.mpr hb.1
  have hn : |-e| ≤ M := by rwa [abs_neg]
  rw [← div_le_iff₀ hz, ← zPlus_energy_of_pos h.qI_mid hz, zPlus_rev h.qI_mid]
  exact ⟨zPlus_bound h.qI_mid_bound he, zPlus_bound h.qI_mid_bound hn⟩

private theorem extend_pm (h : S.Valid n) (f s g) {w : V 2} (hw : w ≠ 0) {c : ℝ} (hc : 0 < c) :
    S.labelExtend f (sp (S.labX s g)) (dir (c • pm S s g w)) =
    f s (g * SO.phase (polarArg w)) (energy (S.qI S.mid) (rad w)) := by
  rw [← h.extend_lab f s _ _, h.label_pm hw hc]

section

variable {F : L → Stage} {a : L}
    {f : L → ℝ → SO → ℝ → ℝ} {s : L → ℝ} {g : L → SO} {M : ℝ}
    (hv : ∀ᶠ y in 𝓝 a, (F y).Valid n)
    (hs : ∀ᶠ y in 𝓝 a, ∀ s g e, f y s g e ≠ 0 → |e| ≤ M)
    (dq : ContDiffAt ℝ k (fun y => (F y).qI (F y).mid) a)
    (ds : ContDiffAt ℝ k s a)
    (dg : ContDiffAt ℝ k (fun y => (g y).1) a)
    (df : SmoothLabels k f a)
include hv hs dq ds dg df

private theorem cd_pm {c : L → ℝ} {w : L → V 2}
    (dc : ContDiffAt ℝ k c a) (dw : ContDiffAt ℝ k w a) (hc : 0 < c a) :
    ContDiffAt ℝ k (fun y => (F y).labelExtend (f y) (sp ((F y).labX (s y) (g y)))
      (dir (c y • pm (F y) (s y) (g y) (w y)))) a := by
  have hc := dc.continuousAt.eventually (lt_mem_nhds hc)
  by_cases hw : w a = 0
  · have ha : (2*M+10) * rad (w a) < 2*(F a).qI (F a).mid := by
      rw [hw, rad_zero, mul_zero]
      exact mul_pos (by norm_num) hv.self_of_nhds.qI_mid
    have eh := (continuousAt_const.mul (continuous_rad.continuousAt.comp
      dw.continuousAt)).eventually_lt (continuousAt_const.mul dq.continuousAt) ha
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hv, hs, hc, eh] with y hy hs hc h
    by_contra hn
    exact (hy.extend_bound hs _ _ _ hc hn).2.not_gt h
  · have dw' := (contDiffAt_rad hw).comp a dw
    have de : ContDiffAt ℝ k (fun y => energy ((F y).qI (F y).mid) (rad (w y))) a :=
      (((dw'.pow 2).div_const _).sub dq).div dw' (rad_eq_zero.not.mpr hw)
    have dg' : ContDiffAt ℝ k (fun y => (g y * SO.phase (polarArg (w y))).1) a :=
      dg.matrix_mul ((cd_phase_arg hw).comp a dw)
    refine (df _ _ _ ds dg' de).congr_of_eventuallyEq ?_
    filter_upwards [hv, hc, dw.continuousAt.eventually_ne hw] with y hy hc hw
    exact hy.extend_pm _ _ _ hw hc

private theorem cd_at_labX
    (dG : ContDiffAt ℝ k (fun y => Cyl.met (F y).g ((F y).labX (s y) (g y))) a)
    (dA : ContDiffAt ℝ k (fun y => (F y).I.frame (s y, (F y).mid) (g y)) a)
    {p : L → V 3} (dp : ContDiffAt ℝ k p a) (hp : p a ≠ 0) :
    ContDiffAt ℝ k (fun y =>
      (F y).labelExtend (f y) (sp ((F y).labX (s y) (g y))) (dir (p y))) a := by
  have hr := SmoothRay.mk (σ := 1) dG dA dq.continuousAt dp hp
    (hv.mono fun y hy => ⟨_, hy.viewLab _ _⟩)
  refine hr.smooth (M := 2*M+10)
    (B := fun y p => (F y).labelExtend (f y) (sp ((F y).labX (s y) (g y))) (dir p)) ?_
    (fun _ _ => cd_pm hv hs dq ds dg df)
  filter_upwards [hv, hs] with y hy hs
  intro c hc
  constructor
  · by_contra hn
    exact hy.no_pole _ _ _ hc (extend_band hs hn)
  · intro w hw
    by_contra hn
    exact (hy.extend_bound hs _ _ _ hc hn).1.not_gt hw

end
end Valid

section

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {F : D → Stage}

theorem SmoothAt.cd_roll
    {a : L} {u : L → D} {x p : L → V 3} {f : L → ℝ → SO → ℝ → ℝ} {M : ℝ}
    (h : SmoothAt n F (u a)) (hv : ∀ᶠ y in 𝓝 a, (F (u y)).Valid n)
    (le : k ≤ n)
    (du : ContDiffAt ℝ k u a) (dx : ContDiffAt ℝ k x a) (dp : ContDiffAt ℝ k p a)
    (hx : x a ≠ 0)
    (hs : ∀ᶠ y in 𝓝 a, ∀ s g e, f y s g e ≠ 0 → |e| ≤ M)
    (df : SmoothLabels k f a) :
    ContDiffAt ℝ k (fun y => (F (u y)).roll (f y) (x y) (p y)) a := by
  unfold roll
  rw [show chi = (fun r => chi r ^ 1) from funext fun _ => (pow_one _).symm]
  refine contDiffAt_masked (le.trans (nat_le_top _)) one_ne_zero dp ?_
  intro hp
  have hx' := dx.continuousAt.eventually_ne hx
  obtain ⟨g, dg, eg⟩ := SO.exists_cd_ang ((contDiffAt_dir hx).comp a dx)
    (hx'.mono fun _ hy => rad_dir hy)
  have v := hv.self_of_nhds
  have ds := h.cd_labTime v le du ((contDiffAt_rad hx).comp a dx) (rad_pos_iff.mpr hx)
  refine (Valid.cd_at_labX (F := fun y => F (u y)) hv hs (h.cd_qMid v le du) ds dg df
    (h.cd_met le du (h.cd_labX v le du ds dg) ((F (u a)).labX_ne _ _))
    (h.cd_labFrame v le du ds dg)
    dp hp).congr_of_eventuallyEq ?_
  filter_upwards [hv, hx', eg] with y vy hx eg
  simp only [Function.comp_apply] at eg ⊢
  rw [vy.labX_eq _ hx eg, sp_tx]

theorem SmoothAt.cd_roll_family {a : D} {f : D → ℝ → SO → ℝ → ℝ} {M : ℝ}
    (h : SmoothAt n F a) (hv : ∀ᶠ y in 𝓝 a, (F y).Valid n)
    (le : k ≤ n)
    (hx : x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 a, ∀ s g e, f y s g e ≠ 0 → |e| ≤ M)
    (df : SmoothLabels k (fun y => f y.1) (a, x, p)) :
    ContDiffAt ℝ k (fun y => (F y.1).roll (f y.1) y.2.1 y.2.2) (a, x, p) :=
  SmoothAt.cd_roll h ((continuous_fst.tendsto (a, x, p)).eventually hv) le
    contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hx
    ((continuous_fst.tendsto (a, x, p)).eventually hs) df

end

end Stage

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
