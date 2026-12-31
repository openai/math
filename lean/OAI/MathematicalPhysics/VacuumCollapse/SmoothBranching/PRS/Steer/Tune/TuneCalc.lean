module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune.Tune

/-!
# Tunable rates: calculus of the readings

The pattern dual to a metric perturbation is linear in the perturbation,
works smoothly with auxiliary parameters, and gives the first variations of the
sheet's gravity and wind (the latter is `Sweeps.drift`).

As in `Eye.Spin`, the most convenient path for computing the variations
is linear in chamber components, independent of nonlinear projection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar Cyl
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {i : Bool} {x : V 3}

/-! ## Parameter regularity -/

section

lemma cd2 {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {z : P × Q} {f : P × Q → ℝ} {n m : ℕ∞ω}
    (h : ContDiffAt ℝ n f z) (hle : m+1 ≤ n) :
    ContDiffAt ℝ m (fun y => fderiv ℝ (fun x => f (y.1, x)) y.2) z :=
  (h.comp (f := fun t => (t.1.1, t.2)) (z, z.2)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)).fderiv
      (f := fun y x => f (y.1, x)) contDiffAt_snd hle

lemma cut {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {p : P} {f : P × ℝ → Q} {n : ℕ∞ω}
    (h : ContDiffAt ℝ n f (p, 0.1)) :
    ContDiffAt ℝ n (fun y => f (y, 0.1)) p :=
  h.comp (f := fun y => (y, 0.1)) p (contDiffAt_id.prodMk contDiffAt_const)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {g : P → Fabric} {n : ℕ∞ω}
    (hg : ∀ z, ContDiffAt ℝ n (fun z => Eye.G (g z.1) i z.2) (p, z))
include hg

lemma cd_pt (x : V 3) (r : ℝ) : ContDiffAt ℝ n
    (fun y => Eye.G (g y.1.1) i (Eye.pt y.2 y.1.2)) ((p, x), r) :=
  (hg _).comp (f := fun y => (y.1.1, Eye.pt y.2 y.1.2)) ((p, x), r)
    (contDiffAt_fst.fst.prodMk (contDiffAt_const.tx (contDiffAt_snd.smul contDiffAt_fst.snd)))

lemma cd_value (x : V 3) (r : ℝ) : ContDiffAt ℝ n
    (fun y => value (g y.1.1) i y.1.2 y.2) ((p, x), r) :=
  (contDiffAt_pi.mp (contDiffAt_pi.mp (cd_pt hg x r) 0) 0).div_const 2

lemma cd_area (x : V 3) (r : ℝ) : ContDiffAt ℝ n
    (fun y => area (g y.1.1) i y.1.2 y.2) ((p, x), r) :=
  ((contDiffAt_pi.mp (cd_pt hg x r) 0).sp.dotProduct contDiffAt_fst.snd).neg

lemma cd_dvalue (x : V 3) (r : ℝ) {m : ℕ∞ω} (hle : m+1 ≤ n) :
    ContDiffAt ℝ m (fun y => deriv (value (g y.1.1) i y.1.2) y.2) ((p, x), r) :=
  (cd2 (cd_value hg x r) hle).clm_apply contDiffAt_const

/-- Joint smoothness in parameters and angle. -/
public lemma answer_cd {h : P → Fabric}
    (hh : ∀ z, ContDiffAt ℝ n (fun z => Eye.G (h z.1) i z.2) (p, z))
    (c : Eye.Crown (g p) i x) (hx : rad x = 1) {m : ℕ∞ω} (hle : m+2 ≤ n) :
    ContDiffAt ℝ m (fun y => answer (g y.1) (h y.1) i y.2) (p, x) := by
  have l₂ : m+1+1 ≤ n := by simpa [add_assoc, one_add_one_eq_two] using hle
  have l₁ : m+1 ≤ n := (self_le_add_right _ _).trans l₂
  have l₀ : m ≤ m+1 := self_le_add_right _ _
  have h0 := cut (contDiffAt_pi.mp (cd_pt hh x 0.1) 0)
  have g00 := contDiffAt_pi.mp (contDiffAt_pi.mp (cd_pt hg x 0.1) 0) 0
  have ds : ContDiffAt ℝ (m+1)
      (fun y => Eye.displacement (g y.1) (h y.1) i y.2) (p, x) := by
    exact ((contDiffAt_pi.mp h0 0).neg.of_le l₁).div
      (cut ((cd2 g00 l₂).clm_apply contDiffAt_const)) c.slope_ne
  have d := ds.of_le l₀
  have ah := cd_area hh x 0.1
  have ag := cd_area hg x 0.1
  have a := cut (ag.of_le (l₀.trans l₁))
  refine ContDiffAt.prodMk ?_ (ContDiffAt.sub ?_ ?_)
  · have dg := cut (cd_dvalue hg x 0.1 l₁)
    have dh := cut (cd_dvalue hh x 0.1 l₁)
    have dd := cut ((cd2 (cd_dvalue hg x 0.1 l₂) le_rfl).clm_apply
      (contDiffAt_const (c := 1)))
    have da := cut ((cd2 ag l₁).clm_apply (contDiffAt_const (c := 1)))
    have u := (cut (ah.of_le (l₀.trans l₁))).add (da.mul d)
    exact ((dh.add (dd.mul d)).sub ((dg.div a c.scale_ne).mul u)).div a c.scale_ne
  · have ds' : ContDiffAt ℝ (m+1)
        (fun y => Eye.displacement (g y.1) (h y.1) i (dir y.2)) (p, x) := by
      have ne := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
      rw [← dir_eq hx] at ds
      exact ds.comp (f := fun y => (y.1, dir y.2)) (p, x)
        (contDiffAt_fst.prodMk ((contDiffAt_dir ne).comp (p, x) contDiffAt_snd))
    exact contDiffAt_pi.mpr fun _ => (cd2 ds' le_rfl).clm_apply contDiffAt_const
  · have v := h0.sp.of_le (l₀.trans l₁)
    exact (contDiffAt_const.div a c.scale_ne).smul
      (v.sub ((v.dotProduct contDiffAt_snd).smul contDiffAt_snd))

end

variable {g h k l : Fabric}

lemma radial_d (hg : ContDiff ℝ 3 (Eye.G g i)) (x : V 3) (r : ℝ) :
    DifferentiableAt ℝ (value g i x) r ∧
    DifferentiableAt ℝ (area g i x) r ∧
    DifferentiableAt ℝ (deriv (value g i x)) r := by
  have h (z : V 4) : ContDiffAt ℝ 3 (fun z => Eye.G ((fun _ => g) z.1) i z.2) (r, z) :=
    hg.comp_contDiffAt _ contDiffAt_snd
  exact ⟨(cd_value (g := fun _ => g) h x r |>.comp r (contDiffAt_const.prodMk contDiffAt_id))
      |>.differentiableAt (by decide),
    (cd_area (g := fun _ => g) h x r |>.comp r (contDiffAt_const.prodMk contDiffAt_id))
      |>.differentiableAt (by decide),
    (cd_dvalue (g := fun _ => g) (m := 2) h x r le_rfl |>.comp r
      (contDiffAt_const.prodMk contDiffAt_id)) |>.differentiableAt (by decide)⟩

/-! ## Linearity -/

public lemma answer_mix (c : Eye.Crown g i x)
    (hg : ContDiff ℝ 3 (Eye.G g i)) (hh : ContDiff ℝ 3 (Eye.G h i))
    (hk : ContDiff ℝ 3 (Eye.G k i)) (hx : rad x = 1)
    {r s : ℝ} (hl : Eye.G l i = r • Eye.G h i + s • Eye.G k i) :
    answer g l i x = r • answer g h i x + s • answer g k i x := by
  refine Prod.ext ?_ (Eye.read_mix c hg hh hk hx hl)
  change heat g l i x = r * heat g h i x + s * heat g k i x
  have hv : value l i x = r • value h i x + s • value k i x := by
    funext t
    simp only [value, hl, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, add_div, mul_div_assoc]
  have ha : area l i x 0.1 = r * area h i x 0.1 + s * area k i x 0.1 := by
    rw [area, hl]
    change -((r • sp (Eye.G h i _ 0) + s • sp (Eye.G k i _ 0)) ⬝ᵥ x) = _
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      neg_add, ← mul_neg, ← mul_neg]
    rfl
  have hd : Eye.displacement g l i x =
      r * Eye.displacement g h i x + s * Eye.displacement g k i x := by
    rw [Eye.displacement, ← Eye.G, hl, Pi.add_apply, Matrix.add_apply, neg_add, add_div]
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, ← mul_neg, mul_div_assoc]
    rfl
  unfold heat
  rw [hd, ha, hv, deriv_add ((radial_d hh x _).1.const_smul r) ((radial_d hk x _).1.const_smul s),
    deriv_const_smul_field, deriv_const_smul_field, smul_eq_mul, smul_eq_mul]
  dsimp only
  ring

/-! ## Variation -/

open Geometry

lemma path_grav (hg : ContDiff ℝ 3 (Eye.G g i)) (hh : ContDiff ℝ 3 (Eye.G h i))
    (hx : rad x = 1) (f : Sheet) (t : ℝ) :
    let r := f.r 0 x
    f.grav (Eye.path g h i t) x =
      (deriv (value g i x) r + t * deriv (value h i x) r) /
        (area g i x r + t * area h i x r) := by
  intro r
  let p := Eye.path g h i t
  have dp : Differentiable ℝ p :=
    fun _ => (hg.differentiable (by decide) _).add
      ((hh.differentiable (by decide) _).const_smul t)
  have dt : DifferentiableAt ℝ (timeSq p) (r • x) :=
    differentiableAt_pi.mp (differentiableAt_pi.mp ((dp _).comp (r • x)
      ((differentiableAt_const 0).tx differentiableAt_id)) 0) 0
  have num : fderiv ℝ (timeSq p) (r • x) x / 2 =
      deriv (value g i x) r + t * deriv (value h i x) r := by
    have dr : HasDerivAt (fun r : ℝ => r • x) x r := by
      simpa using (hasDerivAt_id' r).smul_const x
    refine ((dt.hasFDerivAt.comp_hasDerivAt _ dr).div_const 2).unique
      (((radial_d hg x r).1.hasDerivAt.add
        ((radial_d hh x r).1.hasDerivAt.const_mul t)).congr_of_eventuallyEq ?_)
    apply Filter.Eventually.of_forall
    intro u
    change (_ + t * _) / 2 = _ / 2 + t * (_ / 2)
    rw [add_div, mul_div_assoc]
    rfl
  have den : -bil (p (Eye.pt r x)) (tx 1 0) (tx 0 x) =
      area g i x r + t * area h i x r := by
    rw [← Eye.T, Eye.bil_T]
    change -((sp _ + t • sp _) ⬝ᵥ x) = _
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, neg_add, ← mul_neg]
    rfl
  have e : (f.phase 0 x).1 = r • x := by
    change r • angle x = _
    rw [angle_eq hx]
  rw [← num, ← den, Sheet.grav, angle_eq hx, Sheet.pt, e, div_neg, div_div, neg_div]
  rfl

lemma path_d {r : ℝ → ℝ} {d : ℝ} (hr : HasDerivAt r d 0) {φ ψ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ (r 0)) (hψ : DifferentiableAt ℝ ψ (r 0)) :
    HasDerivAt (fun t => φ (r t) + t * ψ (r t))
      (ψ (r 0) + deriv φ (r 0) * d) 0 := by
  rw [add_comm]
  simpa using! (hφ.hasDerivAt.comp _ hr).add ((hasDerivAt_id' (0 : ℝ)).mul
    (hψ.hasDerivAt.comp _ hr))

/-- Variation in the linear chamber family. -/
public theorem d_answer [Sheet.CSSAPI]
    (hg : ContDiff ℝ 3 (Eye.G g i)) (hh : ContDiff ℝ 3 (Eye.G h i))
    {f : ℝ → Sheet} (s : Eye.Sweeps g h i f) (hx : rad x = 1) :
    HasDerivAt (fun t => ((f t).grav (Eye.path g h i t) x, (f t).wind (Eye.path g h i t) x))
      (answer g h i x) 0 := by
  refine HasDerivAt.prodMk ?_ ((s.d_wind x hx).hasDerivAt.congr_deriv (s.drift hx))
  simp_rw [path_grav hg hh hx]
  have e : (f 0).r 0 x = 0.1 := by rw [s.base]; rfl
  have hne : area g i x 0.1 ≠ 0 := (s.crown x hx).scale_ne
  have dr := s.d_moves hx
  refine ((path_d dr (radial_d hg x _).2.2 (radial_d hh x _).2.2).div
    (path_d dr (radial_d hg x _).2.1 (radial_d hh x _).2.1) (by simpa [e])).congr_deriv ?_
  rw [e, zero_mul, add_zero, zero_mul, add_zero, heat]
  rw [div_mul_eq_mul_div, sub_div (a := _ + _), div_div, sq, sub_div, mul_div_mul_right _ _ hne]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune
