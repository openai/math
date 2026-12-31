module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.SphereCap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Toll readings

Local observations, both trial and actual. Also the interpolation
result `zoom` used for very localized readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll

noncomputable section
open SmoothBranching
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter SmoothBranching.Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Geometry SmoothBranching.World SmoothBranching.Ultra
open SmoothBranching.Geometry.Neck (north)

@[expose] public section

/-- Actual toll (for the radial, i.e. facing-corrected, multiplier)
and angular velocity, per unit shrinking time, on the sheet.
Compare to trial readings `(read g t r w).2`. -/
def actual (g : Met) (h : Sheet) (t : ℝ) (w : V 3) : ℝ × V 3 :=
  let z := h.pt t w
  let p := h.p t w
  let d := fderiv ℝ angle (h.phase t w).1 (Bichar.vel (g z) p)
  (((angle w) ⬝ᵥ force g z p + d ⬝ᵥ p) / h.facing t w, -d)

end

/-! ## Tracking readings -/

@[expose] public section

/-- Local angular observation from a state. -/
def observe (g : Met) (p : (ℝ × V 3) × (ℝ × V 3)) : ℝ × V 3 :=
  let e := Sheet.toPhase p.1.2 p.2
  let f := field g (p.1.1, e)
  let w := angle p.1.2
  let d := fderiv ℝ angle e.1 f.1
  ((w ⬝ᵥ f.2 + d ⬝ᵥ e.2) / (e.2 ⬝ᵥ w), -d)

lemma observe_actual (g : Met) (h : Sheet) (t : ℝ) (w : V 3) :
    observe g ((t, w), h.state (t, w)) = actual g h t w := rfl

end

public lemma angle_perp {u : V 3} (hu : u ≠ 0) (v : V 3) :
    angle u ⬝ᵥ fderiv ℝ angle u v = 0 := by
  rw [fderiv_angle hu, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    rad_eq_one.mp (rad_angle _), smul_eq_mul (angle u ⬝ᵥ v), mul_one, sub_self, smul_zero]

public lemma actual_perp {g : Met} {h : Sheet} (hv : h.Valid g) (t : ℝ) (w : V 3) :
    angle w ⬝ᵥ (actual g h t w).2 = 0 := by
  unfold actual
  dsimp only
  rw [dotProduct_neg, ← hv.angle_phase t, angle_perp (hv.phase_ne t w), neg_zero]

public lemma observe_read (g : Met) (t : ℝ) {r : ℝ} (hr : 0 < r)
    {w : V 3} (hw : rad w = 1) :
    observe g ((t, w), (r, w)) = (read g t r w).2 := by
  have ne : r • w ≠ 0 := smul_ne_zero hr.ne' (rad_pos_iff.mp (hw.symm ▸ zero_lt_one))
  have h (v) : fderiv ℝ angle (r • w) v ⬝ᵥ w = 0 := by
    have := angle_perp ne v
    rw [angle_smul hr, angle_eq hw, dotProduct_comm] at this
    exact this
  simp only [observe, Sheet.toPhase, angle_eq hw, h, add_zero, rad_eq_one.mp hw, div_one]
  rw [dotProduct_comm]
  rfl

public lemma actual_shift (g : Met) (h : Sheet) (a t : ℝ) (w : V 3) :
    actual (shift a g) (h.shift a) t w = actual g h (t + a) w := by
  rw [← observe_actual, ← observe_actual]
  simp only [observe, field_shift]
  rfl

public lemma read_shift (g : Met) (a t r : ℝ) (w : V 3) :
    read (shift a g) t r w = read g (t + a) r w := by
  have hf : force (shift a g) (tx t (r • w)) w = force g (tx (t+a) (r • w)) w :=
    congrArg Prod.snd (field_shift a g t (r • w, w))
  unfold read
  simp only [hf, shift_tx]

variable {ι : Type*} {l : Filter ι} {n : ℕ∞ω} {g : ι → Met} {g₀ : Met}
  {t r : ℝ} {w : V 3}

private lemma dot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h : ι → E → V 3} {f₀ h₀ : E → V 3} {x : E}
    (hf : TendsCAt n l f f₀ x) (hh : TendsCAt n l h h₀ x) :
    TendsCAt n l (fun i y => f i y ⬝ᵥ h i y) (fun y => f₀ y ⬝ᵥ h₀ y) x := by
  unfold dotProduct
  exact TendsCAt.sum (fun j _ => (hf.apply j).mul (hh.apply j))

public lemma read_tends_param {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {a : A} {g : ι → A → Met} {g₀ : A → Met} (hr : r ≠ 0) (hw : w ≠ 0)
    (hg : TendsCAt (n+1) l (fun i x => g i x.1 x.2) (fun x => g₀ x.1 x.2)
      (a, tx t (r • w)))
    (hs : Sliced (g₀ a (tx t (r • w)))) :
    TendsCAt n l (fun i p => read (g i p.1) p.2.1 p.2.2.1 p.2.2.2)
      (fun p => read (g₀ p.1) p.2.1 p.2.2.1 p.2.2.2) (a, t, r, w) := by
  have i := tendsCAt_id (l := l) (n := n) (x := (a, t, r, w))
  have o := i.snd
  have x := o.snd.fst.smul o.snd.snd
  have z := (o.fst.prodMk x).clm (txCLE 3).toContinuousLinearMap
  have f := (i.fst.prodMk (o.fst.prodMk (x.prodMk o.snd.snd))).andThen
    (tends_field_param hg hs hw)
  have h := (i.fst.prodMk z).andThen (hg.of_le (le_self_add))
  have d := (x.post ((contDiffAt_angle (smul_ne_zero hr hw)).fderiv_right le_rfl)).clm_apply
    f.fst
  exact ((h.prodMk o.snd.snd).post (cd_ham hs hw)).prodMk
    ((dot f.snd o.snd.snd).prodMk d.neg)

public lemma read_tends (hr : r ≠ 0) (hw : w ≠ 0)
    (hg : TendsCAt (n+1) l g g₀ (tx t (r • w))) (hs : Sliced (g₀ (tx t (r • w)))) :
    TendsCAt n l (fun i p => read (g i) p.1 p.2.1 p.2.2)
      (fun p => read g₀ p.1 p.2.1 p.2.2) (t, r, w) := by
  exact ((tendsCAt_const (c₀ := (0 : ℝ)) tendsto_const_nhds).prodMk tendsCAt_id).andThen
    (read_tends_param (g := fun i _ => g i) (g₀ := fun _ => g₀) hr hw
      (tendsCAt_id.snd.andThen hg) hs)

variable {h : ι → Sheet} {h₀ : Sheet}

public lemma observe_tends (hw : w ≠ 0) (hv : h₀.Valid g₀)
    (hg : TendsCAt (n+1) l g g₀ (h₀.pt t w)) :
    TendsCAt n l (fun i => observe (g i)) (observe g₀) ((t, w), h₀.state (t, w)) := by
  have o := tendsCAt_id (l := l) (n := n) (x := ((t, w), h₀.state (t, w)))
  have a := o.fst.snd.post (contDiffAt_angle hw)
  have x := o.snd.fst.smul a
  have p := o.snd.snd
  have hs := (hv.lives t w t).start.1.sliced_near.self_of_nhds
  have f := (o.fst.fst.prodMk (x.prodMk p)).andThen (tends_field hg hs (hv.p_ne t w))
  have d := (x.post ((contDiffAt_angle (hv.phase_ne t w)).fderiv_right le_rfl)).clm_apply f.fst
  exact (((dot a f.snd).add (dot d p)).div (dot p a) (hv.facing_ne t w)).prodMk d.neg

public lemma actual_tends (hw : w ≠ 0) (hv : h₀.Valid g₀)
    (hg : TendsCAt (n+1) l g g₀ (h₀.pt t w))
    (hh : TendsCAt n l (fun i => (h i).state) h₀.state (t, w)) :
    TendsCAt n l (fun i p => actual (g i) (h i) p.1 p.2)
      (fun p => actual g₀ h₀ p.1 p.2) (t, w) :=
  (tendsCAt_id.prodMk hh).andThen (observe_tends hw hv hg)

end

/-!
## Microscopic zooms

Use convergence in local C^k under a small spatial zoom.
We may blow up the values by the inverse k-th power of the zoom,
provided the values converge even just on the fixed grid
of Taylor interpolation nodes.

Indeed we know convergence of the k-th derivatives on the rescaled
domain, so after subtracting Taylor polynomials we have convergence
to zero. Now interpolate to see that the polynomials themselves
converge. A second case uses flatness instead of the grid.
-/

open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open _root_.Set _root_.Filter SmoothBranching.Ultra
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {s : Hy ℝ}
  {f : Hy (E → F)} {f₀ : E → F}
local notation "D" => iteratedFDeriv ℝ

def Top (k : ℕ) (g : Hy (E → F)) (T : E [×k]→L[ℝ] F) :=
  ∀ ⦃x₀⦄ ⦃x : Hy E⦄, Near (𝓝 x₀) x →
    Ev (ContDiffAt ℝ k g x) ∧ Near (𝓝 T) (D k g x)

lemma zero (h : Top k f 0) (low : Ev (∀ i < k, D i f 0 = 0)) :
    TendsCOn k uf @f 0 univ := by
  refine fun x₀ _ => TendsCAt.of_near_jet contDiffAt_const fun x hx =>
    ⟨(h hx).1, fun j hj => ?_⟩
  rw [iteratedFDeriv_zero, Pi.zero_apply]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨c, hc, he⟩ : ∃ c > (0 : ℝ), c * ‖x₀‖^(k-j) / (k-j).factorial < ε := by
    have h : Continuous (fun c : ℝ => c * ‖x₀‖^(k-j) / (k-j).factorial) :=
      (continuous_id.mul continuous_const).div_const _
    exact ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi 0))).and
      ((h.continuousWithinAt (x := 0)).eventually (gt_mem_nhds (by simpa using hε)))).exists
  have bound : Ev (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ k f (t • x) ∧ ‖D k f (t • x)‖ ≤ c) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨t₀, _, ht⟩ := isCompact_Icc.exists_near ht
    obtain ⟨cd, hi⟩ := h (ht.smul hx)
    exact cd.and ((hi.norm.ev_lt (.const c) (by simpa)).mono fun h => h.le)
  have small := ((tendsto_const_nhds.mul (hx.tendsto.norm.pow _)).div_const _).eventually
    (gt_mem_nhds he)
  filter_upwards [bound, low, small] with _ h hl he
  rw [dist_zero_right]
  exact (Taylor.norm_iterated_le_flat (fun t ht => (h t ht).1) (fun t ht => (h t ht).2) hl
    (Nat.cast_le.mp hj)).trans_lt he

lemma scale_deriv (f : E → F) (s a : ℝ) (x) :
    fderiv ℝ (fun y => a • f (s • y)) x = (a*s) • fderiv ℝ f (s • x) := by
  change fderiv ℝ (a • (fun y => f (s • y))) x = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, mul_smul]

lemma scale_jet (f : E → F) (s a : ℝ) (k : ℕ) (x) :
    D k (fun y => a • f (s • y)) x = (a*s^k) • D k f (s • x) := by
  induction k generalizing x with
  | zero => ext; simp
  | succ k ih =>
    ext v
    rw [smul_apply, iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left,
      funext ih, scale_deriv, smul_apply, smul_apply, pow_succ, ← mul_assoc]

lemma high (hs : Near (𝓝[>] 0) s) (hf : TendsCAt k uf @f f₀ 0) :
    Top k (fun x => (s^k)⁻¹ • f (s • x)) (D k f₀ 0) := by
  intro x₀ x hx
  have hy := hs.of_within.smul hx
  rw [zero_smul] at hy
  have cd := hf.ev_contDiffAt hy (by simp)
  refine ⟨cd.mono fun h => (h.comp _ (contDiffAt_const.smul contDiffAt_id)).const_smul _,
    (hf.near_jet hy le_rfl).congr ?_⟩
  filter_upwards [hs.mem_of_within] with _ hs
  rw [scale_jet, inv_mul_cancel₀ (pow_ne_zero _ (mem_Ioi.mp hs).ne'), one_smul]

/-- Matching jets: no difference on the zoom. -/
public theorem zoom_same {g : Hy (E → F)} {g₀ : E → F}
    (hs : Near (𝓝[>] 0) s) (hf : TendsCAt k uf @f f₀ 0) (hg : TendsCAt k uf @g g₀ 0)
    (same : Ev (∀ i ≤ k, iteratedFDeriv ℝ i f 0 = iteratedFDeriv ℝ i g 0)) :
    TendsCOn k uf (fun _ x => (s^k)⁻¹ • (f (s • x) - g (s • x))) 0 univ := by
  let w : Hy _ := fun x => (s^k)⁻¹ • (f (s • x) - g (s • x))
  have t := high hs (hf.sub hg)
  have low : Ev (∀ i ≤ k, D i w 0 = 0) := by
    filter_upwards [hf.ev_contDiffAt (.const 0) (by simp), hg.ev_contDiffAt (.const 0) (by simp),
      same] with _ cf cg eq i hi
    have le := Nat.cast_le (α := ℕ∞ω) |>.mpr hi
    change D i (fun x => (s^k)⁻¹ • (f - g) (s • x)) 0 = 0
    rw [scale_jet, smul_zero, iteratedFDeriv_sub_apply (cf.of_le le)
      (cg.of_le le), eq i hi, sub_self, smul_zero]
  rw [(t (.const 0)).2.eq_of_eq (.const 0) (low.mono fun h => h k le_rfl)] at t
  exact zero t (low.mono fun h i hi => h i hi.le)

/-! ## Interpolation -/

open SmoothBranching.Taylor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : Hy ((ι → ℝ) → F)}
  {T : (ι → ℝ) [×k]→L[ℝ] F}

lemma remainder (h : Top k g T) :
    TendsCOn k uf (fun _ => g - cut k g) 0 univ := by
  obtain ⟨cd₀, hi₀⟩ := h (.const 0)
  apply zero
  · intro x₀ x hx
    obtain ⟨cd, hi⟩ := h hx
    have l := hi.sub hi₀
    rw [sub_self] at l
    refine ⟨cd.mono fun hx => hx.sub isPoly_cut.contDiffAt, l.congr ?_⟩
    filter_upwards [cd, cd₀] with _ cd cd₀
    rw [iteratedFDeriv_sub_apply cd isPoly_cut.contDiffAt, isPoly_cut.iterated_top,
      iterated_cut_zero cd₀ le_rfl]
  · exact cd₀.mono fun cd i hi =>
      iterated_sub_cut_zero (cd.of_le (Nat.cast_le.mpr hi.le)) hi.le

lemma interpolate {u} (h : Top k g T) (hu : ∀ x, Near (𝓝 (u x)) (g x)) :
    TendsCOn k uf @g u univ := by
  have r := remainder h
  have v (x) : Near (𝓝 (u x)) (cut k g x) := by
    simpa using (hu x).sub ((r x trivial).near (.const x))
  have b : TendsCOn k uf (fun _ => cut k g) (interp k (fun σ => u (node σ))) univ := by
    intro x _
    rw [← show (fun i => interp k (fun σ => cut k (@g i) (node σ))) = (fun i => cut k (@g i))
      from funext fun _ => isPoly_cut.interp_eq]
    exact .sum fun σ hσ =>
      ((isPoly_lagrange (mem_through.mp hσ)).contDiffAt.tendsCAt).smul (tendsCAt_const (v _))
  have e := funext fun x => ((b x trivial).near (.const x)).unique (v x)
  rw [e] at b
  intro x _
  simpa using (r x trivial).add (b x trivial)

variable [FiniteDimensional ℝ E]

/-- Pointwise convergence implies smooth convergence on a zoom. -/
public theorem zoom {u : E → F}
    (hs : Near (𝓝[>] 0) s) (hf : TendsCAt k uf @f f₀ 0)
    (hu : ∀ x, Near (𝓝 (u x)) ((s^k)⁻¹ • f (s • x))) :
    TendsCOn k uf (fun _ x => (s^k)⁻¹ • f (s • x)) u univ := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have r : TendsCAt k uf (fun _ y => f (e.symm y)) (fun y => f₀ (e.symm y)) 0 :=
    (tendsCAt_id.clm e.symm.toContinuousLinearMap).andThen (by simpa)
  have p := interpolate (u := fun y => u (e.symm y)) (high hs r) fun x => by
    simpa only [map_smul] using hu (e.symm x)
  intro x _
  have v := (tendsCAt_id.clm e.toContinuousLinearMap).andThen (p (e x) trivial)
  simpa using v

/-- If zoomed values are negligible in order `p+j`, the center jet
through order `j` is negligible in order `p`. -/
public theorem zoom_jet {p j : ℕ}
    (hs : Near (𝓝[>] 0) s) (hf : TendsCAt (p+j : ℕ) uf @f f₀ 0)
    (hu : ∀ x, Near (𝓝 0) ((s^(p+j))⁻¹ • f (s • x))) :
    Near (𝓝 0) (jnorm j f 0 / s^p) := by
  have v := ((zoom (u := 0) hs hf hu 0 trivial).nearJet (.const 0)).jnorm_sub
  simp only [sub_zero] at v
  have hp : Ev (0 < s) := hs.mem_of_within
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    (hp.mono fun h => div_nonneg (jnorm_nonneg ..) (pow_nonneg h.le _)) ?_
  filter_upwards [hp, hs.of_within.ev_lt (.const 1) zero_lt_one] with _ hp hs
  rw [div_le_iff₀ (pow_pos hp p)]
  refine jnorm_le_iff.mpr fun i hi => (div_le_iff₀ (pow_pos hp p)).mp ?_
  refine le_trans ?_ (iteratedFDeriv_le_jnorm (hi.trans (Nat.le_add_left ..)))
  rw [scale_jet, smul_zero, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [le_inv_mul_iff₀ (pow_pos hp _), add_comm p, pow_add, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero p hp.ne'), mul_one]
  exact pow_le_pow_of_le_one hp.le hs.le hi

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll
