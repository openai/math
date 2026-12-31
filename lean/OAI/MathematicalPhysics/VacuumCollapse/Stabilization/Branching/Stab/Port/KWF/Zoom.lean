module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.Torus
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.Touch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Propagation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF

/-!
# Wavefront in the zoom construction

* `Study.Bubble`: a neighborhood of a zoom center.
* Solve the symbol ODE only for openness of a propagation condition.
* At scale zero near the origin can propagate using **straight** rays.
  We obtain the wavefront information in directions needed for
  smoothness of scaled line integrals (V.I4). See
  `Bubble.bright` and `Lamp`.
* `Microscope.Pin.focus`: choose a small time c and a Study (solver
  for zoomed tester) at the node. Near there, zoom so c corresponds to
  the actual delay. The scaled line integral is smooth and on positive
  delays gives exactly the kernel (a rescaling identity with extra
  weight is `Focus.scaled_eq`).
* `Terrain.extends_self`, `Terrain.sound`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Filter Set MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Geometry Branching.EAlg SmoothBranching.EAlg SmoothBranching.Distr Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Distr.FastFD

sb_fix_matrix
attribute [local instance] calculus_thm parameters_thm

local notation "G" => Ten ℝ

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

open SmoothBranching.PDE SmoothBranching.WJ
open scoped SmoothBranching.Distr.FastMatrixFD

local notation "X" => V 4

namespace Study
open SmoothBranching.Extensions

variable {s : Study} {y : Zoom} {x w : V 4}

def A (s : Study) (y : Zoom) : HJ.Principal := fun x => (s.T.code y x).a

lemma code_cd (s : Study) : ContDiff ℝ ∞ (Function.uncurry s.T.code) :=
  s.T.cl.comp s.T.cp

lemma A_cd (s : Study) : ContDiff ℝ ∞ (Function.uncurry s.A) :=
  s.code_cd.fst

lemma inv (s : Study) (y x) : s.A y x = (s.T.geo y x)⁻¹ :=
  (s.T.inv _).symm

lemma symm (s : Study) (y x) : (s.A y x).IsSymm := by
  rw [inv]
  exact (s.T.sl _).isSymm.inv

def Bubble (s : Study) (b : Scope e n) (y : Zoom) : Prop :=
  ∀ᶠ z in 𝓝 y, s.Fits b z

namespace Bubble

variable (u : s.Bubble b y)
include u

lemma fits : s.Fits b y := u.self_of_nhds

lemma patch₀ : (0 : X) ∈ s.patch := by
  simpa only [patch, Torus.patch, mem_ofPred_eq, norm_zero] using
    half_pos (neg_pos.mpr u.fits.neg)

lemma eventually : ∀ᶠ z in 𝓝 y, s.Bubble b z := u.eventually_nhds

lemma path : RaySm (Icc s.τ 0) (arc b) y := u.fits.path

lemma param [WaveSmoothAPI] [FinitePropagation] (hp : x ∈ s.patch) :
    Param (s.W b) y x :=
  Torus.Source.param (u.mono fun _ h => h.toSource) hp

end Bubble

lemma lapp_bound {I : Type} [Fintype I] {l : Hy (V 4 → LC I ℝ)}
    {v : Hy (Sq (V 4 → I → ℝ))}
    (hl : CB .base l x 1) (h : DB .base v x 1) :
    DB .base (lapp l v) x 1 := by
  have h₁ (i) : DB .base (pd i v) x 1 :=
    h.fderiv.clm (ContinuousLinearMap.apply ℝ _ _)
  have hj : DB .base (j2 v) x 1 :=
    (h.prodMk (.pi h₁)).prodMk (.pi fun i => .pi fun j =>
      (h₁ j).fderiv.clm (ContinuousLinearMap.apply ℝ _ _))
  simpa only [one_mul] using! hj.clm_apply (hl.clm lappL)

/-- Source-clean condition in the patch. -/
structure Fair (s : Study) (b : Scope e n) (y : Zoom) (x w : V 4) : Prop where
  bubble : s.Bubble b y
  patch : x ∈ s.patch
  ne : w ≠ 0
  through : ∀ t ∈ Icc s.τ 0, arc b y t = x →
    t ∈ interior (Icc s.τ 0) ∧ w ⬝ᵥ deriv (arc b y) t ≠ 0

abbrev Start := Zoom × X × X

namespace Fair

variable (f : s.Fair b y x w)
include f

lemma eventually : ∀ᶠ p : Start in 𝓝 (y, x, w), s.Fair b p.1 p.2.1 p.2.2 := by
  have h : ∀ᶠ p : Start in 𝓝 (y, x, w),
      ∀ t ∈ Icc s.τ 0, arc b p.1 t = p.2.1 →
        t ∈ interior (Icc s.τ 0) ∧ p.2.2 ⬝ᵥ deriv (arc b p.1) t ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have c : ContinuousAt (fun q : Start × ℝ => (q.1.1, q.2)) ((y, x, w), t) :=
      continuousAt_fst.fst.prodMk_nhds continuousAt_snd
    by_cases e : arc b y t = x
    · obtain ⟨ti, ne⟩ := f.through t ht e
      filter_upwards [continuousAt_snd.eventually (isOpen_interior.eventually_mem ti),
        (continuousAt_fst.snd.snd.dotProduct
          ((f.bubble.path.cont_deriv t ht).comp_of_eq c rfl)).eventually_ne ne]
        with q h g _ using ⟨h, g⟩
    · filter_upwards [(((f.bubble.path _ ht).cd.continuousAt.comp_of_eq c rfl).sub
        continuousAt_fst.snd.fst).eventually_ne (sub_ne_zero.mpr e)]
        with _ ne he using (ne (sub_eq_zero.mpr he)).elim
  filter_upwards [continuousAt_fst.eventually f.bubble.eventually,
    continuousAt_snd.fst.eventually (Torus.patch_open.eventually_mem f.patch),
    continuousAt_snd.snd.eventually_ne f.ne, h] with p a g ne e
  exact ⟨a, g, ne, e⟩

lemma ξne : dotDual w ≠ 0 := (map_ne_zero_iff _ dotDual.injective).mpr f.ne

variable [WaveSmoothAPI] [FinitePropagation] {z : Hy Zoom}

lemma wave (hz : Near (𝓝 y) z) :
    WaveAt (s.A y) (ladj (s.T.code z)) (s.W b z) x w := by
  have code : CNear (s.T.code z) (s.T.code y) x :=
    (Sm.cnear (.of_forall fun _ => s.code_cd.contDiffAt)).comp
      ((CNear.const hz).prodMk cnear_id)
  have g (q) : CNear (s.A z) (s.A y) q :=
    (Sm.cnear (.of_forall fun _ => s.A_cd.contDiffAt)).comp
      ((CNear.const hz).prodMk cnear_id)
  have l := code.cb.ladj
  have db := (f.bubble.param f.patch).db hz
  refine ⟨l, .of_forall fun q => ⟨(g q).tends.of_le (by decide),
    .of_forall fun _ => s.symm _ _⟩, db, ?_⟩
  have h := f.bubble.fits
  refine .ray (r := arc b z) (g := tone b z)
    (lapp_bound l db) CB.zero f.ξne isCompact_Icc
    (fun t ht => (h.path _ ht).cnear.comp ((CNear.const hz).prodMk cnear_id))
    (fun t ht => ((h.amp _ ht).cnear.comp ((CNear.const hz).prodMk cnear_id)).cb)
    f.through (Torus.patch_open.mem_nhds f.patch) ?_
  filter_upwards [hz.ev f.bubble] with _ p a ha
  refine ((dotPair_ladj (fun _ _ => .of_forall fun _ =>
    (s.T.cl.comp (s.T.cp_at _)).contDiffAt) (fun _ g => (p.weak g).reps) ha).trans (
    p.equation ha)).trans ?_
  simp [Torus.src]

lemma pos (hz : Near (𝓝 y) z) (hx : 0 < x 0) :
    PClean (s.W b z) x (dotDual w) := by
  refine HSame.pclean ⟨_, inter_mem (Torus.patch_open.mem_nhds f.patch)
    ((continuous_apply 0).continuousAt (lt_mem_nhds hx)),
    (hz.ev f.bubble).mono fun p _ g => p.future g.1 g.2⟩ (.zero f.ξne)

end Fair

/-! ### Reachability is open -/

-- Use + Hamiltonian, allowing both signs of elapsed time.

def ham (s : Study) (p : Start) (x : X) := p.2.2 ⬝ᵥ (s.A p.1 x *ᵥ p.2.2)

def gen (s : Study) (p : Start) : Start :=
  (0, (2*1:ℝ) • (s.A p.1 p.2.1 *ᵥ p.2.2), (-1:ℝ) • HJ.grad (s.ham p) p.2.1)

lemma ham_cd (s : Study) : ContDiff ℝ ∞ (Function.uncurry s.ham) :=
  contDiff_fst.snd.snd.dotProduct
    ((s.A_cd.comp (contDiff_fst.fst.prodMk contDiff_snd)).matrix_mulVec contDiff_fst.snd.snd)

def evo (s : Study) : Evolution Start := ode univ (s.gen ∘ Prod.snd)

lemma good (s : Study) : (s.evo).Good := by
  have h : ContDiff ℝ ∞ (fun p : Start => HJ.grad (s.ham p) p.2.1) :=
    contDiff_pi.mpr fun _ =>
      (s.ham_cd.fderiv contDiff_snd.fst (by decide)).clm_apply contDiff_const
  have g : ContDiff ℝ ∞ s.gen :=
    contDiff_const.prodMk ((contDiff_const.fun_smul
      ((s.A_cd.comp (contDiff_fst.prodMk contDiff_snd.fst)).matrix_mulVec contDiff_snd.snd)
      ).prodMk (contDiff_const.fun_smul h))
  exact ode_good_of_contDiff isOpen_univ ((g.comp contDiff_snd).of_le (by decide))

variable {t : ℝ} {p : Start}

lemma deriv_flow (h : s.evo.Lives 0 p t) :
    HasDerivAt (s.evo.flow 0 p) (s.gen (s.evo.flow 0 p t)) t :=
  s.good.hasDerivAt h

lemma fst_flow (h : s.evo.Lives 0 p t) :
    (s.evo.flow 0 p t).1 = p.1 := by
  have d (r) (hr : r ∈ s.evo.life 0 p) :
      HasDerivAt (fun q => (s.evo.flow 0 p q).1) 0 r :=
    (deriv_flow hr).fst
  have e := (s.good.isOpen_life 0 p).is_const_of_deriv_eq_zero
    (s.good.isPreconnected_life 0 p)
    (fun r hr => (d r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (d r hr).deriv) h (s.good.uIcc_life h left_mem_uIcc)
  simpa only [Evolution.flow_self] using e

structure Visit (s : Study) (b : Scope e n) (p : Start) (t : ℝ) : Prop where
  lives : s.evo.Lives 0 p t
  route : ∀ r ∈ uIcc 0 t, let q := s.evo.flow 0 p r; s.Fair b q.1 q.2.1 q.2.2
  endpt : 0 < (s.evo.flow 0 p t).2.1 0

lemma Visit.eventually (h : s.Visit b p t) : ∀ᶠ q in 𝓝 p, s.Visit b q t := by
  let R := {v : ℝ × Start | s.Fair b v.2.1 v.2.2.1 v.2.2.2}
  have g := s.good.eventually_segment h.lives (A := R)
    (fun r hr => (continuous_snd.tendsto (r, s.evo.flow 0 p r)).eventually
      (h.route r hr).eventually)
  have m := (s.good.isOpen_states 0 t).mem_nhds h.lives
  have c := ((s.good.continuousOn_states 0 t).continuousAt m).snd.fst
  filter_upwards [m, ((continuous_apply 0).continuousAt.comp c).eventually
    (lt_mem_nhds h.endpt),
    (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).eventually g]
    with q l e r
  exact ⟨l, r, e⟩

lemma visit_of_path (C : ℝ → Start)
    (init : C 0 = p)
    (der : ∀ r ∈ uIcc 0 t, HasDerivAt C (s.gen (C r)) r)
    (route : ∀ r ∈ uIcc 0 t, s.Fair b (C r).1 (C r).2.1 (C r).2.2)
    (late : 0 < (C t).2.1 0) :
    s.Visit b p t := by
  subst p
  have c : s.evo.Sol C (uIcc 0 t) :=
    fun r hr => ⟨trivial, (der r hr).hasDerivWithinAt⟩
  have e := fun {r} => s.good.eq_of_sol (t := r) isPreconnected_uIcc c left_mem_uIcc
  refine ⟨⟨_, c, rfl⟩, fun r hr => ?_, ?_⟩
  · rw [e hr]; exact route r hr
  · rw [e right_mem_uIcc]; exact late

lemma paramClean_of
    (h : ∀ᶠ p : Start in 𝓝 (y, x, w), ∀ z : Hy Zoom, Near (𝓝 p.1) z →
      PClean (s.W b z) p.2.1 (dotDual p.2.2)) :
    ParamClean (s.W b) y x (dotDual w) := by
  have c : Tendsto (fun q => (q.1, q.2.1, dotDual.symm q.2.2))
      (𝓝 (y, x, dotDual w)) (𝓝 (y, x, w)) :=
    by simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using
      (continuous_fst.prodMk (continuous_snd.fst.prodMk
        (dotDual.symm.continuous.comp continuous_snd.snd))).tendsto (y, x, dotDual w)
  filter_upwards [c.eventually h] with q g z hz
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using g z hz

section
variable [WaveSmoothAPI] [FinitePropagation] [Propagation]

omit [Propagation] in
lemma Fair.late (h : s.Fair b y x w) (late : 0 < x 0) :
    ParamClean (s.W b) y x (dotDual w) := by
  apply paramClean_of
  filter_upwards [h.eventually,
    ((continuous_apply 0).comp continuous_snd.fst).continuousAt.eventually (lt_mem_nhds late)]
    with _ g t _ hz
  exact g.pos hz t

lemma Fair.elliptic (h : s.Fair b y x w) (ell : w ⬝ᵥ (s.A y x *ᵥ w) ≠ 0) :
    ParamClean (s.W b) y x (dotDual w) := by
  apply paramClean_of
  filter_upwards [h.eventually,
    (s.ham_cd.continuous.comp (continuous_id.prodMk continuous_snd.fst)).continuousAt.eventually_ne
      (show s.ham (y, x, w) x ≠ 0 from ell)] with _ g ne _ hz
  exact (g.wave hz).elliptic ne

lemma Visit.char (h : s.Visit b (y, x, w) t) :
    ParamClean (s.W b) y x (dotDual w) := by
  apply paramClean_of
  filter_upwards [h.eventually] with p g z hz
  let C := s.evo.flow 0 p
  have e : C 0 = p := Evolution.flow_self ..
  have l := s.good.uIcc_life g.lives
  have fair (r) (hr : r ∈ uIcc 0 t) :
      s.Fair b p.1 (C r).2.1 (C r).2.2 := by
    have f := g.route r hr
    dsimp only at f
    rwa [fst_flow (l hr)] at f
  have tr : HJ.Trajectory (s.A p.1) 1 (fun r => (C r).2.1)
      (fun r => (C r).2.2) (uIcc 0 t) := by
    intro r hr
    have d := (deriv_flow (l hr)).snd
    rw [show p.1 = (C r).1 from (fst_flow (l hr)).symm]
    exact ⟨d.fst, d.snd⟩
  have start := (fair t right_mem_uIcc).pos hz g.endpt
  rw [← e]
  exact Propagation.propagate (ht := right_mem_uIcc) (htraj := tr) start
    isPreconnected_uIcc left_mem_uIcc (.inl rfl) (fun r hr => (fair r hr).wave hz)

end

/-! ### Straight ray computation -/

/-- Little ball inside which we can follow any null velocity just
past time zero, staying in patch. -/
lemma room_to_go {g : Mat 4 4} (hg : Sliced g) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ x : X in 𝓝 0, ∀ v : X, bil g v v = 0 → v ≠ 0 →
      ∃ t : ℝ, 0 < (x + t • v) 0 ∧ ∀ r ∈ uIcc 0 t, ‖x + r • v‖ < R := by
  obtain ⟨C, pos, speed⟩ := hg.eventually_speed_abs
  obtain ⟨d, hd, h⟩ : ∃ d, 0 < d ∧ C*d < R :=
    ⟨(R/2)/C, by positivity, by rw [mul_div_cancel₀ _ pos.ne']; exact half_lt_self hR⟩
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (lt_mem_nhds (neg_lt_zero.mpr hd)),
    continuousAt_id.norm.eventually (gt_mem_nhds
      (show ‖(0 : X)‖ < R-C*d from by simpa using h))]
    with x hx nx v hv ne
  have b := speed.self_of_nhds v hv.le
  have n : v 0 ≠ 0 := by
    intro e
    rw [e, abs_zero, mul_zero] at b
    exact ne (norm_le_zero_iff.mp b)
  let t := d / v 0
  have td : t * v 0 = d := div_mul_cancel₀ _ n
  refine ⟨t, by change 0 < x 0 + t * v 0; rw [td]; exact neg_lt_iff_pos_add.mp hx,
    fun r hr => lt_of_le_of_lt (norm_add_le ..) ?_⟩
  have m : |r| ≤ |t| := abs_le.mpr
    ((uIcc_subset_Icc (show 0 ∈ Icc (-|t|) |t| from by simp)
      (abs_le.mp le_rfl)) hr)
  rw [norm_smul, Real.norm_eq_abs]
  have w := mul_le_mul m b (norm_nonneg _) (abs_nonneg _)
  rw [mul_left_comm, ← abs_mul, td, abs_of_pos hd] at w
  exact (add_lt_add_of_lt_of_le nx w).trans_eq (sub_add_cancel ..)
variable {z : Sky}

def velo (b : Scope e n) (z : Sky) := (z.rayGen b.g).1

lemma arc_base (t : ℝ) : arc b (0, z) t = t • velo b z :=
  ite_eq_left (show ((0, z) : Zoom).1 = 0 from rfl)

lemma arc_deriv (t : ℝ) : deriv (arc b (0, z)) t = velo b z := by
  rw [funext arc_base]
  simpa using ((hasDerivAt_id' t).smul_const (velo b z)).deriv

namespace Bubble

variable (u : s.Bubble b (0, z))
include u

lemma princ (hp : x ∈ s.patch) : s.A (0, z) x = (b.lc z.1).a := by
  rw [A, u.fits.code _ (u.fits.patch_room hp)]
  simp only [focal, zero_smul, add_zero]
  rfl

lemma along (hp : x ∈ s.patch) (hw : w ⬝ᵥ x ≠ 0) :
    s.Fair b (0, z) x w := by
  refine ⟨u, hp, by rintro rfl; exact hw (zero_dotProduct _), ?_⟩
  rintro t ht rfl
  rw [arc_base, dotProduct_smul] at hw
  rw [interior_Icc, arc_deriv]
  have ne := mul_ne_zero_iff.mp hw
  have l := (u.fits.patch_room hp).2.1
  rw [arc_time] at l
  exact ⟨⟨l, ht.2.lt_of_ne ne.1⟩, ne.2⟩

lemma straight (hp : x ∈ s.patch) :
    s.gen ((0, z), x, w) =
      (0, (2*1:ℝ) • ((b.lc z.1).a *ᵥ w), 0) := by
  have e : s.ham ((0, z), x, w) =ᶠ[𝓝 x] (fun _ => w ⬝ᵥ ((b.lc z.1).a *ᵥ w)) := by
    filter_upwards [Torus.patch_open.eventually_mem hp] with q h
    change w ⬝ᵥ (s.A _ q *ᵥ w) = _
    rw [u.princ h]
  have g : HJ.grad (s.ham ((0, z), x, w)) x = 0 := by
    funext i
    rw [HJ.grad, pd, e.fderiv_eq, fderiv_fun_const]
    rfl
  simp only [gen, u.princ hp, g, smul_zero]

lemma radial_visit : ∀ᶠ x in 𝓝 0, ∀ w, w ⬝ᵥ x ≠ 0 →
    w ⬝ᵥ ((b.lc z.1).a *ᵥ w) = 0 →
    ∃ t, s.Visit b ((0, z), x, w) t := by
  let g := s.T.geo (0, z) 0
  have hg : Sliced g := s.T.sl _
  have ai : (b.lc z.1).a = g⁻¹ := (u.princ u.patch₀).symm.trans (s.inv _ _)
  filter_upwards [room_to_go hg (half_pos (neg_pos.mpr u.fits.neg))] with x room w hw null
  let v := (2*1:ℝ) • ((b.lc z.1).a *ᵥ w)
  have orth : w ⬝ᵥ v = 0 := by rw [dotProduct_smul, null, smul_zero]
  have eq (q) : bil g v q = (2*1:ℝ) * (w ⬝ᵥ q) := by
    rw [bil_smul_left, ai, hg.bil_raise_left]
  have ne : v ≠ 0 := by
    intro e
    exact hw ((mul_eq_zero.mp ((eq x).symm.trans (by rw [e, bil_zero_left]))).resolve_left
      (by norm_num))
  obtain ⟨t, late, path⟩ := room v (by rw [eq, orth, mul_zero]) ne
  refine ⟨t, visit_of_path (fun r => ((0, z), x + r • v, w)) (by simp)
    (fun r hr => ?_) (fun r hr => u.along (path r hr) ?_) late⟩
  · rw [u.straight (path r hr)]
    have d : HasDerivAt (fun r => x + r • v) v r := by
      simpa using ((hasDerivAt_id' r).smul_const v).const_add x
    exact (hasDerivAt_const ..).prodMk (d.prodMk (hasDerivAt_const ..))
  · simpa only [dotProduct_add, dotProduct_smul, orth, smul_zero, add_zero]

end Bubble

lemma velo_time (b : Scope e n) (z : Sky) : velo b z 0 = 1 := by
  rw [velo, Sky.fst_rayGen, tang_time]

lemma velo_null [Tracks] [Cal.SiteCore] (p : Terrain b) (h : z ∈ b.O) :
    bil (b.g z.1) (velo b z) (velo b z) = 0 := by
  rw [velo, Sky.fst_rayGen]
  exact tang_null (p.sliced (mem_of_mem_nhds (p.patchWarm h)).1) (p.ne h)

/-- Wavefront result for timelike offsets:
`x` sufficiently small, of form `d+t v` with timelike d.
All directions clean if t=0 or x late; else at least
those conormal to v. -/
structure Bright (s : Study) (b : Scope e n) (z : Sky) (x : V 4) : Prop where
  patch : x ∈ s.patch
  clean (d : X) (t : ℝ) (ξ : X →L[ℝ] ℝ)
    (tim : bil (b.g z.1) d d < 0) (eq : x = d + t • velo b z)
    (ne : ξ ≠ 0) (co : ξ (velo b z) = 0 ∨ t = 0 ∨ 0 < x 0) :
    ParamClean (s.W b) (0, z) x ξ

lemma Bubble.bright [WaveSmoothAPI] [FinitePropagation] [Propagation]
    [Tracks] [Cal.SiteCore] (u : s.Bubble b (0, z)) (p : Terrain b) :
    ∀ᶠ x in 𝓝 0, s.Bright b z x := by
  have hz : z ∈ b.O := u.fits.base
  filter_upwards [Torus.patch_open.eventually_mem u.patch₀, u.radial_visit] with x patch visit
  refine ⟨patch, fun d t ξ tim eq ne co => ?_⟩
  obtain ⟨w, rfl⟩ := dotDual.surjective ξ
  have wn : w ≠ 0 := by rintro rfl; exact ne (map_zero _)
  have f : s.Fair b (0, z) x w := by
    refine ⟨u, patch, wn, fun a _ e => False.elim (tim.ne ?_)⟩
    have de : d = (a - t) • velo b z := by
      rw [sub_smul]
      exact eq_sub_of_add_eq ((e.trans eq).symm.trans (arc_base _))
    rw [de, bil_smul_left, bil_smul_right, velo_null p hz]
    simp
  by_cases late : 0 < x 0
  · exact f.late late
  by_cases null : w ⬝ᵥ ((b.lc z.1).a *ᵥ w) = 0
  · have wd : w ⬝ᵥ d ≠ 0 :=
      fun h => p.elliptic (mem_of_mem_nhds (p.patchWarm hz)).1 tim wn h null
    have hw : w ⬝ᵥ x ≠ 0 := by
      rw [eq, dotProduct_add, dotProduct_smul]
      rcases co with c | rfl | h
      · rw [dotDual_apply] at c
        rwa [c, smul_zero, add_zero]
      · rwa [zero_smul, add_zero]
      · exact (late h).elim
    obtain ⟨_, v⟩ := visit w hw null
    exact v.char
  · exact f.elliptic (by rwa [u.princ patch])

/-! ### Lit paths -/

/-- Along the path we have the parametric conormal cleanliness that
secures smoothness of lines. -/
structure Lamp (s : Study) (b : Scope e n) (y : Zoom) (m : ℝ) (C : ℝ → X) : Prop where
  bubble : s.Bubble b y
  mapsto : MapsTo C (Icc 0 m) s.patch
  sm : ∀ t ∈ Icc 0 m, Sm C t
  clean : ∀ t ∈ Icc 0 m, ∀ ξ : X →L[ℝ] ℝ, ξ ≠ 0 →
    (ξ (deriv C t) = 0 ∨ t ∈ frontier (Icc 0 m)) →
    ParamClean (s.W b) y (C t) ξ

abbrev Flash (s : Study) (b : Scope e n) (y : Zoom) (x : X) := s.Lamp b y 1 (fun _ => x)

variable {m : ℝ} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {r : D → ℝ → V 4} {d : D} {C : ℝ → V 4}

lemma Lamp.family {y : D → Zoom} (h : s.Lamp b (y d) m (r d))
    (cy : ContinuousAt y d) (cr : RaySm (Icc 0 m) r d) :
    ∀ᶠ q in 𝓝 d, s.Lamp b (y q) m (r q) := by
  have mp : ∀ᶠ q in 𝓝 d, ∀ t ∈ Icc 0 m, r q t ∈ s.patch :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun _ ht =>
      (cr _ ht).cd.continuousAt.eventually (Torus.patch_open.eventually_mem (h.mapsto ht))
  let v (p : D × ℝ) := (y p.1, r p.1 p.2)
  have cv (t) (ht : t ∈ Icc 0 m) : ContinuousAt v (d, t) :=
    (cy.comp (continuousAt_fst (p := (d, t)))).prodMk (cr _ ht).cd.continuousAt
  filter_upwards [cy.eventually h.bubble.eventually, mp, cr.eventually isCompact_Icc,
    paramClean_conic.arc isCompact_Icc cv cr.cont_deriv h.clean] with q u g c k
  exact ⟨u, fun _ => g _, fun _ => c.sm, k⟩

lemma Flash.neighborhood (h : s.Flash b y x) :
    ∀ᶠ p in 𝓝 (y, x), s.Flash b p.1 p.2 :=
  Lamp.family (d := (y, x)) (r := fun p _ => p.2) (y := Prod.fst) h continuousAt_fst
    (fun _ _ => .of_forall fun _ => contDiffAt_fst.snd)

lemma Lamp.flash (h : s.Lamp b y m C) (hm : 0 ≤ m) : s.Flash b y (C 0) :=
  let i := left_mem_Icc.mpr hm
  ⟨h.bubble, fun _ _ => h.mapsto i, fun _ _ => .const _, fun _ _ ξ ne _ =>
    h.clean 0 i ξ ne (.inr (by rw [frontier_Icc hm]; exact .inl rfl))⟩

section
variable [WaveSmoothAPI] [FinitePropagation]

lemma Lamp.shoots (h : s.Lamp b y m C) : Shoots (Icc 0 m) (s.W b y) C :=
  ⟨isCompact_Icc, h.sm, fun _ ht => h.bubble.fits.weak (h.mapsto ht),
    fun _ ht _ ne co => h.bubble.fits.rf (h.mapsto ht)
      ((h.clean _ ht _ ne co).hclean (.const _))⟩

lemma Flash.clear (h : s.Flash b y x) : Clear (s.W b y) x :=
  fun _ ne => h.shoots.rf 0 (left_mem_Icc.mpr zero_le_one) _ ne (.inl (by simp))

lemma Lamp.beam (h : s.Lamp b y m (r d)) (cr : RaySm (Icc 0 m) r d) :
    Distr.Beam (Icc 0 m) (s.W b) r y d := by
  have cr' : RaySm (Icc 0 m) (fun p => r p.2) (y, d) :=
    fun t ht => (((Arr.fst ((y, d), t)).right.prod (Arr.snd _)).trans (.of (cr t ht))).sm
  have g := Lamp.family (y := Prod.fst) (d := (y, d)) (r := fun p => r p.2)
    h continuousAt_fst cr'
  exact ⟨cr, ⟨_, g, .of_forall fun _ h => h.shoots⟩,
    fun _ ht => h.bubble.param (h.mapsto ht), h.clean⟩

lemma Lamp.line [FiniteDimensional ℝ D] {y : D → Zoom} (h : s.Lamp b (y d) m (r d))
    (cy : Sm y d) (cr : RaySm (Icc 0 m) r d)
    {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {w : D → ℝ → G →L[ℝ] L} (cw : RaySm (Icc 0 m) w d) :
    Sm (fun q => Distr.line (Icc 0 m) (s.W b (y q)) (r q) (w q)) d :=
  ((Arr.of cy |>.prod (Arr.id d)).trans (.of ((h.beam cr).line_sm cw))).sm

lemma Flash.value_sm (h : s.Flash b y x) :
    Sm (fun p : Zoom × X => value (s.W b p.1) p.2) (y, x) := by
  refine (Lamp.line (d := (y, x)) (r := fun p _ => p.2) (y := Prod.fst)
    h (Arr.fst _).sm (fun _ _ => (Arr.fst _).right.sm)
    (w := fun _ _ => .id ℝ _) (fun _ _ => .const _)).congr ?_
  filter_upwards [h.neighborhood] with p g
  symm
  have wk := g.shoots.weak 0 (left_mem_Icc.mpr zero_le_one)
  have c : Conv (s.W b p.1 p.2) (value (s.W b p.1) p.2) :=
    (wk.tends_of_rf g.clear).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  exact Conv.sqlim_eq (c.congr (by simp))

end

end Study

/-! ### Node axes -/

attribute [local instance] Node.makeTheory

def spindle (g : Met) (a : Node) (r : ℝ) := a.center g (a.proper g r)

def tilt (g : Met) (a : Node) (r t : ℝ) :=
  chord (Function.uncurry (spindle g)) ((a, r), (a, t)) (0, 1)

variable {g : Met} {a : Node}

lemma spindle_spot {l : Desk} (h : a.Axis g l.1) :
    spindle g a (Sky.t (a.spot g l)) = (a.spot g l).1 :=
  congrArg _ h.proper_stamp

lemma spindle_arr (h : a.Good g) :
    Arr (a, a.time) a.event (Function.uncurry (spindle g)) := by
  have p : Arr (a, a.time) 0 (fun q : Node × ℝ => q.1.proper g q.2) :=
    ⟨h.slice_joint.mono fun _ k => k.cd_proper, by simpa using h.origin.proper_stamp⟩
  have c : Arr (a, 0) a.event (fun q : Node × ℝ => q.1.center g q.2) :=
    ⟨h.axis_joint.mono fun _ k => k.cd_center, Node.center_zero ..⟩
  exact ((Arr.fst _).prod p).trans c

lemma spindle_sm (h : a.Good g) : Sm (spindle g a) a.time :=
  (((Arr.const a).prod (Arr.id _)).trans (spindle_arr h)).sm

lemma tilt_deriv {t : ℝ} (h : Sm (Function.uncurry (spindle g)) (a, t)) :
    HasDerivAt (spindle g a) (tilt g a t t) t := by
  have d := (hasDerivAt_const t a).prodMk (hasDerivAt_id' t)
  rw [tilt, chord_diag]
  exact h.diff.hasFDerivAt.comp_hasDerivAt t d

lemma tilt_timelike (h : a.Good g) :
    (Cone.ofSlice (g a.event)).time (tilt g a a.time a.time) ∧
      tilt g a a.time a.time 0 = 1 := by
  let t := a.time
  have v := tilt_deriv (spindle_arr h).sm
  have k : HasDerivAt (fun r => spindle g a r 0) 1 t :=
    (hasDerivAt_id' t).congr_of_eventuallyEq
      (h.slice.mono fun _ k => k.stamp_proper)
  have eq := ((hasDerivAt_pi.mp v) 0).unique k
  refine ⟨⟨?_, eq.symm ▸ zero_lt_one⟩, eq⟩
  have d := h.origin.center_velocity
  have st : HasDerivAt (a.stamp g) (deriv (a.stamp g) 0) 0 :=
    (hasDerivAt_pi.mp d 0).differentiableAt.hasDerivAt
  have vd : HasDerivAt (spindle g a) _ (a.stamp g 0) := Node.stamp_zero g a ▸ v
  have vn := d.unique ((vd.scomp 0 st).congr_of_eventuallyEq
    (h.axis.mono fun _ q => (congrArg (a.center g) q.proper_stamp).symm))
  rw [Node.center_zero, Node.stamp_zero] at vn
  have neg := h.smooth.self_of_nhds.2.sliceNormal_time.1
  rw [vn, bil_smul_left, bil_smul_right] at neg
  exact lt_of_not_ge fun nn => neg.not_ge (mul_nonneg h.origin.stamp_pos.le
    (mul_nonneg h.origin.stamp_pos.le nn))

lemma tilt_sm (h : a.Good g) :
    Sm (fun q : Node × ℝ × ℝ => tilt g q.1 q.2.1 q.2.2) (a, a.time, a.time) ∧
      ∀ᶠ q : Node × ℝ × ℝ in 𝓝 (a, a.time, a.time),
        spindle g q.1 q.2.1 - spindle g q.1 q.2.2 =
          (q.2.1-q.2.2) • tilt g q.1 q.2.1 q.2.2 := by
  obtain ⟨c, m⟩ := smChord (spindle_arr h).sm
  have f := Arr.fst (a, a.time, a.time)
  have s := Arr.snd (a, a.time, a.time)
  have w := (f.prod s.left).prod (f.prod s.right)
  refine ⟨(w.trans (.of c)).sm.clm_apply (.const _), ?_⟩
  filter_upwards [w.tends.eventually m] with q e
  refine e.symm.trans ?_
  rw [tilt, ← map_smul]
  exact congrArg _ (Prod.ext (by simp) (by simp))

/-! ### Scaled shot -/

/-- Study and chosen little time c. -/
structure Microscope where
  s : Study
  c : ℝ

/-- Node, sender, receiver. -/
abbrev Slide := Node × Sky × Sky

namespace Microscope

variable (M : Microscope)

def size (q : Slide) := (q.2.2.t - q.2.1.t)/M.c

def inZ (q : Slide) : Zoom := (M.size q, q.2.2)

def outZ (q : Slide) : Zoom := (M.size q, q.2.1)

def m := 2*M.c

variable (b)

def offset (q : Slide) := (-M.c) • tilt b.g q.1 q.2.1.t q.2.2.t

def shot (q : Slide) (t : ℝ) := M.offset b q + arc b (M.outZ q) t

def weight (q : Slide) (t : ℝ) := b.weight q.2.1 (M.size q * t)

/-- Conditions used for the self-line. -/
structure Focus (q : Slide) : Prop where
  pos : 0 < M.c
  lamp : M.s.Lamp b (M.inZ q) M.m (M.shot b q)
  in_patch : q.2.1 ∈ b.O
  shot_sm : RaySm (Icc 0 M.m) (M.shot b) q
  weight_sm : RaySm (Icc 0 M.m) (M.weight b) q
  offset_eq : (q.2.1.1 = spindle b.g q.1 q.2.1.t) →
    (q.2.2.1 = spindle b.g q.1 q.2.2.t) →
    focal (M.inZ q) (M.offset b q) = q.2.1.1

def scaled (q : Slide) :=
  Distr.line (Icc 0 M.m) (M.s.W b (M.inZ q)) (M.shot b q) (M.weight b q)

variable {b} {q : Slide} {z : Sky}

lemma time_cd : ContDiff ℝ ∞ Sky.t :=
  (contDiff_apply ℝ ℝ 0).comp contDiff_fst

lemma size_cd : ContDiff ℝ ∞ M.size :=
  ((time_cd.comp contDiff_snd.snd).sub (time_cd.comp contDiff_snd.fst)).div_const _

lemma in_cd : ContDiff ℝ ∞ M.inZ := M.size_cd.prodMk contDiff_snd.snd

lemma size_zero (a z) : M.size (a, z, z) = 0 := by simp [size]

lemma in₀ (a z) : M.inZ (a, z, z) = (0, z) :=
  Prod.ext (M.size_zero ..) rfl

lemma out₀ (a z) : M.outZ (a, z, z) = (0, z) :=
  Prod.ext (M.size_zero ..) rfl

lemma size_eq (hc : 0 < M.c) : M.size q * M.c = q.2.2.t - q.2.1.t :=
  div_mul_cancel₀ _ hc.ne'

lemma shot_zero (q : Slide) : M.shot b q 0 = M.offset b q := by
  rw [shot, arc]
  split
  · rw [zero_smul, add_zero]
  · rw [mul_zero, path_zero, reverse, sub_self, smul_zero, add_zero]

namespace Focus

variable {M} (f : M.Focus b q)
include f

lemma mpos : 0 < M.m := mul_pos (by norm_num) f.pos

lemma flash : M.s.Flash b (M.inZ q) (M.offset b q) :=
  M.shot_zero q ▸ f.lamp.flash f.mpos.le

omit f in
lemma focal_shot (align : focal (M.inZ q) (M.offset b q) = q.2.1.1) (t : ℝ) :
    focal (M.inZ q) (M.shot b q t) = b.path q.2.1 (M.size q * t) := by
  rw [shot, focal, smul_add, ← add_assoc]
  unfold focal at align
  rw [align]
  change focal (M.outZ q) _ = b.path (M.outZ q).2 ((M.outZ q).1*t)
  rw [arc]
  split
  · rename_i h
    rw [focal, h, zero_mul, path_zero, zero_smul, add_zero]
  · exact frev ‹_› _

variable [WaveSmoothAPI] [FinitePropagation]

lemma scaled_sm : Sm (M.scaled b) q :=
  f.lamp.line (.of_forall fun _ => M.in_cd.contDiffAt) f.shot_sm f.weight_sm

lemma scaled_eq [Tracks] [Cal.SiteCore] (p : Terrain b)
    (hf : Free b.shell b.O q.2.1 q.2.2)
    (align : focal (M.inZ q) (M.offset b q) = q.2.1.1)
    {t} (g : Trip b q.2.1 t) (long : M.size q * M.m ≤ t)
    {w : ℝ → G →L[ℝ] ℝ} (hw : ∀ r ∈ Icc 0 t, Sm w r) :
    Distr.line (Icc 0 t) (b.testerR q.2.2) (b.path q.2.1) w =
      Distr.line (Icc 0 M.m) (M.s.W b (M.inZ q)) (M.shot b q)
        (fun r => w (M.size q * r)) := by
  have d := sub_pos.mpr (show q.2.1.t < q.2.2.t from hf.earlier.lt)
  refine f.lamp.bubble.fits.rescale p hf g (div_pos d f.pos) f.mpos.le long ?_
    (focal_shot align) f.lamp.mapsto f.lamp.shoots hw
  change q.2.2.t < _ + M.size q * (2*M.c)
  rw [mul_left_comm, M.size_eq f.pos]
  linarith only [d]

lemma kernel [Tracks] [Cal.SiteCore] (p : Terrain b)
    (hf : Free b.shell b.O q.2.1 q.2.2)
    (align : focal (M.inZ q) (M.offset b q) = q.2.1.1)
    {t} (g : Trip b q.2.1 t) (long : M.size q * M.m ≤ t) :
    kernel b q.2.1 q.2.2 = M.scaled b q :=
  (p.kernel_eq hf g).trans (f.scaled_eq p hf align g long (fun _ => (p.weightSm g).sm))

end Focus

/-- Located on a node axis. -/
structure Pin (b : Scope e n) (a : Node) (z : Sky) : Prop where
  good : a.Good b.g
  mem : z ∈ b.O
  center : z.1 = a.event

namespace Pin

variable {M} (h : Pin b a z)
include h

lemma time : z.t = a.time := congrArg (· 0) h.center

lemma tilt_args : Arr (a, z, z) (a, a.time, a.time)
    (fun p : Slide => (p.1, p.2.1.t, p.2.2.t)) :=
  ⟨.of_forall fun _ => (contDiff_fst.prodMk ((time_cd.comp contDiff_snd.fst).prodMk
    (time_cd.comp contDiff_snd.snd))).contDiffAt, Prod.ext rfl (Prod.ext h.time h.time)⟩

variable (M)

lemma offset_sm : Sm (M.offset b) (a, z, z) :=
  (Sm.const _).smul (h.tilt_args.trans (.of (tilt_sm h.good).1)).sm

lemma offset_law (hc : 0 < M.c) :
    ∀ᶠ q : Slide in 𝓝 (a, z, z),
      focal (M.inZ q) (M.offset b q) - q.2.2.1 =
        spindle b.g q.1 q.2.1.t - spindle b.g q.1 q.2.2.t := by
  filter_upwards [h.tilt_args.tends.eventually (tilt_sm h.good).2] with q e
  change q.2.2.1 + M.size q • _ - _ = _
  rw [e, offset, smul_smul, add_sub_cancel_left, mul_neg, M.size_eq hc, neg_sub]

variable [Tracks] [Cal.SiteCore] (p : Terrain b)
include p

lemma shot_sm : RaySm (Icc 0 M.m) (M.shot b) (a, z, z) := by
  have g : Arr (a, z, z) (0, z) M.outZ :=
    ⟨.of_forall fun _ => (M.size_cd.prodMk contDiff_snd.fst).contDiffAt, M.out₀ ..⟩
  intro t _
  have v := Arr.fst ((a, z, z), t)
  exact (v.trans (.of (h.offset_sm M))).sm.add
    ((((v.trans g).prod (Arr.snd _)).trans (.of (p.arc_sm h.mem _))).sm)

lemma weight_sm : RaySm (Icc 0 M.m) (M.weight b) (a, z, z) := by
  intro t _
  obtain ⟨_, k⟩ := p.trip h.mem
  have g : Arr ((a, z, z), t) (z, 0)
      (fun q : Slide × ℝ => (q.1.2.1, M.size q.1 * q.2)) :=
    ⟨.of_forall fun _ => (contDiff_fst.snd.fst.prodMk
      ((M.size_cd.comp contDiff_fst).mul contDiff_snd)).contDiffAt,
      Prod.ext rfl (show M.size (a, z, z)*t = 0 from by rw [size_zero, zero_mul])⟩
  exact (g.trans (.of (p.weightSm k _ (left_mem_Icc.mpr k.pos.le)))).sm

open Study

lemma light (hc : 0 < M.c) (u : M.s.Bubble b (0, z))
    (all : ∀ t ∈ Icc 0 M.m, M.s.Bright b z (M.shot b (a, z, z) t)) :
    M.s.Lamp b (M.inZ (a, z, z)) M.m (M.shot b (a, z, z)) := by
  rw [in₀]
  have tim := tilt_timelike h.good
  rw [← h.time, ← h.center] at tim
  let d := (-M.c) • tilt b.g a z.t z.t
  have eq (t) : M.shot b (a, z, z) t = d + t • velo b z := by
    rw [shot, out₀, arc_base]
    rfl
  have tneg : bil (b.g z.1) d d < 0 := by
    rw [bil_smul_left, bil_smul_right]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc)
      (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hc) tim.1.1)
  refine ⟨u, fun t ht => (all t ht).patch, fun _ => (h.shot_sm M p).sm, ?_⟩
  intro t ht ξ ne co
  refine (all t ht).clean _ _ _ tneg (eq t) ne ?_
  rcases co with deriv|edge
  · left
    rw [funext eq, (((hasDerivAt_id' t).smul_const _).const_add d).deriv,
      one_smul] at deriv
    exact deriv
  right
  rw [frontier_Icc (ht.1.trans ht.2), mem_insert_iff, mem_singleton_iff] at edge
  rcases edge with rfl|rfl
  · exact .inl rfl
  right
  have k : d 0 = -M.c := by unfold d; rw [Pi.smul_apply, tim.2, smul_eq_mul, mul_one]
  rw [eq, Pi.add_apply, k, Pi.smul_apply, velo_time, smul_eq_mul, mul_one, m]
  linarith only [hc]

lemma focus [WaveSmoothAPI] [FinitePropagation] [Propagation] :
    ∃ M : Microscope, ∀ᶠ q in 𝓝 (a, z, z), M.Focus b q := by
  obtain ⟨s, u⟩ := p.study h.mem
  have e : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
      s.Bright b z ((⟨s, q.1⟩ : Microscope).shot b (a, z, z) q.2) := by
    simp only [shot, out₀, offset, arc_base]
    have c : Tendsto (fun q : ℝ × ℝ =>
        (-q.1) • tilt b.g a z.t z.t + q.2 • velo b z) (𝓝 (0, 0)) (𝓝 0) :=
      by
        have d : Continuous (fun q : ℝ × ℝ =>
            (-q.1) • tilt b.g a z.t z.t + q.2 • velo b z) :=
          (continuous_fst.neg.smul continuous_const).add (continuous_snd.smul continuous_const)
        simpa using d.tendsto (0, 0)
    exact c.eventually (Bubble.bright u p)
  obtain ⟨r, hr, g⟩ := Metric.eventually_nhds_iff.mp e
  let N : Microscope := ⟨s, r/4⟩
  have pos : 0 < N.c := by unfold N; exact div_pos hr (by norm_num)
  have all : ∀ t ∈ Icc 0 N.m, N.s.Bright b z (N.shot b (a, z, z) t) := by
    intro t ht
    apply @g (N.c, t)
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos pos, abs_of_nonneg ht.1]
    exact ⟨show r/4 < _ by linarith only [hr], ht.2.trans_lt (show 2*(r/4)<_ by linarith only [hr])⟩
  refine ⟨N, ?_⟩
  have lamp := h.light N p pos u all
  filter_upwards [lamp.family N.in_cd.continuous.continuousAt (h.shot_sm N p),
    continuousAt_snd.fst.eventually (p.zone.isOpen.eventually_mem h.mem),
    (h.shot_sm N p).eventually isCompact_Icc, (h.weight_sm N p).eventually isCompact_Icc,
    h.offset_law N pos] with q l i cs cw law
  refine ⟨pos, l, i, cs, cw, fun g₁ g₂ => ?_⟩
  rw [← g₁, ← g₂] at law
  exact sub_left_inj.mp law

end Pin

abbrev Rack := Node × Desk × Desk

def load (b : Scope e n) (r : Rack) : Slide :=
  (r.1, r.1.spot b.g r.2.1, r.1.spot b.g r.2.2)

lemma load_arr (h : a.Good b.g) :
    Arr (a, 0, 0) (a, cap b a 0, cap b a 0) (load b) :=
  let f := Arr.fst ((a, 0, 0) : Rack)
  let s := Arr.snd ((a, 0, 0) : Rack)
  let g := Arr.of (spotSm h)
  f.prod (((f.prod s.left).trans g).prod ((f.prod s.right).trans g))

lemma load_align (h : a.Good b.g) (M : Microscope) :
    ∀ᶠ r in 𝓝 (a, 0, 0), let q := load b r; M.Focus b q →
      focal (M.inZ q) (M.offset b q) = q.2.1.1 := by
  filter_upwards [(continuousAt_fst.prodMk continuousAt_snd.fst.fst).eventually h.axis_joint,
    (continuousAt_fst.prodMk continuousAt_snd.snd.fst).eventually h.axis_joint]
    with r x y _ f
  exact f.offset_eq (spindle_spot x).symm (spindle_spot y).symm

lemma short_size (M : Microscope) (a : Node) (z : Sky) {t} (ht : 0 < t) :
    ∀ᶠ q in 𝓝 (a, z, z), M.size q * M.m ≤ t :=
  (M.size_cd.continuous.mul continuous_const).continuousAt.eventually
    (ge_mem_nhds (show M.size (a, z, z)*M.m < t by rwa [size_zero, zero_mul]))

end Microscope

/-! ### Self-delay -/
open Microscope

/-- Local wave scaling gives smooth extension through delay zero
(the direct kernel itself uses zero at nonpositive delay). -/
lemma Terrain.extends_self [WaveSmoothAPI] [FinitePropagation] [Propagation]
    [Tracks] [Cal.SiteCore] (p : Terrain b) (ha : Admitted b.shell b.O a) :
    ∃ F : Rack → ℝ, ∀ᶠ r in 𝓝 (a, 0, 0),
      ContDiffAt ℝ ∞ F r ∧
        (r.2.1.1 < r.2.2.1 → F r = kernel b (r.1.spot b.g r.2.1) (r.1.spot b.g r.2.2)) := by
  let z := cap b a 0
  have pin : Pin b a z :=
    ⟨ha.good, (p.floor.spot_mem ha).self_of_nhds, Node.center_zero ..⟩
  obtain ⟨t, g⟩ := p.trip pin.mem
  obtain ⟨M, f⟩ := pin.focus p
  have c := load_arr pin.good
  refine ⟨M.scaled b ∘ load b, ?_⟩
  filter_upwards [(c.trans (.of f.self_of_nhds.scaled_sm)).sm,
    p.floor.short ha, load_align pin.good M, c.tends.eventually f,
    c.right.left.tends.eventually (p.trip_ev g),
    c.tends.eventually (M.short_size a z g.pos)] with r cd short e h k m
  exact ⟨cd, fun lt => (h.kernel p (short lt) (e h) k m).symm⟩

theorem Terrain.sound [WaveSmoothAPI] [FinitePropagation] [Propagation]
    [Tracks] [Cal.SiteCore] [ContactSigns] (p : Terrain b) :
    Sound b.shell b.O b.η b.responses (kernel b) where
  zero _ _ := kernel_zero
  smooth h := (p.kernel_sm h).cd
  shift := p.kernel_shift
  tail := p.tail
  extends_self := p.extends_self
  tune := p.tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF
