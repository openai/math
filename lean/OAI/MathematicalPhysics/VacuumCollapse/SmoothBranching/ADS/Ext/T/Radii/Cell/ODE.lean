module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Second-order equations

Tools for scalar and coupled radial Schrödinger problems (ADS ttorus).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology

abbrev Line := ℝ → ℝ

structure Bend (y b : Line) : Prop where
  diff : Differentiable ℝ y
  sec (x : ℝ) : HasDerivAt (deriv y) (b x) x

abbrev Sol (W y F : Line) := Bend y fun x => W x * y x - F x

/-- Homogeneous solution -/
abbrev Hom (W y : Line) := Bend y fun x => W x * y x

def jet (y : Line) (x : ℝ) := (y x, deriv y x)

variable {y z b c W F : Line} {x : ℝ}

theorem hom_iff : Hom W y ↔ Sol W y 0 := by simp [Hom, Sol]

namespace Bend

theorem of {y' : Line} (d : ∀ x, HasDerivAt y (y' x) x)
    (d' : ∀ x, HasDerivAt y' (b x) x) : Bend y b :=
  ⟨fun x => (d x).differentiableAt, by rwa [show deriv y = y' from funext fun x => (d x).deriv]⟩

theorem d (h : Bend y b) (x : ℝ) : HasDerivAt y (deriv y x) x :=
  (h.diff x).hasDerivAt

theorem ct (h : Bend y b) : Continuous y := h.diff.continuous

theorem ct' (h : Bend y b) : Continuous (deriv y) :=
  continuous_iff_continuousAt.mpr fun x => (h.sec x).continuousAt

theorem ct_jet (h : Bend y b) : Continuous (jet y) :=
  h.ct.prodMk h.ct'

theorem jet_d (h : Bend y b) (x : ℝ) :
    HasDerivAt (jet y) (deriv y x, b x) x :=
  (h.d x).prodMk (h.sec x)

theorem change (h : Bend y b) (e : ∀ x, b x = c x) : Bend y c :=
  funext e ▸ h

theorem add (h : Bend y b) (g : Bend z c) :
    Bend (fun x => y x + z x) (fun x => b x + c x) :=
  of (fun x => (h.d x).add (g.d x)) (fun x => (h.sec x).add (g.sec x))

theorem sub (h : Bend y b) (g : Bend z c) :
    Bend (fun x => y x - z x) (fun x => b x - c x) :=
  of (fun x => (h.d x).sub (g.d x)) (fun x => (h.sec x).sub (g.sec x))

theorem neg (h : Bend y b) : Bend (fun x => -y x) (fun x => -b x) :=
  of (fun x => (h.d x).neg) (fun x => (h.sec x).neg)

theorem mul (h : Bend y b) (r : ℝ) :
    Bend (fun x => r * y x) (fun x => r * b x) :=
  of (fun x => (h.d x).const_mul r) (fun x => (h.sec x).const_mul r)

theorem add_jet (h : Bend y b) (g : Bend z c) (x : ℝ) :
    jet (fun t => y t + z t) x = jet y x + jet z x :=
  Prod.ext rfl ((h.d x).add (g.d x)).deriv

theorem sub_jet (h : Bend y b) (g : Bend z c) (x : ℝ) :
    jet (fun t => y t - z t) x = jet y x - jet z x :=
  Prod.ext rfl ((h.d x).sub (g.d x)).deriv

theorem mul_jet (h : Bend y b) (r x : ℝ) :
    jet (fun t => r * y t) x = r • jet y x :=
  Prod.ext rfl ((h.d x).const_mul r).deriv

theorem pull_d (h : Bend y b) (r s x : ℝ) :
    HasDerivAt (fun x => y (r*x+s)) (deriv y (r*x+s) * r) x :=
  (h.d _).comp x (by simpa using ((hasDerivAt_id' x).const_mul r).add_const s)

theorem pull (h : Bend y b) (r s : ℝ) :
    Bend (fun x => y (r*x+s)) (fun x => r^2 * b (r*x+s)) := by
  refine of (h.pull_d r s) fun x => ?_
  have e : HasDerivAt (fun x => r*x+s) r x := by
    simpa using ((hasDerivAt_id' x).const_mul r).add_const s
  rw [show r ^ 2 * b (r*x+s) = b (r*x+s) * r * r by ring]
  exact ((h.sec _).comp x e).mul_const r

theorem const (r : ℝ) : Bend (fun _ => r) (fun _ => 0) :=
  of (fun x => hasDerivAt_const x r) (fun x => hasDerivAt_const x 0)

end Bend

theorem hom_zero : Hom W 0 :=
  (Bend.const 0).change (by simp)

@[simp] theorem jet_zero (x : ℝ) : jet 0 x = 0 := by ext <;> simp [jet]

/-! ## Initial value problem -/

open ContinuousLinearMap in
private noncomputable def matrix (a : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (snd ℝ ℝ ℝ).prod 0 + a • (0 : ℝ × ℝ →L[ℝ] ℝ).prod (fst ℝ ℝ ℝ)

private theorem matrix_ct : Continuous matrix :=
  continuous_const.add (continuous_id.smul continuous_const)

private theorem matrix_run (a : ℝ) (p : ℝ × ℝ) :
    matrix a p = (p.2, a * p.1) := by
  ext <;> simp [matrix]

open ContinuousLinearMap in
theorem solve (cw : Continuous W) (cf : Continuous F) (t : ℝ) (p : ℝ × ℝ) :
    ∃ y, Sol W y F ∧ jet y t = p := by
  obtain ⟨γ, eq, h⟩ := exists_linear_ode isPreconnected_univ
    (matrix_ct.comp cw).continuousOn
    (continuous_const (y := (0:ℝ)) |>.prodMk cf.neg).continuousOn (mem_univ t) p
  have d (x : ℝ) : HasDerivAt γ ((γ x).2, W x * (γ x).1 - F x) x := by
    simpa [matrix_run, sub_eq_add_neg] using h x (mem_univ _)
  have e (x) : HasDerivAt (fun t => (γ t).1) (γ x).2 x :=
    (fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (d x)
  refine ⟨_, Bend.of e ?_, Eq.trans ?_ eq⟩
  · exact fun x => (snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (d x)
  · exact Prod.ext rfl (e t).deriv

private theorem sol_sys (h : Sol W y F) :
    ∀ x ∈ univ, HasDerivWithinAt (jet y)
        ((matrix ∘ W) x (jet y x) + (0, - F x)) univ x := by
  intro x _
  simp only [Function.comp_apply, matrix_run, jet, Prod.mk_add_mk, add_zero]
  exact (h.jet_d x).hasDerivWithinAt

theorem sol_unique (cw : Continuous W) (h : Sol W y F) (g : Sol W z F)
    (eq : jet y x = jet z x) : y = z := by
  have t := unique_linear_ode isPreconnected_univ (matrix_ct.comp cw).continuousOn
    (b := fun t => (0, - F t)) (sol_sys h) (sol_sys g) (mem_univ _) eq
  exact funext fun x => congrArg Prod.fst (t (mem_univ x))

theorem hom_solve (cw : Continuous W) (t : ℝ) (p : ℝ × ℝ) :
    ∃ y, Hom W y ∧ jet y t = p := by
  simpa only [hom_iff] using solve cw (F := 0) continuous_const t p

theorem hom_unique (cw : Continuous W) (h : Hom W y) (g : Hom W z)
    (eq : jet y x = jet z x) : y = z :=
  sol_unique cw (hom_iff.mp h) (hom_iff.mp g) eq

theorem gronwall {R K A ε : ℝ} (h : Sol W y F) (kn : 1 ≤ K) (ep : 0 ≤ ε)
    (hw : ∀ t, |t| ≤ R → |W t| ≤ K) (hf : ∀ t, |t| ≤ R → |F t| ≤ ε)
    (h0 : ‖jet y 0‖ ≤ A) (hx : |x| ≤ R) :
    ‖jet y x‖ ≤ gronwallBound A K ε R := by
  have k : 0 ≤ K := zero_le_one.trans kn
  refine (norm_le_gronwall (fun t _ => (h.jet_d t).hasDerivWithinAt)
    h0 ?_).trans (gronwallBound_mono ((norm_nonneg _).trans h0) ep k (by simpa using hx))
  intro t ht
  have tr : |t| ≤ R := by
    rcases mem_uIcc.mp ht with ⟨t0,t1⟩|⟨t0,t1⟩ <;> rw [abs_le] <;>
      constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  rw [Prod.norm_def]
  change max |deriv y t| |W t * y t - F t| ≤ _
  apply max_le
  · exact (norm_snd_le (jet y t)).trans
      ((le_mul_of_one_le_left (norm_nonneg _) kn).trans (le_add_of_nonneg_right ep))
  · refine (abs_sub _ _).trans (add_le_add ?_ (hf t tr))
    rw [abs_mul]
    exact mul_le_mul (hw t tr) (norm_fst_le (jet y t)) (abs_nonneg _) k

variable {ι : Type} {l : Filter ι} {Ws ys : ι → Line}

theorem local_iff {E : Type} [PseudoMetricSpace E] {Y : ι → ℝ → E} {v : ℝ → E} :
    TendstoLocallyUniformly Y v l ↔
      ∀ R, ∀ ε > 0, ∀ᶠ i in l, ∀ x, |x| ≤ R → dist (Y i x) (v x) < ε := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  simp only [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h R ε e
    filter_upwards [h _ (isCompact_Icc (a := -R) (b := R)) ε e] with i hi x hx
    rw [dist_comm]
    exact hi x (abs_le.mp hx)
  · intro h K hk ε e
    obtain ⟨R, b⟩ := hk.exists_bound_of_continuousOn continuousOn_id
    filter_upwards [h R ε e] with i hi x hx
    rw [dist_comm]
    exact hi x (b x hx)

theorem local_bound {E : Type} [SeminormedAddGroup E] {v : ℝ → E}
    (c : Continuous v) (R : ℝ) :
    ∃ K > (0:ℝ), ∀ x, |x| ≤ R → ‖v x‖ ≤ K := by
  obtain ⟨K, h⟩ := isCompact_Icc (a := -R) (b := R) |>.exists_bound_of_continuousOn c.continuousOn
  exact ⟨max K 1, zero_lt_one.trans_le (le_max_right ..),
    fun x hx => (h x (abs_le.mp hx)).trans (le_max_left ..)⟩

theorem jet_tends (cw : Continuous W) (h : Sol W y F) (hs : ∀ i, Sol (Ws i) (ys i) F)
    (hw : TendstoLocallyUniformly Ws W l)
    (he : Tendsto (fun i => jet (ys i) 0) l (𝓝 (jet y 0))) :
    TendstoLocallyUniformly (fun i => jet (ys i)) (jet y) l := by
  rw [local_iff]
  intro R ε e
  obtain ⟨K,k,w⟩ := local_bound cw R
  obtain ⟨M,m,b⟩ := local_bound h.ct R
  obtain ⟨δ,d1,d2,d⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ gronwallBound δ (K+1) (δ*M) R < ε := by
    have t : Tendsto (fun δ => gronwallBound δ (K+1) (δ*M) R)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
      let k' : K+1 ≠ 0 := by positivity
      simp only [gronwallBound_of_K_ne_0 k']
      have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (t.mul_const (Real.exp ((K+1)*R))).add
        (((t.mul_const M).div_const (K+1)).mul_const (Real.exp ((K+1)*R)-1))
    exact (eventually_mem_nhdsWithin.and
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds |>.and
      (t.eventually (eventually_lt_nhds e)))).exists
  filter_upwards [local_iff.mp hw R δ d1, Metric.tendsto_nhds.mp he δ d1] with i a v x hx
  have sol : Sol (Ws i) (fun t => ys i t - y t) (fun t => (W t - Ws i t)*y t) := by
    refine ((hs i).sub h).change fun t => ?_
    ring
  rw [dist_eq_norm, ← (hs i).sub_jet h]
  refine (gronwall sol (by linarith) (by positivity) ?_ ?_ ?_ hx).trans_lt d
  · intro t ht
    rw [← add_sub_cancel (W t) (Ws i t)]
    refine (norm_add_le _ _).trans (add_le_add (w t ht) ?_)
    rw [← dist_eq_norm]
    exact (a t ht).le.trans d2.le
  · intro t ht
    rw [abs_mul, abs_sub_comm, ← Real.dist_eq]
    exact mul_le_mul (a t ht).le (b t ht) (abs_nonneg _) d1.le
  · rw [(hs i).sub_jet h, ← dist_eq_norm]
    exact v.le

theorem jet_hom_tends (cw : Continuous W) (h : Hom W y) (hs : ∀ i, Hom (Ws i) (ys i))
    (hw : TendstoLocallyUniformly Ws W l)
    (he : Tendsto (fun i => jet (ys i) 0) l (𝓝 (jet y 0))) :
    TendstoLocallyUniformly (fun i => jet (ys i)) (jet y) l :=
  jet_tends cw (hom_iff.mp h) (fun i => hom_iff.mp (hs i)) hw he

/-! ## Comparison -/

theorem mvt (h : ∀ t, HasDerivAt y (b t) t) {s t : ℝ} (e : s < t) :
    ∃ u ∈ Ioo s t, y t - y s = b u * (t-s) := by
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope y b e
    (fun x _ => (h x).continuousAt.continuousWithinAt) fun x _ => h x
  exact ⟨u,hu, (div_eq_iff (sub_pos.mpr e).ne').mp eq.symm⟩

namespace Bend

theorem vmax (h : Bend y b) (hm : IsLocalMax y x) : b x ≤ 0 := by
  by_contra! e
  obtain ⟨v,hv,g⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((((h.sec x).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually (eventually_gt_nhds e)).and
      ((show ∀ᶠ t in 𝓝 x, y t ≤ y x from hm).filter_mono nhdsWithin_le_nhds))
  obtain ⟨u,⟨l,r⟩,m⟩ := mvt h.d hv
  have pos := (g ⟨l,r.le⟩).1
  rw [slope_def_field, hm.deriv_eq_zero, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr l)] at pos
  exact (mul_pos pos (sub_pos.mpr hv)).not_ge (m ▸ sub_nonpos.mpr (g ⟨hv, le_rfl⟩).2)

theorem principle (h : Bend y b) {s t : ℝ} (l : y s ≤ 0) (r : y t ≤ 0)
    (test : ∀ u ∈ Ioo s t, 0 < y u → 0 < b u) (hx : x ∈ Icc s t) : y x ≤ 0 := by
  by_contra! e
  obtain ⟨u,⟨a,c⟩,m⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ h.ct.continuousOn
  have p := e.trans_le (m hx)
  rcases a.eq_or_lt with rfl|a; exact p.not_ge l
  rcases c.eq_or_lt with rfl|c; exact p.not_ge r
  exact (test u ⟨a,c⟩ p).not_ge (h.vmax (m.isLocalMax (Icc_mem_nhds a c)))

theorem d_bound (h : Bend y b) {M N : ℝ} (f : ∀ t ∈ Icc x (x+1), |y t| ≤ M)
    (g : ∀ t ∈ Icc x (x+1), |b t| ≤ N) : |deriv y x| ≤ 2*M + N := by
  have hx : x < x+1 := by linarith
  obtain ⟨t,⟨l,r⟩,e⟩ := mvt h.d hx
  rw [add_sub_cancel_left, mul_one] at e
  obtain ⟨u,⟨a,c⟩,m⟩ := mvt h.sec l
  calc
    _ ≤ |deriv y t| + |deriv y t - deriv y x| :=
      by simpa using abs_sub (deriv y t) (deriv y t - deriv y x)
    _ ≤ _ := by
      rw [m, abs_mul, abs_of_pos (sub_pos.mpr l), ← e]
      apply add_le_add
      · rw [two_mul]
        exact (abs_sub ..).trans (add_le_add (f _ ⟨hx.le,le_rfl⟩) (f _ ⟨le_rfl,hx.le⟩))
      · exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans
          (g _ ⟨a.le,(c.trans r).le⟩)

end Bend

theorem barrier (h : Sol W y F) (k : Bend z c) {s t : ℝ}
    (l : |y s| ≤ z s) (r : |y t| ≤ z t)
    (w : ∀ u ∈ Ioo s t, 0 < W u)
    (e : ∀ u ∈ Ioo s t, |F u| + c u ≤ W u * z u)
    (hx : x ∈ Icc s t) : |y x| ≤ z x := by
  rw [abs_le'] at l r ⊢
  constructor
  · refine sub_nonpos.mp ((h.sub k).principle (sub_nonpos.mpr l.1) (sub_nonpos.mpr r.1) ?_ hx)
    intro u hu p
    linarith [e u hu, mul_pos (w u hu) p, le_abs_self (F u)]
  · refine sub_nonpos.mp ((h.neg.sub k).principle (sub_nonpos.mpr l.2) (sub_nonpos.mpr r.2) ?_ hx)
    intro u hu p
    linarith [e u hu, mul_pos (w u hu) p, neg_le_abs (F u)]

/-- Gain a power by comparison with a quadratic in a unit box. -/
theorem sol_local (h : Sol W y F) (x : ℝ) {a B : ℝ} (ha : 0 < a)
    (w : ∀ u, |u-x| ≤ 1 → a ≤ W u)
    (f : ∀ u, |u-x| ≤ 1 → |F u| ≤ B)
    (b : ∀ u, |u-x| ≤ 1 → |y u| ≤ B) : |y x| ≤ 3*B/a := by
  let C := 3*B/a
  have bs : 0 ≤ B := (abs_nonneg _).trans (f x (by simp))
  have c : 0 ≤ C := by unfold C; positivity
  have k : Bend (fun t => B*(t-x)^2+C) (fun _ => B*2) := by
    refine Bend.of (y' := fun t => B*(2*(t-x))) (fun t => ?_) fun t => ?_
    · have t' := (hasDerivAt_id' t).sub_const x
      simpa [sq, two_mul] using ((t'.mul t').const_mul B).add_const C
    · simpa using (((hasDerivAt_id' t).sub_const x).const_mul 2).const_mul B
  have edge (t : ℝ) (ht : |t-x| = 1) : |y t| ≤ B*(t-x)^2+C := by
    rw [← sq_abs, ht, one_pow, mul_one]
    exact (b t ht.le).trans (le_add_of_nonneg_right c)
  have short : ∀ u ∈ Ioo (x-1) (x+1), |u-x| ≤ 1 := by
    rintro u ⟨l,r⟩
    rw [abs_le]
    constructor <;> linarith
  have far : |y x| ≤ B*(x-x)^2+C := by
    refine barrier h k (edge (x-1) (by simp)) (edge (x+1) (by simp))
      (fun u hu => ha.trans_le (w u (short u hu))) ?_ ⟨by linarith, by linarith⟩
    intro u hu
    calc
      _ ≤ 3*B := by linarith [f u (short u hu)]
      _ = a*C := (mul_div_cancel₀ _ ha.ne').symm
      _ ≤ _ := mul_le_mul (w u (short u hu)) (le_add_of_nonneg_left (by positivity)) c
        (ha.le.trans (w u (short u hu)))
  simpa using far

/-! ## Dirichlet and positive inverse -/

theorem Sol.add_hom (h : Sol W y F) (g : Hom W z) :
    Sol W (fun x => y x + z x) F :=
  (h.add g).change fun _ => by ring

theorem Sol.sub_hom (h : Sol W y F) (g : Hom W z) :
    Sol W (fun x => y x - z x) F :=
  (h.sub g).change fun _ => by ring

theorem Sol.diff_hom (h : Sol W y F) (g : Sol W z F) :
    Hom W (fun x => y x - z x) :=
  (h.sub g).change fun _ => by ring

theorem Hom.scale (h : Hom W y) (a : ℝ) : Hom W (fun x => a * y x) :=
  (h.mul a).change fun _ => by ring

theorem Hom.diff_sol (h : Hom W y) (g : Hom W z) : Hom W (fun x => y x - z x) :=
  (h.sub g).change fun _ => by ring

theorem Hom.abs_le (h : Hom W y) {s t M : ℝ} (l : |y s| ≤ M) (r : |y t| ≤ M)
    (w : ∀ u ∈ Ioo s t, 0 < W u)
    (hx : x ∈ Icc s t) : |y x| ≤ M := by
  have e : 0 ≤ M := (abs_nonneg _).trans l
  refine barrier (hom_iff.mp h) (Bend.const _) l r w ?_ hx
  simpa using fun u hu => mul_nonneg (w u hu).le e

theorem dirichlet (cw : Continuous W) (cf : Continuous F) (w : ∀ x, 0 < W x)
    {s t : ℝ} (st : s < t) : ∃ y, Sol W y F ∧ y s = 0 ∧ y t = 0 := by
  obtain ⟨z,h,hs⟩ := hom_solve cw s (0,1)
  have zs : z s = 0 := congrArg Prod.fst hs
  have zt : z t ≠ 0 := by
    intro e
    have d : 0 < deriv z s := (show deriv z s = 1 from congrArg Prod.snd hs).symm ▸ zero_lt_one
    obtain ⟨x,hx,r,p⟩ := (eventually_mem_nhdsWithin.and
      (((eventually_lt_nhds st).filter_mono nhdsWithin_le_nhds).and
        (((h.d s).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually (eventually_gt_nhds d)))).exists
    have z0 : |z x| ≤ 0 := h.abs_le (by simp [zs]) (by simp [e])
      (fun u _ => w u) (show x ∈ Icc s t from ⟨le_of_lt hx,r.le⟩)
    simp at z0
    rw [slope_def_field, zs, z0, sub_zero, zero_div] at p
    exact lt_irrefl _ p
  obtain ⟨y,g,ys⟩ := solve cw cf s (0,0)
  refine ⟨_, g.sub_hom (h.scale (y t / z t)), ?_, ?_⟩
  · simp [zs]; exact congrArg Prod.fst ys
  · rw [div_mul_cancel₀ _ zt, sub_self]

theorem local_lim {E : Type} [PseudoMetricSpace E] {Y : ι → ℝ → E} {v : ℝ → E}
    (h : TendstoLocallyUniformly Y v l) (x : ℝ) :
    Tendsto (fun i => Y i x) l (𝓝 (v x)) :=
  Metric.tendsto_nhds.mpr fun ε e =>
    (local_iff.mp h |x| ε e).mono fun _ hi => hi x le_rfl

theorem positive_inverse (cw : Continuous W) (cf : Continuous F)
    (w : ∀ x, 1 ≤ W x) {B : ℝ} (f : ∀ x, |F x| ≤ B) :
    ∃ y, Sol W y F ∧ ∀ x, |y x| ≤ B := by
  let R (n : ℕ) : ℝ := n+1
  have r (n) : 1 ≤ R n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have p (x) := zero_lt_one.trans_le (w x)
  choose ys h l e using fun n => dirichlet cw cf p (show -R n < R n by linarith [r n])
  have b := (abs_nonneg _).trans (f 0)
  have bound (n : ℕ) (x : ℝ) (hx : |x| ≤ R n) : |ys n x| ≤ B := by
    refine barrier (h n) (Bend.const _) (by simpa [l]) (by simpa [e])
      (fun u _ => p u) ?_ (abs_le.mp hx)
    simpa using fun u (_ : u ∈ Ioo (-R n) (R n)) =>
      (f u).trans (le_mul_of_one_le_left b (w u))
  obtain ⟨K,k,g⟩ := local_bound cw 1
  have compact (n) : jet (ys n) 0 ∈ Metric.closedBall 0 (2*B + (K*B + B)) := by
    have small : ∀ t ∈ Icc (0:ℝ) (0+1), |t| ≤ 1 := by
      rintro t ⟨a,c⟩; rwa [zero_add, ← abs_of_nonneg a] at c
    have u t ht := bound n t ((small t ht).trans (r n))
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ((u _ (left_mem_Icc.mpr (by norm_num))).trans (by nlinarith))
      ((h n).d_bound u ?_)
    intro t ht
    refine (abs_sub ..).trans (add_le_add ?_ (f t))
    rw [abs_mul]
    exact mul_le_mul (g _ (small _ ht)) (u t ht) (abs_nonneg _) k.le
  obtain ⟨a,-,φ,m,t⟩ := (isCompact_closedBall ..).tendsto_subseq compact
  obtain ⟨y,h0,q⟩ := solve cw cf 0 a
  rw [← q] at t
  have v := jet_tends cw h0 (fun i => h (φ i)) (local_iff.mpr fun _ _ e => .of_forall fun _ _ _ => by simpa) t
  have g : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine ⟨y,h0,fun x => le_of_tendsto (local_lim v x).fst_nhds.abs ?_⟩
  exact ((g.comp m.tendsto_atTop).eventually (eventually_ge_atTop |x|)).mono
    fun _ hx => bound _ _ hx

/-! ## Shooting -/

theorem Hom.no_double (cw : Continuous W) (h : Hom W y) (hy : y ≠ 0)
    (x : ℝ) : jet y x ≠ 0 :=
  fun e => hy (hom_unique cw h hom_zero (e.trans (jet_zero x).symm))

theorem Hom.positive (cw : Continuous W) (h : Hom W y) (hy : y ≠ 0)
    (p : ∀ x, 0 ≤ y x) (x : ℝ) : 0 < y x := by
  refine (p x).lt_of_ne' fun e => h.no_double cw hy x (Prod.ext e ?_)
  exact (show IsLocalMin y x from Eventually.of_forall fun u => e ▸ p u).deriv_eq_zero

theorem Hom.reflect (cw : Continuous W) (h : Hom W y) (ev : W.Even)
    (d : deriv y 0 = 0) : y.Even := by
  have g : Hom W (fun x => y (-1*x+0)) :=
    (h.pull (-1) 0).change fun x => by simp [ev _]
  have e : jet (fun x => y (-1*x+0)) 0 = jet y 0 :=
    Prod.ext (by simp [jet]) ((h.pull_d (-1) 0 0).deriv.trans (by simp [jet,d]))
  intro x
  simpa using congrFun (hom_unique cw g h e) x

theorem Hom.forward (h : Hom W y) {s : ℝ} (w : ∀ x, s ≤ x → 0 ≤ W x)
    (p : 0 < y s) (d : 0 ≤ deriv y s) : ∀ x, s ≤ x → 0 < y x := by
  intro x hx
  by_contra! e
  obtain ⟨t,⟨⟨l,r⟩,n⟩,m⟩ :=
    (isCompact_Icc.inter_right (isClosed_le h.ct continuous_const)).exists_isMinOn
      ⟨x,⟨hx,le_rfl⟩,e⟩ continuousOn_id
  change y t ≤ 0 at n
  have st : s < t := by
    rcases l.eq_or_lt with rfl|l
    · exact False.elim (p.not_ge n)
    · exact l
  obtain ⟨a,⟨la,ra⟩,eq⟩ := mvt h.d st
  obtain ⟨b,⟨lb,rb⟩,de⟩ := mvt h.sec la
  have bt := rb.trans ra
  have pos : 0 < y b := by
    by_contra! e
    exact bt.not_ge (m ⟨⟨lb.le,bt.le.trans r⟩,e⟩)
  have g : 0 ≤ deriv y a := by
    refine d.trans (sub_nonneg.mp ?_)
    rw [de]
    exact mul_nonneg (mul_nonneg (w b lb.le) pos.le) (sub_nonneg.mpr la.le)
  exact (sub_neg.mpr (n.trans_lt p)).not_ge (eq.symm ▸ mul_nonneg g (sub_nonneg.mpr l))

/-- Too much concavity would force a node by x=2. -/
theorem Hom.concavity_test (h : Hom W y) (p : ∀ x, 0 < y x) (d : deriv y 0 = 0)
    (w : ∀ x ∈ Ioo 0 2, W x ≤ -1) : False := by
  have g : AntitoneOn (deriv y) (Icc 0 2) := by
    rintro s ⟨l,-⟩ t ⟨-,r⟩ e
    rcases e.eq_or_lt with rfl|e
    · exact le_rfl
    obtain ⟨u,⟨a,b⟩,m⟩ := mvt h.sec e
    apply sub_nonpos.mp
    rw [m]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ((w u ⟨l.trans_lt a,b.trans_le r⟩).trans (by norm_num)) (p u).le)
      (sub_nonneg.mpr e.le)
  have one : (1:ℝ) ∈ Icc (0:ℝ) 2 := ⟨zero_le_one, by norm_num⟩
  obtain ⟨u,⟨l,r⟩,m⟩ := mvt h.sec zero_lt_one
  obtain ⟨v,⟨a,b⟩,n⟩ := mvt h.d r
  have v0 : deriv y v ≤ 0 := d ▸ g ⟨le_rfl, by norm_num⟩
    ⟨(l.trans a).le,b.le.trans one.2⟩ (l.trans a).le
  have yu : y 1 ≤ y u := sub_nonpos.mp (n.trans_le
    (mul_nonpos_of_nonpos_of_nonneg v0 (sub_nonneg.mpr r.le)))
  obtain ⟨t,⟨c,e⟩,f⟩ := mvt h.d (by norm_num : (1:ℝ) < 2)
  have tg := g one ⟨one.1.trans c.le,e.le⟩ c.le
  have wu := mul_le_mul_of_nonneg_right (w u ⟨l,r.trans_le one.2⟩) (p u).le
  linarith [p 2]

/-- Shoot for a bounded positive solution at an eigenparameter, in the even
problem. A potential upper bound is imposed near 0 just to simplify the
uniform energy bound in our application. -/
theorem even_shoot {V : Line} (cv : Continuous V) (ev : V.Even)
    (m : MonotoneOn V (Ici 0)) (z : 0 ≤ V 0)
    (v : ∀ x ∈ Ioo 0 2, V x ≤ 2) {Q : ℝ} (q : 1 ≤ Q) :
    ∃ e ∈ Icc (0:ℝ) 8, ∃ y, Hom (fun x => Q * (V x - e)) y ∧
      y.Even ∧ (∀ x, 0 < y x) ∧ AntitoneOn y (Ici 0) := by
  let U (e x : ℝ) := Q * (V x - e)
  have qp := zero_lt_one.trans_le q
  have c (e) : Continuous (U e) := continuous_const.mul (cv.sub continuous_const)
  have u (e) : MonotoneOn (U e) (Ici 0) := fun _ a _ b g =>
    mul_le_mul_of_nonneg_left (by linarith [m a b g]) qp.le
  choose y h hj using fun e => hom_solve (c e) 0 (1,0)
  have pos (e) : 0 < y e 0 := zero_lt_one.trans_eq (congrArg Prod.fst (hj e)).symm
  have d (e) : deriv (y e) 0 = 0 := congrArg Prod.snd (hj e)
  have r (e) : (y e).Even := (h e).reflect (c e) (by intro x; simp [U, ev _]) (d e)
  have t (a) : TendstoLocallyUniformly (fun e => jet (y e)) (jet (y a)) (𝓝 a) := by
    refine jet_hom_tends (c a) (h a) h ?_ ?_
    · refine local_iff.mpr fun _ ε e => ?_
      filter_upwards [Metric.eventually_nhds_iff.mpr
        ⟨ε/Q, div_pos e qp, fun _ g => g⟩] with b hb x _
      rw [Real.dist_eq, show U b x - U a x = Q*(a-b) by unfold U; ring,
          abs_mul, abs_of_pos qp, ← Real.dist_eq, dist_comm]
      exact (lt_div_iff₀' qp).mp hb
    · simp only [hj]; exact tendsto_const_nhds
  let S := {e | ∀ x ∈ Ici (0:ℝ), 0 ≤ y e x}
  have cl : IsClosed S := by
    simp only [S,ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_iff_continuousAt.mpr
        fun a => (local_lim (t a) x).fst_nhds)
  have s : (0:ℝ) ∈ Icc (0:ℝ) 8 ∩ S := by
    have e : 0 ≤ U 0 0 := by simpa [U] using mul_nonneg qp.le z
    exact ⟨⟨le_rfl,by norm_num⟩, fun x hx =>
      ((h 0).forward (fun _ g => e.trans (u 0 self_mem_Ici g g)) (pos 0) (d 0).ge x hx).le⟩
  obtain ⟨a,⟨ha,p⟩,max⟩ := (isCompact_Icc.inter_right cl).exists_isMaxOn
    ⟨0,s⟩ continuousOn_id
  have p' : ∀ x, 0 < y a x := by
    refine (h a).positive (c a) (Function.ne_iff.mpr ⟨0, (pos a).ne'⟩) ?_
    intro x
    rcases le_total 0 x with hx | hx
    · exact p x hx
    rw [← r a]
    exact p _ (neg_nonneg.mpr hx)
  have lt : a < 8 := by
    by_contra! e
    apply (h a).concavity_test p' (d a)
    intro x hx
    dsimp [U]
    nlinarith [v x hx]
  have non (x) (hx : 0 < x) : deriv (y a) x ≤ 0 := by
    by_contra! g
    have up : 0 < U a x := by
      obtain ⟨s,⟨l,r⟩,e⟩ := mvt (h a).sec hx
      rw [d,sub_zero,sub_zero] at e
      exact ((pos_of_mul_pos_left
        (pos_of_mul_pos_left (e ▸ g) hx.le) (p' s).le)).trans_le (u a l.le hx.le r.le)
    obtain ⟨s,_,b⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx.le)
      (h a).ct.continuousOn
    have Uc : Continuous (fun e => U e x) := by unfold U; fun_prop
    have event : ∀ᶠ e in 𝓝 a, e ≤ 8 ∧ e ∈ S := by
      filter_upwards [eventually_lt_nhds lt, Uc.continuousAt.eventually (eventually_gt_nhds up),
        (local_lim (t a) x).snd_nhds.eventually (eventually_gt_nhds g),
        local_iff.mp (t a) x _ (p' s)] with e e8 eu ed ey
      refine ⟨e8.le, ?_⟩
      have core z (hz : z ∈ Icc 0 x) : 0 < y e z := by
        have m := b hz
        have j := ey z (by rw [abs_of_nonneg hz.1]; exact hz.2)
        rw [Prod.dist_eq] at j
        have : |y e z - y a z| < y a z := (max_lt_iff.mp j).1.trans_le m
        linarith [(abs_lt.mp this).1]
      intro z hz
      rcases le_total z x with l | l
      · exact (core z ⟨hz,l⟩).le
      · exact ((h e).forward (fun t ht => eu.le.trans (u e hx.le (hx.le.trans ht) ht))
          (core _ ⟨hx.le,le_rfl⟩) ed.le z l).le
    obtain ⟨e,gt,v,inS⟩ := ((show ∀ᶠ e in 𝓝[>] a, a < e from eventually_mem_nhdsWithin).and
      (event.filter_mono nhdsWithin_le_nhds)).exists
    exact gt.not_ge (max ⟨⟨ha.1.trans gt.le,v⟩,inS⟩)
  refine ⟨a,ha,y a,h a,r a,p',?_⟩
  intro x hx z _ g
  rcases g.eq_or_lt with rfl|lt
  · exact le_rfl
  obtain ⟨u,⟨l,_⟩,e⟩ := mvt (h a).d lt
  exact sub_nonpos.mp (e.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (non _ (lt_of_le_of_lt hx l)) (sub_nonneg.mpr lt.le)))

/-! ## Single crossing -/

/-- Derivative has the sign of a reference function. -/
structure Cross (y z : Line) : Prop where
  diff : Differentiable ℝ y
  pos (x : ℝ) : 0 < deriv y x ↔ 0 < z x
  neg (x : ℝ) : deriv y x < 0 ↔ z x < 0

namespace Cross

theorem of (h : ∀ x, ∃ a : ℝ, 0 < a ∧ HasDerivAt y (a * z x) x) : Cross y z where
  diff x := by obtain ⟨_,_,d⟩ := h x; exact d.differentiableAt
  pos x := by obtain ⟨a,p,d⟩ := h x; rw [d.deriv, mul_pos_iff_of_pos_left p]
  neg x := by obtain ⟨a,p,d⟩ := h x; rw [d.deriv, ← not_le, mul_nonneg_iff_of_pos_left p, not_le]

theorem rise (h : Cross y z) {s t} (st : s < t) (e : y s < y t) :
    ∃ u ∈ Ioo s t, 0 < z u := by
  obtain ⟨u,hu,m⟩ := mvt (fun x => (h.diff x).hasDerivAt) st
  exact ⟨u,hu,(h.pos u).mp (pos_of_mul_pos_left (m ▸ sub_pos.mpr e) (sub_nonneg.mpr st.le))⟩

theorem fall (h : Cross y z) {s t} (st : s < t) (e : y t < y s) :
    ∃ u ∈ Ioo s t, z u < 0 := by
  obtain ⟨u,hu,m⟩ := mvt (fun x => (h.diff x).hasDerivAt) st
  exact ⟨u,hu,(h.neg u).mp (lt_of_not_ge fun g =>
    (sub_neg.mpr e).not_ge (m.symm ▸ mul_nonneg g (sub_nonneg.mpr st.le)))⟩

theorem right_rule (h : Cross y z) (at0 : y 0 = 0) (t : Tendsto y atTop (𝓝 0))
    (a : AntitoneOn z (Ici 0)) (hx : 0 ≤ x) : 0 ≤ y x := by
  rcases hx.eq_or_lt with e|hx
  · rw [← e, at0]
  by_contra! p
  obtain ⟨u,⟨l,r⟩,n⟩ := h.fall hx (p.trans_eq at0.symm)
  obtain ⟨s,g,i⟩ := ((eventually_gt_atTop x).and (t.eventually (eventually_gt_nhds p))).exists
  obtain ⟨v,⟨g,-⟩,j⟩ := h.rise g i
  exact n.not_ge (j.le.trans (a l.le (hx.trans g).le (r.trans g).le))

theorem monotone (h : Cross y z) (p : ∀ x, 0 ≤ z x) : Monotone y := by
  intro s t a
  rcases a.eq_or_lt with rfl|a
  · exact le_rfl
  by_contra! e
  obtain ⟨u,-,n⟩ := h.fall a e
  exact n.not_ge (p u)

theorem right_mono (h : Cross y z) (p : ∀ x, 0 ≤ x → 0 ≤ z x) :
    MonotoneOn y (Ici 0) := by
  intro s hs t _ a
  rcases a.eq_or_lt with rfl|a
  · exact le_rfl
  by_contra! e
  obtain ⟨u,⟨g,-⟩,n⟩ := h.fall a e
  exact n.not_ge (p u (le_trans hs g.le))

end Cross

structure Span (y z : Line) : Prop extends Cross y z where
  left : Tendsto y atBot (𝓝 0)
  right : Tendsto y atTop (𝓝 0)

namespace Span

theorem if_left (h : Span y z) (p : y x < 0) : ∃ u < x, z u < 0 := by
  obtain ⟨s,a,b⟩ := ((eventually_lt_atBot x).and (h.left.eventually (eventually_gt_nhds p))).exists
  obtain ⟨u,⟨-,r⟩,n⟩ := h.fall a b
  exact ⟨_,r,n⟩

theorem if_right (h : Span y z) (p : y x < 0) : ∃ u, x < u ∧ 0 < z u := by
  obtain ⟨s,a,b⟩ := ((eventually_gt_atTop x).and (h.right.eventually (eventually_gt_nhds p))).exists
  obtain ⟨u,⟨l,-⟩,n⟩ := h.rise a b
  exact ⟨_,l,n⟩

theorem nonneg (h : Span y z) (g : ∀ u v, u < v → z u < 0 → z v ≤ 0)
    (x : ℝ) : 0 ≤ y x := by
  by_contra! p
  obtain ⟨u,l,n⟩ := h.if_left p
  obtain ⟨v,r,m⟩ := h.if_right p
  exact m.not_ge (g u v (l.trans r) n)

theorem rule (h : Span y z) (a : Antitone z) : ∀ x, 0 ≤ y x :=
  h.nonneg fun _ _ g n => (a g.le).trans n.le

theorem zero_at_min (h : Span y z) (m : IsLocalMin y x) : z x = 0 :=
  le_antisymm (not_lt.mp fun p => ((h.pos x).mpr p).ne' m.deriv_eq_zero)
    (not_lt.mp fun p => ((h.neg x).mpr p).ne m.deriv_eq_zero)

theorem strict (h : Span y z) (a : Antitone z) (ne : y ≠ 0) (x : ℝ) : 0 < y x := by
  refine (h.rule a x).lt_of_ne' fun e => ?_
  have v := h.zero_at_min (x := x) (Eventually.of_forall fun s => e ▸ h.rule a s)
  obtain ⟨t,p⟩ := Function.ne_iff.mp ne
  have r : y x < y t := e ▸ (h.rule a t).lt_of_ne' p
  rcases lt_trichotomy t x with g|rfl|g
  · obtain ⟨u,⟨-,i⟩,m⟩ := h.fall g r
    exact m.not_ge (v ▸ a i.le)
  · exact r.false
  · obtain ⟨u,⟨i,-⟩,m⟩ := h.rise g r
    exact m.not_ge (v ▸ a i.le)

theorem signs (h : Span y z) (p : 0 < y 0) :
    (∃ u < 0, 0 < z u) ∧ ∃ v > 0, z v < 0 := by
  constructor
  · obtain ⟨s,a,b⟩ := ((eventually_lt_atBot 0).and (h.left.eventually (eventually_lt_nhds p))).exists
    obtain ⟨u,⟨-,r⟩,m⟩ := h.rise a b
    exact ⟨_,r,m⟩
  · obtain ⟨s,a,b⟩ := ((eventually_gt_atTop 0).and (h.right.eventually (eventually_lt_nhds p))).exists
    obtain ⟨u,⟨r,-⟩,m⟩ := h.fall a b
    exact ⟨_,r,m⟩

theorem stable {P : Type} [TopologicalSpace P] {Y Z : P → Line} {p : P}
    (h : ∀ q, Span (Y q) (Z q)) (a : Antitone (Z p)) (ne : Y p ≠ 0)
    (cy : Continuous (Function.uncurry Y))
    (cz : ∀ ε > 0, ∀ᶠ q in 𝓝 p, ∀ x, |Z q x - Z p x| ≤ ε) :
    ∀ᶠ q in 𝓝 p, ∀ x, 0 ≤ Y q x := by
  have pos := (h p).strict a ne
  obtain ⟨⟨s,-,l⟩,t,-,r⟩ := (h p).signs (pos 0)
  have core : ∀ᶠ q in 𝓝 p, ∀ x ∈ Icc s t, 0 < Y q x :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x _ =>
      (cy.continuousAt (x := (p,x))).eventually (eventually_gt_nhds (pos x))
  filter_upwards [core, cz _ l, cz _ (neg_pos.mpr r)] with q g m n x
  by_contra! f
  obtain ⟨u,ux,i⟩ := (h q).if_left f
  obtain ⟨v,xv,j⟩ := (h q).if_right f
  have sx : s ≤ x := by
    by_contra! xs
    linarith [a (ux.trans xs).le,(abs_le.mp (m u)).1]
  have xt : x ≤ t := by
    by_contra! tx
    linarith [a (tx.trans xv).le,(abs_le.mp (n v)).2]
  exact (g x ⟨sx,xt⟩).not_ge f.le

end Span

/-! ## The sliding mechanism

The same sign argument will be used for pairs and their linearizations.
In the nonlinear case one pair is translated; `Δ` compares two potentials,
`J` the corresponding Wronskian, `u` the profile ratio minus 1. In the
linearized case `Δ` is a potential variation, `J` again a Wronskian,
and `u` the relative profile variation.
-/

theorem Cross.vanishes (h : Cross y z) (e : y = 0) : z = 0 :=
  funext fun x => by
    have p := h.pos x
    have n := h.neg x
    rw [e] at p n
    simp at p n
    exact le_antisymm p n

abbrev Hand2 := Fin 2

structure Braid (J Δ u : Hand2 → Line) : Prop where
  wr (i : Hand2) : Span (J i) (Δ i)
  rel (i : Hand2) : Cross (u i) (J i)
  pot (i : Hand2) : Differentiable ℝ (Δ i)
  back (i : Hand2) : Span (-(deriv (Δ i))) (-(u i.rev))

namespace Braid

variable {J Δ u : Hand2 → Line}

theorem force (h : Braid J Δ u) (p : ∀ i x, 0 ≤ J i x) (i : Hand2) (x : ℝ) :
    deriv (Δ i) x ≤ 0 := by
  have g := (h.back i).rule ((h.rel i.rev).monotone (p i.rev)).neg x
  simpa using g

theorem chain (h : Braid J Δ u) {i : Hand2} (e : J i = 0) :
    Δ i = 0 ∧ u i.rev = 0 ∧ J i.rev = 0 := by
  have d := (h.wr i).toCross.vanishes e
  have g := (h.back i).toCross.vanishes (by simp [d])
  rw [neg_eq_zero] at g
  exact ⟨d, g, (h.rel _).vanishes g⟩

theorem both (h : Braid J Δ u) {i : Hand2} (e : J i = 0) :
    Δ = 0 ∧ u = 0 := by
  have g (j : Hand2) : J j = 0 := by
    have f : j = i ∨ j = i.rev := by fin_cases j <;> fin_cases i <;> decide
    rcases f with rfl|rfl
    · exact e
    · exact (h.chain e).2.2
  exact ⟨funext fun j => (h.chain (g j)).1,
    funext fun j => by simpa using (h.chain (g j.rev)).2.1⟩

theorem slide {P : Type} [TopologicalSpace P] [PreconnectedSpace P]
    {J Δ u : P → Hand2 → Line} (h : ∀ p, Braid (J p) (Δ p) (u p))
    (cj : ∀ i, Continuous (fun t : P × ℝ => J t.1 i t.2))
    (cd : ∀ p i, ∀ ε > 0, ∀ᶠ q in 𝓝 p, ∀ x, |Δ q i x - Δ p i x| ≤ ε)
    (start : ∃ p, ∀ i x, 0 ≤ J p i x)
    (stop : ¬ ∀ p i x, deriv (Δ p i) x ≤ 0) :
    ∃ p, Δ p = 0 ∧ u p = 0 := by
  by_contra no
  let S := {p | ∀ i x, 0 ≤ J p i x}
  have cl : IsClosed S := by
    simp only [S,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun x =>
      isClosed_le continuous_const ((cj i).comp (continuous_id.prodMk continuous_const))
  have op : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    change ∀ᶠ q in 𝓝 p, ∀ i x, 0 ≤ J q i x
    rw [eventually_all]
    intro i
    exact Span.stable (fun q => (h q).wr i)
      (antitone_of_deriv_nonpos ((h p).pot i) ((h p).force hp i))
      (fun e => no ⟨p,(h p).both e⟩) (cj i) (cd p i)
  have g : S = univ := IsClopen.eq_univ ⟨cl, op⟩ start
  exact stop fun p => (h p).force (show p ∈ S from g ▸ mem_univ _)

end Braid

/-! ## Wronskians -/

def wr (y z : Line) (x : ℝ) := deriv y x * z x - y x * deriv z x

theorem Bend.wr_d (h : Bend y b) (g : Bend z c) (x : ℝ) :
    HasDerivAt (wr y z) (b x * z x - y x * c x) x := by
  convert ((h.sec x).mul (g.d x)).sub ((h.d x).mul (g.sec x)) using 1 <;>
    first | rfl | ring

theorem Bend.ratio_cross (h : Bend y b) (g : Bend z c) (p : ∀ x, 0 < z x) (t : ℝ) :
    Cross (fun x => y x / z x - t) (wr y z) := by
  refine Cross.of fun x => ⟨(z x ^ 2)⁻¹, inv_pos.mpr (pow_pos (p x) _), ?_⟩
  rw [mul_comm, ← div_eq_mul_inv]
  exact ((h.d x).div (g.d x) (p x).ne').sub_const t

theorem Hom.cross {V : Line} (h : Hom W y) (g : Hom V z)
    (p : ∀ x, 0 < y x) (q : ∀ x, 0 < z x) {Δ : Line} {a : ℝ}
    (ha : 0 < a) (e : ∀ x, W x - V x = a * Δ x) :
    Cross (wr y z) Δ := by
  refine Cross.of fun x => ⟨y x * z x * a, mul_pos (mul_pos (p x) (q x)) ha, ?_⟩
  rw [mul_assoc, ← e]
  convert h.wr_d g x using 1
  ring

theorem hom_line (cw : Continuous W) (h : Hom W y) (g : Hom W z) (ne : z ≠ 0)
    (t : Tendsto (wr y z) atTop (𝓝 0)) :
    ∃ a : ℝ, y = fun x => a * z x := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  change z x ≠ 0 at hx
  have d (x) : HasDerivAt (wr y z) 0 x := by
    convert h.wr_d g x using 1
    ring
  have c := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv)
  have e := tendsto_nhds_unique
    (tendsto_const_nhds (x := wr y z x) |>.congr (c x)) t
  refine ⟨y x / z x, hom_unique cw h (g.scale _) (x := x) ?_⟩
  rw [g.mul_jet]
  refine Prod.ext (div_mul_cancel₀ _ hx).symm ?_
  change deriv y x = y x / z x * deriv z x
  rw [div_mul_eq_mul_div, eq_div_iff hx]
  exact sub_eq_zero.mp e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell
