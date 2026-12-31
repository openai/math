module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver.ReducedGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedTrim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Fatou
import Mathlib.Algebra.Order.Star.Real

/-!
# Bootstrap: Safety and bootstrapping

We record fixed open safety conditions attained throughout the two
domains for small arrays. In particular we check stability for
the symbol in the trimmed charts (for the exterior, after using stationarity
to switch one coefficient).

We also give the local regularity upgrade, in a rescaled form for
later reuse with estimates, and an application in the two charts to
a solution at first only twice differentiable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
section
open SmoothBranching.Extensions

open scoped Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise _root_.ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced _root_.Filter

open Ell.Reg Ultra

/-! ## The effective symbol -/

variable {𝕜 : Type} [RCLike 𝕜] {α : ℝ}

/-- In the real stationary chart one second derivative may have
its coefficient altered freely. We switch the sign of the coefficient of
the second time derivative, to get stability on a full domain. -/
def switch (s : Bool) (m : Mat4 𝕜) :=
  Matrix.of fun i j => if s ∧ i = 0 ∧ j = 0 then -(m i j) else m i j

def lap (s : Bool) (g : Mat4 𝕜) : Bulk 4 (Mat4 𝕜) (Mat4 𝕜) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => tr (switch s g⁻¹) x.2.2
      map_add' := by
        intros; simp only [tr, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro t x
        simp only [tr, Prod.smul_snd, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply,
          smul_comm _ t] }

lemma smooth_lap (s : Bool) {g : Mat4 𝕜} (d : g.det ≠ 0) :
    ContDiffAt ℝ ∞ (lap s) g := by
  apply smooth_clm
  change ContDiffAt ℝ ∞ (fun x : Mat4 𝕜 × MJ 𝕜 => tr (switch s x.1⁻¹) x.2.2.2) _
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ContDiffAt.smul (f := fun x : Mat4 𝕜 × MJ 𝕜 => switch s x.1⁻¹ i j)
      (g := fun x => x.2.2.2 i j) ?_
    (contDiffAt_pi.mp (contDiffAt_pi.mp contDiffAt_snd.snd.snd i) j)
  have e := contDiffAt_mx.mp (contDiffAt_inv_mx (𝕜 := ℝ) (n := ∞)
    (contDiffAt_fst (p := (g,(0:MJ 𝕜)))) d) i j
  simp only [switch,Matrix.of_apply]
  split_ifs
  · exact e.neg
  · exact e

structure Clear (s : Bool) (α : ℝ) (g : Mat4 𝕜) : Prop where
  ne : g.det ≠ 0
  stable : Stable α (principal (lap s g))

lemma Clear.near {s : Bool} {g : Mat4 𝕜} (h : Clear s α g) : ∀ᶠ m in 𝓝 g, Clear s α m := by
  have t : ContinuousAt (fun m => Reg.principal (lap s m)) g :=
    principalL.continuous.continuousAt.comp (smooth_lap s h.ne).continuousAt
  filter_upwards [continuous_id.matrix_det.continuousAt.eventually_ne h.ne,
    t.eventually ((isOpen_stable _).eventually_mem h.stable)] with m d e
  exact ⟨d,e⟩

lemma spd {g : M₄} (h : g.PosDef) : SPD g :=
  ⟨Matrix.isHermitian_iff_isSymm.mp h.isHermitian,
    fun _ hv => by simpa only [star_trivial] using h.dotProduct_mulVec_pos hv⟩

section
variable [RegTheory] (ha : Goodα α)
include ha

lemma clear_switched {g : M₄} (d : g.det ≠ 0) (h : (switch true g⁻¹).PosDef) :
    Clear true α g :=
  ⟨d, BulkTest.stable (fun _ _ => id) (spd h) (good_lt ha)⟩

lemma clear_wick {g : CM₄} (d : g.det ≠ 0) (h : Positive g) : Clear false α g := by
  obtain ⟨p,pos,e⟩ := h.inv
  refine ⟨d, BulkTest.stable ?_ (spd pos) (good_lt ha)⟩
  intro H _ z
  change tr (switch false g⁻¹) H = 0 at z
  rw [show switch false g⁻¹ = g⁻¹ from rfl, ← e] at z
  change (∑ i, ∑ j, (p i j : ℂ) • H i j) = 0 at z
  simpa only [Complex.coe_smul] using! z

lemma clear_schwarz [Kerr.BLTheory] {x} (hx : x ∈ extDom) :
    Clear true α (Kerr.bl 0 x) := by
  refine clear_switched ha (metric_schwarz hx).det_ne ?_
  have e : switch true (Kerr.bl 0 x)⁻¹ = (riem x)⁻¹ := by
    ext; simp [switch,riem_inv_eq hx]
  exact e.symm ▸ (riem_pos hx).inv

lemma clear_zero : Clear true α (eta 4) := by
  have d : eta 4 * eta 4 = 1 := by
    rw [eta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr; funext i; split <;> norm_num
  have dd : (eta 4).det ≠ 0 :=
    left_ne_zero_of_mul (by rw [← Matrix.det_mul,d,Matrix.det_one]; norm_num)
  have e : switch true (eta 4) = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases l : i = 0
      · subst i; simp [switch,eta]
      · simp [switch,eta,l]
    · simp [switch,eta,h]
  refine clear_switched ha dd ?_
  rw [Matrix.inv_eq_left_inv d,e]
  exact Matrix.PosDef.one

end

/-! ## Open safety conditions -/

/-- Outer gate in compactified coordinates. -/
def Window (p : ℝ × M₄) :=
  (-0.63 < p.2 0 0 ∨ p.1 < 5.2⁻¹) ∧
  (p.2 0 0 < -0.7 ∨ 7.5⁻¹ < p.1)

lemma open_window : IsOpen {p | Window p} := by
  have c : Continuous (fun p : ℝ × M₄ => p.2 0 0) :=
    (contDiff_matrix.mp (contDiff_snd (𝕜 := ℝ) (n := ∞)) 0 0).continuous
  exact ((isOpen_lt continuous_const c).union (isOpen_lt continuous_fst continuous_const)).inter
    ((isOpen_lt c continuous_const).union (isOpen_lt continuous_const continuous_fst))

lemma Window.gate {r : ℝ} (hr : 0 < r) {g} (w : Window (r⁻¹,g)) : Gate r g where
  high _ h := w.1.resolve_right (not_lt.mpr ((inv_le_inv₀ (by norm_num) hr).mpr h))
  low h _ := w.2.resolve_right (not_lt.mpr ((inv_le_inv₀ hr (by norm_num)).mpr h))

lemma schwarz_window [Kerr.BLTheory] {x} (hx : x ∈ extDom) :
    Window ((srad x)⁻¹, Kerr.bl 0 x) := by
  have e := riem_eq hx 0 0
  rw [ite_eq_left (by simp),riem_time,ite_eq_left rfl, div_eq_mul_inv] at e
  unfold Window
  dsimp only
  constructor
  · rw [or_iff_not_imp_right]
    intro h; push Not at h; norm_num at h; linarith
  · rw [or_iff_not_imp_right]
    intro h; push Not at h; norm_num at h; linarith

lemma eta_window : Window (0,eta 4) := by norm_num [Window,eta]

variable {a : ℝ} {u : Pair .m}

lemma pack_total (ha : |a| < 1) :
    pack .m a (realField a u) (wickField a u) = model a + u := by
  refine Prod.ext ?_ rfl
  change center .m a (base a + out .m a u.1) = (model a).1 + u.1
  calc
    _ = center .m a (base a) + center .m a (out .m a u.1) :=
      funext fun _ => Rank.m.pull_add ..
    _ = _ := by rw [center_out _ _ ha]; rfl

structure Ready (α a : ℝ) (u : Pair .m) : Prop extends SoundField a u where
  spin : |a| < 1
  real : ∀ x ∈ boltTrim 0, Clear true α (realField a u x)
  wick : ∀ x ∈ wickTrim, Clear false α (wickField a u x)

lemma ready_of_trim [ChartTheory] (ha : |a| < 1) (l : Linked u)
    (r : ∀ x ∈ boltTrim 0, Clear true α (realField a u x) ∧
      Window ((srad x)⁻¹, realField a u x))
    (w : ∀ y ∈ wickTrim, Clear false α (wickField a u y)) :
    Ready α a u := by
  have t (x) (hx : x ∈ overlap) :
      (realField a u x).det ≠ 0 ↔ (wickField a u (whirl x)).det ≠ 0 :=
    (det_pull (frame_ne ha x) _).symm.trans (det_link
      (f := pack .m a (realField a u) (wickField a u))
      (by rw [pack_total ha]; exact (model_linked ha).add l) hx)
  obtain ⟨m,n⟩ := via_core t (fun _ h => (r _ (trim_of_in h)).1.ne)
    (fun _ h => (w _ h.le).ne)

  refine ⟨⟨m,n,fun x hx => ?_⟩, ha, fun _ h => (r _ h).1,w⟩
  rcases lt_or_ge 2.1 (srad x) with l|l
  · exact Window.gate (srad_pos hx) (r _ (trim_of_in l)).2
  · exact ⟨by intros; exfalso; linarith, by intros; exfalso; linarith⟩

theorem readiness [RegTheory] [Kerr.BLTheory] [Kerr.BLExtraTheory] [ChartTheory]
    (hα : Goodα α) :
    ∃ δ > 0, ∀ {a : ℝ}, |a| ≤ δ → ∀ {h} {u : Pair .m},
      Linked u → BBdX α h 0 δ u → Ready α a u := by
  let P (p : ℝ × M₄) := Clear true α p.2 ∧ Window p
  have t {p : ℝ × M₄} (c : Clear true α p.2) (w : Window p) : ∀ᶠ m in 𝓝 p, P m :=
    (continuousAt_snd.eventually c.near).and (open_window.eventually_mem w)
  obtain ⟨δ,d,g⟩ := safe_tests (t (clear_zero hα) eta_window)
    (fun _ hx => t (clear_schwarz hα (boltDom_sub (boltTrim_sub hx)))
      (schwarz_window (boltDom_sub (boltTrim_sub hx))))
    (fun _ hy => (clear_wick hα (wick_nonzero (by norm_num) (wickTrim_sub hy))
      (wick_pos (wickTrim_sub hy))).near)
  refine ⟨min (1/2) δ,lt_min (by norm_num) d,fun {_} ha _ _ l b => ?_⟩
  obtain ⟨r,w⟩ := g (le_min_iff.mp ha).2 (b.mono (min_le_right ..))
  exact ready_of_trim ((le_min_iff.mp ha).1.trans_lt (by norm_num)) l r w

/-! ## Lower terms on a normalized variation -/

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

abbrev LocalInput (𝕜 Z : Type) := (ℝ × MJ 𝕜) × ℝ × MJ 𝕜 × Z

def proc (s : Load 𝕜 Z) (d : ℝ × MJ 𝕜) (x : MJ 𝕜 × Z) :=
  lhs s d.1 d.2 (d.2 + x.1) x.2

def low (s : Load 𝕜 Z) (i : LocalInput 𝕜 Z) :=
  (2:𝕜) • delta (proc s) i.1 i.2.1 i.2.2

lemma smooth_proc (s : Load 𝕜 Z) {d : ℝ × MJ 𝕜} {x : MJ 𝕜 × Z}
    (b : d.2.1.det ≠ 0) (g : (d.2.1 + x.1.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (proc s)) (d,x) := by
  have c := (contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := (d,x))).snd
  have f := c.add contDiffAt_snd.fst
  exact ((contDiffAt_redForm f g c b).sub (contDiffAt_redForm c b c b)).add
    (s.smooth_get contDiffAt_fst.fst f contDiffAt_snd.snd g).fst

lemma smooth_low [FiniteDimensional ℝ Z] (s : Load 𝕜 Z) {i : LocalInput 𝕜 Z}
    (b : i.1.2.1.det ≠ 0) (g : (i.1.2.1 + i.2.1 • i.2.2.1.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (low s) i :=
  (contDiffAt_const (c := (2:𝕜))).smul
    (smooth_delta contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd
      (smooth_proc s b (by rwa [Prod.fst_zero,Prod.fst_zero,add_zero]))
      (smooth_proc s b g))

lemma lap_eq {σ : Bool} (g : Mat4 𝕜) (x : MJ 𝕜) (h : σ → x.2.2 0 0 = 0) :
    lap σ g x = tr g⁻¹ x.2.2 := by
  change tr (switch σ g⁻¹) x.2.2 = _
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [switch,Matrix.of_apply]; split
  · rename_i e
    rw [e.2.1,e.2.2,h e.1,smul_zero,smul_zero]
  rfl

lemma lhs_pp (s : Load 𝕜 Z) (r b g z H) :
    lhs s r b (g+(0,0,H)) z = lhs s r b g z - (EE.half : 𝕜) • tr g.1⁻¹ H := by
  have l : Level (g+(0,0,H)) g := ⟨add_zero _,add_zero _⟩
  rw [lhs, lhs,redForm_pp,s.level _ l,sub_right_comm,sub_add_eq_add_sub]

lemma lap_low (s : Load 𝕜 Z) {r t : ℝ} {σ : Bool} (ht : t ≠ 0)
    {b x : MJ 𝕜} {z : Z} (h : lhs s r b (b+t • x) (t • z) = 0)
    (stat : σ → x.2.2 0 0 = 0) :
    lap σ (b.1+t • x.1) x = low s ((r,b),t,halfJet x,z) := by
  have ex : b + t • x = b + t • halfJet x + (0,0,t • x.2.2) := by
    symm
    refine Prod.ext (add_zero _) (Prod.ext (add_zero _) ?_)
    change _ + t • 0 + _ = _
    rw [smul_zero,add_zero]; rfl
  rw [ex,lhs_pp,sub_eq_zero] at h
  have u (m : Mat4 𝕜) : tr m (t • x.2.2) = t • tr m x.2.2 := by
    simp only [tr,Pi.smul_apply,Finset.smul_sum, smul_comm _ t]
  have p : proc s (r,b) 0 = 0 := by
    rw [proc,Prod.fst_zero,add_zero,lhs,sub_self, Prod.snd_zero, (s.linear ..).map_zero,
      Prod.fst_zero,add_zero]
  rw [low, delta_eq ht]
  dsimp only
  rw [p,sub_zero,proc,Prod.smul_fst,Prod.smul_snd]
  dsimp only
  rw [h,u,smul_comm t⁻¹,inv_smul_smul₀ ht,smul_smul,EE.two_mul_half,one_smul,
    lap_eq _ _ stat]; rfl

/-! ## Local regularity gain -/

def High {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (x : V 4) (f : Hy (V 4 → E)) :=
  ∀ n, HAt α n x f

variable {x : V 4}

lemma time_hess {u : V 4 → Mat4 𝕜} (c : ContDiffAt ℝ 2 u x)
    (s : ∀ᶠ y in 𝓝 x, StationaryAt u y) :
    (jetTwo u x).2.2 0 0 = 0 := by
  have e : pd 0 u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [s,c.eventually (by decide)] with y sy cy
    exact time_zero (cy.differentiableAt (by decide)) sy
  exact e.pd_eq.trans (by simp [pd])

/-- The background jets `b`, normalized loads `z`, inverse dilation
`r`, and the perturbation scaled as `t • u`. We assume `u` (`2+α`)
takes values where the limiting symbol is stable, and improve its regularity.

All estimates are on the halo. -/
theorem boot [RegTheory] [FiniteDimensional ℝ Z] (hα : Goodα α) (s : Load 𝕜 Z) {σ : Bool}
    {b : Hy (V 4 → MJ 𝕜)} {z : Hy (V 4 → Z)} {r t : Hy ℝ}
    {u : Hy (V 4 → Mat4 𝕜)}
    (hb : High α x b) (hz : High α x z) (hr : r ≲ 1) (ht : t ≲ 1) (ne : Ev (t ≠ 0))
    (hu : HAt α 2 x u)
    {m g : Mat4 𝕜}
    (lb : Near (𝓝 m) (b x).1) (d : m.det ≠ 0)
    (lg : Near (𝓝 g) ((b x).1 + t • u x)) (safe : Clear σ α g)
    (eq : ∀ y : Hy (V 4), Halo x y →
      Ev (lhs s r (b y) (b y + t • jetTwo u y) (t • z y) = 0))
    (stat : σ → ∀ y : Hy (V 4), Halo x y → Ev (∀ᶠ y' in 𝓝 y, StationaryAt u y')) :
    High α x u := by
  let A : Hy (V 4 → Bulk 4 (Mat4 𝕜) (Mat4 𝕜)) := fun y => lap σ ((b y).1 + t • u y)
  let I : Hy (V 4 → LocalInput 𝕜 Z) := fun y => ((r,b y),t,halfJet (jetTwo u y),z y)
  have e (y : Hy (V 4)) (hy : Halo x y) :
      Ev (A y (state u y) = low s (I y)) := by
    by_cases q : σ
    · filter_upwards [ne,eq y hy,hu.cd y hy,stat q y hy] with _ nt eq c s'
      have H := lap_low s (σ := σ) nt eq (fun _ => time_hess c s')
      exact H
    · filter_upwards [ne,eq y hy] with _ nt eq
      have H := lap_low s (σ := σ) nt eq (fun c => False.elim (q c))
      exact H
  have ap : Halo (Reg.principal (lap σ g)) (Reg.principal (A x)) :=
    (halo_std _ _).mpr ((lg.map (smooth_lap σ safe.ne).continuousAt).map principalL.continuous.continuousAt)
  intro n
  induction n with
  | zero => exact hu.lower (by decide)
  | succ n ih =>
    cases n with
    | zero => exact hu.lower (by decide)
    | succ n =>

      have u₀ := ih.lower (Nat.le_succ n)
      have hA : HAt α n x A :=
        post hα ((hb n).fst.add (u₀.const_smul ht).of_one_mul) lg (smooth_lap σ safe.ne)
      have hI : HAt α n x I :=
        ((HC.const (a := r) hr.abs).prodMk (hb n)).prodMk
          ((HC.const (a := t) ht.abs).prodMk
            ((u₀.prodMk (ih.grad.prodMk .zero)).prodMk (hz n)))
      obtain ⟨i,li⟩ := hlimit hI
      have bm : i.1.2.1 = m :=
        (li.map_nhds continuousAt_fst.snd.fst).unique lb
      have gm : i.1.2.1 + i.2.1 • i.2.2.1.1 = g :=
        (li.map_nhds (continuousAt_fst.snd.fst.add
          (continuousAt_snd.fst.smul continuousAt_snd.snd.fst.fst))).unique lg
      exact schauder (good_lt hα) safe.stable ap hA
        (post hα hI li (smooth_low s (by rwa [bm]) (by rw [gm]; exact safe.ne)))
        ⟨_,hu⟩ hu.val e

/-! ## Ordinary local regularity consequence -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : V 4 → E}

lemma high_const (hα : Goodα α) (hf : ContDiffAt ℝ ∞ f x) : High α x f :=
  fun _ => hAt_of_cd (good_le hα) (hf.of_le (WithTop.coe_le_coe.mpr le_top))

lemma high_cd (h : High α x f) : ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun n => ev_const.mp ((h n).cd x (.refl _))

end

lemma boot_std [RegTheory] [FiniteDimensional ℝ Z] (hα : Goodα α) (s : Load 𝕜 Z)
    {σ : Bool} {b u : V 4 → Mat4 𝕜} {z : V 4 → Z}
    (hb : ContDiffAt ℝ ∞ b x) (hz : ContDiffAt ℝ ∞ z x)
    (d : (b x).det ≠ 0) (hu : HAt α 2 x u) (safe : Clear σ α (b x + u x))
    (eq : ∀ᶠ y in 𝓝 x,
      lhs s 1 (jetTwo b y) (jetTwo (b+u) y) (z y) = 0)
    (stat : σ → ∀ᶠ y in 𝓝 x, StationaryAt u y) :
    ContDiffAt ℝ ∞ u x := by
  refine high_cd (boot hα s (high_const hα (cd_jetTwo hb le_rfl)) (high_const hα hz)
    .rfl .rfl (.of_forall one_ne_zero) hu (.const _) d ?_ safe ?_ ?_)
  · simp only [one_smul]; exact Near.const _

  · intro y hy
    filter_upwards [((halo_std _ _).mp hy).ev eq,hu.cd y hy,(high_const hα hb 2).cd y hy]
      with _ e c cb
    rwa [one_smul,one_smul, ← jetTwo_add cb c]
  · exact fun hs y hy => ((halo_std _ _).mp hy).ev (stat hs).eventually_nhds

/-- Changing stored perturbations to physical ones in local bounds. -/
lemma hAt_out (hα : Goodα α) {n} {k : Rank} {u : Hy (V 4 → k.R)} {a : Hy ℝ} {a₀ : ℝ}
    (ha : Near (𝓝 a₀) a) (h : |a₀| < 1) (hx : x ∈ extDom) (hu : HAt α n x u) :
    HAt α n x (Chart.out k a u) := by
  obtain ⟨v,l⟩ := hlimit hu
  have b : HAt α n x (fun _ => a) := HC.const ?_
  · exact post hα ((b.prodMk (hAt_x hα)).prodMk hu) ((ha.prodMk (.const x)).prodMk l)
      (k.contDiffAt_pull (((cd_frame_inv h hx).comp ((a₀,x),v) contDiffAt_fst))
        contDiffAt_snd)
  · obtain ⟨C,hC⟩ := ha.bounded
    exact (Bound.of_le (.of_forall (norm_nonneg _)) (hC.2.mono le_of_lt)).trans (.const _)

variable [RegTheory] [ReductionTheory] [GaugeTheory] [ChartTheory] [Kerr.BLTheory] [CurvatureAPI]

structure OnTrim (d : Seed) (u : Pair .m) : Prop where
  real : Set.EqOn (realEq d u) 0 (boltTrim 0)
  wick : Set.EqOn (wickEq d u) 0 wickTrim

theorem polish (hα : Goodα α) {d : Seed} (h : Planted d) (v : Valid u)
    (r : ∀ x ∈ extDom, HAt α 2 x u.1)
    (w : ∀ x ∈ wickDom, HAt α 2 x u.2)
    (ready : Ready α d.a u) (eq : OnTrim d u) : Solves d u := by
  have ha := ready.spin
  have c₁ (x) (hx : 2.1 < srad x) : ContDiffAt ℝ ∞ u.1 x := by
    have t := trim_of_in hx
    have hx' := boltDom_sub (boltTrim_sub t)
    have hu := hAt_out hα (.const d.a) ha hx' (r _ hx')
    rw [← center_out .m u.1 ha]
    have b := metric_base ha hx'
    refine cd_center _ ha hx' (boot_std hα outLoad b.contDiffAt (cda_feed h hx') b.det_ne
      hu (ready.real x t) ?_ ?_)
    · filter_upwards [isOpen_extDom.eventually_mem hx',
        continuous_srad.continuousAt.eventually (lt_mem_nhds hx)] with y hy t
      rw [lhs_ext ha hy]; exact eq.real (trim_of_in t)

    · exact fun _ => (isOpen_extDom.eventually_mem hx').mono fun y hy =>
        ((both_out _ ha).mpr (v.both y hy)).time
  have c₂ (x) (hx : rho x < 0.15) : ContDiffAt ℝ ∞ u.2 x := by
    have t : x ∈ wickTrim := hx.le
    have hy := wickTrim_sub t
    refine boot_std hα wickLoad ((wick_cd ha hy).of_le le_top)
      (contDiffAt_const (c := d.Λ)) (wick_nonzero ha hy)
      (w _ hy) (ready.wick x t) ?_ (by simp)
    filter_upwards [isOpen_wickDom.eventually_mem hy,
      continuous_rho.continuousAt.eventually (gt_mem_nhds hx)] with y hy t
    change lhs _ _ _ (jetTwo (wickField d.a u) y) _ = 0
    rw [lhs_wick ha hy]; exact eq.wick t.le
  obtain ⟨c,g⟩ := via_core (fun _ hx => v.linked.cd_iff hx ∞) c₁ c₂
  have adm : Admissible d u :=
    ⟨h, ready.toSoundField, ha, BRegular.zero_iff.mpr ⟨v,c,g⟩⟩
  have z := same_link adm.physical.linked .zero (by
    intro x hx
    change Rank.m.pull _ (realEq d u x) = _
    rw [eq.real hx,Pi.zero_apply,Rank.pull_zero]
    rfl) eq.wick
  refine adm.solves fun x hx => Rank.m.pull_injective (frame_ne ha x) ?_
  rw [Pi.zero_apply,Rank.pull_zero]
  exact z.real hx

end

/-!
# Params: Array residuals and a priori estimates
-/

section

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced Filter

open scoped InjectiveBox.Fast

open scoped Hot FastInstances.Normed
set_option synthInstance.maxSize 512

abbrev Params (α : Exp) :=
  ℝ × outer.Array α Zout × inner.Array α ℝ

abbrev MIn := XBox .m
abbrev VIn := XBox .v
abbrev BothIn (α : Exp) := MIn α × VIn α

variable {α : Exp} {d : Seed} {u : Pair .m} {J : FieldV} {v : Pair .v} {h : Width}

structure RP (h : Width) (p : Params α) (d : Seed) (J : FieldV) : Prop where
  spin : p.1 = d.a
  real : Reads h p.2.1 ((outer.zone h).yQty (feed d J))
  wick : Reads h p.2.2 ((inner.zone h).yQty (fun _ => d.Λ))

lemma RP.spin_le {p : Params α} (r : RP h p d J) : |d.a| ≤ ‖p‖ := by
  rw [← r.spin]; exact norm_fst_le p

def vacuum (α : Exp) (a : ℝ) : Params α := (a, 0, 0)

lemma norm_vacuum (a : ℝ) : ‖vacuum α a‖ = |a| := by simp [vacuum,Prod.norm_def]

lemma rp_vacuum (a) : RP h (vacuum α a) (empty a) 0 := by
  refine ⟨rfl,?_,Reads.zero.congr (fun _ _ _ _ => (smul_zero ..).symm)⟩
  rw [feed_empty]

  exact Reads.zero.congr (fun _ _ _ _ => (smul_zero ..).symm)

section

variable [GaugeTheory] [ReductionTheory]
variable [Kerr.BLTheory] [Kerr.BLExtraTheory] [ChartTheory] [CurvatureAPI]

private lemma lift (α : Exp) (k : Rank)
    (pr : TwoY ℝ →L[ℝ] k.R) (q : TwoY ℂ →L[ℝ] k.C) :
    ∃ f : Params α × BothIn α → YBox k α, Rest f ∧
      ∀ᶠ x in 𝓝 0, ∀ {h d J u v}, RP h x.1 d J →
        RX h x.2.1 u → RX h x.2.2 v → BWeak .m 0 u → BWeak .v 0 v →
        RY h (f x)
          ((fun y => pr ((err d u).1 y,(errV d.a u J v).1 y)),
           (fun y => q ((err d u).2 y,(errV d.a u J v).2 y))) := by
  obtain ⟨f,b,e⟩ := lift_patch (A := Params α) (E := BothIn α) outLoad (extCard α) pr
    (.fst ..) (.comp (.fst ..) (.snd ..)) (.comp (.fst ..) (.fst ..)) (.comp (.fst ..) (.snd ..))
  obtain ⟨g,c,j⟩ := lift_patch (A := Params α) (E := BothIn α) wickLoad (wickCard α) q
    (.fst ..) (.comp (.snd ..) (.snd ..)) (.comp (.snd ..) (.fst ..)) (.comp (.snd ..) (.snd ..))
  refine ⟨_,b.pair c,?_⟩
  filter_upwards [e,j,small_nhds (half_pos zero_lt_one)] with x r w n h d J u v p m l hu hv

  have t := p.spin_le.trans ((norm_fst_le x).trans n)
  have s := t.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  constructor
  · refine (r p.real m.fst l.fst).congr fun _ _ _ hy => ?_
    have z := boltTrim_sub hy
    rw [Zone.yQty,ContinuousLinearMap.coe_fst',p.spin,
      core_ext s (boltDom_sub z) (hu.cd _ z) (hv.cd _ z)]; rfl
  · refine (w p.wick m.snd l.snd).congr fun _ _ _ hy => ?_
    have z := wickTrim_sub hy
    rw [Zone.yQty,ContinuousLinearMap.coe_fst',p.spin,core_wick s z (hu.wick_cd _ z) v J]; rfl

lemma residual_m (α : Exp) :
    ∃ f : Params α × MIn α → YBox .m α, Rest f ∧
      ∀ᶠ x in 𝓝 0, ∀ {h d u}, RP h x.1 d 0 →
        RX h x.2 u → BWeak .m 0 u → RY h (f x) (err d u) := by
  obtain ⟨f,b,e⟩ := lift α .m (.fst ..) (.fst ..)
  refine ⟨_,b.pre (.inl ..),?_⟩
  have t : Tendsto (fun x : Params α × MIn α => (x.1,(x.2,(0 : VIn α)))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)
  exact (t.eventually e).mono fun _ g _ _ _ p m hu => g p m .zero hu .zero

lemma residual_v (α : Exp) :
    ∃ f : Params α × BothIn α → YBox .v α, Rest f ∧
      ∀ᶠ x in 𝓝 0, ∀ {h d J u v}, RP h x.1 d J →
        RX h x.2.1 u → RX h x.2.2 v → BWeak .m 0 u → BWeak .v 0 v →
        RY h (f x) (errV d.a u J v) :=
  lift α .v (.snd ..) (.snd ..)

end

/-! ## A priori estimates -/

variable {k : Rank}

lemma Linear.recovery (lin : Linear k) (α : Exp) :
    ∃ T : YBox k α →L[ℝ] XBox k α, Recovers T :=
  let ⟨_,n,e⟩ := lin.estimate α
  exists_recovers n e

lemma Recovers.apply [ReductionTheory] {T : YBox k α →L[ℝ] XBox k α} (t : Recovers T)
    {x : XBox k α} {y} {u f : Pair k} (hu : BOK k 0 u) (rx : RX h x u)
    (ry : RY h y f) (e : BEq k 0 u f) :
    RX h (T y) u :=
  t hu (ReductionTheory.bolt_regular (.inl rfl) hu) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ rx.fin
    ⟨ry.fst.congr (fun _ _ _ hz => congrArg (_ • ·) (e.1 (boltTrim_sub hz)).symm),
      ry.snd.congr (fun _ _ _ hz => congrArg (_ • ·) (e.2 (wickTrim_sub hz)).symm)⟩

private lemma absorb {a b C D : ℝ} (h : b ≤ 1/2*a + C*D) (l : a ≤ b) :
    a ≤ (2*C)*D := by linarith

private lemma absorbed {u u' : Pair k} {x x' y y' : XBox k α} {C D : ℝ}
    (hu : BOK k 0 u) (hu' : BOK k 0 u')
    (m : RX h x u) (m' : RX h x' u') (p : RX.Padded h (x-x'))
    (l : RX h y u) (l' : RX h y' u')
    (e : ‖y-y'‖ ≤ 1/2 * ‖x-x'‖ + C*D) :
    BBdX α h 0 ((2*C)*D) (u-u') :=
  let z := m.sub m' hu.weak hu'.weak

  z.bound.mono (absorb e (z.tight p (l.sub l' hu.weak hu'.weak).bound))

lemma zero_estimate {u v : Pair k} (m : Linked u) (n : Linked v)
    (z : BBdX α h 0 0 (u-v)) : Same u v := by
  apply same_link m n
  · intro x hx
    have e := congrArg Prod.fst (norm_le_zero_iff.mp (z.fst.bound x hx))
    exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left
      ((outer.ok h).wpos hx).ne')
  · intro x hx
    have e := congrArg Prod.fst (norm_le_zero_iff.mp (z.snd.bound x hx))
    exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (wickZ_ok.wpos hx).ne')

/-- Approximate solution. -/
def Rough (α : Exp) (h : Width) (d : Seed) (u : Pair .m) (C : ℝ) :=
  ∃ e, BEq .m 0 u (err d u + e) ∧ BBdY α h 0 C e

lemma Solution.rough (sol : Solution d u) : Rough α h d u 0 :=
  ⟨0, by rw [add_zero]; exact sol.err, .zero⟩

lemma rough {C : ℝ} (e : BBdY α h 0 C (defect d u)) : Rough α h d u (2*C) := by
  have t := e.smul (-2)
  rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)] at t
  refine ⟨_,?_,t⟩
  rw [err,neg_smul, add_neg_cancel_right]
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

def Compare (α : Exp) (ε C : ℝ) :=
  ∀ (h : Width) {p : Params α} {d u u' D},
    RP h p d 0 → ‖p‖ ≤ ε → BOK .m 0 u → BOK .m 0 u' →
    BBdX α h 0 ε u → BBdX α h 0 ε u' →
    Rough α h d u D → Solution d u' → BBdX α h 0 (C*D) (u-u')

lemma Compare.unique {ε C} (est : Compare α ε C) {p : Params α}
    {u'} (r : RP h p d 0) (n : ‖p‖ ≤ ε)
    (hu : BOK .m 0 u) (hu' : BOK .m 0 u')
    (s : BBdX α h 0 ε u) (s' : BBdX α h 0 ε u')
    (a : Solution d u) (b : Solution d u') :
    Same u u' := by
  have e := est h r n hu hu' s s' a.rough b
  rw [mul_zero] at e
  exact zero_estimate hu.linked hu'.linked e

section
variable [GaugeTheory] [ReductionTheory]
variable [Kerr.BLTheory] [Kerr.BLExtraTheory] [ChartTheory] [CurvatureAPI]

theorem comparison (lin : Linear .m) (α : Exp) :
    ∃ ε > 0, ∃ C, Compare α ε C := by
  obtain ⟨f,b,e⟩ := residual_m α
  obtain ⟨T,t⟩ := lin.recovery α
  obtain ⟨r,rp,E⟩ := small_of_eventually e
  obtain ⟨s,sp,L⟩ := tiny_lip (b.post T).smooth (b.post T).deriv (half_pos zero_lt_one)
  refine ⟨min r s,lt_min rp sp,2*‖T‖,?_⟩
  rintro h p d u u' D P n hu hu' m m' ⟨w,I,B⟩ sol

  obtain ⟨x,a,q,xs⟩ := RX.make h m
  obtain ⟨x',a',q',xs'⟩ := RX.make h m'
  obtain ⟨y,g,l⟩ := RY.make h B
  rw [le_min_iff] at n xs xs'
  have b := E (p,x) (max_le n.1 xs.1) P a hu.weak
  have b' := E (p,x') (max_le n.1 xs'.1) P a' hu'.weak
  refine absorbed hu hu' a a' (q.sub q') (t.apply hu a (b.add g) I)
    (t.apply hu' a' b' sol.err) ?_
  rw [map_add,add_sub_right_comm]
  exact (norm_add_le ..).trans (add_le_add (L _ n.2 x x' xs.2 xs'.2)
    (T.le_opNorm_of_le l))

/-- A version for small approximate perturbations of Kerr at small spin. -/
theorem perturb_estimate (lin : Linear .m) (α : Exp) :
    ∃ ε > 0, ∃ C : ℝ, ∀ (h : Width) {a : ℝ}, |a| ≤ ε →
      ∀ {u D}, BOK .m 0 u → BBdX α h 0 ε u →
        BBdY α h 0 D (defect (empty a) u) → BBdX α h 0 (C*D) u := by
  obtain ⟨ε,ep,C,e⟩ := comparison lin α
  refine ⟨min ε (1/2),lt_min ep (by norm_num),C*2,fun h a s u D hu m b => ?_⟩
  rw [le_min_iff] at s
  have j := e h (rp_vacuum a) (by rw [norm_vacuum]; exact s.1) hu .zero (m.mono (min_le_left ..))
    (.mono .zero ep.le) (rough b) (solution_empty (s.2.trans_lt (by norm_num)))
  rwa [sub_zero,← mul_assoc] at j

end

variable {d' : Seed} {J' : FieldV} {p p' : Params α}

lemma Planted.zero : Planted 0 := plant_empty 0
lemma Planted.add (b : Planted d) (b' : Planted d') : Planted (d+d') :=
  ⟨b.s.add b'.s,b.h.add b'.h⟩

lemma Planted.smul (b : Planted d) (c : ℝ) : Planted (c • d) :=
  ⟨b.s.smul c,b.h.smul c⟩

lemma Planted.sub (b : Planted d) (b' : Planted d') : Planted (d-d') :=
  ⟨b.s.sub b'.s,b.h.sub b'.h⟩

lemma feed_add (b : Planted d) (b' : Planted d') (x) :
    feed (d+d') (J+J') x = feed d J x + feed d' J' x :=
  Prod.ext (add_smul d.Λ d'.Λ _) (Prod.ext rfl (Prod.ext (Prod.ext rfl
    (funext fun _ => pd_add (b.h.cd.differentiable (by decide) x)
      (b'.h.cd.differentiable (by decide) x))) rfl))

lemma feed_smul (c : ℝ) (x) :
    feed (c • d) (c • J) x = c • feed d J x :=
  Prod.ext (mul_smul c d.Λ _) (Prod.ext rfl (Prod.ext (Prod.ext rfl
    (funext fun _ => pd_const_smul c)) rfl))

lemma RP.zero : RP h (0 : Params α) 0 0 := rp_vacuum 0

lemma RP.add (m : RP h p d J) (n : RP h p' d' J') (b : Planted d) (b' : Planted d') :
    RP h (p+p') (d+d') (J+J') := by

  refine ⟨congrArg₂ _ m.spin n.spin, (m.real.add n.real).congr (fun _ _ _ _ => ?_),
    (m.wick.add n.wick).congr (fun _ _ _ _ => (smul_add _ d.Λ d'.Λ).symm)⟩
  simp only [Pi.add_apply,Zone.yQty,feed_add b b',smul_add]

lemma RP.smul (m : RP h p d J) (c : ℝ) :
    RP h (c • p) (c • d) (c • J) := by
  refine ⟨congrArg (c • ·) m.spin, (m.real.smul c).congr (fun _ _ _ _ => ?_),
    (m.wick.smul c).congr (fun _ _ _ _ => smul_comm c _ d.Λ)⟩
  simp only [Pi.smul_apply,Zone.yQty,feed_smul]
  exact smul_comm ..

lemma RP.sub (m : RP h p d J) (n : RP h p' d' J') (b : Planted d) (b' : Planted d') :
    RP h (p-p') (d-d') (J-J') := by
  simpa only [sub_eq_add_neg, neg_one_smul] using m.add (n.smul (-1)) b (b'.smul (-1))

lemma Rest.lip {A E F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : A × E → F} (r : Rest f) :
    ∃ δ > 0, ∃ C : ℝ, 0 < C ∧ ∀ a b : A, ∀ x y : E,
      ‖(a,x)‖ ≤ δ → ‖(b,y)‖ ≤ δ →
        ‖f (a,x) - f (b,y)‖ ≤ 1/2 * ‖x-y‖ + C * ‖a-b‖ := by
  obtain ⟨r₁,pos,L⟩ := tiny_lip r.smooth r.deriv (half_pos zero_lt_one)
  obtain ⟨r₂,q,C,c,M⟩ := smooth_lip r.smooth
  refine ⟨min r₁ r₂,lt_min pos q,C,c,fun a b x y hx hy => ?_⟩
  rw [Prod.norm_def,max_le_iff,le_min_iff,le_min_iff] at hx hy
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f (a,y)) _).trans
    (add_le_add (L a hx.1.1 x y hx.2.1 hy.2.1) ?_)
  simpa [Prod.norm_def] using M (a,y) (b,y) (max_le hx.1.2 hy.2.2) (max_le hy.1.2 hy.2.2)

variable [GaugeTheory] [ReductionTheory]
variable [Kerr.BLTheory] [Kerr.BLExtraTheory] [ChartTheory] [CurvatureAPI]

private theorem small_vector (lin : Linear .v) (α : Exp) :
    ∃ ε > 0, ∃ C : ℝ, 0 < C ∧ ∀ (h : Width) {a : ℝ} {q : Params α} {u J v},

      |a| ≤ ε → RP h q 0 J → ‖q‖ ≤ ε →
      BWeak .m 0 u → BBdX α h 0 ε u →
      BOK .v 0 v → BBdX α h 0 ε v →
      VectorEq a u J v → BBdX α h 0 (C * ‖q‖) v := by
  obtain ⟨f,b,e⟩ := residual_v α
  obtain ⟨T,t⟩ := lin.recovery α
  obtain ⟨r,rp,E⟩ := small_of_eventually e
  obtain ⟨s,sp,C,c,L⟩ := (b.post T).lip
  let ε := min r s / 2
  have ep : 0 < ε := half_pos (lt_min rp sp)
  have l : ε ≤ min r s := half_le_self (lt_min rp sp).le
  refine ⟨ε,ep,2*C,by positivity,?_⟩
  intro h a q u J v ha P qn hu m hv n eq
  obtain ⟨x,M,-,xs⟩ := RX.make h m
  obtain ⟨y,N,p,ys⟩ := RX.make h n
  let g := vacuum α a
  have gn : ‖g‖ ≤ ε := (norm_vacuum ..).symm ▸ ha
  have j : ‖g+q‖ ≤ min r s :=
    (norm_add_le ..).trans ((add_le_add gn qn).trans (add_halves _).le)
  have k := le_min_iff.mp (show ‖(g+q,x,y)‖ ≤ min r s from
    max_le j ((max_le xs ys).trans l))
  have k' := le_min_iff.mp (show ‖(g,x,(0 : VIn α))‖ ≤ min r s from
    (max_le gn (max_le xs ((norm_zero ..).le.trans ep.le))).trans l)
  have R : RP h g (empty a) 0 := rp_vacuum _
  have R' := R.add P (plant_empty _) .zero
  rw [add_zero,zero_add] at R'

  rw [← sub_zero v]
  refine absorbed hv .zero N .zero (by rwa [sub_zero])
    (t.apply hv N (E _ k.1 R' M N hu hv.weak) eq.err)
    (t.apply .zero .zero (E _ k'.1 R M .zero hu .zero) (vector_zero a u).err) ?_
  have e := L (g+q) g (x,y) (x,0) k.2 k'.2
  have z : ‖(x,y)-(x,0)‖ = ‖y-0‖ := by rw [Prod.mk_sub_mk,sub_self,Prod.norm_def]; simp
  rwa [add_sub_cancel_left,z] at e

def VectorEst (α : Exp) (ε C : ℝ) :=
  ∀ (h : Width) {a : ℝ} {q : Params α} {u J v},
      |a| ≤ ε → RP h q 0 J →
      BWeak .m 0 u → BBdX α h 0 ε u →
      BOK .v 0 v → FinX α v →
      VectorEq a u J v → BBdX α h 0 (C * ‖q‖) v

theorem vector_estimate (lin : Linear .v) (α : Exp) :
    ∃ ε > 0, ∃ C > 0, VectorEst α ε C := by
  obtain ⟨ε,e,C,c,f⟩ := small_vector lin α
  refine ⟨ε,e,C,c,?_⟩
  intro h a q u J v ha r hu m hv n eq
  obtain ⟨K,b⟩ := n.at_width h
  have small (D : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), |t| * D ≤ ε :=
    (continuousAt_id.abs.mul_const D).continuousWithinAt.eventually
      (ge_mem_nhds (by simpa using e))
  obtain ⟨t,tp,l,g⟩ := (eventually_mem_nhdsWithin.and ((small K).and (small ‖q‖))).exists
  have p : (0:ℝ) < t := tp
  have R := r.smul t
  rw [smul_zero] at R
  have w := (f h ha R (by rwa [norm_smul]) hu m (hv.smul t)
    ((b.smul t).mono l) (eq.smul t)).smul t⁻¹

  rwa [inv_smul_smul₀ p.ne',abs_inv,norm_smul,Real.norm_eq_abs,abs_of_pos p,
    mul_left_comm C,inv_mul_cancel_left₀ p.ne'] at w

end

/-!
# Response: Nonlinear solution

Picard iteration in the array spaces solves the metric problem. The
iterates also have realizations as smooth actual fields; passage to the
limit gives a solution field, too, which we bootstrap to smoothness.

-/

section

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced Filter

open Ell.Reg Ultra

/-! ## Compactness -/

variable {α : Exp} {h : Width}

/-- Use of local Hölder control extracted from the weighted bounds, here
with the width fixed. -/
def Profiles :=
  ∀ (α : Exp) (h : Width) (C : ℝ) (u : Hy (Pair .m)),
    Ev (BOK .m 0 u) → Ev (BBdX α h 0 C u) →
      (∀ x ∈ extDom, HAt α 2 x u.1) ∧
      (∀ x ∈ wickDom, HAt α 2 x u.2)

structure Inputs : Prop where
  linear (k : Rank) : Linear k
  shoot : Shoot .m
  profiles : Profiles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : Rank}

lemma near_pull {𝕜 : Type} [RCLike 𝕜] (m : Mat4 𝕜) {x : Hy (k.Ten 𝕜)} {a}
    (h : Near (𝓝 a) x) : Near (𝓝 (k.pull m a)) (k.pull m x) :=
  h.map (k.pullL m).continuous_of_finiteDimensional.continuousAt

lemma valid_limit {u : Hy (Pair k)} {v : Pair k} (hu : Ev (Valid u))
    (r : ∀ x ∈ extDom, Near (𝓝 (v.1 x)) (u.1 x))
    (w : ∀ y ∈ wickDom, Near (𝓝 (v.2 y)) (u.2 y)) : Valid v where
  symm x hx := k.isClosed_symm.mem_of_tendsto (r x hx) (hu.mono fun h => h.symm x hx)
  wick_symm y hy := k.isClosed_symm.mem_of_tendsto (w y hy) (hu.mono fun h => h.wick_symm y hy)
  both x hx := by
    have b := hu.mono fun h => h.both x hx
    have l (y) (e : srad y = srad x) := r y (by change 2 < srad y; rw [e]; exact hx)
    exact ⟨fun t => ((l _ (srad_shiftT t x)).congr (b.mono fun h => h.time t)).unique (r x hx),
      fun z => ((near_pull _ (l _ (srad_rot z x))).congr
          (b.mono fun h => h.axial z)).unique (r x hx),
      ((near_pull _ (l _ (srad_rev x))).congr (b.mono fun h => h.reverse)).unique (r x hx)⟩

  linked x hx :=
    ((near_pull _ (w _ (whirl_mem hx))).congr (hu.mono fun h => h.linked x hx)).unique
      (near_pull _ ((r x (overlap_sub hx)).map k.cast.continuous.continuousAt))

open scoped Hot FastInstances.Normed InjectiveBox.Fast
set_option synthInstance.maxSize 512

lemma shadow_high [FiniteDimensional ℝ E] {x : V 4} {u : Hy (V 4 → E)}
    (b : HAt α 2 x u) : HAt α 2 x (shadow u) := by
  obtain ⟨r,rp,c,h,-⟩ := b.fatou α.property.1
  exact hAt_iff.mpr ⟨r,rp,max c 1,lt_max_of_lt_right zero_lt_one,
    .of_forall (h.mono (le_max_left ..))⟩

def silhouette (u : Hy (Pair k)) : Pair k :=
  (shadow u.1,shadow u.2)

structure Limit (α : Exp) (u : Hy (Pair k)) (v : Pair k) : Prop where
  weak : BWeak k 0 v
  real : ∀ x ∈ extDom, HAt α 2 x v.1
  wick : ∀ x ∈ wickDom, HAt α 2 x v.2
  near : ∀ x ∈ extDom, Near (𝓝 (jetTwo v.1 x)) (jetTwo u.1 x)
  near' : ∀ x ∈ wickDom, Near (𝓝 (jetTwo v.2 x)) (jetTwo u.2 x)

lemma silhouette_limit (pr : Profiles) {C} {u : Hy (Pair .m)} (hu : Ev (BOK .m 0 u))
    (b : Ev (BBdX α h 0 C u)) : Limit α u (silhouette u) := by
  let v := silhouette u
  obtain ⟨r,w⟩ := pr α h C u hu b
  have a := α.property.1
  have l (x) (hx : x ∈ extDom) : Near (𝓝 (jetTwo v.1 x)) (jetTwo u.1 x) :=
    (r x hx).near_shadow_state a (.refl _)

  have l' (x) (hx : x ∈ wickDom) : Near (𝓝 (jetTwo v.2 x)) (jetTwo u.2 x) :=
    (w x hx).near_shadow_state a (.refl _)
  refine ⟨BRegular.zero_iff.mpr ⟨valid_limit (hu.mono fun g => (BRegular.zero_iff.mp g).1)
      (fun x hx => (l x hx).fst) (fun x hx => (l' x hx).fst),
      fun x hx => ?_, fun x hx => ?_⟩,
    fun x hx => shadow_high (r x hx),fun x hx => shadow_high (w x hx),l,l'⟩
  · simpa using! (r x hx).contDiffAt_shadow a
  · simpa using! (w x hx).contDiffAt_shadow a

lemma continuous_scaled (Z : Zone) (x) : Continuous (Z.scaled x : JetTwo E → JetTwo E) :=
  by unfold Zone.scaled; fun_prop

lemma Limit.rx {u : Hy (Pair k)} {v} (l : Limit α u v)
    {X : Hy (XBox k α)} {x} (n : Near (𝓝 x) X) (r : Ev (RX h X u)) :
    RX h x v := by
  constructor
  · rintro i rfl b
    exact ((n.fst.map (read i b).continuous.continuousAt).congr
      (r.mono fun j => j.fst i rfl b)).unique
      ((l.near _ (boltDom_sub (boltTrim_sub (i.mem b)))).map
        (continuous_scaled ..).continuousAt)
  · rintro i rfl b
    exact ((n.snd.map (read i b).continuous.continuousAt).congr
      (r.mono fun j => j.snd i rfl b)).unique
      ((l.near' _ (wickTrim_sub (i.mem b))).map (continuous_scaled ..).continuousAt)

private lemma pass {p : Patch} {X : Hy (p.Array α (JetTwo E))}
    {Y : Hy (p.Array α E)} {x y}
    (nx : Near (𝓝 x) X) (ny : Near (𝓝 y) Y)
    {u : Hy (V 4 → E)} {g f : V 4 → E}
    (ux : Ev (Reads h X ((p.zone h).xQty u)))
    (L : V 4 → JetTwo E →L[ℝ] E)
    (uy : Ev (Reads h Y ((p.zone h).yQty (fun z => L z (jetTwo u z)))))
    (rx : Reads h x ((p.zone h).xQty g))
    (ry : Reads h y ((p.zone h).yQty f))

    {z} (hz : z ∈ (p.zone h).set) :
    L z (jetTwo g z) = f z := by
  let i := Slot.diag p α h z hz
  have scaled : Near (𝓝 (i.z.scaled z (jetTwo g z))) (i.z.scaled z (jetTwo u z)) := by
    have n := (nx.map (read i false).continuous.continuousAt).congr
      (ux.mono fun j => j i rfl false)
    rw [rx i rfl] at n
    exact n
  let A (s : JetTwo E) := (i.w⁻¹ • s.1, (i.w*i.r)⁻¹ • s.2.1,i.top⁻¹ • s.2.2)
  have c : Continuous A :=
    by unfold A; fun_prop
  have e (s) : A (i.z.scaled z s) = s :=
    Prod.ext (inv_smul_smul₀ i.wp.ne' _)
      (Prod.ext (inv_smul_smul₀ (mul_pos i.wp i.rp).ne' _) (inv_smul_smul₀ i.tp.ne' _))
  have n := scaled.map c.continuousAt
  simp only [e] at n
  have t := n.map (continuous_const.smul (L z).continuous (f := fun _ => i.top)).continuousAt
  have m := (ny.map (read i false).continuous.continuousAt).congr
    (uy.mono fun j => j i rfl false)
  rw [ry i rfl] at m
  exact smul_right_injective _ i.tp.ne' (t.unique m)

lemma RY.bolt {u f : Pair k} {y : YBox k α} (ry : RY h y f) (e : BEq k 0 u f) :
    RY h y (boltOp k u) :=
  ⟨ry.fst.congr (fun _ _ _ hz => congrArg (_ • ·) (e.1 (boltTrim_sub hz)).symm),
    ry.snd.congr (fun _ _ _ hz => congrArg (_ • ·) (e.2 (wickTrim_sub hz)).symm)⟩

private lemma wipe {x y : E} (h : x = x + (2:ℝ) • y) : y = 0 :=
  (smul_eq_zero.mp (add_eq_left.mp h.symm)).resolve_left (by norm_num)

lemma trim_limit {d : Seed} (a : |d.a| < 1)
    {X : Hy (MIn α)} {Y : Hy (YBox .m α)} {x y}
    (nx : Near (𝓝 x) X) (ny : Near (𝓝 y) Y)
    {u : Hy (Pair .m)} {v : Pair .m}
    (m : Ev (RX h X u)) (b : Ev (RY h Y (boltOp .m u)))
    (r : RX h x v) (s : RY h y (err d v)) :
    OnTrim d v where
  real := by
    intro z hz
    apply Rank.m.pull_injective (frame_ne a z)
    rw [Pi.zero_apply,Rank.pull_zero]
    exact wipe (pass nx.fst ny.fst (m.mono fun j => j.fst)
      (fun z => LC .m (jetTwo (Kerr.bl 0) z))
      (b.mono fun j => j.fst) r.fst s.fst hz)
  wick := by
    intro z hz
    exact wipe (pass nx.snd ny.snd (m.mono fun j => j.snd)
      (fun z => LC .m (jetTwo (model 0).2 z))
      (b.mono fun j => j.snd) r.snd s.snd hz)

/-! ## Iteration -/

def series (d : Seed) : ℕ → Pair .m
  | 0 => 0
  | n+1 => repair (err d (series d n))

def answer (d : Seed) :=
  silhouette (series d UIdx.index)

def fullField (d : Seed) := realField d.a (answer d)

structure Tracks (α : Exp) (X : Params α → MIn α) : Prop where
  zero : X 0 = 0
  smooth : ContDiffAt ℝ ∞ X 0
  works : ∀ᶠ p in 𝓝 0, ∀ {h d}, Planted d → RP h p d 0 →
    Solves d (answer d) ∧ RX h (X p) (answer d)

variable [GaugeTheory] [ReductionTheory] [RegTheory]
variable [Kerr.BLTheory] [Kerr.BLExtraTheory] [ChartTheory] [CurvatureAPI]

theorem track (P : Inputs) (α : Exp) : ∃ X, Tracks α X := by
  obtain ⟨f,c,F⟩ := residual_m α
  have lin := P.linear .m
  obtain ⟨T,t⟩ := lin.recovery α
  have g := c.post T
  obtain ⟨X,b⟩ := exists_picard g.smooth g.zero g.deriv
  refine ⟨X,b.zero,b.smooth,?_⟩
  obtain ⟨δ,dp,R⟩ := readiness α.property
  have a := F.and (small_nhds dp)
  have n : Tendsto (fun p => (p,X p)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (b.zero ▸ b.smooth.continuousAt)
  have ct : ∀ᶠ x in 𝓝 0, ContinuousAt f x :=
    ((c.smooth.of_le (show 0 ≤ _ by decide)).eventually (by decide)).mono
      fun _ h => h.continuousAt
  filter_upwards [b.eq_tendsto,b.small a,n.eventually a,n.eventually ct] with p conv G H ct h d hp r

  have spin := r.spin_le.trans ((norm_fst_le _).trans H.2)
  let x (n) := (fun x => T (f (p,x)))^[n] 0
  let u := series d
  let y (n) := f (p,x n)
  have step (n) (ok : BOK .m 0 (u n)) (m : RX h (x n) (u n)) :
      BOK .m 0 (u (n+1)) ∧ RX h (x (n+1)) (u (n+1)) ∧
      RY h (y n) (boltOp .m (u (n+1))) := by
    have k := R spin ok.linked (m.bound.mono ((norm_snd_le _).trans (G n).2))
    have adm : Admissible d (u n) := ⟨hp,k.toSoundField,k.spin,ok⟩
    have Y := (G n).1 r m ok.weak
    obtain ⟨ok',eq,m'⟩ := t.repair lin P.shoot adm.ok_err Y
    rw [show x (n+1) = T (y n) from Function.iterate_succ_apply' _ _ _]
    exact ⟨ok',m',Y.bolt eq⟩
  have M (n) : BOK .m 0 (u n) ∧ RX h (x n) (u n) := by
    induction n with
    | zero => exact ⟨.zero,.zero⟩
    | succ n ih =>
      obtain ⟨a,b,-⟩ := step n ih.1 ih.2
      exact ⟨a,b⟩
  let N : Hy ℕ := UIdx.index
  have big : Near atTop N := near_atTop.mpr ev_index
  have bigger := big.map (tendsto_add_atTop_nat 1)
  have l : Tendsto x atTop (𝓝 (X p)) := conv.2
  have S : Limit α (u N) (answer d) :=
    silhouette_limit P.profiles (.of_forall (M N).1)
      (.of_forall ((M N).2.bound.mono ((norm_snd_le _).trans (G N).2)))
  have rx := S.rx (big.map l) (.of_forall (M N).2)
  have ready := R spin S.weak.linked (rx.bound.mono ((norm_snd_le _).trans H.2))
  exact ⟨polish α.property hp (BRegular.zero_iff.mp S.weak).1 S.real S.wick ready
      (trim_limit ready.spin (bigger.map l) (((Near.const p).prodMk (big.map l)).map ct)
        (.of_forall (M (N+1)).2)
        (.of_forall (step N (M N).1 (M N).2).2.2)
        rx (H.1 r rx S.weak)),rx⟩

@[instance_reducible] def respond : Respond where
  cr _ a Λ S H := fullField (a,Λ,S,H)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Engine.Solver.respond

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver
