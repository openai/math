module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Barrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-!
# The radar-coordinate Morawetz estimate and local solution

The estimate uses the energy and Morawetz currents together as in
`Energy`. For existence we reduce to smooth solvability with periodic
coefficients; the latter is supplied separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Radar

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open Filter Set MeasureTheory

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open WJ Gauge Ultra Core

sb_fix_matrix

local notation "X4" => V 4
local notation "η" => eta 4

def flat : Mor.Frame := ⟨fun _ => 0,fun _ => η⟩

structure Zone {I : Type} [Fintype I]
    (s : Scale) (τ δ : Hy ℝ) (Q : Hy (X4 → LC I ℝ)) (θ : Hy (X4 → ℝ)) : Prop
    extends Region s τ Q θ where
  delta : Ev (0 < δ)
  small : δ ≺[s.sub] 1
  atPoint : ∀ x : Hy X4, Ev (x ∈ slab τ) → ‖sp x‖ ≲ τ → Bounds s δ Q θ x

variable {I : Type} [Fintype I] {s : Scale} {τ δ : Hy ℝ}
  {Q : Hy (X4 → LC I ℝ)} {θ : Hy (X4 → ℝ)} {x : Hy X4}

theorem ηgood : GoodA η := ⟨lorentz_eta _,by simp [eta]⟩

theorem ηwave : Gate.GoodWave η := ⟨lorentz_eta _,by rw [ηgood.2]; norm_num⟩

theorem flat_good (t : ℝ) : flat.Good t where
  metric := ηgood
  cd_m := contDiffAt_const
  cd := contDiffAt_id.tx contDiffAt_const
  inv := by dsimp [flat]; exact contDiffAt_const

theorem flat_speed (y : X4) : flat.speed y = Mor.vel η := by
  have e : Mor.vel η = tx 1 0 := by
    ext i; cases i using Fin.cases <;> simp [Mor.vel,Mor.dt,eta]
  rw [e]
  exact ((hasDerivAt_id' (y 0)).tx (hasDerivAt_const _ _)).deriv

theorem flat_drift (y : X4) : flat.drift y = 0 := sub_eq_zero.mpr (flat_speed y)

namespace Zone

variable (h : Zone s τ δ Q θ)
include h

theorem cd (hx : Ev (x ∈ slab τ)) (n : ‖sp x‖ ≲ τ) :
    Ev (ContDiffAt ℝ ∞ Q x) := by
  refine h.smooth x ?_ n
  filter_upwards [hx,h.pos] with i hx p
  exact Icc_subset_Icc (by linarith) (by linarith) hx

theorem near (hx : Ev (x ∈ slab τ)) (n : ‖sp x‖ ≲ τ) :
    Near (𝓝 η) (Q x).a := by
  have e := (h.atPoint x hx n).a
  unfold r at e
  rw [near_nhds_iff]
  simp only [dist_eq_norm]
  ugrow [e,n,h.short,h.small,s.huge.one_strict]

theorem frame (hx : Ev (x ∈ slab τ)) (n : ‖sp x‖ ≲ τ) :
    Mor.Frame.NearGood flat x := by
  have t : Ev (|x 0| ≤ τ) := hx.mono fun h => abs_le.mpr h
  have e : Ev (‖x‖ ≤ |x 0| + ‖sp x‖) := by
    apply Ev.of_forall
    intro
    have k := norm_tx (x 0) (sp x)
    simpa using (k.le.trans (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))))
  obtain ⟨p,n⟩ := exists_shadow (x := x) (by ugrow [e,t,n,h.short])
  refine ⟨.of_forall (flat_good _), ⟨_,ηgood, tendsto_const_nhds⟩,
    limited_of_near (((flat_good _).X_cd (x := p)).continuousAt.tendsto.comp n.tendsto),
    fun i => limited_of_near
      ((((flat_good _).g_cd (x := p)).pd (m := 0) i (by decide)).continuousAt.tendsto.comp
        n.tendsto), ?_⟩
  simp only [flat_speed]; ugrow []

theorem radius (hx : Ev (x ∈ slab τ)) (n : ‖sp x‖ ≲ τ) :
    Mor.Frame.R flat s x ≐ r s.K x := by
  have g : Mor.Frame.NearGood flat (tx (x 0) (sp x)) := by simpa using h.frame hx n
  simpa [flat,r] using Mor.Patch.r_slice (s := s) g

end Zone

local notation "U" => I → ℝ

structure Pulse (τ : Hy ℝ) (σ : ℝ) (Q : Hy (X4 → LC I ℝ))
    (f u : Hy (X4 → U)) : Prop where
  sign : σ = 1 ∨ σ = -1
  test : Ev (TestField 2 (-τ) τ u)
  space : ∀ x : Hy X4, Ev (x ∈ tsupport u) → ‖sp x‖ ≲ τ
  init : Ev (slice (j1 u) (σ * -τ) = 0)
  eqn : Ev (∀ x ∈ slab τ, wc Q u x = f x)

variable {σ : ℝ} {f u : Hy (X4 → I → ℝ)} {M : Hy ℝ}

namespace Pulse

open Core.Mor

variable (h : Zone s τ δ Q θ) (g : Pulse τ σ Q f u)

local notation "A" => (fun y => LC.a (Q y))
local notation "R" => Mor.Frame.rad flat s
local notation "J" => jet R u
local notation "w" => wt (d s) R
local notation "G" => (fun y => (√(d s))⁻¹ * ‖D s.K f y‖)
local notation "μ" => bulkμ (-τ) τ

def lip (k δ : ℝ) (y : X4) := 1 + δ / r k y
local notation "ℓ" => lip s.K δ

theorem rpos : Ev (0 < r s.K x) := s.K_pos.mono fun k =>
  add_pos_of_pos_of_nonneg (inv_pos.mpr k) (norm_nonneg _)

include h g

theorem patch : Patch s flat (-τ) τ A u ℓ := by
  refine ⟨h.pos.mono fun p => neg_le_self p.le,g.test,?_⟩
  intro y hy dy
  have n := g.space y dy
  have b := h.atPoint y hy n
  refine {
    cd := (h.cd hy n).mono fun t => t.fst.of_le (by decide)
    symm := b.symm
    good := ⟨_,ηwave,h.near hy n⟩
    frame := h.frame hy n
    one := ?_
    lip := b.da
    err := ?_
    drift := by simp only [flat_drift,norm_zero]; ugrow []
  }
  · unfold lip
    ugrow [h.delta, rpos (s := s) (x := y)]
  · change ‖(Q y).a - η‖ ≲ _
    unfold lip
    ugrow [b.a,h.radius hy n,h.delta,rpos (s := s) (x := y)]

theorem cost (y : Hy X4) (hy : Ev (y ∈ slab τ)) (dy : Ev (y ∈ tsupport u)) :
    Mor.cost A u R ℓ y ≲
      ‖J y‖ + |(0 : X4 → ℝ) y| + |w y| * (|δ / d s| * ‖w y • J y‖ + |G y|) := by
  have n := g.space y dy
  have b := h.atPoint y hy n
  have e : Ev (‖wc Q u y‖ = ‖f y‖) :=
    filter_all _ => congrArg _ ((¡g.eqn) y ¡hy)
  have p := (h.frame hy n).r_pos s
  have r' := h.radius hy n
  have rp := rpos (s := s) (x := y)
  have z : ‖u y‖ ≲ R y * ‖J y‖ := by
    unfold jet
    vgrow [p]
  have j : ‖grad u y‖ ≲ ‖J y‖ := by unfold jet; vgrow []
  have k : ‖wavePrincipal (Q y).a u y‖ ≲ ‖f y‖ + ℓ y * ‖J y‖ := by
    unfold lip
    ugrow [wavePrincipal_est Q u y,e,b.b,b.c,h.delta,z,j,r',rp]
  unfold lip at k
  unfold Mor.cost lip wt D
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [k,r',rp,p,h.delta,d_pos s]

variable [Gate.StressAPI]

theorem gain (hg : G ≲g[L2 μ] M) :
    (fun y => w y • J y) ≲g[L2 μ] M := by
  have a := patch h g
  have sh : τ - -τ ≺ 1 := by ugrow [h.short]
  have sm : δ / d s ≺ 1 := by ugrow [h.small,d_sub s]
  apply a.gain (by ugrow [sh]) _ .lzero hg sm (cost h g)
  apply slice_control a.le (filter_all _ => (¡g.test).jet.slice_bound)
  intro N m b t ht
  have hw := a.leakage sh b .lzero (hg.trans_rel (by ugrow [m])) sm (cost h g)
  have p : Ev (σ * -τ ∈ Icc (-τ) τ) := by
    rcases g.sign with s|s <;> simpa [s] using a.le
  exact (a.energy.slices hw ht p).mpr (GBound.lzero.congr (g.init.mono fun d => d.symm))

theorem estimate (hf : D s.K f ≲g[L2 μ] M) :
    Z s.K u ≲g[L2 μ] (Real.log s.K * M) := by
  have hg : G ≲g[L2 μ] ((√(d s))⁻¹ * M) :=
    hf.lscale fun _ => by simp only [Real.norm_eq_abs]; ugrow []
  have e : (√(d s))⁻¹ * ((√(d s))⁻¹ * M) ≲[Budget.base] Real.log s.K * M := by
    have p := d_pos s
    unfold d at *
    ugrow [p]
  refine ((gain h g hg).lscaleOn (fun y => y ∈ slab τ) (bulk_ae ..) ?_).trans e
  intro y hy
  change ‖(√(r s.K y))⁻¹ • jet (r s.K) u y‖ ≲[Budget.base] _
  simp only [norm_smul, Real.norm_eq_abs]
  by_cases d' : Ev (y ∈ tsupport u)
  · have n := g.space y d'
    have k : ‖jet (r s.K) u y‖ ≲ ‖J y‖ := by unfold jet; vgrow [h.radius hy n]
    unfold wt
    ugrow [k,h.radius hy n,(h.frame hy n).r_pos s,d_pos s]
  · have z : Ev (‖jet (r s.K) u y‖ = 0) :=
      (ev_not.mpr d').mono fun t => norm_eq_zero.mpr (jet_vanish t)
    ugrow [z]

end Pulse

/-! ## Smooth local solver by periodizing -/

open Metric

theorem squeeze {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : E) {r R : ℝ}
    (h : r < R) (hp : 0 < R) :
    ∃ f : E → E, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ ball p R) ∧ EqOn f id (closedBall p r) := by
  obtain ⟨χ,c,m,e,z⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    isClosed_closedBall isOpen_ball.isClosed_compl
    (disjoint_compl_right.mono_left (closedBall_subset_ball (x := p) h))
  refine ⟨fun x => χ x • (x-p) + p, by fun_prop, fun x => ?_, fun x hx => ?_⟩
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (m x).1]
    by_cases d : x ∈ ball p R
    · exact (mul_le_of_le_one_left (norm_nonneg _) (m x).2).trans_lt (by simpa [dist_eq_norm] using d)
    · rw [z.self_of_nhdsSet _ d,zero_mul]
      exact hp
  · simp [e.self_of_nhdsSet _ hx]

local notation "M4" => Mat 4 4

theorem clip_metric :
    ∃ C : M4 → M4, ContDiff ℝ ∞ C ∧
      (∀ a, Gate.GoodWave (C a)) ∧
      ∀ᶠ a in 𝓝 η, a.IsSymm → C a = a := by
  let S (a : M4) := (2:ℝ)⁻¹ • (a + aᵀ)
  have c : ContDiff ℝ ∞ S :=
    (contDiff_const (c := (2:ℝ)⁻¹)).smul (contDiff_id.add contDiff_id.matrix_transpose)
  have e (a : M4) (h : a.IsSymm) : S a = a := by
    simp [S,h.eq,← two_smul ℝ]
  have m : Tendsto S (𝓝 η) (𝓝 η) := by
    simpa only [e η (by simp [eta,Matrix.IsSymm])] using c.continuous.tendsto η
  have g : ∀ᶠ a in 𝓝 η, Gate.GoodWave (S a) := by
    have l : Continuous (fun a : M4 => a 0 0) := by fun_prop
    filter_upwards [m.eventually ηwave.1.eventually_symm,
      ((l.tendsto η).comp m).eventually (gt_mem_nhds ηwave.2)] with a h k
    exact ⟨h (by simp [S,Matrix.IsSymm,add_comm]),k⟩
  obtain ⟨r,p,b⟩ := Metric.eventually_nhds_iff.mp g
  obtain ⟨f,d,h,k⟩ := squeeze η (half_lt_self p) p
  refine ⟨S ∘ f,c.comp d,fun a => b (h a),?_⟩
  filter_upwards [closedBall_mem_nhds η (half_pos p)] with a ha s
  exact (congrArg S (k ha)).trans (e a s)

/-- Smooth solvability input (no estimate). -/
def Solvable (I : Type) [Fintype I] : Prop :=
  ∀ {τ t : ℝ} {Q : X4 → LC I ℝ} {f : X4 → I → ℝ},
    0 < τ → t ∈ Icc (-τ) τ → ContDiff ℝ ∞ Q → ContDiff ℝ ∞ f →
    PDE.PerOn univ Q → PDE.PerOn univ f → (∀ x, GoodA (Q x).a) →
    ∃ u : X4 → I → ℝ, ContDiff ℝ ∞ u ∧ slice (j1 u) t = 0 ∧ ∀ x ∈ slab τ, wc Q u x = f x

theorem local_solver (h : Solvable I)
    {C : M4 → M4} (c : ContDiff ℝ ∞ C) (g : ∀ a, Gate.GoodWave (C a))
    {τ t r : ℝ} {Q : X4 → LC I ℝ} {f : X4 → U}
    (p : 0 < τ) (ht : t ∈ Icc (-τ) τ) (rp : 0 < r) (rl : r < 1/2)
    (cq : ∀ x ∈ slab (2*τ), ‖sp x‖ < 2*r → ContDiffAt ℝ ∞ Q x)
    (eq : ∀ x ∈ slab τ, ‖sp x‖ ≤ r → C (Q x).a = (Q x).a)
    (cf : ContDiff ℝ ∞ f) :
    ∃ u : X4 → U, ContDiff ℝ ∞ u ∧ slice (j1 u) t = 0 ∧
      ∀ x ∈ slab τ, ‖sp x‖ ≤ r → wc Q u x = f x := by
  obtain ⟨T,cT,mT,eT⟩ := squeeze (0:ℝ) (show τ < 2*τ by linarith) (by positivity)
  obtain ⟨Y,pY,cY,mY,eY⟩ := PDE.exists_contDiff_periodic_local_id_ball 0 rl
    (show 0 < 2*r by positivity) (by linarith)
  let H (x : X4) := tx (T (x 0)) (Y (sp x))
  have ch : ContDiff ℝ ∞ H :=
    (cT.comp (contDiff_apply ℝ ℝ 0)).tx (cY.comp contDiff_sp)
  have ph : PDE.PerOn univ H := by
    intro t _ y k
    simp [PDE.slice,H,pY y k]
  have cp : ContDiff ℝ ∞ (Q ∘ H) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    refine (cq (H x) ?_ ?_).comp x ch.contDiffAt
    · change H x 0 ∈ Icc _ _
      simpa [H] using abs_le.mp (le_of_lt (show |T (x 0)| < 2*τ by simpa using mT (x 0)))
    · simpa [H] using mY (sp x)
  let A x := C (Q (H x)).a
  let k x := (-A x 0 0)⁻¹
  let P (x) : LC I ℝ := k x • (A x, (Q (H x)).2)
  let F x := k x • f (H x)
  have n x : 0 < -A x 0 0 := neg_pos.mpr (g _).2
  have kp x : 0 < k x := inv_pos.mpr (n x)
  have a : ContDiff ℝ ∞ A := c.comp cp.fst
  have v : ContDiff ℝ ∞ k := by
    apply ContDiff.inv _ fun x => (n x).ne'
    fun_prop
  have pp : PDE.PerOn univ P := by
    intro t ht y i
    have he := ph t ht y i
    unfold PDE.slice at he
    simp only [PDE.slice,P,k,A,he]
  have pf : PDE.PerOn univ F := by
    intro t ht y i
    have he := ph t ht y i
    unfold PDE.slice at he
    simp only [PDE.slice,F,k,A,he]
  have pg x : GoodA (P x).a := by
    change GoodA (k x • A x)
    refine ⟨(g _).1.smul (kp x), ?_⟩
    change (-A x 0 0)⁻¹ * A x 0 0 = -1
    rw [← neg_eq_iff_eq_neg, ← mul_neg, inv_mul_cancel₀ (n x).ne']
  obtain ⟨u,d,z,e⟩ := h (Q := P) (f := F) p ht (v.smul (a.prodMk cp.snd))
    (v.smul (cf.comp ch)) pp pf pg
  refine ⟨u,d,z,fun x hx hy => ?_⟩
  have ex : H x = x := by
    unfold H
    rw [eT (show x 0 ∈ _ by simpa using (abs_le.mpr hx)),
      eY (show sp x ∈ _ by simpa)]
    simp
  have px : P x = k x • Q x := by simp only [P,A,ex,eq x hx hy]
  have wx := e x hx
  unfold wc F at wx
  rw [ex,px,LC.smul_resid] at wx
  exact smul_right_injective _ (kp x).ne' wx

/-! ## Local propagation and cutoff -/

def box (τ σ R : ℝ) (z : V 3) (ρ : X4 → ℝ) : Core.Box :=
  ⟨-τ,τ,z,R,σ,ρ⟩

structure Local (τ σ R : ℝ) (Q : X4 → LC I ℝ) (θ : X4 → ℝ)
    (f u : X4 → U) : Prop where
  pos : 0 < τ
  sign : σ = 1 ∨ σ = -1
  radius : 0 < R
  compact : HasCompactSupport f
  time : tsupport f ⊆ slab4 (Ioo (-τ) τ)
  space : ∀ x, f x ≠ 0 → ‖sp x‖ ≤ R
  causal : ∀ x ∈ slab τ, σ * θ x ≤ 0 → f x = 0
  slope : ∀ x ∈ slab τ, ‖sp x‖ ≤ 4*R → 0 < σ * pd 0 (fun x => σ * θ x) x
  proper : ∀ z, ‖z‖ ≤ 4*R → (box τ σ R z (fun x => σ * θ x)).Proper Q
  proper_time : ∀ z, ‖z‖ ≤ 4*R → ∀ b : ℝ, (box τ σ R z (fun x => σ * x 0 - b)).Proper Q
  smooth : ContDiff ℝ ∞ u
  init : slice (j1 u) (σ * -τ) = 0
  eqn : ∀ x ∈ slab τ, ‖sp x‖ ≤ 8*R → wc Q u x = f x

namespace Local

variable {τ R : ℝ} {Q : X4 → LC I ℝ} {θ : X4 → ℝ} {f u : X4 → I → ℝ} {x : X4}
  (h : Local τ σ R Q θ f u)
include h

theorem gap : ∃ b : ℝ, -τ < b ∧ ∀ y, σ * y 0 < b → f y = 0 := by
  by_cases k : (tsupport f).Nonempty
  · obtain ⟨y,hy,m⟩ := h.compact.exists_isMinOn k (f := fun y => σ * y 0)
      (by fun_prop)
    refine ⟨_, ?_, fun z lt => by_contradiction fun nz =>
      (m (subset_tsupport f nz)).not_gt lt⟩
    obtain ⟨l,r⟩ := h.time hy
    rcases h.sign with s|s <;> rw [s] <;> linarith
  · exact ⟨0,neg_lt_zero.mpr h.pos,fun _ _ =>
      image_eq_zero_of_notMem_tsupport fun d => k ⟨_,d⟩⟩

variable [Gate.StressAPI]

theorem zero (ht : x ∈ slab τ) (hx : ‖sp x‖ ≤ 4*R) {ρ : X4 → ℝ}
    (hp : (box τ σ R (sp x) ρ).Proper Q)
    (e : ρ x < 0 ∨ (ρ x ≤ 0 ∧ 0 < σ * pd 0 ρ x))
    (z : ∀ y ∈ slab τ, dist (sp y) (sp x) < R → ρ y < 0 → f y = 0) :
    u x = 0 := by
  let B := box τ σ R (sp x) ρ
  have s : B.start = σ * -τ := by
    rcases h.sign with s|s <;> norm_num [B,Box.start,box,s]
  have t : B.Test u := by
    refine ⟨fun _ _ => h.smooth.contDiffAt.of_le (by decide),fun y _ yt => ?_⟩
    simpa [slice,← s, ← yt] using congrFun h.init (sp y)
  apply hp.core_zero t _ ht (mem_ball_self (show 0 < R/4 by linarith [h.radius])) e
  intro y d
  have hy : y ∈ slab τ := (Box.small d).1
  have dh : dist (sp y) (sp x) < R := d.1.1.2
  exact (h.eqn y hy (by
    rw [dist_eq_norm] at dh
    linarith [norm_le_norm_sub_add (sp y) (sp x),h.radius])).trans
    (z _ hy dh d.2)

theorem causal_zero (ht : x ∈ slab τ) (hx : ‖sp x‖ ≤ 4*R) (d : σ * θ x ≤ 0) :
    u x = 0 :=
  h.zero ht hx (h.proper _ hx) (.inr ⟨d,h.slope _ ht hx⟩)
    fun y hy _ e => h.causal y hy e.le

theorem core {b : ℝ} (z : ∀ y, σ * y 0 < b → f y = 0)
    (ht : x ∈ slab τ) (hx : ‖sp x‖ ≤ 4*R) (ne : u x ≠ 0) :
    ‖sp x‖ ≤ 2*R ∧ b ≤ σ * x 0 := by
  constructor
  · by_contra! far
    apply ne
    apply h.zero ht hx (h.proper_time _ hx (σ * x 0 + 1)) (.inl (by linarith))
    intro y _ hy _
    rw [dist_comm,dist_eq_norm] at hy
    by_contra d
    linarith [norm_le_norm_sub_add (sp x) (sp y),h.space y d]
  · by_contra! early
    exact ne (h.zero ht hx (h.proper_time _ hx b) (.inl (by linarith))
      fun y _ _ d => z y (sub_neg.mp d))

end Local

structure Output (τ σ R : ℝ) (Q : X4 → LC I ℝ) (θ : X4 → ℝ)
    (f v : X4 → U) : Prop where
  smooth : ContDiff ℝ ∞ v
  compact : HasCompactSupport v
  support : ∀ x ∈ tsupport v, -τ < σ * x 0 ∧ ‖sp x‖ < 4*R
  causal : ∀ x ∈ slab τ, σ * θ x ≤ 0 → v x = 0
  eqn : ∀ x ∈ slab τ, wc Q v x = f x

theorem Local.finish [Gate.StressAPI] {τ R : ℝ}
    {Q : X4 → LC I ℝ} {θ : X4 → ℝ} {f u : X4 → U}
    (h : Local τ σ R Q θ f u) : ∃ v, Output τ σ R Q θ f v := by
  obtain ⟨b,hb,z⟩ := h.gap
  let K : Set X4 := txProd (Icc (-τ) τ) (closedBall 0 (2*R)) ∩ {x | b ≤ σ * x 0}
  let W : Set X4 := txProd (Ioo (-2*τ) (2*τ)) (Metric.ball 0 (4*R)) ∩ {x | -τ < σ * x 0}
  have c : IsClosed K :=
    (isCompact_txProd isCompact_Icc (isCompact_closedBall ..)).isClosed.inter
      (isClosed_le continuous_const (by fun_prop))
  have o : IsOpen W := (isOpen_txProd isOpen_Ioo isOpen_ball).inter
    (isOpen_lt continuous_const (by fun_prop))
  have sub : K ⊆ W := fun x hx =>
    ⟨⟨⟨by linarith [hx.1.1.1,h.pos], by linarith [hx.1.1.2,h.pos]⟩,
      closedBall_subset_ball (by linarith [h.radius]) hx.1.2⟩,hb.trans_le hx.2⟩
  obtain ⟨χ,d,_,one,n⟩ := PDE.exists_contDiff_cutoff_of_isClosed c o.isClosed_compl
    (disjoint_compl_right.mono_left sub)
  let v x := χ x • u x
  have sm : ContDiff ℝ ∞ v := d.smul h.smooth
  have sv : tsupport v ⊆ W := by
    intro x hx
    by_contra p
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
    filter_upwards [n.filter_mono (nhds_le_nhdsSet (show x ∈ Wᶜ from p))] with y e
    simp [v,e]
  have support : ∀ x ∈ tsupport v, -τ < σ * x 0 ∧ ‖sp x‖ < 4*R :=
    fun _ hx => ⟨(sv hx).2,by simpa using (sv hx).1.2⟩
  refine ⟨v,sm,?_,support,?_,?_⟩
  · exact (isCompact_txProd isCompact_Icc (isCompact_closedBall ..)).of_isClosed_subset
      (isClosed_tsupport v) (fun _ hx =>
        ⟨Ioo_subset_Icc_self (sv hx).1.1, ball_subset_closedBall (sv hx).1.2⟩)
  · intro x ht hx
    by_cases p : x ∈ tsupport v
    · simp [v,h.causal_zero ht (support _ p).2.le hx]
    · exact image_eq_zero_of_notMem_tsupport p
  let D : Set X4 := txProd (Ioo (-τ) τ) (Metric.ball 0 (4*R))
  have e : EqOn v u D := by
    intro x hx
    by_cases p : u x = 0
    · simp [v,p]
    have ht : x ∈ slab τ := Ioo_subset_Icc_self hx.1
    have lt : ‖sp x‖ < 4*R := by simpa using hx.2
    have j := h.core z ht lt.le p
    have k : x ∈ K := ⟨⟨ht,by simpa using j.1⟩,j.2⟩
    simp [v,one.self_of_nhdsSet _ k]
  have ej : EqOn (j2 v) (j2 u) (closure D) := by
    refine EqOn.closure (fun x hx => j2_congr (e.eventuallyEq_of_mem
      ((isOpen_txProd isOpen_Ioo isOpen_ball).mem_nhds hx))) ?_ ?_
    · exact continuous_iff_continuousAt.mpr fun _ =>
        (j2_cd (m := 0) sm.contDiffAt (by decide)).continuousAt
    · exact continuous_iff_continuousAt.mpr fun _ =>
        (j2_cd (m := 0) h.smooth.contDiffAt (by decide)).continuousAt
  intro x ht
  by_cases d : ‖sp x‖ ≤ 4*R
  · have hx : x ∈ closure D := by
      rw [closure_txProd, closure_Ioo (by linarith [h.pos]), closure_ball _ (by linarith [h.radius])]
      exact ⟨ht,by simpa⟩
    rw [← h.eqn _ ht (by linarith [h.radius]), wc, ej hx]
    rfl
  · have p : x ∉ tsupport v := fun p => d (support _ p).2.le
    rw [wc_congr rfl (notMem_tsupport_iff_eventuallyEq.mp p),wc_zero]
    by_contra e'
    exact d ((h.space x (Ne.symm e')).trans (by linarith [h.radius]))

local notation "dt" => (Pi.single 0 1 : X4)

def Front (τ : Hy ℝ) (σ : ℝ) (ρ : Hy (X4 → ℝ)) : Prop :=
  ∀ x : Hy X4, Ev (x ∈ slab τ) → ‖sp x‖ ≲ τ →
    Ev (ContDiffAt ℝ 1 ρ x) ∧ Near (𝓝 dt) (σ • grad ρ x)

theorem Zone.front (h : Zone s τ δ Q θ) (sg : σ = 1 ∨ σ = -1) :
    Front τ σ (fun y => σ * θ y) := by
  intro x hx n
  have b := h.atPoint x hx n
  refine ⟨b.dθ.mono fun c => contDiffAt_const.mul c, ?_⟩
  change Near (𝓝 dt) (σ • grad (fun y => σ • θ y) x)
  have e : σ * σ = 1 := by rcases sg with d | d <;> rw [d] <;> norm_num
  simpa only [grad_const_smul,smul_smul,e,one_smul,near_nhds_iff,dist_eq_norm] using b.grad

theorem Front.time (τ : Hy ℝ) (sg : σ = 1 ∨ σ = -1) (b : Hy ℝ) :
    Front τ σ (fun y => σ * y 0 - b) := by
  intro x _ _
  refine ⟨.of_forall (by intro; fun_prop), tendsto_const_nhds.congr' ?_⟩
  have e : σ * σ = 1 := by rcases sg with d | d <;> rw [d] <;> norm_num
  suffices k : Ev (dt = σ • grad (fun y => σ * y 0 - b) x) from k
  apply Ev.of_forall
  intro
  ext j
  by_cases d : j = 0
  · subst j
    simp (disch := fun_prop) [grad,pd,fderiv_sub_const,fderiv_const_mul,fderiv_apply,e]
  · simp (disch := fun_prop) [grad,pd,fderiv_sub_const,fderiv_const_mul,fderiv_apply,Pi.single_apply,d,Ne.symm d]

theorem Front.slope {ρ : Hy (X4 → ℝ)} (g : Front τ σ ρ)
    (hx : Ev (x ∈ slab τ)) (n : ‖sp x‖ ≲ τ) :
    Ev (0 < σ * pd 0 ρ x) :=
  (tendsto_pi_nhds.mp (g x hx n).2.tendsto 0).eventually
    (lt_mem_nhds (by simp))

namespace Zone

variable (h : Zone s τ δ Q θ)
include h

theorem boxes [Gate.StressAPI] (sg : σ = 1 ∨ σ = -1) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : Hy ℝ, R ≲ τ → Ev (A * τ ≤ R) →
      ∀ z : Hy (V 3), Ev (‖z‖ ≤ 4*R) → ∀ ρ : Hy (X4 → ℝ), Front τ σ ρ →
      Ev ((box τ σ R z ρ).Proper Q) := by
  obtain ⟨m,p,e⟩ := Box.proper_margin (I := I) ηwave
  refine ⟨2/m,by positivity,?_⟩
  intro R r' l z d ρ g
  let B : Hy Core.Box := box τ σ R z ρ
  have len : Ev (τ - -τ ≤ m * R) :=
    l.mono fun l => by
      rw [div_mul_eq_mul_div,div_le_iff₀ p] at l
      linarith
  have rp : Ev (0 < R) := by ugrow [len,p,h.pos]
  have width (x : Hy X4) (hx : Ev (x ∈ B.K)) :
      Ev (x ∈ slab τ) ∧ ‖sp x‖ ≲ τ := by
    have dx : Ev (‖sp x - z‖ ≤ R) :=
      hx.mono fun hx => by rw [← dist_eq_norm]; exact hx.2
    have j : Ev (‖sp x‖ ≤ ‖sp x - z‖ + ‖z‖) := .of_forall (norm_le_norm_sub_add ..)
    exact ⟨hx.mono fun hx => hx.1, by ugrow [dx,d,r',j]⟩
  have c : Ev (∀ x ∈ B.K, ContDiffAt ℝ 1 ρ x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      let ⟨t,n⟩ := width _ hx; (g _ t n).1
  apply e B Q (filter_all _ => ⟨neg_lt_self ¡h.pos, ¡rp, sg, ¡c⟩) len
  intro x hx
  obtain ⟨t,n⟩ := width x hx
  exact ⟨(h.cd t n).mono fun k => k.of_le (by decide),
    (h.atPoint x t n).symm, h.near t n,
    .inr ⟨_,Box.Strict.time ηwave,(g x t n).2⟩⟩

theorem local_sol (solve : Solvable I) (sg : σ = 1 ∨ σ = -1)
    {r : Hy ℝ} (rp : Ev (0 < r)) (n : r ≲ τ) (cf : Ev (ContDiff ℝ ∞ f)) :
    Ev (∃ u : X4 → U, ContDiff ℝ ∞ u ∧ slice (j1 u) (σ * -τ) = 0 ∧
      ∀ x ∈ slab τ, ‖sp x‖ ≤ r → wc Q u x = f x) := by
  obtain ⟨C,c,g,e⟩ := clip_metric
  have ht : Ev (σ * -τ ∈ Icc (-τ) τ) := by
    rcases sg with a | a <;> simpa [a] using
      (show Ev (-τ ≤ τ) from h.pos.mono fun p => neg_le_self p.le)
  have rl : Ev (r < 1/2) := by ugrow [n,h.short]
  have cq : Ev (∀ x ∈ slab (2*τ), ‖sp x‖ < 2*r → ContDiffAt ℝ ∞ Q x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun d =>
      h.smooth x hx (by ugrow [d,n])
  have eq : Ev (∀ x ∈ slab τ, ‖sp x‖ ≤ r → C (Q x).a = (Q x).a) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun d => ?_
    have nx : ‖sp x‖ ≲ τ := by ugrow [d,n]
    exact ev_imp.mp ((h.near hx nx).tendsto.eventually e) (h.atPoint _ hx nx).symm
  exact filter_all _ => local_solver solve c g ¡h.pos ¡ht ¡rp ¡rl ¡cq ¡eq ¡cf

variable [Gate.StressAPI]

theorem output (solve : Solvable I) (sg : σ = 1 ∨ σ = -1)
    (hf : Source s σ τ θ f M) :
    ∃ R : Hy ℝ, R ≲ τ ∧ Ev (∃ u, Output τ σ R Q θ f u) := by
  obtain ⟨A,p,d⟩ := h.boxes sg
  obtain ⟨C,c,e⟩ := uniformizeBound (fun x => f x ≠ 0) (fun x => ‖sp x‖)
    (fun _ => τ) hf.space
  let R : Hy ℝ := (A+C)*τ
  have rp : Ev (0 < R) := by unfold R; ugrow [p,c,h.pos]
  have rn : R ≲ τ := by unfold R; ugrow []
  have l : Ev (A * τ ≤ R) := h.pos.mono fun a =>
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right c.le) a.le
  have space : Ev (∀ x, f x ≠ 0 → ‖sp x‖ ≤ R) := by
    filter_upwards [e,h.pos] with i e a x hx
    specialize e x hx
    rw [abs_of_pos a] at e
    exact ((le_abs_self _).trans e).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left p.le) a.le)
  have slope : Ev (∀ x ∈ slab τ, ‖sp x‖ ≤ 4*R →
      0 < σ * pd 0 (fun x => σ * θ x) x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun z =>
      (h.front sg).slope hx (by ugrow [z,rn])
  have proper : Ev (∀ z, ‖z‖ ≤ 4*R → (box τ σ R z (fun x => σ * θ x)).Proper Q) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => d _ rn l z hz _ (h.front sg)
  have pt : Ev (∀ z, ‖z‖ ≤ 4*R → ∀ b : ℝ,
      (box τ σ R z (fun x => σ * x 0 - b)).Proper Q) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_forall.mpr fun b =>
      d _ rn l z hz _ (Front.time τ sg b)
  have u := h.local_sol solve sg (r := 8*R) (by ugrow [rp]) (by ugrow [rn]) hf.smooth
  refine ⟨_,rn,?_⟩
  exact filter_all _ =>
    let ⟨_,sm,z,eq⟩ := ¡u
    Local.finish ⟨¡h.pos,sg,¡rp,¡hf.compact,¡hf.time,¡space,¡hf.causal,
      ¡slope,¡proper,¡pt,sm,z,eq⟩

theorem solution (solve : Solvable I) (sg : σ = 1 ∨ σ = -1)
    (hf : Source s σ τ θ f M) :
    ∃ u : Hy (X4 → U), Solution s σ τ Q θ f M u := by
  obtain ⟨R,rn,o⟩ := h.output solve sg hf
  obtain ⟨u,v⟩ := ev_exists.mp o
  have off : Ev (∀ x : X4, σ * x 0 ≤ -τ → x ∉ tsupport u) :=
    v.mono fun a _ hx p => (a.support _ p).1.not_ge hx
  have k : Pulse τ σ Q f u := by
    refine ⟨sg, v.mono fun a =>
      ⟨fun _ _ => a.smooth.contDiffAt.of_le (by decide),a.compact⟩, ?_, ?_,
      v.mono fun a => a.eqn⟩
    · intro x hx
      have e : Ev (‖sp x‖ < 4*R) := filter_all _ => ((¡v).support _ ¡hx).2
      ugrow [e,rn]
    · filter_upwards [off] with i z
      funext y
      exact j1_vanish (z (tx (σ * -τ) y) (by rcases sg with g|g <;> simp [g]))
  exact ⟨u, v.mono fun a => a.smooth, v.mono fun a => a.compact,
    off.mono fun z _ hx => image_eq_zero_of_notMem_tsupport (z _ hx),
    fun x _ ne => k.space x (ne.mono fun n => subset_tsupport _ n),
    v.mono fun a => a.causal, k.eqn, k.estimate h hf.bound⟩

end Zone

theorem api [Gate.StressAPI] (solve : ∀ I : Type, ∀ [Fintype I], Solvable I) :
    RadarAPI := by
  constructor
  intro I inst s σ τ Q θ f M sg h hf
  obtain ⟨δ,p,c,b⟩ := h.bound
  exact Zone.solution ⟨h,p,c,b⟩ (solve _) sg hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Radar
