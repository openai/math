module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Radar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserNormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Slow coefficients and leading symbol at focus

[V] L4. A number of estimates go through the single finite-dimensional
map `op`: input a two-jet etc., output all three slots of a rescaled
operator.

* Start with `baseLC` (base linearization pushed forward), `meanLC`
  (similarly at the mean). Rescaling both at radius R, they differ in
  all slots by order α (`mean_gap`).
* As in L4.1 project the latter principal part to an optically exact
  `metric`. Form lower coefficients using the base, cutting off the
  divergence-form drift near core. Result: `slow` (Q₀). Transport error
  bound `slow_transport`. Estimates `fast_gap`, `fast_gap_c` when
  comparing to the mean in wavelength units.
* At this fast scale, the map on jets (`kick`) recovers the actual operator
  at the actual jet perturbation (`kick_live`). Its first variation on a
  carrier jet is modeled by `response`; `response_c`, `response_null` are
  two leading identities. Estimates for the jet perturbation itself are
  left for the next file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow Ultra.JGrow

open WJ Ultra
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ### Base normalization -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
local notation "U" => (I → ℝ)
variable {C : Context P I} {W : Scale} {x : Hy X}
local notation "R" => rr W.K x

namespace Context

def standard (C : Context P I) (z : X) : Mat 4 4 :=
  jacmat C.κ z * C.F.a (C.base z) * (jacmat C.κ z)ᵀ

/-- Scalar normalization (fixed in the family). -/
def rho (C : Context P I) (z : X) : ℝ :=
  (-C.standard z 0 0)⁻¹

def seed (C : Context P I) (z : X) : Ins P I :=
  flat (C.base z) (j1 C.κ z) (C.rho z)

namespace OK
open SmoothBranching.Extensions

variable (h : C.OK)
include h

lemma base_valid :
    ∀ᶠ z in 𝓝 C.node, C.F.Smooth (C.base z) ∧ (C.F.a (C.base z)).IsSymm :=
  h.base_sm.self_of_nhds.continuousAt.eventually h.sm

lemma standard_sm : SmoothNear C.node C.standard := by
  filter_upwards [h.base_valid, h.base_sm, h.euler_sm] with z v b k
  have m := k.jacmat (r := ∞) (by decide)
  exact (m.matrix_mul (v.1.1.fun_comp z b)).matrix_mul m.matrix_transpose

lemma axis_normal :
    ∀ᶠ t in 𝓝 (0 : ℝ), let z := C.χ (tx t 0)
      0 < -C.standard z 0 0 ∧ C.rho z • C.standard z = eta 4 := by
  filter_upwards [h.axis] with t e
  obtain ⟨c, p, g⟩ := e
  change C.standard _ = _ at g
  dsimp only [rho]; rw [g]
  have i : -(c • eta 4) 0 0 = c := by simp [eta]
  rw [i, inv_smul_smul₀ p.ne']
  exact ⟨p, rfl⟩

lemma rho_sm_pos :
    ∀ᶠ z in 𝓝 C.node, ContDiffAt ℝ ∞ C.rho z ∧ 0 < C.rho z := by
  have s : SmoothNear C.node (fun z => -C.standard z 0 0) :=
    h.standard_sm.mono fun _ k => (contDiffAt_matrix.mp k 0 0).neg
  have p : 0 < -C.standard C.node 0 0 := by
    simpa [node] using h.axis_normal.self_of_nhds.1
  filter_upwards [s, s.self_of_nhds.continuousAt.eventually (lt_mem_nhds p)] with z s p
  exact ⟨s.inv p.ne', inv_pos.mpr p⟩

lemma rho_sm : SmoothNear C.node C.rho :=
  h.rho_sm_pos.mono fun _ k => k.1

lemma baseY_sm : SmoothNear C.node C.baseY :=
  h.base_sm.mono fun _ d => d.fst
lemma baseU_sm : SmoothNear C.node C.baseU :=
  h.base_sm.mono fun _ d => d.snd

lemma lc_sm : SmoothNear C.node C.baseLC := by
  filter_upwards [h.base_valid, h.baseY_sm, h.baseU_sm.j2] with z v y u
  exact smooth_lin v.1 contDiffAt_const y u

lemma seed_sm : SmoothNear C.node C.seed := by
  filter_upwards [h.base_sm, h.euler_sm.j2, h.rho_sm] with z s t u
  exact ((s.fst.prodMk contDiffAt_const).prodMk ((t.fst.prodMk contDiffAt_const).prodMk u)).prodMk
    ((s.snd.prodMk contDiffAt_const).prodMk contDiffAt_const)

lemma valid : ∀ᶠ p in 𝓝 (C.seed C.node),
    C.F.Smooth (state p) ∧ (C.F.a (state p)).IsSymm :=
  (show Tendsto state (𝓝 (C.seed C.node)) (𝓝 (C.base C.node)) from
    (show Continuous (state (P := P) (I := I)) from
      continuous_fst.fst.fst.prodMk continuous_snd.fst.fst).continuousAt).eventually h.sm

lemma op_sm [DecidableEq I] : SmoothNear (C.seed C.node) (op C.F) :=
  h.valid.mono fun _ g => smooth_op g.1

end OK

private lemma lower_zero {l : LC I ℝ} (h : scaleLC 2 l = l) : l = (l.a, 0, 0) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply (smul_eq_zero_iff_right (show (2:ℝ)-1 ≠ 0 by norm_num)).mp
    rw [sub_smul, one_smul, sub_eq_zero]
    exact congrArg (·.2.1) h
  · apply (smul_eq_zero_iff_right (show (2:ℝ)^2-1 ≠ 0 by norm_num)).mp
    rw [sub_smul, one_smul, sub_eq_zero]
    exact congrArg (·.2.2) h

lemma op_seed [DecidableEq I] {z : X} (h : C.F.Smooth (C.base z)) :
    op C.F (C.seed z) = (C.rho z • C.standard z, 0, 0) := by
  apply lower_zero
  rw [scale_op (by norm_num) (show C.F.Smooth (state (C.seed z)) from h)]
  simp [seed, flat, cst, scaleIn, scaleJ, scaleChart]

end Context

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget} {A : Hy ℝ} {f g h : Hy (X → E)}

lemma Lens.via_minus (g : Hy (X → E)) (hfg : Lens W b x A (fun y => f y - g y))
    (hg : Lens W b x A g) : Lens W b x A f := by
  simpa only [sub_add_cancel] using hfg.add hg

lemma Lens.middle (g : Hy (X → E)) (hfg : Lens W b x A (fun y => f y - g y))
    (hgh : Lens W b x A (fun y => g y - h y)) :
    Lens W b x A (fun y => f y - h y) := by
  simpa only [sub_add_sub_cancel] using hfg.add hgh

lemma Lens.reverse (h : Lens W b x A (fun y => f y - g y)) :
    Lens W b x A (fun y => g y - f y) := by
  simpa only [neg_sub] using h.neg

lemma Frame.via_minus {c : E} (hg : Frame W x c g)
    (hfg : Clear W x A (fun y => f y - g y)) (hA : A ≺ 1) :
    Frame W x c f := hg.perturb (by ugrow [hA]) hfg

end

/-! ### Inputs to the scaled symbol -/

namespace Rig

variable (D : Rig W C)

def rho : Hy (X → ℝ) := fun y => C.rho (D.Z y)

def baseY : Hy (X → P) := fun y => C.baseY (D.Z y)
def baseU : Hy (X → U) := fun y => C.baseU (D.Z y)

def param : Hy (X → P) := fun y => D.y (D.Z y)
def mean : Hy (X → U) := fun y => D.d.mean (D.Z y)

lemma rho_frame (hx : Halo x) : Frame W x (C.rho C.node) D.rho :=
  (D.chart hx).map D.ok.rho_sm

lemma y_frame (hx : Halo x) : Frame W x (C.baseY C.node) D.baseY :=
  (D.chart hx).map D.ok.baseY_sm

lemma u_frame (hx : Halo x) : Frame W x (C.baseU C.node) D.baseU :=
  (D.chart hx).map D.ok.baseU_sm

def input : Hy (ℝ → (X → P) → (X → U) → X → Ins P I) :=
  fun t g f y =>
    (((g y, t), scaleChart t (D.jet y), D.rho y), scaleJ t (j2 f y))

def bare : Hy (X → Ins P I) :=
  fun y => flat (D.baseY y, D.baseU y) (D.jet y).1 (D.rho y)

def baseIn : Hy (ℝ → X → Ins P I) :=
  fun t => D.input t D.baseY D.baseU

def meanIn : Hy (ℝ → X → Ins P I) :=
  fun t => D.input t D.param D.mean

namespace Point

variable {D} {α t : Hy ℝ} (h : D.Point α x)
include h

lemma param_sub : Clear W x α (fun y => D.param y - D.baseY y) :=
  D.carry h.halo h.local_data.param

lemma mean_sub : Clear W x α (fun y => D.mean y - D.baseU y) :=
  D.carry h.halo h.local_data.mean

lemma param_frame : Frame W x (C.baseY C.node) D.param :=
  (D.y_frame h.halo).via_minus h.param_sub h.local_data.small

lemma mean_frame : Frame W x (C.baseU C.node) D.mean :=
  (D.u_frame h.halo).via_minus h.mean_sub h.local_data.small

lemma base_grad : Clear W x 1 (grad D.baseU) :=
  (h.grad_frame D.ok.baseU_sm).clear

lemma bare_seed : Clear W x (R + α) (fun y => D.bare y - C.seed (D.Z y)) := by
  simp only [bare, Context.seed, flat, baseY, baseU, Context.base, rho,
    Prod.mk_sub_mk, sub_self]
  exact .prodMk (.prodMk (.prodMk .zero .zero)
    (.prodMk (.prodMk h.jet_first_sub .zero) .zero)) .zero

lemma seed_frame : Frame W x (C.seed C.node) (fun y => C.seed (D.Z y)) :=
  (D.chart h.halo).map D.ok.seed_sm

lemma bare_frame : Frame W x (C.seed C.node) D.bare :=
  h.seed_frame.via_minus h.bare_seed (by ugrow [h.slim])

lemma base_bare (ht : t ≲ R) :
    Clear W x (|t| + α) (fun y => D.baseIn t y - D.bare y) := by
  simp only [baseIn, input, scaleChart, scaleJ, bare, flat, cst, j2, j1, Prod.mk_sub_mk,
    sub_self, sub_zero]
  refine .prodMk (.prodMk (.prodMk .zero ?_) (.prodMk (.prodMk .zero ?_) .zero))
    (.prodMk (.prodMk .zero ?_) ?_)
  · jgrow [h.slim]
  · jgrow [h.hess_est, ht, h.slim]
  · jgrow [h.base_grad, h.slim]
  · have s := (D.u_frame h.halo).clear.smAt
    jgrow [h.base_grad.hess_via_grad h.halo s, ht, h.slim]

lemma base_frame (ht : t ≲ R) :
    Frame W x (C.seed C.node) (D.baseIn t) :=
  h.bare_frame.via_minus (h.base_bare ht) (by ugrow [ht, h.slim])

lemma mean_base (ht : t ≲ R) :
    Clear W x α (fun y => D.meanIn t y - D.baseIn t y) := by
  have s := h.mean_frame.clear.smAt
  have v := (D.u_frame h.halo).clear.smAt
  simp only [meanIn, baseIn, input, scaleJ, j2, j1, Prod.mk_sub_mk, sub_self, ← smul_sub]
  refine .prodMk (.prodMk (.prodMk h.param_sub .zero) (.prodMk .zero .zero))
    (.prodMk (.prodMk h.mean_sub ?_) ?_)
  · jgrow [h.mean_sub.grad_sub h.halo s v, ht]
  · jgrow [h.mean_sub.hess_sub h.halo s v, ht]

lemma mean_in_frame (ht : t ≲ R) :
    Frame W x (C.seed C.node) (D.meanIn t) :=
  (h.base_frame ht).via_minus (h.mean_base ht) h.local_data.small

lemma mean_bare : Clear W x α (fun y => D.meanIn W.K⁻¹ y - D.bare y) := by
  have ht := rr_inv W x
  exact Lens.middle _ (h.mean_base ht)
    ((h.base_bare ht).at_cost (by ugrow [h.stock]))

end Point

/-! ### Slow operators -/

variable [DecidableEq I]

def baseLC : Hy (X → LC I ℝ) :=
  fun y => op C.F (D.baseIn 1 y)

def meanLC : Hy (X → LC I ℝ) :=
  fun y => op C.F (D.meanIn 1 y)

def pushLC : Hy ((X → LC I ℝ) → X → LC I ℝ) :=
  fun L y => D.rho y • (L (D.Z y)).push (D.jet y)

lemma input_push [UIdx] (v : X → U) (p : X → P) (x : X)
    (e : j2 v (D.Z x) = (j2 (fun y => v (D.Z y)) x).comp (D.jet x)) :
    op C.F (D.input 1 (fun y => p (D.Z y)) (fun y => v (D.Z y)) x) =
      D.pushLC (C.lin p v) x := by
  simp only [op, input, pushLC, scaleChart, one_smul, Prod.mk.eta, scaleJ_one, ← e]
  rfl

lemma scale_input [UIdx] (v : X → U) (p : X → P) (x : X)
    (h : C.F.Smooth (p x, v x)) {t : ℝ} (ht : t ≠ 0) :
    scaleLC t (op C.F (D.input 1 p v x)) = op C.F (D.input t p v x) := by
  rw [scale_op ht (by exact h)]
  simp [scaleIn, input, scaleChart, scaleJ_one]

lemma base_push (hx : Halo x) :
    Ev (D.baseLC x = D.pushLC C.baseLC x) :=
  (D.pulled hx (u := C.baseU) (D.u_frame hx).clear.smAt).mono fun g =>
    D.input_push _ _ _ g.2

lemma germ_base_push (hx : Halo x) :
    Ev (∀ᶠ y in 𝓝 x, D.baseLC y = D.pushLC C.baseLC y) := by
  apply germ_of_near _ hx
  exact fun _ => D.base_push

lemma base_c (hx : Halo x) :
    Clear W x 1 (fun y => (D.baseLC y).c) := by
  apply Lens.replace (u := fun y => D.rho y • (C.baseLC (D.Z y)).c)
  · fjgrow [(D.rho_frame hx).clear, ((D.chart hx).map D.ok.lc_sm).clear]
  · filter_upwards [D.germ_base_push hx] with i e
    filter_upwards [e] with y g
    rw [g]; rfl

lemma scale_base (hx : Halo x) {t : Hy ℝ} (ht : Ev (t ≠ 0)) :
    Ev (∀ᶠ y in 𝓝 x, scaleLC t (D.baseLC y) = op C.F (D.baseIn t y)) := by
  apply germ_of_near _ hx
  intro y hy
  filter_upwards [(D.chart_near hy).ev D.ok.base_valid, ht] with i s t
  exact D.scale_input D.baseU D.baseY y s.1 t

omit [DecidableEq I] in
lemma mean_valid (hx : Halo x) :
    Ev (C.F.Smooth (D.param x, D.mean x) ∧ (C.F.a (D.param x, D.mean x)).IsSymm) := by
  obtain ⟨α, h⟩ := D.point hx
  exact (h.param_frame.close.prodMk h.mean_frame.close).ev D.ok.sm

lemma scale_mean (hx : Halo x) {t : Hy ℝ} (ht : Ev (t ≠ 0)) :
    Ev (∀ᶠ y in 𝓝 x, scaleLC t (D.meanLC y) = op C.F (D.meanIn t y)) := by
  apply germ_of_near _ hx
  intro y hy
  filter_upwards [D.mean_valid hy, ht] with i s t
  exact D.scale_input D.mean D.param y s.1 t

lemma mean_a [UIdx] (x : X) :
    (D.meanLC x).a = D.rho x •
      ((D.jet x).1.jac * C.F.a (D.param x, D.mean x) * (D.jet x).1.jacᵀ) := rfl

lemma mean_symm (hx : Halo x) : Ev (D.meanLC x).a.IsSymm := by
  filter_upwards [D.mean_valid hx] with i s
  rw [mean_a]
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    s.2, Matrix.mul_assoc]

end Rig

def free (I : Type) : LC I ℝ := (eta 4, 0, 0)

def center (x : X) : X := tx (x 0) 0

lemma center_frame (W : Scale) (hx : Halo x) :
    Frame W x 0 center := by
  refine Frame.mk ?_ (time_halo hx.time)
  exact sj_tx ((Lens.id W hx).apply 0) JAt.zero

lemma center_diff (W : Scale) (x : Hy X) :
    Clear W x (rr W.K x) (fun y => y - center y) := by
  apply Lens.replace (u := fun y => tx 0 (sp y))
  · exact sj_tx JAt.zero (Lens.spatial _ _)
  · exact .of_forall (.of_forall fun y => by
      ext i; cases i using Fin.cases <;> simp [center, sp])

lemma center_est {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (W : Scale) (hx : Halo x) {v : X → G} {a : G} (hv : SmoothNear 0 v)
    (ha : ∀ᶠ t in 𝓝 (0:ℝ), v (tx t 0) = a) :
    Clear W x (rr W.K x) (fun y => v y - a) := by
  have e : Ev (∀ᶠ y in 𝓝 x, v (center y) = a) := by
    apply germ_of_near _ hx
    exact fun _ hy => (Halo.time hy).ev ha
  apply Lens.replace ((Frame.self W hx).compare (center_frame W hx) hv (center_diff W x))
  exact e.mono fun g => g.mono fun _ p => congrArg (_ - ·) p.symm

namespace Rig
variable [DecidableEq I]

lemma axis_op (D : Rig W C) (hx : Halo x) :
    Clear W x R (fun y => op C.F (C.seed (D.Z y)) - free I) := by
  have m : Tendsto (fun t => C.χ (tx t 0)) (𝓝 (0 : ℝ)) (𝓝 C.node) :=
    D.ok.local_sm.self_of_nhds.continuousAt.tendsto.comp (by
      have h := (txCLE 3).continuous.tendsto ((0, 0) : ℝ × V 3)
      simpa only [Prod.mk_zero_zero, map_zero] using! h.comp (tendsto_id.prodMk_nhds tendsto_const_nhds))
  have s : SmoothNear 0 (fun y => op C.F (C.seed (C.χ y))) :=
    (D.ok.op_sm.comp D.ok.seed_sm).comp (c := 0) (u := C.χ) D.ok.local_sm
  have a : ∀ᶠ t in 𝓝 (0 : ℝ), op C.F (C.seed (C.χ (tx t 0))) = free I := by
    filter_upwards [m.eventually D.ok.base_valid, D.ok.axis_normal] with t b e
    rw [Context.op_seed b.1, e.2]; rfl
  exact (D.carry hx (center_est W (D.back_halo hx) s a)).at_cost
    (by ugrow [D.rr_back hx])

namespace Point
variable {D : Rig W C} {α : Hy ℝ} (h : D.Point α x)
include h

lemma base_scale :
    Clear W x (R + α) (fun y => scaleLC R (D.baseLC y) - free I) := by
  have ht : R ≲ R := by ugrow []
  apply Lens.replace (u := fun y => op C.F (D.baseIn R y) - free I)
  · apply Lens.middle (fun y => op C.F (C.seed (D.Z y)))
    · exact (h.base_frame ht).compare h.seed_frame D.ok.op_sm (Lens.middle D.bare
        ((h.base_bare ht).at_cost (by ugrow [h.slim])) h.bare_seed)
    · exact (D.axis_op h.halo).at_cost (by ugrow [h.slim])
  · filter_upwards [D.scale_base h.halo (rr_ne W x)] with i e
    filter_upwards [e] with y g
    rw [g]

lemma mean_gap :
    Clear W x α (fun y => scaleLC R (D.meanLC y) - scaleLC R (D.baseLC y)) := by
  have ht : R ≲ R := by ugrow []
  apply Lens.replace ((h.mean_in_frame ht).compare (h.base_frame ht) D.ok.op_sm (h.mean_base ht))
  filter_upwards [D.scale_mean h.halo (rr_ne W x), D.scale_base h.halo (rr_ne W x)] with i m b
  filter_upwards [m, b] with y g k
  rw [g, k]

lemma mean_scale :
    Clear W x (R + α) (fun y => scaleLC R (D.meanLC y) - free I) :=
  Lens.middle _ (h.mean_gap.at_cost (by ugrow [h.slim])) h.base_scale

lemma mean_principal :
    Clear W x (R + α) (fun y => (D.meanLC y).a - eta 4) :=
  h.mean_scale.fst

end Point
end Rig

lemma Lens.div_const {A t : Hy ℝ} {b : Budget} {u : Hy (X → E)} (ht : Ev (t ≠ 0))
    (h : Lens W b x A (fun y => t • u y)) : Lens W b x (A / t) u := by
  apply Lens.replace (u := fun y => t⁻¹ • t • u y)
  · jgrow [h]
  · exact ht.mono fun p => .of_forall fun _ => (inv_smul_smul₀ p _).symm

variable [DecidableEq I]

lemma Rig.Point.base_b {D : Rig W C} {α : Hy ℝ} (h : D.Point α x) :
    Clear W x (1 + α/R) (fun y => (D.baseLC y).b) := by
  have g : Clear W x (R + α) (fun y => R • (D.baseLC y).b - 0) := h.base_scale.snd.fst
  simp only [sub_zero] at g
  exact (Lens.div_const (rr_ne W x) g).at_cost (by ugrow [h.slim])

/-! ### Eikonal error and optical projection -/

local notation "pay" => (W.K * R)⁻¹

lemma Rig.eik (D : Rig W C) (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Soft W x (W.a^2 * pay) (fun y => symb (D.meanLC y).a (grad (cone i) y)) := by
  let f : Hy (X → ℝ) := fun z =>
    symb (C.F.a (D.y z, D.d.mean z)) (grad (D.d.φ i) z)
  have g : Soft W x (W.a^2 * pay) (fun y => f (D.Z y)) :=
    (D.carry hx ((D.outer hx e).eik i).soft).at_cost (by ugrow [D.ratios_same hx])
  apply Lens.replace (u := fun y => D.rho y * f (D.Z y)) (by jgrow [(D.rho_frame hx).clear, g])
  apply germ_outer _ hx e
  intro y h p
  filter_upwards [D.pull_cone h p i] with j q
  have q' : grad (D.d.φ i) (D.Z y) = (D.jet y).1.jacᵀ *ᵥ grad (cone i) y :=
    congrArg Prod.fst q
  unfold f
  rw [mean_a, symb_smul, symb_push, q']
  rfl

section
variable {x : X}

private lemma tx_dot (a b : ℝ) (n m : V 3) :
    tx a n ⬝ᵥ tx b m = a*b + n ⬝ᵥ m := by
  rw [dotProduct, Fin.sum_univ_succ, dotProduct]
  simp

private lemma eta_tx (a : ℝ) (n : V 3) :
    eta 4 *ᵥ tx a n = tx (-a) n := by
  ext i
  rw [eta, Matrix.mulVec_diagonal]
  cases i using Fin.cases <;> simp

lemma cone_null (h : 0 < radius x) (i : Bool) :
    symb (eta 4) (grad (cone i) x) = 0 := by
  rw [symb_dot_mulVec, grad_cone h, eta_tx, tx_dot, ← rad_sq,
    rad_smul, rad_dir (radius_pos.mp h)]
  cases i <;> norm_num [sign]

lemma cone_dot (h : 0 < radius x) (i j : Bool) :
    grad (cone i) x ⬝ᵥ grad (cone j) x = if i = j then 2 else 0 := by
  rw [grad_cone h, grad_cone h, tx_dot, dotProduct_smul, smul_dotProduct, ← rad_sq,
    rad_dir (radius_pos.mp h)]
  cases i <;> cases j <;> norm_num [sign]

lemma symb_rank (q v : X) :
    symb (Matrix.vecMulVec v v) q = (v ⬝ᵥ q)^2 := by
  have e : MulOpposite.op (v ⬝ᵥ q) • v = (v ⬝ᵥ q) • v :=
    funext fun i => mul_comm _ _
  rw [symb_dot_mulVec, Matrix.vecMulVec_mulVec, e, dotProduct_smul, smul_eq_mul,
    dotProduct_comm q v, pow_two]

def fixCone (x : X) (i : Bool) (a : Mat 4 4) : Mat 4 4 :=
  let q := grad (cone i) x
  (symb a q / 4) • Matrix.vecMulVec q q

def optical (x : X) (a : Mat 4 4) : Mat 4 4 :=
  a - fixCone x true a - fixCone x false a

lemma optical_null (h : 0 < radius x) (a : Mat 4 4) (i : Bool) :
    symb (optical x a) (grad (cone i) x) = 0 := by
  simp only [optical, fixCone, symb_sub, symb_smul, symb_rank, cone_dot h]
  cases i <;> norm_num

lemma optical_symm {a : Mat 4 4} (h : a.IsSymm) :
    (optical x a).IsSymm := by
  have s (i : Bool) : (fixCone x i a).IsSymm :=
    Matrix.IsSymm.smul (Matrix.IsSymm.ext fun _ _ => mul_comm ..) _
  exact (h.sub (s _)).sub (s _)

end

def core (W : Scale) : Hy ℝ := 2 * Real.log W.K ^ 2 / W.K

lemma core_size (W : Scale) :
    (core W ≐[W.sub] W.K⁻¹) ∧ (W.K⁻¹ ≺ core W) ∧ Ev (0 < core W) := by
  unfold core
  constructor
  · ugrow [W.K_pos, W.huge.log.one_lt, W.huge.log_subpow]
  constructor <;> ugrow [W.K_pos, W.huge.log.one_strict]

lemma inside_of_core (h : ¬ Exterior W x) : Ev (radius x < core W) := by
  filter_upwards [ev_not.mpr h, W.log_pos, W.K_pos] with i e p k
  rw [core, lt_div_iff₀ k, mul_comm]
  exact (not_lt.mp e).trans_lt (by linarith only [sq_pos_of_pos p])

lemma shell_est {d : Hy ℝ} (hp : Ev (0 < d)) (h : W.K⁻¹ ≲ d) (x : Hy X) :
    Clear W x 1 (shell d) :=
  mag_shell 1 hp (by ugrow [rr_size W x, W.K_pos, h, hp])

lemma shell_zone {d : Hy ℝ} (hp : Ev (0 < d)) (h : W.K⁻¹ ≲ d) (x : Hy X) :
    (Ev (∀ᶠ y in 𝓝 x, shell d y = 0) ∨ (d ≲ rr W.K x)) ∧
    (Ev (∀ᶠ y in 𝓝 x, shell d y = 1) ∨ (rr W.K x ≲ d)) := by
  constructor
  · by_cases e : Ev (radius x < d)
    · left; filter_upwards [hp, e] with i p k
      exact ((continuous_radius.tendsto _).eventually (gt_mem_nhds k)).mono fun _ k =>
        shell_zero p k.le
    · right; ugrow [ev_not.mpr e, hp, rr_radius W x]
  · by_cases e : Ev (2*d < radius x)
    · left; filter_upwards [hp, e] with i p k
      exact ((continuous_radius.tendsto _).eventually (lt_mem_nhds k)).mono fun _ k =>
        shell_one p k.le
    · right; ugrow [ev_not.mpr e, hp, h, W.K_pos, rr_size W x]

namespace Rig

def raw (D : Rig W C) : Hy (X → Mat 4 4) :=
  fun y => (D.meanLC y).a - eta 4

/-- Slow principal part in radar coordinates. -/
def metric (D : Rig W C) : Hy (X → Mat 4 4) :=
  fun y => shell (core W) y • optical y (D.raw y) + eta 4

lemma eta_symm : (eta 4).IsSymm := Matrix.isSymm_diagonal _

lemma metric_symm (D : Rig W C) (hx : Halo x) : Ev (D.metric x).IsSymm :=
  (D.mean_symm hx).mono fun s => ((optical_symm (s.sub eta_symm)).smul _).add eta_symm

lemma metric_null (D : Rig W C) [UIdx] {x : X} (hx : 0 < radius x) (i : Bool) :
    symb (D.metric x) (grad (cone i) x) = 0 := by
  rw [← sub_zero (symb _ _), ← cone_null hx i, ← symb_sub]
  rw [metric, add_sub_cancel_right, symb_smul, optical_null hx, mul_zero, cone_null hx]

lemma metric_flat (D : Rig W C) :
    Ev (W.K * radius x ≤ 1 → D.metric x = eta 4) := by
  apply ev_imp.mpr
  intro h
  have p : Ev (radius x ≤ core W) := by ugrow [h, W.K_pos, core_size W, rr_size W x]
  filter_upwards [p, (core_size W).2.2] with i e p
  rw [metric, shell_zero p e, zero_smul, zero_add]

lemma raw_symb (D : Rig W C) (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Soft W x (W.a^2 * pay) (fun y => symb (D.raw y) (grad (cone i) y)) := by
  apply Lens.replace (D.eik hx e i)
  filter_upwards [e.rad_pos] with j p
  filter_upwards [(continuous_radius.tendsto x).eventually (lt_mem_nhds p)] with y g
  rw [raw, symb_sub, cone_null g, sub_zero]

end Rig

lemma Exterior.rank (e : Exterior W x) (i : Bool) :
    Clear W x 1 (fun y => Matrix.vecMulVec (grad (cone i) y) (grad (cone i) y)) := by
  change Clear W x 1 (fun y => Matrix.of (FCalc.outer (grad (cone i) y) (grad (cone i) y)))
  fjgrow [e.cone_grad i]

namespace Rig.Point

variable {D : Rig W C} {α : Hy ℝ} (h : D.Point α x)
include h

lemma metric_est :
    Clear W x (R + α) (fun y => D.metric y - eta 4) := by
  simp only [metric, add_sub_cancel_right]
  have p := (core_size W).2.2
  by_cases e : Exterior W x
  · have r : Clear W x (R + α) D.raw := h.mean_principal
    have s := shell_est (W := W) p (by ugrow [core_size W]) x
    dsimp only [optical, fixCone]
    fjgrow [s, r, e.rank true, e.rank false, e.cone_grad true, e.cone_grad false]
  · apply Lens.replace (u := fun _ => 0) JAt.zero
    filter_upwards [inside_of_core e, p] with j g p
    filter_upwards [(continuous_radius.tendsto x).eventually (gt_mem_nhds g)] with y k
    rw [shell_zero p k.le, zero_smul]

lemma projection :
    Soft W x (W.a^2 * pay) (fun y => (D.meanLC y).a - D.metric y) := by
  by_cases g : R ≲ core W
  · apply Lens.middle (fun _ => eta 4)
    · jgrow [h.mean_principal, h.stock, g, core_size W]
    · jgrow [h.metric_est.reverse, h.stock, g, core_size W]
  have e : Exterior W x := by
    by_contra k
    exact g (by ugrow [inside_of_core k, W.K_pos, rr_size W x, core_size W])
  apply Lens.replace (u := fun y => fixCone y true (D.raw y) + fixCone y false (D.raw y))
  · dsimp only [fixCone]
    jgrow [D.raw_symb h.halo e true, D.raw_symb h.halo e false, e.rank true, e.rank false]
  · have p := (core_size W).2.2
    filter_upwards [(shell_zone (W := W) p (by ugrow [core_size W]) x).2.resolve_right g]
      with i d
    filter_upwards [d] with y k
    rw [metric, k, one_smul, optical]
    unfold raw; abel

lemma metric_clear : Clear W x 1 D.metric := by
  apply Lens.via_minus (fun _ => eta 4)
  · jgrow [h.metric_est, h.slim]
  · jgrow []

lemma metric_grad :
    Clear W x (1 + α/R) (grad D.metric) := by
  have s := h.metric_est.grad_sub h.halo h.metric_clear.smAt (.of_forall contDiffAt_const)
  simp only [grad_const, sub_zero] at s
  exact s.at_cost (by ugrow [h.slim])

end Rig.Point

/-! ### Divergence and lower coefficients -/

abbrev Square (I : Type) := Matrix I I ℝ
abbrev Drift (I : Type) := Fin 4 → Square I

def divPrincipal (I : Type) [Fintype I] [DecidableEq I] :
    (Fin 4 → Mat 4 4) →L[ℝ] Drift I :=
  LinearMap.toContinuousLinearMap
    { toFun w j := (∑ i, w i i j) • 1
      map_add' := by intros; funext j; simp [Finset.sum_add_distrib, add_smul]
      map_smul' := by intros; funext j; simp [← Finset.mul_sum, mul_smul] }

def divFlux : (Fin 4 → Fin 4 → E) →L[ℝ] E :=
  ∑ i : Fin 4, (ContinuousLinearMap.proj i : (Fin 4 → E) →L[ℝ] E).comp
    (ContinuousLinearMap.proj i : (Fin 4 → Fin 4 → E) →L[ℝ] (Fin 4 → E))

lemma divFlux_apply (w : Fin 4 → Fin 4 → E) : divFlux w = ∑ i, w i i := by
  simp [divFlux]

def flux (f : X → Fin 4 → E) (x : X) : E :=
  divFlux (grad f x)

def divergenceForm (a : X → Mat 4 4) (b : X → Drift I) (c : X → Square I) (x : X) : LC I ℝ :=
  (a x, divPrincipal I (grad a x) + b x, c x)

namespace Rig
variable (D : Rig W C)

def divG : Hy (X → Drift I) :=
  fun y => divPrincipal I (grad D.metric y)

def drift : Hy (ℝ → X → Drift I) :=
  fun α y => shell α y • ((D.baseLC y).b - D.divG y)

def potential : Hy (X → Square I) :=
  fun y => (D.baseLC y).c

def slow : Hy (ℝ → X → LC I ℝ) :=
  fun α => divergenceForm D.metric (D.drift α) D.potential

namespace Point
variable {D} {α : Hy ℝ} (h : D.Point α x)
include h

lemma divG_est : Clear W x (1 + α/R) D.divG :=
  h.metric_grad.map _

lemma drift_est : Clear W x 1 (D.drift α) := by
  have p := h.local_data.pos
  have pa : W.K⁻¹ ≲ α := by ugrow [h.stock]
  rcases (shell_zone p pa x).1 with g|g
  · apply Lens.replace (u := fun _ => 0) JAt.zero
    filter_upwards [g] with i e
    filter_upwards [e] with y k
    rw [drift, k, zero_smul]
  · unfold drift
    jgrow [shell_est p pa x, h.base_b, h.divG_est, g]

lemma potential_est : Clear W x 1 D.potential :=
  D.base_c h.halo

lemma slow_low : Clear W x (1 + α/R) (fun y => (D.slow α y).2) := by
  change Clear W x _ (fun y => (D.divG y + D.drift α y, D.potential y))
  jgrow [h.divG_est, h.drift_est, h.potential_est, h.slim]

lemma slow_b_gap :
    Clear W x (α/R) (fun y => (D.slow α y).b - (D.baseLC y).b) := by
  have p := h.local_data.pos
  have pa : W.K⁻¹ ≲ α := by ugrow [h.stock]
  rcases (shell_zone p pa x).2 with g|g
  · apply Lens.replace (u := fun _ => 0) JAt.zero
    filter_upwards [g] with i e
    filter_upwards [e] with y k
    change D.divG y + D.drift α y - _ = 0
    rw [drift, k, one_smul]; abel
  · fjgrow [h.base_b, h.slow_low, g, h.slim]

lemma slow_base :
    Soft W x (W.a^2) (fun y => scaleLC R (D.slow α y) - scaleLC R (D.baseLC y)) := by
  simp only [scaleLC, Prod.mk_sub_mk, ← smul_sub]
  refine .prodMk ?_ (.prodMk ?_ ?_)
  · have a : Clear W x α (fun y => (D.meanLC y).a - (D.baseLC y).a) :=
      h.mean_gap.fst
    change Soft W x _ (fun y => D.metric y - (D.baseLC y).a)
    apply Lens.middle (fun y => (D.meanLC y).a)
    · jgrow [h.projection.reverse, h.stock]
    · jgrow [a, h.stock]
  · jgrow [h.slow_b_gap, h.stock]
  · change Soft W x _ (fun y => R^2 • (D.potential y - D.potential y))
    simp only [sub_self, smul_zero]
    exact JAt.zero

lemma scaled_base :
    Clear W x 1 (fun y => scaleLC R (D.baseLC y)) := by
  apply Lens.via_minus (fun _ => free I)
  · jgrow [h.base_scale, h.slim]
  · jgrow []

lemma scale_gap :
    Soft W x (W.a^2) (fun y => scaleLC R (D.meanLC y - D.slow α y)) := by
  simp only [scaleLC_sub]
  apply Lens.middle (fun y => scaleLC R (D.baseLC y))
  · jgrow [h.mean_gap, h.stock]
  · exact h.slow_base.reverse

lemma fast_gap_c :
    Soft W x (W.a^2 * pay^2)
      (fun y => (scaleLC W.K⁻¹ (D.meanLC y - D.slow α y)).c) := by
  have s : Soft W x (W.a^2 / R^2) (fun y => (D.meanLC y - D.slow α y).c) :=
    Lens.div_const (by ugrow [h.slim]) h.scale_gap.snd.snd
  change Soft W x _ (fun y => W.K⁻¹^2 • (D.meanLC y - D.slow α y).c)
  jgrow [s]

lemma fast_gap :
    Soft W x (W.a^2 * pay)
      (fun y => scaleLC W.K⁻¹ (D.meanLC y - D.slow α y)) := by
  dsimp only [scaleLC]
  refine .prodMk h.projection (.prodMk ?_ (h.fast_gap_c.mono (by ugrow [h.stock])))
  have s : Soft W x (W.a^2 / R) (fun y => (D.meanLC y - D.slow α y).b) :=
    Lens.div_const (rr_ne W x) h.scale_gap.snd.fst
  jgrow [s]

lemma slow_sm : Ev (ContDiffAt ℝ ∞ (D.slow α) x) :=
  (h.metric_clear.smAt.and h.slow_low.smAt).mono fun p => p.1.prodMk p.2

end Point
end Rig

/-! ### Transport accuracy -/

namespace Rig

variable (D : Rig W C)

lemma base_transport (hx : Halo x) (e : Exterior W x) (i : Bool) (θ : Hy ℝ) :
    Ev ((D.baseLC x).transport (jCov (D.pole i) x) (j1 (D.coneAmp i θ) x) = 0) := by
  filter_upwards [D.base_push hx, D.pull_pole hx e i, D.pull_cone_amp hx e i θ,
    (D.outer hx e).transport] with j b p q k
  rw [b, pushLC, LC.transport, LC.smul_resid, ← LC.transport, LC.transport_push, ← q, ← p,
    Z, k i θ, smul_zero]

end Rig

lemma bil_bound {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {b : Budget} {p : Hy E} {q : Hy F} {r s : Hy ℝ}
    (hp : ‖p‖ ≲[b] r) (hq : ‖q‖ ≲[b] s) : ‖B p q‖ ≲[b] r*s := by
  have e : Ev (‖B p q‖ ≤ ‖B‖ * ‖p‖ * ‖q‖) := .of_forall (B.le_opNorm₂ ..)
  ugrow [e, hp, hq]

omit [NormedSpace ℝ E] in
lemma plus_bound {b : Budget} {p q z : Hy E} {A : Hy ℝ} (e : Ev (z = p + q))
    (hp : ‖p‖ ≲[b] A) (hq : ‖q‖ ≲[b] A) : ‖z‖ ≲[b] A := by
  vgrow [e, hp, hq]

omit [DecidableEq I] in
private lemma transport_perturb {l m : Hy (LC I ℝ)} {ξ ζ : Hy Cov} {w : Hy (Jet1 (I → ℝ))}
    {a A : Hy ℝ} (hz : Ev (m.transport ζ w = 0))
    (hl : ‖l - m‖ ≲[W.sub] a) (hm : ‖m‖ ≲[W.sub] 1)
    (hx : ‖ξ‖ ≲[W.sub] 1) (hd : ‖ξ - ζ‖ ≲[W.sub] a)
    (hw : ‖w‖ ≲[W.sub] A) :
    ‖l.transport ξ w‖ ≲[W.sub] a*A := by
  simp only [LC.transport, FCalc.r_res, ← crossJetL_apply] at hz ⊢
  have s := bil_bound FCalc.resid hl (bil_bound (crossJetL _) hx hw)
  have t := bil_bound FCalc.resid hm (bil_bound (crossJetL _) hd hw)
  simp only [one_mul] at s t
  refine plus_bound ?_ s t
  filter_upwards [hz] with i p
  simp only [map_sub, sub_apply, p, sub_zero, sub_add_cancel]

omit [DecidableEq I] in
private lemma transport_scaled {l m : Hy (LC I ℝ)} {ξ ζ : Hy Cov} {w : Hy (Jet1 (I → ℝ))}
    (hz : Ev (m.transport ζ w = 0))
    (hl : ‖scaleLC R l - scaleLC R m‖ ≲[W.sub] W.a^2)
    (hm : ‖scaleLC R m‖ ≲[W.sub] 1)
    (hx : ‖scaleCov R ξ‖ ≲[W.sub] 1)
    (hd : ‖scaleCov R ξ - scaleCov R ζ‖ ≲[W.sub] W.a^2)
    (hw : ‖(w.1, R • w.2)‖ ≲[W.sub] R⁻¹) :
    ‖l.transport ξ w‖ ≲[W.sub] W.a^2 / R^2 := by
  have e : Ev ((scaleLC R m).transport (scaleCov R ζ) (w.1, R • w.2) = 0) := by
    filter_upwards [hz] with i g
    rw [scale_transport, g, smul_zero]
  have h := transport_perturb e hl hm hx hd hw
  simp only [scale_transport, norm_smul] at h
  ugrow [h, rr_ne W x]

lemma Rig.Point.slow_transport {D : Rig W C} {α : Hy ℝ} (h : D.Point α x)
    (e : Exterior W x) (i : Bool) (θ : Hy ℝ) :
    ‖(D.slow α x).transport (jCov (cone i) x) (j1 (D.coneAmp i θ) x)‖
      ≲[W.sub] W.a^2 / R^2 := by
  apply transport_scaled (x := x) (D.base_transport h.halo e i θ)
  · exact h.slow_base.size
  · ugrow [h.scaled_base.size]
  · let g := e.cone_grad i
    have s : Soft W x 1 (fun y => scaleCov R (jCov (cone i) y)) := by
      dsimp only [scaleCov, jCov]
      jgrow [g, g.hess_via_grad h.halo (e.sm i)]
    exact s.size
  · have s : Soft W x (W.a^2) (fun y =>
        scaleCov R (jCov (cone i) y) - scaleCov R (jCov (D.pole i) y)) := by
      simp only [scaleCov, jCov, Prod.mk_sub_mk, ← smul_sub]
      jgrow [D.cone_grad_diff h.halo e i, D.cone_hess_diff h.halo e i]
    exact s.size
  · have m := D.cone_amps h.halo e i θ
    have s : Soft W x R⁻¹ (fun y => (D.coneAmp i θ y, R • grad (D.coneAmp i θ) y)) := by
      jgrow [m, m.grad_est h.halo]
    exact s.size

/-! ### Leading fast coefficient -/

open scoped Real

/-- Panning on a cone. -/
abbrev film (W : Scale) (x : Hy X) (i : Bool) : Stage W :=
  ⟨x, rr W.K x, 1, cone i⟩

lemma valid_film (hx : Halo x) (e : Exterior W x) (i : Bool) : (film W x i).Valid :=
  Stage.valid_cone (hx.rr_le W _) (by ugrow [rr_inv W x]) e.rad_pos (by ugrow [e.rad_eq]) i

namespace Rig

variable (D : Rig W C)

/-- Leading normalized fast jet. In its gradient slot use the *base* phase
gradient (`pole`); this lets the collinear cancellation work exactly. The
angle still uses actual radar cone. -/
def model (i : Bool) : Hy (ℝ → X → Jet2 U) :=
  fun θ y => carrier (grad (D.pole i) y) (D.amp i y) (θ + W.K * cone i y)

def response (i : Bool) : Hy (ℝ → X → LC I ℝ) :=
  fun θ y => fderiv ℝ (op C.F) (D.bare y) (0, D.model i θ y)

def coeff (i : Bool) : Hy (X → U) :=
  fun y => weight C.F (C.base (D.Z y))
    ((D.jet y).1.jacᵀ *ᵥ grad (D.pole i) y) (D.rho y)

lemma response_eq [UIdx] (i : Bool) (θ : ℝ) (y : X) :
    D.response i θ y =
      lead C.F (C.base (D.Z y)) (D.jet y).1 (D.rho y) (D.model i θ y) := rfl

lemma response_add [UIdx] (i : Bool) (θ δ : ℝ) (y : X) :
    D.response i (θ + δ) y =
      wavelet (D.response i θ y, D.response i (θ + π/2) y) δ := by
  simp only [response_eq, model]
  rw [add_right_comm θ δ, carrier_shift, lead_wavelet, add_right_comm θ _ (π/2)]

lemma response_pi [UIdx] (i : Bool) (θ : ℝ) (y : X) :
    D.response i (θ + π) y = -D.response i θ y := by
  rw [response_add]
  simp [wavelet]

lemma response_c (hx : Halo x) (i : Bool) :
    Ev (∀ θ w, (D.response i θ x).c *ᵥ w =
      (D.coeff i x ⬝ᵥ w) • wavelet (D.amp i x) (θ + W.K * cone i x)) := by
  filter_upwards [(D.chart_near hx).ev D.ok.base_valid] with j h
  intro θ w
  rw [response_eq, model, lead_c h.1, coeff]

lemma response_null (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Ev ((D.response i 0 x).resid (D.model i (π/2) x) = 0) := by
  filter_upwards [(D.chart_near hx).ev D.ok.base_valid, D.amp_collinear hx e i] with j h g
  rw [response_eq, model, model, zero_add, add_comm (π/2), lead_cross h.1 _ _ _ g]

lemma coeff_est (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Soft W x 1 (D.coeff i) := by
  obtain ⟨α, h⟩ := D.point hx
  have m : SmoothNear (C.base C.node) (fderiv ℝ C.F.a) :=
    D.ok.sm.mono fun _ s => s.1.1.fderiv_right (by decide)
  have d := (((D.chart hx).map D.ok.base_sm).map m).clear
  unfold coeff weight
  apply JAt.pi
  intro j
  have k : Soft W x 1 (fun _ => ((0 : P), (Pi.single j 1 : U))) := by jgrow []
  fjgrow [k, d, (D.rho_frame hx).clear, h.first_frame.clear, D.pole_grad hx e i]

omit [DecidableEq I] in
lemma film_wave (hx : Halo x) (e : Exterior W x) (i : Bool) (θ : Hy ℝ) :
    (film W x i).Pan θ 1 (fun u y => wavelet (D.amp i y) (u + W.K * cone i y)) ∧
    (film W x i).Pan θ 1 (fun u y => wavelet (D.amp i y) (u + W.K * cone i y + π/2)) :=
  have h := Stage.Pan.wave (l := film W x i)
  ⟨by simpa only [add_zero] using! h θ 0 (D.amps hx e i), h θ _ (D.amps hx e i)⟩

omit [DecidableEq I] in
lemma model_est (hx : Halo x) (e : Exterior W x) (i : Bool) (θ : Hy ℝ) :
    (film W x i).Pan θ 1 (D.model i) := by
  have g := Stage.Pan.still (l := film W x i) θ (D.pole_grad hx e i)
  obtain ⟨m, n⟩ := D.film_wave hx e i θ
  unfold model carrier
  fjgrow [m, n, g]

private lemma top_sub [FiniteDimensional ℝ E] (q r : X) (v : E) :
    topHess q v - topHess r v =
      FCalc.outerPair (FCalc.outer (q-r) q + FCalc.outer r (q-r)) v := by
  simp only [FCalc.r_top, map_sub, sub_apply, sub_add_sub_cancel]

omit [DecidableEq I] in
lemma model_diff (hx : Halo x) (e : Exterior W x) (i : Bool) (θ : Hy ℝ) :
    (film W x i).Pan θ (W.a^2) (fun u y =>
      carrier (grad (cone i) y) (D.amp i y) (u + W.K * cone i y) - D.model i u y) := by
  have g := Stage.Pan.still (l := film W x i) θ (D.pole_grad hx e i)
  have a : Soft W x 1 (grad (cone i)) := by jgrow [e.cone_grad i]
  have s := Stage.Pan.still (l := film W x i) θ a
  have d := Stage.Pan.still (l := film W x i) θ (D.cone_grad_diff hx e i)
  obtain ⟨m, n⟩ := D.film_wave hx e i θ
  simp only [model, carrier, Prod.mk_sub_mk, sub_self, top_sub, FCalc.r_mod,
    ← sub_apply, ← map_sub]
  refine .prodMk (.prodMk .zero ?_) ?_ <;> jgrow [m, n, s, g, d]

omit [DecidableEq I] in
lemma ideal_diff (hx : Halo x) (e : Exterior W x) (i : Bool) :
    ‖ideal W.K i x (D.amp i x) - D.model i (π/2) x‖ ≲[W.sub] W.a^2 := by
  simp only [ideal_carrier, add_comm _ (π/2)]
  exact (D.model_diff hx e i (π/2)).value

lemma ideal_test (hx : Halo x) (e : Exterior W x) (i : Bool)
    {l : Hy (LC I ℝ)} (hl : ‖l‖ ≲[W.sub] 1)
    (hd : ‖l - D.response i 0 x‖ ≲[W.sub] W.a^2 + pay) :
    ‖l.resid (ideal W.K i x (D.amp i x))‖ ≲[W.sub] W.a^2 + pay := by
  have m : ‖D.model i (π/2) x‖ ≲[W.sub] 1 := (D.model_est hx e i _).value
  have s := bil_bound FCalc.resid hd m
  have t := bil_bound FCalc.resid hl (D.ideal_diff hx e i)
  simp only [one_mul, mul_one] at s t
  refine plus_bound ?_ (t.trans (by ugrow [W.K_pos, rr_size W x])) s
  filter_upwards [D.response_null hx e i] with j g
  simp only [FCalc.r_res, map_sub, sub_apply] at g ⊢
  rw [g, sub_zero, sub_add_cancel]

end Rig

/-! ### Linear response, with panning -/

abbrev scene (W : Scale) (x : Hy X) (μ : Hy (X → ℝ)) : Stage W :=
  ⟨x, rr W.K x, 1, μ⟩

lemma Soft.still {A : Hy ℝ} {u : Hy (X → E)} (h : Soft W x A u)
    (μ : Hy (X → ℝ)) (θ : Hy ℝ) :
    (scene W x μ).Pan θ A (fun _ => u) :=
  Stage.Pan.still θ h

section
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : F → G} {c : F}

private lemma chord_sm (hf : SmoothNear c f) : SmoothNear (c, c) (chord f) := by
  obtain ⟨ε, p, h⟩ := Metric.mem_nhds_iff.mp hf
  filter_upwards [continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds c p),
    continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds c p)] with z u v
  exact contDiffAt_chord (fun _ k => h ((convex_ball c ε).segment_subset u v k))
    (by decide)

lemma Framed.linearize [CompleteSpace G] {b : Budget} {A : Hy ℝ} {m w : Hy (E → F)}
    (hm : Framed b c m) (hw : SmoothJetAt b A w 0) (hs : A ≺[b] 1) (hf : SmoothNear c f) :
    SmoothJetAt b (A^2)
      (fun y => f (m y + w y) - f (m y) - fderiv ℝ f (m y) (w y)) 0 := by
  have g : Framed b c (fun y => m y + w y) :=
    hm.perturb hs (by simpa only [add_sub_cancel_left])
  have k := (g.pair hm).change_est (hm.pair hm) (chord_sm hf) (A := A) (by
    simp only [Prod.mk_sub_mk, add_sub_cancel_left, sub_self]
    exact hw.prodMk .zero)
  have t := eventually_chord_apply_sub (x := c) (y := c) (f := f) (by
    rintro z hz; rw [segment_same, Set.mem_singleton_iff] at hz
    exact hz ▸ hf.self_of_nhds.of_le (by decide))
  simp only [pow_two]
  apply (k.clm_apply hw).congr
  filter_upwards [(g.pair hm).jet.sm, (g.pair hm).near.ev (eventually_eventually_nhds.mpr t)]
    with i s v
  filter_upwards [s.continuousAt.eventually v] with y p
  simp only [add_sub_cancel_left] at p
  rw [sub_apply, p, chord_diag]

end

def slopeFn (C : Context P I) (p : Ins P I) : Jet2 U →L[ℝ] LC I ℝ :=
  (fderiv ℝ (op C.F) p).comp (ContinuousLinearMap.inr ℝ _ _)

lemma slopeFn_sm (h : C.OK) :
    SmoothNear (C.seed C.node) (slopeFn C) :=
  h.op_sm.mono fun _ g => (g.fderiv_right (by decide)).clm_comp contDiffAt_const

namespace Rig
variable (D : Rig W C)

def slope : Hy (X → Jet2 U →L[ℝ] LC I ℝ) :=
  fun y => slopeFn C (D.meanIn W.K⁻¹ y)

def flatSlope : Hy (X → Jet2 U →L[ℝ] LC I ℝ) :=
  fun y => slopeFn C (D.bare y)

lemma response_slope [UIdx] (i : Bool) (θ : ℝ) (y : X) :
    D.response i θ y = D.flatSlope y (D.model i θ y) := rfl

lemma slope_est (hx : Halo x) : Soft W x 1 D.slope := by
  obtain ⟨α, h⟩ := D.point hx
  exact ((h.mean_in_frame (rr_inv W x)).map (slopeFn_sm D.ok)).clear.mono_budget
    (Budget.base_le _)

lemma slope_gap (hx : Halo x) :
    Soft W x (W.a^2) (fun y => D.slope y - D.flatSlope y) := by
  obtain ⟨α, h⟩ := D.point hx
  have g : Clear W x α (fun y => D.slope y - D.flatSlope y) :=
    (h.mean_in_frame (rr_inv W x)).compare h.bare_frame (slopeFn_sm D.ok) h.mean_bare
  jgrow [g, h.local_data.size]

/-- Value of the symbol at the wavelength scale after perturbing scaled
state jet by v. -/
def kick : Hy (X → Jet2 U → LC I ℝ) :=
  fun y v => op C.F (D.meanIn W.K⁻¹ y + (0, v))

lemma kick_error (hx : Halo x) {μ : Hy (X → ℝ)} {θ A : Hy ℝ}
    {v : Hy (ℝ → X → Jet2 (I → ℝ))}
    (hv : (scene W x μ).Pan θ A v) (hs : A ≺[W.sub] 1) :
    (scene W x μ).Pan θ (A^2) (fun u y =>
      D.kick y (v u y) - scaleLC W.K⁻¹ (D.meanLC y) - D.slope y (v u y)) := by
  obtain ⟨α, h⟩ := D.point hx
  let l := scene W x μ
  have m := h.mean_in_frame (rr_inv W x)
  have k : Framed W.sub (C.seed C.node) (fun p => D.meanIn W.K⁻¹ (l.sight p)) := by
    constructor
    · exact Stage.Pan.still (l := l) θ (m.clear.mono_budget (Budget.base_le _))
    · exact m.near
  apply Stage.Pan.local_eq (f := fun u y => D.kick y (v u y) -
    op C.F (D.meanIn W.K⁻¹ y) - D.slope y (v u y))
  · exact k.linearize (.prodMk .zero hv) hs D.ok.op_sm
  · filter_upwards [D.scale_mean (t := W.K⁻¹) hx (by ugrow [W.K_pos])] with i e
    filter_upwards [e] with y p
    intro u; rw [p]

/-- Actual operator pushed and normalized. -/
def actual : Hy (X → LC I ℝ) :=
  D.pushLC (C.lin D.y D.u)

lemma kick_live (hx : Halo x) {w : Hy (X → I → ℝ)}
    (hw : Ev (ContDiffAt ℝ ∞ w x)) (hs : ‖w x‖ ≺ 1)
    (e : Ev (∀ᶠ y in 𝓝 x, D.u (D.Z y) = D.mean y + w y)) :
    Ev (D.kick x (scaleJ W.K⁻¹ (j2 w x)) = scaleLC W.K⁻¹ (D.actual x) ∧
      (D.actual x).a.IsSymm) := by
  obtain ⟨α, h⟩ := D.point hx
  let u : Hy (X → U) := fun y => D.u (D.Z y)
  have n : Near (𝓝 (C.baseU C.node)) (u x) := by
    apply near_of_small h.mean_frame.close
    have k : Ev (u x - D.mean x = w x) := by
      filter_upwards [e] with i p
      rw [show u x = _ from p.self_of_nhds, add_sub_cancel_left]
    vgrow [k, hs]
  have m := h.mean_frame.clear.smAt
  have s : Ev (ContDiffAt ℝ ∞ u x) := by
    filter_upwards [m, hw, e] with i f g p
    exact (f.add g).congr_of_eventuallyEq p
  filter_upwards [D.pulled hx (u := D.u) s, m, hw, e,
    (h.param_frame.close.prodMk n).ev D.ok.sm, W.K_pos] with i p m g q a b
  have j : j2 u x = j2 D.mean x + j2 w x :=
    (j2_congr (f := u) q).trans (Laser.j2_add (m.of_le (by decide)) (g.of_le (by decide)))
  have aeq : op C.F (D.input 1 D.param u x) = D.actual x :=
    D.input_push D.u D.y x p.2
  constructor
  · rw [← aeq, D.scale_input _ _ _ a.1 (inv_ne_zero b.ne'), kick, meanIn, input, input,
      j, scaleJ_add, Prod.mk_add_mk, add_zero]
  · change Matrix.IsSymm (D.rho x •
      ((D.jet x).1.jac * C.F.a (D.param x, u x) * (D.jet x).1.jacᵀ))
    apply Matrix.IsSymm.smul
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      a.2, Matrix.mul_assoc]

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
