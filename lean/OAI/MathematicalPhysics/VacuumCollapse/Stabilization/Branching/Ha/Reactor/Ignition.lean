module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Reactor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopFloor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Schauder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor

open scoped Names

open_stabilization_methods

/-!
# Secants for Ha4

The extension problem in Ha4.1 uses stability not just to produce
solutions, but also for linearized solvability and difference estimates.
Here we set up all three problems at once; this is the common reduced
PDE part, not the rim geometry. Main results here:
`Working.solves`, `Working.inverts`, etc., conditional on linear
estimates `SupplyAPI`.

Compared to the low-level extension argument in Ha4.1, we organize
some steps differently:

* Rather than starting nonlinear solves at early times and passing
  to an ancient limit, work directly on all of time. As there, use
  stability and compactness to get existence and local uniqueness.
  Here the long-time block estimates and repeated contracting
  propagation are used to enter this argument with strong linear
  control available on all of time; the final compactness argument
  is phrased via a fixed point theorem.
* Use a special secant equation rather than a general average of
  linearizations. It will stay a `Machine`, in particular with
  finite-rank delayed terms. Its principal symbol is evaluated at
  one end of the secant instead of averaged on the segment.

## Writing a residual difference as a linear equation

Hold the principal term's Hessian argument fixed at the base point to
linearize all changes except that of the Hessian itself. This gives a wave on
the difference whose principal symbol is that of the second point; all
coefficients use at most its *first* jet. Include sensor and actuator
variations as in the ordinary linearization, now using secant derivatives
instead of the Jacobians.

Here:
* The pointwise parts of the formula (`Frame`), bundled forms for
  the delayed residual (`chord`) and as a `Machine` (`sec`). We'll
  finish verifying the equation with the wiring identities later.
* Convergence of this expression, with just local uniform convergence
  through low derivatives.
* Compactness and Schauder argument for the nonlinear correction, to be
  used with uniform wave estimates for all small displacements. Freeze one
  displacement and solve the linear wave on a second; at a fixed point
  this solves the nonlinear wave by the secant formula. We use a small
  triangular-norm ball for the correction; also impose the support
  and canonical extension conditions on this ball.

Part of Ha4; also used for the internal nonlinear solves in Hn.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Ha

open _root_.Set Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

/-- Difference derivative (continuous and smooth even on the diagonal). -/
def delta {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F) :
    E × E → E →L[ℝ] F :=
  Classical.epsilon fun S =>
    ContDiff ℝ ∞ S ∧ (∀ x y, f x - f y = S (x, y) (x - y)) ∧
    (∀ x, S (x, x) = fderiv ℝ f x)

theorem delta_spec {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [CompleteSpace F]
    {f : E → F} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (delta f) ∧ (∀ x y, f x - f y = delta f (x, y) (x - y)) ∧
    (∀ x, delta f (x, x) = fderiv ℝ f x) := by
  obtain ⟨S, s, a, b⟩ := PDE.exists_secant_on (n := ⊤) isClosed_univ isOpen_univ (Subset.refl _)
    h.contDiffOn
  refine Classical.epsilon_spec (p := fun D : E × E → E →L[ℝ] F =>
    ContDiff ℝ ∞ D ∧ (∀ x y, f x - f y = D (x, y) (x - y)) ∧
    (∀ x, D (x, x) = fderiv ℝ f x)) ?_
  exact ⟨S, s, fun x y => a x trivial y trivial, fun x => b x trivial⟩

/-! ### Encoding arbitrary lower terms

Reuse the general calculation of linearized coefficients.
-/

namespace Lower

variable {I : Type*} [Fintype I]

local notation "E" => (I → ℝ)
local notation "R" => (Jet1 E →L[ℝ] E)

def dummy : Form R I :=
  ⟨fun _ => 0, fun z => z.1 z.2⟩

theorem dummySmooth (z) : (dummy (I := I)).smoothAt z :=
  ⟨contDiffAt_const, fun _ => contDiffAt_fst.clm_apply contDiffAt_snd⟩

def enc (r : R) := dummy.lin (r, 0) - (dummy (I := I)).lin (0, 0)

theorem enc_cd : ContDiff ℝ ∞ (enc (I := I)) := by
  have c : ContDiff ℝ ∞ (dummy (I := I)).lin :=
    contDiff_iff_contDiffAt.mpr fun _ => (dummySmooth _).lin
  exact (c.comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const

theorem enc_zero : enc (I := I) 0 = 0 := sub_self _

theorem dummyLower (r : R) (j) : (dummy.lin (r, 0)).lower j = -r j := by
  rw [Form.lin_lower, ← boxJetL_apply]
  have i := hasFDerivAt_id (𝕜 := ℝ) (r, (0 : Jet1 E))
  erw [show dummy.rhs = fun z : R × Jet1 E => z.1 z.2 from rfl, (i.fst.clm_apply i.snd).fderiv]
  simp

theorem enc_lower (r : R) (j) : (enc r).lower j = -r j := by
  have e := LC.add_lower (enc r) ((dummy (I := I)).lin (0, 0)) j
  rw [show enc r + (dummy (I := I)).lin (0, 0) = dummy.lin (r, 0) from sub_add_cancel ..,
    dummyLower, dummyLower] at e
  simpa using e.symm

end Lower

/-! ### Secant linearization at a pair of states -/

local notation "Y" => Param × Jet1 G
local notation "Z" => Param × Jet2 G

/-- Pointwise input for the secant coefficients: base environment (before
actuation); first state; new state through order 1. -/
abbrev Frame := Param × Z × Y

-- Nested products for Frame.

set_option synthInstance.maxSize 512

namespace Frame

open ContinuousLinearMap

def diag (p : Param) (z : Z) : Frame :=
  (p, z, z.1, z.2.1)

variable (γ : ℕ) (r : Frame)

def z : Z := r.2.1

/-- Change everything except the Hessian. -/
def top : Z := (r.2.2.1, r.2.2.2, r.z.2.2)

def map := delta (clip γ).form.resid (r.top, r.z)

def feed :=
  (delta (clip γ).C ((r.1, r.2.2.2), (r.1, r.z.2.1))).comp (inr ℝ _ _)

def recv :=
  (r.map γ).comp (inl ℝ _ _)

def join : Jet1 G →L[ℝ] Z := (inr ℝ _ _).comp (inl ℝ _ _)

def lower :=
  (clip γ).form.lin r.z + Lower.enc
    ((r.map γ - fderiv ℝ (clip γ).form.resid r.z).comp join)

def lc : LC SymIx ℝ :=
  ((clip γ).form.a (r.2.2.1, r.2.2.2.1), (r.lower γ).2)

theorem z_cd : ContDiff ℝ ∞ z := contDiff_snd.fst

theorem top_cd : ContDiff ℝ ∞ top :=
  contDiff_snd.snd.fst.prodMk (contDiff_snd.snd.snd.prodMk z_cd.snd.snd)

variable [ClipAPI]

theorem map_cd : ContDiff ℝ ∞ (map γ) :=
  (delta_spec (ClipAPI.resid_cd γ)).1.comp (top_cd.prodMk z_cd)

theorem feed_cd : ContDiff ℝ ∞ (feed γ) :=
  ((delta_spec (ClipAPI.C_cd γ)).1.comp
    ((contDiff_fst.prodMk contDiff_snd.snd.snd).prodMk
      (contDiff_fst.prodMk z_cd.snd.fst))).clm_comp contDiff_const

theorem recv_cd : ContDiff ℝ ∞ (recv γ) :=
  (map_cd γ).clm_comp contDiff_const

theorem lower_cd : ContDiff ℝ ∞ (lower γ) :=
  ((ClipAPI.lin_cd γ).comp z_cd).add (Lower.enc_cd.comp
    (((map_cd γ).sub
      (((ClipAPI.resid_cd γ).fderiv_right (by decide)).comp z_cd)).clm_comp contDiff_const))

theorem lc_cd : ContDiff ℝ ∞ (lc γ) :=
  ((ClipAPI.a_cd γ).comp
    (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd.fst)).prodMk (lower_cd γ).snd

theorem lc_good : (r.lc γ).good := ClipAPI.good γ _

theorem diag_map (p x) : (diag p x).map γ = fderiv ℝ (clip γ).form.resid x :=
  (delta_spec (ClipAPI.resid_cd γ)).2.2 x

theorem diag_feed (p x) : (diag p x).feed γ = (clip γ).feedLin (p, x.2.1) :=
  congrArg (fun l => comp l (inr ℝ _ _)) ((delta_spec (ClipAPI.C_cd γ)).2.2 (p, x.2.1))

theorem diag_recv (p x) : (diag p x).recv γ = (clip γ).recvLin x := by
  rw [recv, diag_map]
  rfl

theorem diag_lc (p x) : (diag p x).lc γ = (clip γ).form.lin x := by
  rw [lc, lower, diag_map, show (diag p x).z = x from rfl, sub_self, zero_comp, Lower.enc_zero,
    add_zero]
  rfl

theorem sense :
    (clip γ).C (r.1, r.2.2.2) - (clip γ).C (r.1, r.z.2.1) =
      r.feed γ (r.2.2.2 - r.z.2.1) := by
  rw [(delta_spec (ClipAPI.C_cd γ)).2.1, Prod.mk_sub_mk, sub_self]
  rfl

theorem lower_lc (j) : (r.lc γ).lower j = -(r.map γ (join j)) := by
  have sm : (clip γ).form.smoothAt (r.z.1, r.z.2.1.1) :=
    ⟨(ClipAPI.a_cd γ).contDiffAt, fun _ => (ClipAPI.rhs_cd γ).contDiffAt⟩
  have h := sm.lin_resid (j, 0)
  rw [LC.resid, ← boxJetL_apply] at h
  simp only [map_zero, zero_add] at h
  change _ = fderiv ℝ _ _ (join j) at h
  change (r.lower γ).lower j = _
  rw [lower, LC.add_lower, Lower.enc_lower, comp_apply, sub_apply, ← h]
  simp

theorem wave (h) :
    (clip γ).form.resid (r.2.2.1, r.2.2.2, h) - (clip γ).form.resid r.z =
      (r.lc γ).resid ((r.2.2.2, h) - r.z.2) + r.recv γ (r.2.2.1 - r.z.1) := by
  have e₁ : (clip γ).form.resid (r.2.2.1, r.2.2.2, h) - (clip γ).form.resid r.top =
      -boxJet (r.lc γ).a (h - r.z.2.2) := by
    rw [← boxJetL_apply, map_sub, boxJetL_apply, boxJetL_apply, Form.resid, Form.resid]
    exact alg _ _ _
  have e₂ : (clip γ).form.resid r.top - (clip γ).form.resid r.z =
      r.map γ (r.top - r.z) :=
    (delta_spec (ClipAPI.resid_cd γ)).2.1 _ _
  have e₃ : r.top - r.z = join (r.2.2.2 - r.z.2.1) + (r.2.2.1 - r.z.1, 0) := by
    ext : 2 <;> simp [top, join]
  rw [← sub_add_sub_cancel _ ((clip γ).form.resid r.top), e₁, e₂, e₃, map_add, LC.resid, lower_lc,
    neg_add, neg_neg, add_assoc]
  rfl
where
  alg (a b c : G) : -(a-c) - -(b-c) = -(a-b) := by abel

end Frame

/-! ### Secant machine -/

section
variable (γ : ℕ) (x : Cell) (d : U)

def frame : Ground Frame := fun t y =>
  (x.scene.envBase t y, (clip γ).state x.scene x.u t y,
    (clip γ).env x.scene (x.u+d) t y, (x.u+d).j1 t y)

def duty : Duty where
  feed t y := (frame γ x d t y).feed γ
  recv t y := (frame γ x d t y).recv γ

def sec : Machine SymIx where
  lc t y := (frame γ x d t y).lc γ
  choice := .actual
  damp := 0
  k := 0
  delay := (duty γ x d).delay x.scene

theorem machine_g : (machine γ x).g = optic γ x.u := rfl

theorem sec_g : (sec γ x d).g = optic γ (x.u+d) := rfl

theorem frame_zero (t y) : frame γ x 0 t y =
    Frame.diag (x.scene.envBase t y) ((clip γ).state x.scene x.u t y) := by
  rw [frame, add_zero]
  rfl

variable [ClipAPI]

theorem duty_zero : duty γ x 0 = (clip γ).duty x.scene x.u := by
  simp only [duty, frame_zero, Frame.diag_feed, Frame.diag_recv]
  rfl

theorem sec_zero : sec γ x 0 = machine γ x := by
  simp only [sec, frame_zero, Frame.diag_lc, duty_zero]
  rfl

end

/-! ### Secant formulas including allocator variation

These will later simplify limit passages as well.
-/

local notation "Cfield" => Ground (Vec ℝ)

def bank (s : Scene) (u : U) (c : Cfield) (ξ : Slots ℝ) (b : ℤ → ℝ) :
    Signals ℝ :=
  (s.setup.readX u, s.setup.readC c, s.setup.readA u + ξ, s.readScale u - b)

section

variable (γ : ℕ) (s : Scene) (u : U) (s' : Scene) (u' w : U) (ξ : Slots ℝ)

def link : Ground Frame := fun t y =>
  (s.envBase t y, (clip γ).state s u t y, (clip γ).env s' u' t y, u'.j1 t y)

def pulse : Cfield := fun t y =>
  (link γ s u s u' t y).feed γ (w.j1 t y)

def post := bank s w (pulse γ s u u' w) ξ 0

def chord : U := fun t y =>
  let r := link γ s u s' u' t y
  (r.lc γ).resid (w.j2 t y) + r.recv γ (s.act (post γ s u u' w ξ) t y)

end

theorem chord_diag [ClipAPI] (γ : ℕ) (s : Scene) (u w : U) (ξ : Slots ℝ) :
    chord γ s u s u w ξ = (clip γ).devalξ s u w ξ := by
  have hl (t y) : link γ s u s u t y =
      Frame.diag (s.envBase t y) ((clip γ).state s u t y) := rfl
  have hp : pulse γ s u u w = (clip γ).dlocalC s u w := by
    funext t y
    rw [pulse, hl, Frame.diag_feed]
    rfl
  have hm : s.act (post γ s u u w ξ) = (clip γ).denvξ s u w ξ := by
    rw [post, hp, bank, sub_zero]
    rfl
  funext t y
  simp only [chord, hl, Frame.diag_lc, Frame.diag_recv, hm]
  rw [((ClipAPI.regular γ).smooth _).lin_resid]
  set z := (clip γ).state s u t y
  set p := (clip γ).denvξ s u w ξ t y
  change _ + fderiv ℝ (clip γ).form.resid z (p, 0) =
    fderiv ℝ (clip γ).form.resid z (p, w.j2 t y)
  rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]

/-! ## Continuity of the secant equations -/

open _root_.Filter

variable {ι : Type} {l : Filter ι}

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

/-- Continuous convergence. -/
structure Flow (l : Filter ι) (f : ι → Ground E) (f₀ : Ground E) : Prop where
  ct : ∀ᶠ i in l, Continuous (f i).uncurry
  ct₀ : Continuous f₀.uncurry
  joint (z) : Tendsto (fun p => (f p.1).uncurry p.2) (l ×ˢ 𝓝 z) (𝓝 (f₀.uncurry z))

namespace Flow

variable {f : ι → Ground E} {f₀ : Ground E}

theorem const (hf : Continuous f₀.uncurry) : Flow l (fun _ => f₀) f₀ :=
  ⟨.of_forall fun _ => hf, hf, fun z => (hf.tendsto z).comp tendsto_snd⟩

theorem map (hf : Flow l f f₀) {h : E → F} (ch : Continuous h) :
    Flow l (fun i t y => h (f i t y)) (fun t y => h (f₀ t y)) :=
  ⟨hf.ct.mono fun _ c => ch.comp c, ch.comp hf.ct₀,
    fun z => (ch.tendsto _).comp (hf.joint z)⟩

theorem point (hf : Flow l f f₀) (t y) :
    Tendsto (fun i => f i t y) l (𝓝 (f₀ t y)) := by
  have h := (hf.joint (tx t y)).comp (tendsto_id.prodMk tendsto_const_nhds)
  simpa [Function.comp_def] using h

theorem prod (hf : Flow l f f₀) {g : ι → Ground F} {g₀ : Ground F} (hg : Flow l g g₀) :
    Flow l (fun i t y => (f i t y, g i t y)) (fun t y => (f₀ t y, g₀ t y)) :=
  ⟨hf.ct.mp (hg.ct.mono fun _ g f => f.prodMk g), hf.ct₀.prodMk hg.ct₀,
    fun z => (hf.joint z).prodMk_nhds (hg.joint z)⟩

theorem fst {f : ι → Ground (E × F)} {f₀} (hf : Flow l f f₀) :
    Flow l (fun i t y => (f i t y).1) (fun t y => (f₀ t y).1) := hf.map continuous_fst

end Flow
end

theorem app {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E →L[ℝ] F}
    {f₀} {g : ι → E} {g₀} (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun i => f i (g i)) l (𝓝 (f₀ g₀)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto _).comp (hf.prodMk_nhds hg)

theorem flow_j2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [l.NeBot] {f : ι → Ground E} {g : Ground E} {R : ℝ}
    (bd : ∀ᶠ i in l, Iso 4 univ (f i) R) (lim : Tendsto f l (𝓝 g)) :
    Flow l (fun i => (f i).j2) g.j2 := by
  have tj (z) : TendsCAt 2 l (fun i => (f i).uncurry) g.uncurry z := by
    apply TendsCAt.ascoli_of_pointwise (k := 2) (B := R)
    · exact (tendsto_fst.eventually bd).mono fun _ h =>
        ⟨(Iso_class h isOpen_univ).at trivial, Iso_jnorm h isOpen_univ trivial⟩
    · exact .of_forall fun z =>
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim (z 0)) (sp z)
  constructor
  · refine bd.mono fun i h => continuous_iff_continuousAt.mpr fun z =>
      ((Iso_class h isOpen_univ).j2.at trivial).continuousAt
  · rw [uncurry_j2]
    exact continuous_iff_continuousAt.mpr fun z =>
      (j2_cd (tj z).contDiffAt (m := 0) (by decide)).continuousAt
  · intro z
    simp only [uncurry_j2]
    have hp (j) : TendsCAt 1 l (fun i => pd j (f i).uncurry) (pd j g.uncurry) z :=
      ((tj z).fderiv_right (by decide)).clm_apply (tendsCAt_const tendsto_const_nhds)
    refine ((tj z).tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun j =>
      (hp j).tendsto)).prodMk_nhds ?_
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      app ((hp j).tendsto_fderiv le_rfl) tendsto_const_nhds

theorem Flow.sample {span : ℝ} {f : ι → Ground ℝ} {g}
    (h : Flow l f g) (hspan : 0 < span) (n) :
    Tendsto (fun i => Ha.sample span n (f i)) l (𝓝 (Ha.sample span n g)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (span/2) < ε := by
    simp_rw [← lt_div_iff₀ (show 0 < span/2 by positivity)]
    exact exists_between (by positivity)
  have e : ∀ᶠ i in l, ∀ z ∈ window span n, ‖(f i).uncurry z - g.uncurry z‖ < δ := by
    apply isCompact_window.eventually_all
    intro z _
    have h₁ := ((h.joint z).sub ((h.ct₀.tendsto z).comp tendsto_snd)).norm
    exact h₁.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [h.ct, e] with i ci ei
  rw [dist_eq_norm_sub, ← sample_sub (show sampleCont span n _ from ci.continuousOn)
    (show sampleCont span n _ from h.ct₀.continuousOn)]
  refine lt_of_le_of_lt (sample_bound hspan fun t ht y hy => ?_) hs
  have hw : tx t y ∈ window span n := by simp [window, ht, hy]
  simpa using (ei _ hw).le

/-- Convergence requirements on varying scenes. No joint continuity
of the actuated environment required, since sensors see only the
base environment. -/
structure Stream (l : Filter ι) (s : ι → Scene) (s₀ : Scene) : Prop where
  pos : 0 < s₀.setup.span
  span : ∀ᶠ i in l, (s i).setup.span = s₀.setup.span
  base : Flow l (fun i => (s i).envBase) s₀.envBase
  x (j) : Flow l (fun i => (s i).setup.recvX j) (s₀.setup.recvX j)
  c (j) : Flow l (fun i => (s i).setup.recvC j) (s₀.setup.recvC j)
  a (j) : Flow l (fun i => (s i).setup.recvA j) (s₀.setup.recvA j)
  scale : Flow l (fun i => (s i).paint.recv) s₀.paint.recv
  xi : Tendsto (fun i => (s i).xi) l (𝓝 s₀.xi)
  bias : Tendsto (fun i => (s i).paint.bias) l (𝓝 s₀.paint.bias)
  act {m : ι → Signals ℝ} {m₀} (hm : Tendsto m l (𝓝 m₀)) (t y) :
    Tendsto (fun i => (s i).act (m i) t y) l (𝓝 (s₀.act m₀ t y))

namespace Stream

variable {s : ι → Scene} {s₀ : Scene} (hs : Stream l s s₀)
include hs

theorem listen {I : Type} [Fintype I] {f g : ι → Ground (I → ℝ)} {f₀ g₀}
    (hf : Flow l f f₀) (hg : Flow l g g₀) (n) :
    Tendsto (fun i => sample (s i).setup.span n (fun t y => f i t y ⬝ᵥ g i t y)) l
      (𝓝 (sample s₀.setup.span n (fun t y => f₀ t y ⬝ᵥ g₀ t y))) := by
  refine (((hf.prod hg).map
    (continuous_fst.dotProduct continuous_snd)).sample hs.pos n).congr' ?_
  filter_upwards [hs.span] with i h
  simp only [h]

variable {u : ι → U} {u₀ : U}

theorem limit_bank {c : ι → Cfield} {c₀} {ξ : ι → Slots ℝ} {ξ₀} {b : ι → ℤ → ℝ} {b₀}
    (hu : Flow l u u₀) (hc : Flow l c c₀)
    (hξ : Tendsto ξ l (𝓝 ξ₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun i => bank (s i) (u i) (c i) (ξ i) (b i)) l (𝓝 (bank s₀ u₀ c₀ ξ₀ b₀)) := by
  unfold bank
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_
    (Tendsto.prodMk_nhds (Tendsto.add ?_ hξ) (Tendsto.sub ?_ hb))) <;>
    simp only [tendsto_pi_nhds]
  · exact fun n j => hs.listen (hs.x j) hu n
  · exact fun n j => hs.listen (hs.c j) hc n
  · exact fun n j => hs.listen (hs.a j) hu n
  · exact hs.listen hs.scale hu

variable [ClipAPI] (γ : ℕ)

theorem env (hu : Flow l (fun i => (u i).j1) u₀.j1) (t y) :
    Tendsto (fun i => (clip γ).env (s i) (u i) t y) l
      (𝓝 ((clip γ).env s₀ u₀ t y)) :=
  (hs.base.point t y).add (hs.act
    (hs.limit_bank hu.fst ((hs.base.prod hu).map (ClipAPI.C_cd γ).continuous)
      hs.xi hs.bias) t y)

variable {v w : ι → U} {v₀ w₀ : U} {ξ : ι → Slots ℝ} {ξ₀ : Slots ℝ}

theorem pulse_flow (hu : Flow l (fun i => (u i).j1) u₀.j1)
    (hv : Flow l (fun i => (v i).j1) v₀.j1)
    (hw : Flow l (fun i => (w i).j1) w₀.j1) :
    Flow l (fun i => pulse γ (s i) (u i) (v i) (w i)) (pulse γ s₀ u₀ v₀ w₀) := by
  have a := ((hs.base.prod hv).prod (hs.base.prod hu)).map
    ((delta_spec (ClipAPI.C_cd γ)).1.continuous)
  have z : Flow l (fun _ => (0 : Ground Param)) 0 := Flow.const continuous_const
  exact (a.prod (z.prod hw)).map (continuous_fst.clm_apply continuous_snd)

/-- Pointwise continuity of the secant expression. -/
theorem limit_chord {s' : ι → Scene} {s₀'} (hs' : Stream l s' s₀')
    (hu : Flow l (fun i => (u i).j2) u₀.j2)
    (hv : Flow l (fun i => (v i).j1) v₀.j1)
    (hw : Flow l (fun i => (w i).j2) w₀.j2)
    (hξ : Tendsto ξ l (𝓝 ξ₀)) (t y) :
    Tendsto (fun i => chord γ (s i) (u i) (s' i) (v i) (w i) (ξ i) t y) l
      (𝓝 (chord γ s₀ u₀ s₀' v₀ w₀ ξ₀ t y)) := by
  have hr : Tendsto (fun i => link γ (s i) (u i) (s' i) (v i) t y) l
      (𝓝 (link γ s₀ u₀ s₀' v₀ t y)) :=
    (hs.base.point t y).prodMk_nhds
      (((hs.env γ hu.fst t y).prodMk_nhds (hu.point t y)).prodMk_nhds
        ((hs'.env γ hv t y).prodMk_nhds (hv.point t y)))
  have he := hs.act (hs.limit_bank hw.fst.fst (hs.pulse_flow γ hu.fst hv hw.fst)
    hξ (tendsto_const_nhds (x := 0))) t y
  have hl := ((Frame.lc_cd γ).continuous.tendsto _).comp hr
  have hk := ((Frame.recv_cd γ).continuous.tendsto _).comp hr
  exact (((LC.resid_cd (n := ∞)).continuous.tendsto _).comp
    (hl.prodMk_nhds (hw.point t y))).add (app hk he)

end Stream

theorem act_limit {s : ι → Scene} {s₀ : Scene} {m : ι → Signals ℝ} {m₀} (t y)
    (keys : ∀ᶠ i in l, s₀.setup.Keys (s i).setup)
    (hx : ∀ j, Tendsto (fun i => (s i).XWire j t y) l (𝓝 (s₀.XWire j t y)))
    (hc : ∀ j, Tendsto (fun i => (s i).CWire j t y) l (𝓝 (s₀.CWire j t y)))
    (ha : ∀ j, Tendsto (fun i => (s i).AWire j t y) l (𝓝 (s₀.AWire j t y)))
    (hb : Tendsto (fun i => (s i).scaleWire t y) l (𝓝 (s₀.scaleWire t y)))
    (hm : Tendsto m l (𝓝 m₀)) :
    Tendsto (fun i => (s i).act (m i) t y) l (𝓝 (s₀.act m₀ t y)) := by
  let a (i : ι) := push s₀.setup.span s₀.setup.nx (s i).XWire (m i).x t y +
    push s₀.setup.span s₀.setup.nc (s i).CWire (m i).c t y +
    push s₀.setup.span s₀.setup.na (s i).AWire (m i).a t y +
    (m i).scale (slabNo s₀.setup.span t) • (s i).scaleWire t y
  have eqn : a =ᶠ[l] fun i => (s i).act (m i) t y := by
    filter_upwards [keys] with i k
    dsimp [a]
    rw [k.span, k.nx, k.nc, k.na]
    rfl
  let n := slabNo s₀.setup.span t
  have h₁ := tendsto_pi_nhds.mp hm.fst_nhds n
  have h₂ := tendsto_pi_nhds.mp hm.snd_nhds.fst_nhds n
  have h₃ := tendsto_pi_nhds.mp hm.snd_nhds.snd_nhds.fst_nhds n
  exact ((((tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp h₁ j).smul (hx j)).add
    (tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp h₂ j).smul (hc j))).add
    (tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp h₃ j).smul (ha j))).add
    ((tendsto_pi_nhds.mp hm.snd_nhds.snd_nhds.snd_nhds n).smul hb)).congr' eqn

theorem Stream.const {s : Scene} {k : ℕ} (hs : Shape k s)
    (ct : Continuous s.envBase.uncurry) : Stream l (fun _ => s) s where
  pos := hs.span_pos
  span := .of_forall fun _ => rfl
  base := Flow.const ct
  x j := Flow.const (hs.smooth.setup.recvX j).cd.continuous
  c j := Flow.const (hs.smooth.setup.recvC j).cd.continuous
  a j := Flow.const (hs.smooth.setup.recvA j).cd.continuous
  scale := Flow.const hs.smooth.paint.recv.cd.continuous
  xi := tendsto_const_nhds
  bias := tendsto_const_nhds
  act hm t y := act_limit t y (.of_forall fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    (fun _ => tendsto_const_nhds) tendsto_const_nhds hm

/-! ## Compact balls for the nonlinear solve -/

open Branching.Micro SmoothBranching.Micro

variable {s : ℝ} {j : ℕ}

def round (s : ℝ) (j : ℕ) (R : ℝ) : Set U :=
  {w | Tri s j univ w R}

structure Depth (s : ℝ) (j : ℕ) : Prop where
  six : 6 ≤ j
  gap : (j : ℝ) + 2 ≤ s

namespace Depth

variable (d : Depth s j) {R : ℝ}
include d

theorem floor : 8 ≤ s :=
  le_trans (show (8 : ℝ) ≤ 6 + 2 by norm_num)
    ((add_le_add_left (by exact_mod_cast d.six : (6 : ℝ) ≤ j) _).trans d.gap)

variable [RegAPI]

theorem compact (R : ℝ) : IsCompact (round s j R) := by
  apply (WS_compact (by linarith [d.floor] : (2 : ℝ) ≤ s) 0 R).of_isClosed_subset
  · simp only [round, Tri_iff, ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun hi => WS_closed ?_ ..
    linarith [d.gap, (by exact_mod_cast hi : (i : ℝ) ≤ j)]
  · exact fun _ => Tri_ws_zero

theorem iso (R : ℝ) : ∃ A, ∀ w ∈ round s j R, Iso 4 univ w A := by
  obtain ⟨C, _, h⟩ := Tri_iso (E := G) j
  exact ⟨_, fun _ hw => Iso_of_le (h (Tri_of_le hw d.gap le_rfl)) ((by decide : 4 ≤ 6).trans d.six)⟩

theorem cd {w : U} (hw : w ∈ round s j R) : w.Class 2 univ := by
  obtain ⟨_, h⟩ := d.iso R
  exact (Iso_class (h _ hw) isOpen_univ).of_le (by decide)

theorem flow [l.NeBot] {w : ι → U} {w₀}
    (h : ∀ᶠ i in l, w i ∈ round s j R) (lim : Tendsto w l (𝓝 w₀)) :
    Flow l (fun i => (w i).j2) w₀.j2 := by
  obtain ⟨_, hd⟩ := d.iso R
  exact flow_j2 (h.mono fun _ hi => hd _ hi) lim

open TopologicalSpace

theorem countable (R : ℝ) : SecondCountableTopology (round s j R) := by
  have := isCompact_iff_compactSpace.mp (d.compact R)
  let f : round s j R → (ℕ → G) := fun w => w.val.uncurry ∘ denseSeq (V 4)
  have ct : Continuous f := by
    unfold f Ground.uncurry
    simp only [Function.comp_def]
    exact continuous_pi fun _ => (continuous_apply _).comp
      ((continuous_apply _).comp continuous_subtype_val)
  have c (w : round s j R) : Continuous w.val.uncurry :=
    continuous_iff_continuousAt.mpr fun _ => ((d.cd w.property).at trivial).continuousAt
  refine (ct.isClosedEmbedding ?_).isEmbedding.secondCountableTopology
  intro u v he
  have eqn := (denseRange_denseSeq _).equalizer (c u) (c v) he
  exact Subtype.ext (funext fun t => funext fun y => by simpa using congrFun eqn (tx t y))

theorem dt (t : ℝ) : Continuous fun w : round s j R => w.val.dt t := by
  rw [continuous_pi_iff]
  intro y
  refine continuous_iff_continuousAt.mpr fun w => ?_
  have hf := (d.flow (R := R) (.of_forall fun u => u.property)
    (continuous_subtype_val.tendsto w)).point t y
  have h := tendsto_pi_nhds.mp hf.fst_nhds.snd_nhds 0
  have idt (u : round s j R) : (u.val.j2 t y).1.2 0 = u.val.dt t y := by
    simpa [Ground.j2] using ((d.cd u.property).of_le (by decide)).grad (mem_univ t) y 0
  simp only [idt] at h
  exact h

variable [ParaExtraAPI]

theorem extend {O : Set (V 3)} (ho : IsOpen O) (st : Stencil 3)
    {f : round s j R → V 3 → G} (hf : Continuous f)
    (bd : ∀ w, TorBall (sob (s-1)) (f w) R) :
    Continuous fun w => st.extendPhys O (f w) := by
  have := d.countable R
  exact continuous_iff_continuousAt.mpr fun w => st.tendsto_extendPhys
    ho (.of_forall fun _ => ho) (.of_forall fun _ => .of_forall fun _ => Iff.rfl)
    (by push_cast; linarith [d.floor]) (.of_forall bd) (hf.tendsto w)

theorem slice {O : Set (V 3)} (ho : IsOpen O) (st : Stencil 3) (t : ℝ) :
    Continuous fun w : round s j R => st.extendPhys O (w.val t) :=
  d.extend ho st ((continuous_apply _).comp continuous_subtype_val) (fun w =>
    Tri_apply (Tri_of_le w.property (sub_le_self _ (by norm_num)) le_rfl) trivial)

theorem fits_closed {c : Shop} (ho : IsOpen c.out) (R : ℝ) :
    IsClosed {w : round s j R | c.FitsOn univ w.val} := by
  simp only [Shop.FitsOn, ofPred_forall, ofPred_and]
  refine isClosed_iInter fun t => isClosed_iInter fun _ =>
    (aux t ((continuous_apply t).comp continuous_subtype_val) (d.slice ho c.st t)).inter
      (aux t (d.dt t) (d.extend ho c.st (d.dt t) ?_))
  intro w
  exact Tri_apply (Tri_dt (j := 0)
    (Tri_of_le w.property le_rfl ((by decide : 1 ≤ 6).trans d.six))
    ((d.cd w.property).of_le (by decide)) Span.univ) trivial
where
  aux (t : ℝ) {f : round s j R → V 3 → G}
      (hf : Continuous f) (hc : Continuous fun w => c.cut (f w)) :
      IsClosed {w | c.Fits t (f w)} := by
    simp only [Shop.Fits, Shop.Safe, ofPred_and, ofPred_forall]
    exact (isClosed_eq hc hf).inter (isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply y).comp hf) continuous_const)

end Depth

def arena (c : Shop) (s : ℝ) (j : ℕ) (R : ℝ) :=
  {w ∈ round s j R | c.FitsOn univ w}

def fitting (c : Shop) : Submodule ℝ U where
  carrier := {w | w.Class 2 univ ∧ c.FitsOn univ w}
  zero_mem' := by
    refine ⟨.zero, fun t _ => ⟨Shop.fits_zero, ?_⟩⟩
    have h : (0 : U).dt t = 0 := by funext y; simp [dt]
    exact h.symm ▸ Shop.fits_zero
  add_mem' := by
    rintro w v ⟨hw, fw⟩ ⟨hv, fv⟩
    refine ⟨hw.add hv, fun t ht => ⟨(fw t ht).1.add (fv t ht).1, ?_⟩⟩
    rw [(hw.of_le (by decide)).dt_add (hv.of_le (by decide)) ht]
    exact (fw t ht).2.add (fv t ht).2
  smul_mem' := by
    rintro a w ⟨hw, fw⟩
    refine ⟨hw.smul _, fun t ht => ⟨(fw t ht).1.smul a, ?_⟩⟩
    rw [(hw.of_le (by decide)).dt_smul a ht]
    exact (fw t ht).2.smul a

variable {c : Shop} {R : ℝ}

theorem arena_nonempty (h : 0 ≤ R) : (arena c s j R).Nonempty :=
  ⟨0, Tri_valid.mono Tri_valid.zero h, (fitting c).zero_mem.2⟩

variable [RegAPI]

theorem Depth.arena_convex (d : Depth s j) : Convex ℝ (arena c s j R) := by
  rintro x ⟨hx, fx⟩ y ⟨hy, fy⟩ a b ha hb e
  have h := Tri_valid.add (Tri_valid.smul a hx) (Tri_valid.smul b hy)
  rw [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, e, one_mul] at h
  exact ⟨h, ((fitting c).add_mem ((fitting c).smul_mem a ⟨d.cd hx, fx⟩)
    ((fitting c).smul_mem b ⟨d.cd hy, fy⟩)).2⟩

theorem Depth.arena_compact [ParaExtraAPI] (d : Depth s j) (ho : IsOpen c.out) :
    IsCompact (arena c s j R) := by
  have := isCompact_iff_compactSpace.mp (d.compact R)
  have h := (d.fits_closed ho R).isCompact.image continuous_subtype_val
  convert h
  ext
  simp [arena]
  exact and_comm

/-! ## The Picard graph -/

omit [RegAPI] in
theorem fix_graph {K : Set U} (ne : K.Nonempty) (conv : Convex ℝ K) (cp : IsCompact K)
    {H : U → U → Prop} (hc : IsClosed {p : K × K | H p.1 p.2})
    (hex : ∀ x ∈ K, ∃! y, y ∈ K ∧ H x y) : ∃ x ∈ K, H x x := by
  classical
  have := isCompact_iff_compactSpace.mp cp
  let f (x : U) := Classical.epsilon fun y => y ∈ K ∧ H x y
  have spec (x) (hx : x ∈ K) : f x ∈ K ∧ H x (f x) :=
    Classical.epsilon_spec (hex _ hx).exists
  have ct : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
    intro C hC
    have h := ((hc.inter (hC.preimage (continuous_subtype_val.comp continuous_snd))).isCompact.image
      continuous_fst).isClosed
    convert h
    ext x
    constructor
    · exact fun hx => ⟨(x, ⟨f x, (spec _ x.property).1⟩), ⟨(spec _ x.property).2, hx⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hxy, hy⟩, rfl⟩
      change f x ∈ C
      rw [(hex _ x.property).unique (spec _ x.property) ⟨y.property, hxy⟩]
      exact hy
  obtain ⟨x, hx, e⟩ := schauder ne conv cp ct (fun x hx => (spec _ hx).1)
  exact ⟨x, hx, by simpa only [e] using (spec _ hx).2⟩

def Test (γ : ℕ) (x : Cell) (f v w : U) : Prop :=
  ∀ t y, y ∈ x.shop.out →
    chord γ x.scene x.u x.scene (x.u+v) w 0 t y = f t y

variable [ClipAPI]

theorem Depth.fix [ParaExtraAPI] (d : Depth s j)
    {γ k : ℕ} {x : Cell} {f : U}
    (hs : Shape k x.scene) (ct : Continuous x.scene.envBase.uncurry)
    (hu : (Iso 4 univ).mem x.u)
    (ho : IsOpen x.shop.out) (hR : 0 ≤ R)
    (hex : ∀ v ∈ arena x.shop s j R, ∃! w, w ∈ arena x.shop s j R ∧ Test γ x f v w) :
    ∃ w ∈ arena x.shop s j R, Test γ x f w w := by
  let K := arena x.shop s j R
  apply Reactor.fix_graph (arena_nonempty hR) d.arena_convex (d.arena_compact ho) _ hex
  simp only [Test, ofPred_forall]
  refine isClosed_iInter fun t => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (continuous_iff_continuousAt.mpr fun p => ?_) continuous_const
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, bd⟩ := d.iso R
  have hs' := Stream.const (l := 𝓝 p) hs ct
  exact hs'.limit_chord γ hs'
    (flow_j2 (.of_forall fun _ => hu) tendsto_const_nhds)
    (flow_j2 (.of_forall fun z : K × K => Iso_valid.add hu (bd _ z.1.property.1))
      (tendsto_const_nhds.add ((continuous_subtype_val.comp continuous_fst).tendsto p))).fst
    (d.flow (.of_forall fun z : K × K => z.2.property.1)
      ((continuous_subtype_val.comp continuous_snd).tendsto p))
    tendsto_const_nhds t y

end

/-!
# The linear routes signal changes can take

* Identification of nonlinear differences with the chord, including
  possible change in allocator.
* Superposition at fixed linearization and the linear selector.
* Changes in level; translation by a period.
-/

section
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
open Branching.Ultra SmoothBranching.Ultra

variable {γ k : ℕ} {s : Scene} {u v : U}

theorem shape_le (h : Shape k s) {j : ℕ} (hj : j ≤ k) : Shape j s :=
  h.of_le (by exact_mod_cast hj)

theorem shape_one (h : Shape k s) (hk : 1 ≤ k) : Shape 1 s :=
  h.of_le (by exact_mod_cast hk)

theorem calm_le {P h x} (hc : Calm P h k x) {j} (le : j ≤ k) :
    Calm P h j x :=
  { hc with
    shape := hc.shape.mono fun h => shape_le h le
    sheet := hc.sheet.map (.of_forall fun _ h => score_of_le h le)
    u := hc.u.iso_of_le le }

theorem base_ct (h : Shape k s) (hk : 1 ≤ k) : Continuous s.envBase.uncurry :=
  ((shape_one h hk).smooth.envBase (k := 0)).cd.continuous

/-! ## Secant algebra -/

theorem post_eq (γ : ℕ) (s : Scene) (u u' w : U) (ξ) :
    post γ s u u' w ξ = s.collect w (pulse γ s u u' w) + Signals.alloc ξ := by
  simp only [post, bank, Scene.collect, Signals.alloc, Prod.mk_add_mk, add_zero, sub_zero]

theorem pulse_smul (γ : ℕ) (s : Scene) (u u' w : U) (a : ℝ) :
    pulse γ s u u' (a • w) = a • pulse γ s u u' w := by
  funext t y
  simp only [pulse, j1_smul, Pi.smul_apply, map_smul]

theorem post_smul (γ : ℕ) (s : Scene) (u u' w : U) (ξ) (a : ℝ) :
    post γ s u u' (a • w) (a • ξ) = a • post γ s u u' w ξ := by
  rw [post_eq, post_eq, pulse_smul, s.collect_smul, Signals.alloc_smul, smul_add]

theorem chord_smul (γ : ℕ) (s : Scene) (u : U) (s' : Scene) (u' w : U) (ξ) (a : ℝ) :
    chord γ s u s' u' (a • w) (a • ξ) = a • chord γ s u s' u' w ξ := by
  funext t y
  simp only [chord, j2_smul, post_smul, s.act_smul, Pi.smul_apply, LC.resid_smul,
    map_smul, smul_add]

section
variable [ClipAPI]

theorem listen (hu : u.Class 2 univ) {R : Set (V 4)} :
    (clip γ).ListenOK s u R where
  one _ _ := (hu.of_le (by decide : 1 ≤ 2)).at (mem_univ _)
  cd _ _ := ((ClipAPI.C_cd γ).of_le (by simp)).contDiffAt

theorem pulse_sub (γ : ℕ) (s : Scene) (hu : u.Class 2 univ) (hv : v.Class 2 univ) :
    pulse γ s u v (v-u) = (clip γ).localC s v - (clip γ).localC s u := by
  funext t y
  have e : (v-u).j1 t y = v.j1 t y - u.j1 t y :=
    congrArg Prod.fst (congrFun (hv.j2_sub hu (mem_univ t)) y)
  unfold pulse
  rw [e]
  exact ((link γ s u s v t y).sense γ).symm

theorem signals_change (γ : ℕ) (hs : Shape 1 s) (hu : u.Class 2 univ) (hv : v.Class 2 univ)
    (ξ : Slots ℝ) :
    (clip γ).signals {s with xi := s.xi + ξ} v - (clip γ).signals s u =
      post γ s u v (v-u) ξ := by
  rw [Doctrine.signals_inc, add_sub_right_comm, Doctrine.signals_eq, Doctrine.signals_eq,
    add_sub_add_right_eq_sub, post_eq, pulse_sub _ _ hu hv]
  refine congrArg (· + Signals.alloc ξ) (sub_eq_iff_eq_add.mpr (Signals.at_ext ?_))
  intro n
  let lu : (clip γ).ListenOK s u (s.probe n) := listen hu
  let lv : (clip γ).ListenOK s v (s.probe n) := listen hv
  have cu := lu.localC hs.smooth
  rw [Signals.at_add, ← hs.smooth.collect_add _ lu.one.cont _ cu,
    sub_add_cancel, sub_add_cancel]
  · exact fun z hz => (lv.one.cont z hz).sub (lu.one.cont z hz)
  · exact fun z hz => (lv.localC hs.smooth z hz).sub (cu z hz)

theorem env_change (γ : ℕ) (hs : Shape 1 s) (hu : u.Class 2 univ) (hv : v.Class 2 univ)
    (ξ : Slots ℝ) :
    (clip γ).env {s with xi := s.xi + ξ} v - (clip γ).env s u =
      s.act (post γ s u v (v-u) ξ) := by
  rw [← signals_change γ hs hu hv, s.act_sub]
  exact add_sub_add_left_eq_sub _ _ s.envBase

theorem eval_change (γ : ℕ) (hs : Shape 1 s) (hu : u.Class 2 univ) (hv : v.Class 2 univ)
    (ξ : Slots ℝ) :
    (clip γ).eval {s with xi := s.xi + ξ} v - (clip γ).eval s u =
      chord γ s u {s with xi := s.xi + ξ} v (v-u) ξ := by
  funext t y
  simp only [chord, ← env_change γ hs hu hv, hv.j2_sub hu (mem_univ t)]
  exact (link γ s u {s with xi := s.xi + ξ} v t y).wave γ (v.j2 t y).2

theorem test_iff {x : Cell} {w f : U} (hs : Shape k x.scene) (hk : 1 ≤ k)
    (hu : x.u.Class 2 univ) (hw : w.Class 2 univ) :
    Test γ x f w w ↔ ∀ t, EqOn
      (((clip γ).eval x.scene (x.u + w) - (clip γ).eval x.scene x.u) t)
      (f t) x.shop.out := by
  have h := eval_change γ (shape_one hs hk) hu (hu.add hw) 0
  rw [add_zero, add_sub_cancel_left] at h
  rw [h]
  rfl

end

/-! ## Regularity conversion -/

section
variable {E : Type} [NormedAddCommGroup E]

theorem iso_mem {u : Ground E} {T} (hu : (Iso k T).mem u) {m} (le : m ≤ k) :
    (Iso m T).mem u :=
  hu.imp fun _ h => Iso_of_le h le

theorem iso_cd [NormedSpace ℝ E] [CompleteSpace E] {u : Ground E}
    (hu : (Iso k univ).mem u) {m} (le : m+1 ≤ k) : u.Class m univ :=
  let ⟨_, h⟩ := iso_mem hu le
  Iso_class h isOpen_univ

end

/-! ## Superposition -/

variable {x : Cell} {f g : U}

theorem lin_zero : Lin γ x 0 0 where
  fits := (fitting x.shop).zero_mem.2
  per _ _ := Micro.TPer.zero
  solves t := by rw [Doctrine.deval_zero]; exact fun _ _ => rfl

theorem Lin.add [ClipAPI] (a : Lin γ x f u) (b : Lin γ x g v)
    (hs : Shape 1 x.scene) (hc : x.u.Class 2 univ)
    (hu : u.Class 2 univ) (hv : v.Class 2 univ) :
    Lin γ x (f+g) (u+v) where
  fits := ((fitting x.shop).add_mem ⟨hu, a.fits⟩ ⟨hv, b.fits⟩).2
  per _ ht := (a.per _ ht).add (b.per _ ht)
  solves t := by
    rw [((listen hc).feed hs.smooth).deval_add hs .univ hu hv (mem_univ t)]
    exact fun _ h => congrArg₂ (· + ·) (a.solves t h) (b.solves t h)

theorem Lin.smul (a : Lin γ x f u) (hu : u.Class 2 univ) (r : ℝ) :
    Lin γ x (r • f) (r • u) where
  fits := ((fitting x.shop).smul_mem r ⟨hu, a.fits⟩).2
  per _ ht := (a.per _ ht).const_smul r
  solves t := by
    rw [Doctrine.deval_smul]
    exact fun _ h => congrArg (r • ·) (a.solves t h)

attribute [local irreducible] Nat.sub

theorem inverse_spec [ClipAPI]
    (hs : Shape k x.scene) (hk : 600000 ≤ k) (hc : x.u.Class 2 univ)
    (a : Lin γ x f u) (hu : (Iso (k-500) univ).mem u) :
    Lin γ x f (inverse γ k x f) ∧ (Iso (k-500) univ).mem (inverse γ k x f) := by
  have cd : ∀ {w : U}, (Iso (k-500) univ).mem w → w.Class 2 univ :=
    fun h => iso_cd h (by omega)
  exact chooseLin_spec (R := fun f u => Lin γ x f u ∧ (Iso (k-500) univ).mem u)
    ⟨lin_zero, Iso_valid.zero_mem⟩
    (fun _ _ _ _ a b => ⟨a.1.add b.1 (shape_one hs (by omega)) hc (cd a.2) (cd b.2),
      Iso_valid.add_mem a.2 b.2⟩)
    (fun r _ _ a => ⟨a.1.smul (cd a.2) r, Iso_valid.smul_mem r a.2⟩)
    _ _ ⟨a, hu⟩

/-! ## Translation -/

theorem advance_iso {E : Type} [NormedAddCommGroup E] {w : Ground E} {r}
    (h : Iso k univ w r) (P : ℝ) : Iso k univ (advance P w) r := by
  change Gauge.ofNorm.cube k _ (advance P w).uncurry r
  rw [advance_uncurry]
  exact Gauge.cube_translate (s := {z | z 0 ∈ univ}) h (fun _ _ => trivial)

theorem advance_eval {P} (h : s.Periodic P) (γ : ℕ) (u : U) :
    advance P ((clip γ).eval s u) = (clip γ).eval s (advance P u) := by
  funext t
  have e := h.eval_shift (clip γ) u 1 t
  rw [Int.cast_one, one_mul] at e
  exact e

theorem advance_corr {P} (a : Corr γ x f u) (h : Period P x) (hf : Function.Periodic f P) :
    Corr γ x f (advance P u) where
  fits := h.shop.advance ▸ a.fits.advance (mapsTo_univ ..)
  per _ _ := a.per _ trivial
  solves t := by
    have e : advance P (x.u + u) = x.u + advance P u := by
      change advance P x.u + advance P u = _
      rw [advance_of_periodic h.u]
    rw [← e, ← advance_eval h.scene, ← hf t]
    have g := a.solves (t+P)
    rw [Pi.sub_apply, h.scene.eval _ h.u t] at g
    exact g

end

/-!
# From stability of the secant machine to a nonlinear correction

See Ha4. We work a few dozen derivatives below the high regularity level,
so higher derivatives of the base state can enter lower-order coefficients;
the correction does not need these extra derivatives. Stability gives
answers to the linear secant equation in the *same* class as for its
displacement input. No derivative loss in getting a fixed point.

* Construct the correction; transfer to the selector.
* Estimates, uniqueness at lower levels, retardation and decay.
* Linear solution operator.
-/

open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

open Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro

/-! ## The secant estimate -/

abbrev pitch (k : ℕ) : ℕ := k-40
abbrev order (k : ℕ) : ℕ := k-52
abbrev Tower (k : ℕ) (T : Set ℝ) : Gauge U := Tri (pitch k) (order k) T

structure Rating (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) : Prop where
  level : 500100 ≤ k
  hub : Hub γ P h k
  cold : Cold γ P h (pitch k)
  stable : Stable γ h (pitch k)

/-- A solution to the secant equation with displacement `v`. -/
structure Answer (γ k : ℕ) (x : Cell) (v f w : U) : Prop where
  mem : (Tower k univ).mem w
  fits : x.shop.FitsOn univ w
  test : Test γ x f v w

structure Supply (γ k : ℕ) (P : ℝ) (x : Hy Cell) (v : Hy U) : Prop where
  unique : Ev (∀ f w z, Answer γ k x v f w → Answer γ k x v f z → w = z)
  bound {f w : Hy U} {δ : Hy ℝ} :
    Ev (Answer γ k x v f w) → Ev (f.Per univ) → f ≲g[Iso k univ] δ →
    w ≲g[Tower k univ] δ
  extra : Ev (Equipped γ x) → Ev (x.shop.FitsOn univ v) →
    ∀ {f : Hy U}, Ev (Force x f) → Ev ((Iso k univ).mem f) →
    (∃ w : Hy U, Ev (Answer γ k x v f w)) ∧
    ∀ {w : Hy U}, Ev (Answer γ k x v f w) → Ev (Retarded P f w) ∧
      ∀ δ : Hy ℝ, f ≲g[Iso k univ] δ →
      ∃ c > (0 : ℝ), ∀ a b : Hy ℝ, Ev (∀ t ≥ a, f t = 0) →
        w ≲g[Tower k (Ici b)] (δ * Real.exp (c * (a-b)))

/-- Secant estimate (internal to the proof). -/
class SupplyAPI : Prop where
  supply {γ k : ℕ} {P : ℝ} {h : Cell} {x : Hy Cell} {v : Hy U} :
    Rating γ P h k → Calm P h k x → v ≺₀g[Tower k univ] 1 →
      Supply γ k P x v

variable {γ k : ℕ} {P : ℝ} {h : Cell} {x : Hy Cell}

/-! ## Conversions -/

theorem depth (hk : 500100 ≤ k) : Depth (pitch k) (order k) where
  six := by unfold order; omega
  gap := by exact_mod_cast show order k + 2 ≤ pitch k by unfold order pitch; omega

theorem tower_mem [RegAPI] {u : U} (hk : 500100 ≤ k)
    (hu : (Iso k univ).mem u) (hp : u.Per univ) : (Tower k univ).mem u := by
  obtain ⟨_, _, hm⟩ := Iso_tri (E := G) (pitch k)
  obtain ⟨_, hu⟩ := iso_mem hu (show pitch k+1 ≤ k by unfold pitch; omega)
  exact ⟨_, Tri_of_le (hm hu hp) le_rfl (by unfold order pitch; omega)⟩

theorem tower [RegAPI] (hk : 500100 ≤ k) {v : Hy U}
    (t : v ≺₀g[Iso k univ] 1) (p : Ev (v.Per univ)) : v ≺₀g[Tower k univ] 1 :=
  ((t.iso_of_le (show pitch k+1 ≤ k by unfold pitch; omega)).iso_tri p).tri_of_le
    le_rfl (by unfold order pitch; omega)

theorem spend [RegAPI] (hk : 500100 ≤ k) {v : Hy U} {T : Hy (Set ℝ)} {δ : Hy ℝ}
    {S} [GRel S .base] (t : GBound S (Tower k T) v δ) :
    GBound S (Iso (k-100) T) v δ :=
  (t.tri_of_le (depth hk).gap le_rfl).tri_iso.iso_of_le (by unfold order; omega)

theorem Stable.up {m} (hk : Stable γ h k) (hm : k ≤ m) : Stable γ h m :=
  fun w hw => hk w (hw.imp fun _ g => Wave_of_le g (by exact_mod_cast hm))

section

theorem Hub.down (hh : Hub γ P h k) {m} (le : m ≤ k) : Hub γ P h m :=
  ⟨hh.one, hh.period, shape_le hh.shape le, iso_mem hh.iso le, hh.per, hh.equipped, hh.robust⟩

theorem Working.rate (hk : Working γ P h k) {m} (lo : k-500 ≤ m) (hi : m ≤ k) :
    Rating γ P h m :=
  have h₁ := aux1 hk.level lo (by decide : 500100 + 500 ≤ 600000)
  have h₂ := aux2 lo (by decide : 40 + 500 ≤ 100000)
  ⟨h₁, hk.hub.down hi, hk.cold _ ⟨h₂, (Nat.sub_le ..).trans hi⟩, hk.stable.up h₂⟩
where
  aux1 {k m i j p : ℕ} (_ : i ≤ k) (_ : k-j ≤ m) (_ : p+j ≤ i) : p ≤ m := by omega
  aux2 {k m i j p : ℕ} (_ : k-j ≤ m) (_ : p+j ≤ i) : k-i ≤ m-p := by omega

theorem Working.top (hk : Working γ P h k) : Rating γ P h k :=
  hk.rate (Nat.sub_le ..) le_rfl

theorem Working.lower (hk : Working γ P h k) : Rating γ P h (k-500) :=
  hk.rate le_rfl (Nat.sub_le ..)

end

theorem Calm.iso (s : Calm P h k x) (r : Rating γ P h k) :
    Ev ((Iso k univ).mem x.u) := by
  filter_upwards [s.u.mem] with i hi
  exact sub_add_cancel x.u h.u ▸ Iso_valid.add_mem hi r.hub.iso

abbrev offset (x : Cell) (v : U) : Cell := ⟨x.shop, x.scene, x.u + v⟩

theorem Calm.offset_input (s : Calm P h k x) {v : Hy U} (per : Ev (v.Per univ))
    (tiny : v ≺₀g[Iso k univ] 1) : Calm P h k (offset x v) where
  bend := s.bend
  shape := s.shape
  keys := s.keys
  per := by
    filter_upwards [s.per, per] with i h g
    exact fun t ht => (h _ ht).add (g _ ht)
  sheet := s.sheet
  u := (Iso_valid.evValid.add s.u tiny).congr (.of_forall (sub_add_eq_add_sub ..))

section

variable {x : Cell} {v w f : U}

theorem Corr.offset_eq (a : Corr γ x f w) (b : Corr γ x f v)
    (wa : w.Class 2 univ) (vb : v.Class 2 univ) :
    Corr γ (offset x v) 0 (w - v) where
  fits := ((fitting x.shop).sub_mem ⟨wa, a.fits⟩ ⟨vb, b.fits⟩).2
  per := fun _ ht => (a.per _ ht).sub (b.per _ ht)
  solves := by
    intro t y hy
    simp only [show x.u + v + (w - v) = x.u + w by abel, Pi.sub_apply, Pi.zero_apply]
    exact sub_eq_zero.mpr (sub_left_inj.mp ((a.solves t hy).trans (b.solves t hy).symm))

theorem answer_zero [ClipAPI] :
    Answer γ k x 0 f w ↔ Lin γ x f w ∧ (Tower k univ).mem w := by
  have e : Test γ x f 0 w ↔
      ∀ t, EqOn ((clip γ).deval x.scene x.u w t) (f t) x.shop.out := by
    simp only [Test, add_zero, chord_diag]; rfl
  constructor
  · intro a
    exact ⟨⟨a.fits, a.mem.elim fun _ => Tri_per, e.mp a.test⟩, a.mem⟩
  · rintro ⟨l, m⟩
    exact ⟨m, l.fits, e.mpr l.solves⟩

end

variable {v w f : Hy U}

theorem self [ClipAPI] [RegAPI] (r : Rating γ P h k) (s : Calm P h k x) :
    Ev (∀ w f, (Tower k univ).mem w → (Answer γ k x w f w ↔ Corr γ x f w)) := by
  filter_upwards [s.shape, s.iso r] with i sh hu
  intro w f m
  obtain ⟨_, hw⟩ := m
  have h₁ := r.level
  have e := test_iff (γ := γ) (f := f) sh (by omega) (iso_cd hu (by omega)) ((depth h₁).cd hw)
  exact ⟨fun a => ⟨a.fits, Tri_per hw, e.mp a.test⟩,
    fun c => ⟨⟨_, hw⟩, c.fits, e.mpr c.solves⟩⟩

theorem SupplyAPI.at_zero [SupplyAPI] (r : Rating γ P h k) (s : Calm P h k x) :
    Supply γ k P x 0 := SupplyAPI.supply r s Tri_valid.evValid.zero

/-! ## Uniqueness and bounds -/

variable {δ : Hy ℝ}

section
variable [ClipAPI] [SupplyAPI] [RegAPI]

theorem Rating.control (r : Rating γ P h k) (s : Calm P h k x)
    (corr : Ev (Corr γ x f w)) (tiny : w ≺₀g[Iso k univ] 1)
    (pf : Ev (f.Per univ)) (bf : f ≲g[Iso k univ] δ) :
    w ≲g[Iso (k-100) univ] δ := by
  have t := tower r.level tiny (corr.mono fun c => c.per)
  refine spend r.level ((SupplyAPI.supply r s t).bound ?_ pf bf)
  filter_upwards [self r s, t.mem, corr] with i g m c using (g _ _ m).mpr c

theorem Rating.corr_unique (r : Rating γ P h k) (s : Calm P h k x)
    (a : Ev (Corr γ x f w)) (b : Ev (Corr γ x f v))
    (tiny : w ≺₀g[Iso k univ] 1) (tiny' : v ≺₀g[Iso k univ] 1) :
    Ev (w = v) := by
  have sv := s.offset_input (b.mono fun c => c.per) tiny'
  have dif : Ev (Corr γ (offset x v) 0 (w-v)) := by
    have lo := r.level
    filter_upwards [a, b, tiny.mem, tiny'.mem] with i h g w v
    exact h.offset_eq g (iso_cd w (by omega)) (iso_cd v (by omega))
  have wz := r.control sv dif (Iso_valid.evValid.sub tiny tiny')
    (.of_forall (fun _ _ => TPer.zero))
    (δ := 0) Iso_valid.evValid.zero
  filter_upwards [Iso_valid.evValid.zero_iff.mp wz] with i h
  exact funext fun t => funext fun y =>
    sub_eq_zero.mp (norm_le_zero_iff.mp (Iso_eval h (mem_univ t) y))

theorem Rating.linear (r : Rating γ P h k) (s : Calm P h k x)
    (lin : Ev (Lin γ x f w)) (mem : Ev ((Iso k univ).mem w))
    (pf : Ev (f.Per univ)) (bf : f ≲g[Iso k univ] δ) :
    w ≲g[Iso (k-100) univ] δ := by
  refine spend r.level ((SupplyAPI.at_zero r s).bound ?_ pf bf)
  filter_upwards [lin, mem] with i l m
  exact answer_zero.mpr ⟨l, tower_mem r.level m l.per⟩

theorem Working.inverse_unique (r : Working γ P h k) (s : Calm P h k x)
    (lin : Ev (Lin γ x f w)) (mem : Ev ((Iso (k-500) univ).mem w)) :
    Ev (inverse γ k x f = w) := by
  have sw := SupplyAPI.at_zero r.lower (calm_le s (Nat.sub_le _ _))
  filter_upwards [sw.unique, s.shape, s.iso r.top, lin, mem] with i u sh iso l m
  have hk := r.level
  obtain ⟨l', m'⟩ := inverse_spec sh hk (iso_cd iso (by omega)) l m
  have lo := r.lower.level
  exact u _ _ _ (answer_zero.mpr ⟨l', tower_mem lo m' l'.per⟩)
    (answer_zero.mpr ⟨l, tower_mem lo m l.per⟩)

theorem Working.inverts (r : Working γ P h k) (s : Lit γ P h k x)
    (hf : Ev (Force x f)) (bf : f ≲g[Iso k univ] δ) :
    Ev (Lin γ x f (inverse γ k x f)) ∧ inverse γ k x f ≲g[Iso (k-100) univ] δ := by
  have g := SupplyAPI.at_zero r.top s.calm
  obtain ⟨w, a⟩ := (g.extra s.equipped (.of_forall (fitting _).zero_mem.2) hf bf.mem).1
  have bw := spend r.top.level (g.bound a (hf.mono fun h => h.per) bf)
  have lin := a.mono fun h => (answer_zero.mp h).1
  have e := r.inverse_unique s.calm lin (bw.iso_of_le (Nat.sub_le_sub_left (by decide) k)).mem
  refine ⟨?_, bw.congr (e.mono fun h => h.symm)⟩
  filter_upwards [e, lin] with i e l
  rwa [e]

end

/-! ## Radius and existence -/

theorem tiny_iff {r : Hy ℝ} : r ≺₀[Budget.base] 1 ↔ Near (𝓝 0) r :=
  Budget.little_base.trans (little_iff_isLittleO.trans (Asymptotics.isLittleO_one_iff ℝ))

theorem tiny_split {r : Hy ℝ} (hr : r ≺₀[Budget.base] 1) :
    ∃ R : Hy ℝ, Ev (0 ≤ R) ∧ R ≺₀[Budget.base] 1 ∧ r ≺₀[Budget.base] R := by
  let R : Hy ℝ := Real.sqrt |r|
  have h : R ≺₀[Budget.base] 1 := by
    rw [tiny_iff, Near]
    simpa using (tiny_iff.mp hr).tendsto.abs.sqrt
  refine ⟨@R, .of_forall (Real.sqrt_nonneg _), h, ?_⟩
  refine GRel.pre (Budget.bound_base.mpr (.of_abs_le ?_)) (GRel.scale h R)
  exact .of_forall (by simp [R, Real.mul_self_sqrt])

/-- Solve on the compact ball using the secant estimate. -/
theorem Rating.exists_corr [SupplyAPI] [RegAPI] [ClipAPI] [ParaExtraAPI]
    (r : Rating γ P h k) (s : Lit γ P h k x) (hf : SmallForce k x f) :
    ∃ w : Hy U, Ev (Corr γ x f w) ∧ w ≺₀g[Tower k univ] 1 := by
  obtain ⟨δ, bf, tiny⟩ := hf.tiny
  obtain ⟨R, hR, hR₁, hδ⟩ := tiny_split tiny
  let K : Hy (Set U) := arena x.shop (pitch k) (order k) R
  have hex : Ev (∀ v ∈ K, ∃! w, w ∈ K ∧ Test γ x f v w) := by
    refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
    have g := SupplyAPI.supply r s.calm (v := v) ⟨@R, hv.mono (fun h => h.1), hR₁⟩
    obtain ⟨w, hw⟩ := (g.extra s.equipped (hv.mono fun h => h.2) hf.force hf.tiny.mem).1
    have bw := (g.bound hw (hf.force.mono fun h => h.per) (.of_ball bf)).trans_rel hδ
    have e := Tri_valid.evValid.little_iff.mp bw 1 (by norm_num)
    filter_upwards [hw, g.unique, e, hR] with i a u e hR
    rw [abs_of_nonneg hR, one_mul] at e
    exact ⟨w, ⟨⟨e, a.fits⟩, a.test⟩, fun z hz => u _ _ _
      ⟨⟨_, hz.1.1⟩, hz.1.2, hz.2⟩ a⟩
  have ex : Ev (∃ w ∈ K, Corr γ x f w) := by
    filter_upwards [hex, s.calm.shape, s.calm.iso r, s.equipped, hR, self r s.calm] with
      i e sh m eq rpos g
    have hk := r.level
    obtain ⟨w, hw, t⟩ := (depth hk).fix sh (base_ct sh (by omega)) (iso_mem m (by omega))
      eq.good.out.torOpen.isOpen rpos e
    exact ⟨w, hw, (g _ _ ⟨_, hw.1⟩).mp ⟨⟨_, hw.1⟩, hw.2, t⟩⟩
  obtain ⟨w, hw⟩ := ev_exists.mp ex
  exact ⟨w, hw.mono (fun h => h.2), R, hw.mono (fun h => h.1.1), hR₁⟩

/-! ## The chosen solution -/

/-- Local uniqueness + small solution imply agreement with a selector by
minimum gauge. -/
theorem select_small {A B : Type} [Nonempty A] [AddCommGroup B] [Module ℝ B]
    (Q : Hy (A → Prop)) (g : Gauge B) (hg : g.Valid) (F : Hy (A → B))
    {z : Hy A} (hz : Ev (Q z)) (tiny : F z ≺₀g[g] 1)
    (u : ∀ y : Hy A, Ev (Q y) → F y ≺₀g[g] 1 → Ev (y = z)) :
    Ev ((Classical.epsilon fun y =>
      Q y ∧ ∀ a r, Q a → g (F a) r → g (F y) r) = z) := by
  obtain ⟨r, b, t⟩ := tiny
  have u' : Ev (∀ y, Q y → g (F y) r → y = z) :=
    ev_forall.mpr fun y => ev_imp.mpr fun h => ev_imp.mpr fun c => u y h ⟨r, c, t⟩
  filter_upwards [u', hz, b] with i h q b
  have e : ∃ y, Q y ∧ ∀ a s, Q a → g (F a) s → g (F y) s := by
    refine ⟨z, q, fun a s qa c => ?_⟩
    rcases le_total r s with l|l
    · exact hg.mono b l
    · rwa [← h _ qa (hg.mono c l)]
  exact h _ (Classical.epsilon_spec e).1 ((Classical.epsilon_spec e).2 _ _ q b)

theorem tiny_exp (c : ℝ) (hc : 0 < c) {a b : Hy ℝ}
    (h : Near Filter.atTop (b-a)) :
    Real.exp (c * (a-b)) ≺₀[Budget.base] 1 := by
  have m := Filter.tendsto_neg_atTop_atBot.comp (h.tendsto.const_mul_atTop hc)
  rw [tiny_iff]
  simpa only [← mul_neg, neg_sub, Function.comp_def, Near] using
    Real.tendsto_exp_atBot.comp m

variable [SupplyAPI] [RegAPI] [ClipAPI]

theorem Rating.period (r : Rating γ P h k) (s : Calm P h k x)
    (corr : Ev (Corr γ x f w)) (tiny : w ≺₀g[Iso k univ] 1) :
    Ev (Period P x → Function.Periodic f P → Function.Periodic w P) := by
  refine ev_imp.mpr fun hp => ev_imp.mpr fun hf => ?_
  have c : Ev (Corr γ x f (fun t => w (t+P))) := by
    filter_upwards [corr, hp, hf] with i c p f using advance_corr c p f
  have e := r.corr_unique s c corr (tiny.map (.of_forall (fun _ h => advance_iso h P))) tiny
  exact e.mono fun h => congrFun h

theorem Working.well (r : Working γ P h k) (s : Lit γ P h k x) (hf : SmallForce k x f)
    (corr : Ev (Corr γ x f w)) (tiny : w ≺₀g[Tower k univ] 1) :
    SolvesWell γ P k x f w := by
  have tw := spend r.top.level tiny
  have low := tw.iso_of_le (Nat.sub_le_sub_left (by decide : 100 ≤ 500) k)
  have s' := calm_le s.calm (Nat.sub_le k 500)
  have a : Ev (Answer γ k x w f w) := by
    filter_upwards [self r.top s.calm, tiny.mem, corr] with i e m c using (e _ _ m).mpr c
  have g := SupplyAPI.supply r.top s.calm tiny
  obtain ⟨re, dc⟩ := (g.extra s.equipped (corr.mono fun c => c.fits) hf.force hf.tiny.mem).2 a
  refine {
    corr := corr
    tiny := tw
    bound := fun _ b => spend r.top.level (g.bound a (hf.force.mono fun h => h.per) b)
    period := r.lower.period s' corr low
    unique := fun _ c t => r.lower.corr_unique s' corr c low t
    retarded := re
    decay := fun δ h => ?decay
    decays := ?decays
  }
  case decay =>
    obtain ⟨c, hc, d⟩ := dc δ h
    exact ⟨c, hc, fun a b g => spend r.top.level (d a b g)⟩
  case decays =>
    intro δ a b h g lim
    obtain ⟨c, hc, d⟩ := dc δ h
    refine (spend r.top.level (d a b g)).trans_rel ?_
    simpa only [mul_one] using GRel.mul_right (.refl δ) (tiny_exp c hc lim)

theorem Working.solves [ParaExtraAPI]
    (r : Working γ P h k) (s : Lit γ P h k x) (hf : SmallForce k x f) :
    SolvesWell γ P k x f (solve γ k x f) := by
  obtain ⟨w, corr, tiny⟩ := r.top.exists_corr s hf
  have h := r.well s hf corr tiny
  have e : Ev (solve γ k x f = w) :=
    select_small (Corr γ x f) _ Iso_valid (fun v => v) corr
      (h.tiny.iso_of_le (Nat.sub_le_sub_left (by decide) k))
      (fun _ c t => (h.unique _ c t).mono fun e => e.symm)
  refine r.well s hf ?_ (tiny.congr (e.mono fun g => g.symm))
  filter_upwards [corr, e] with i c e
  rwa [e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor
