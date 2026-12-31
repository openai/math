module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.CableAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Paladin
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.RetardedGlass
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Crystal.Shade
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Crystal

open scoped Names

open_stabilization_methods

/-!
# Phase-shift certificate for a continuation chamber

On strict active sites the result follows from the WKB expansion.
To get the certificate up to and including the outer edge without
an extension hypothesis on representatives, we use an arbitrarily
small dilation (pull back the phase, carrier etc., but not the
equation coefficients).

## How the long-lane phase argument works

Guide to `Phase`, particularly the extension for paper IV. There's just
one parametrix, for local, slab and chamber applications. Each has its
own packaging of the region, exponential weight, and any boundaries. In
particular the chamber has an outflow case and an inflow (support)
case. The field can be followed a very long time in this estimate. See
IV L3, Hm, Hn4.

* Interface and constants: `API`, especially `Theory.repair`.
* Arena (periodic version), slab and retarded estimates via repair:
  `Tiling`, `Solver`, `Slabs`; applied in `Retarded`.
* Placement: `Glazier` (WKB evaluation identities); here (`Crystal`)
  for the `Deck` chamber. In particular:
  * Only an approximate eikonal is needed: the parametrix uses a
    slightly tuned principal symbol making the phase exactly optical.
  * We can use age-truncated lanes with gently deteriorating geometry.
    On such a lane, J = Jacobian of time and ray labels. Use the rows
    of S = H J⁻ᵀ as vector fields for estimating derivatives. They
    approximately commute with X, the normalized ray vector (because
    they commute with the one from the given layout, and X is close
    with derivatives). Weight squares additionally by exp(-δ age +
    log |det J|), which supplies damping and pays for divergence.
    Thus we can go very far without expensive exponential-in-time
    constants, even if the pointwise deformation of rays isn't small.
    See `API` (`Lease`), `Latitude`, `Bearing`, `Shade`.
* Parametrix proof through `Horizon`; we explain below.

As in the manuscript:

1. Start with a baseline response u (for a different, mild operator).
   The key term to fix is the difference in potentials acting on u,
   essentially K D μ(u). Here K is the large frequency scale, and
   packet amplitude is small. u itself has only a weighted L² bound
   through one derivative, plus its wave operator is under control.
2. Mollify u at scale K⁻¹, retaining the wave bound and support (we
   use spatial kernels with a bias, `Kernel`). Given a carrier B (angle
   derivative of the packet profile) with ∂B ≈ K D ∂φ, use this
   regularized input to choose a phase shift Y, so YB will cancel
   the potential difference up to small error. Indeed B is already
   an approximate solution. Thus we want 2 G(dφ,dY) = -μ(u_moll)
   on the packet (G is the tuned symbol); see `Horizon`, `Engine`.
3. Y is therefore given by a transport equation along X ∥ G dφ,
   with zero bottom data. We have an H¹ bound on the forcing; the
   main issue is that applying the operator to YB differentiates Y
   *twice*. We need a gain for G : ∂²Y (colon denotes contraction),
   to avoid paying K for the highest derivative. As in L3, we use
   angular ellipticity. The implementation differs: use local currents,
   as in the code for V, which we adapt here to very long lanes.

How we get the gain (suppress moderate costs, powers of H = K^0.00001):

* `Matrix`, `Pilot`, `Motion`. First, use the stretched-frame energy
  bound above for the transport equation, obtaining Y through first
  derivatives, and second derivatives with loss K. This also works
  with an additional large damping. Away from the packet we can
  already include such a damping; we can also extend X maintaining
  outflow, before solving the equation.
* `Flash`. First get the gain for the version V of the phase shift
  with additional large damping. Transport Z = G : ∂²V. This needs
  wave (not full Hessian) control of the forcing. The commutation also
  gives some second derivatives on the RHS; here the tensor of
  coefficients is the Lie derivative of G, sending dφ to a multiple
  of X (differentiate G dφ ∝ X along X and use the eikonal equation).
  So up to terms involving ∂²V contracted with X, which were already
  controlled by the basic bound and equation, we get only angular
  components of the Hessian.
* To control angular Hessian by Z, use a current containing a Hessian
  minor identity: see `Characteristic.weave`, and end of `Motion`.
  Choose a transversal covector n, project by Q along X to ker n and
  put L = Qᵀ (∂²V) Q, C = P L P for P the Euclidean projection to
  the annihilator of dφ. Then
    G : C² = (G : L) tr C + minors.
  Here C kills dφ and X, so the LHS is coercive on C. G : L differs
  from Z only by already-controlled terms, and the minors can be
  written as a divergence up to lower order. Moreover we can take
  n adapted to boundaries, getting good boundary control in the
  divergence argument (`Safe`). Thus the transport bound on Z closes,
  using the extra damping for absorption. All this works localized
  (`taper`).
* `Pulse`. Transport ∂²(Y−V) in the moving frame. Project to the
  moving angular plane. This estimate closes by itself because
  having a factor dφ is preserved in the Hessian transport, and the
  source (extra damping times angular part of ∂²V) is now under
  control. No ∂²(forcing) is used. This is how we make the gain last
  for a very long time.
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open _root_.Filter _root_.Set Branching.Ultra SmoothBranching.Ultra Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Glazier
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {d : Deck} {q b N : ℕ} {s : Scale} {ξ : Hy Dial} {u : Hy Next.State}
  {x : Hy Sp}

section

variable (h : d.Firm q b)
include h

lemma high_level : 100 ≤ q := le_trans (by decide) h.large
lemma high_far : W ≤ b := le_trans (by decide) (h.large.trans h.levels)

open Branching.Ground SmoothBranching.Ground

lemma ref_cd : d.u.Class 6 univ :=
  let ⟨_,w⟩ := h.ext.iso
  Iso_class (Iso_of_le w (le_trans (by decide) (high_level h))) isOpen_univ

lemma ref_jet (x : Hy Sp) : JetAt .base 6 1 d.u.uncurry x := by
  obtain ⟨C,w⟩ := h.ext.iso
  have f : d.u ≲g[Iso (6+1) univ] 1 :=
    ⟨C,.of_forall (Iso_of_le w (le_trans (by decide) (high_level h))),by ugrow []⟩
  exact f.iso_univ_jet x

lemma env_diff [CableAPI] (k : d.Forecast W ξ u) (x : Hy Sp) :
    ‖(d.env ξ u).uncurry x - (d.env d.ξ d.u).uncurry x‖ ≺ 1 := by
  obtain ⟨a,cd,ad⟩ := k.close.dial
  obtain ⟨b,cu,bu⟩ := k.close.state
  let δ : Hy ℝ := |a| + |b|
  have tiny : δ ≺ 1 := by unfold δ; ugrow [ad,bu]
  have cl : Ev ((u-d.u).Class 1 univ) := k.ext.mono fun m =>
    let ⟨_,w⟩ := m.iso
    (Iso_class (Iso_of_le w (by decide)) isOpen_univ).sub ((ref_cd h).of_le (by decide))
  have small : JB d.active 1 δ (u-d.u).uncurry := fun _ _ =>
    GBound.iso_jet_class ⟨b,cu,by unfold δ; ugrow []⟩ (.of_forall .univ) cl (.of_forall trivial)
  have base : JB d.active 1 1 d.u.uncurry :=
    fun _ _ => (ref_jet h _).of_le (filter_all _ => by decide)
  have current : JB d.active 1 1 u.uncurry :=
    fun y hy => recover (small y hy) (base y hy) tiny
  have quiet : d.Quiet δ (u-d.u) :=
    .inl fun y hy => Budget.bound_base.mp (small y hy).val
  have est := h.cable.lip base current quiet (ξ := d.ξ) (η := ξ)
    ⟨a,cd,by unfold δ; ugrow []⟩ x (.of_forall trivial)
  exact (Budget.bound_base.mp est.val).trans_strict tiny

end

def epoch (P : ℝ) (m : ℤ) (y : Sp) := y + m • tx P (0 : V 3)

lemma epoch_sp (P : ℝ) (m : ℤ) (y : Sp) : sp (epoch P m y) = sp y := by
  change sp y + m • sp (tx P (0 : V 3)) = _
  rw [sp_tx, smul_zero, add_zero]

lemma periodize {P R : ℝ} (p : 0 < P) (y : Sp) (h : outer y ≤ R) :
    ∃ m, epoch P m y ∈ cylinder R 0 P := by
  obtain ⟨m,b⟩ := (existsUnique_add_zsmul_mem_Ico p (y 0) 0).exists
  rw [zero_add] at b
  exact ⟨m, Ico_subset_Icc_self b, by simpa only [outer, epoch_sp]⟩

structure Echo (d : Deck) (x : Hy Sp) (y : Sp) : Prop where
  mem : y ∈ closure d.active
  near : ∃ m : Hy ℤ, Near (𝓝 y) (epoch d.P m x)

lemma echo (h : d.Firm q b) (hx : Ev (x ∈ d.active)) : ∃ y, Echo d x y := by
  obtain ⟨m,e⟩ := ev_exists.mp (hx.mono fun hz =>
    periodize (one_pos.trans_le h.period) _ (le_of_lt hz.1))
  obtain ⟨y,-,n⟩ := compact_cylinder.exists_near e
  refine ⟨y,n.closed isClosed_closure (hx.mono fun hz => subset_closure ⟨?_,?_⟩),m,n⟩
  · show rad (sp _) < _
    rw [epoch_sp]
    exact hz.1
  · rw [epoch,h.echo.zsmul]
    exact hz.2

variable {y : Sp}

lemma un_periodic {P : ℝ} {F : Type} {f : Ground F}
    (p : Function.Periodic f P) : Function.Periodic f.uncurry (tx P 0) :=
  fun z => by
    show f (z 0 + P) (sp z + sp (tx P (0 : V 3))) = _
    rw [p, sp_tx, add_zero]
    rfl

namespace Echo

variable (e : Echo d x y)
include e

lemma map {F : Type} [TopologicalSpace F] {f : Sp → F}
    (per : Function.Periodic f (tx d.P 0)) (c : ContinuousAt f y) :
    Near (𝓝 (f y)) (f x) :=
  let ⟨_,n⟩ := e.near
  (n.map c).congr (.of_forall (per.zsmul _ _))

lemma jet {n : ℕ} {f : Sp → ℝ} (per : Function.Periodic f (tx d.P 0))
    (c : ContDiffAt ℝ n f y) : JetAt .base n 1 f x := by
  obtain ⟨m,n⟩ := e.near
  have z := n.congr (filter_all _ => add_comm x _)
  exact (JetAt.comp_add_left _ (.of_near c z)).congr (filter_all _ =>
    .of_forall fun w => by beta_reduce; rw [add_comm _ w, per.zsmul])

variable (h : d.Firm q b)
include h

lemma slope {f : Sp → ℝ} (per : Function.Periodic f (tx d.P 0))
    (c : ContDiffAt ℝ q f y) : Near (𝓝 (grad f y)) (grad f x) := by
  have l : (1 : ℕ∞ω)+1 ≤ q :=
    le_trans (by decide) (Nat.cast_le.mpr (high_level h))
  refine e.map (fun z => ?_) (c.grad l).continuousAt
  funext i
  rw [grad, grad, pd, pd, ← fderiv_comp_add_right, funext per]

lemma ref : Near (𝓝 (d.u.uncurry y)) (d.u.uncurry x) :=
  e.map (un_periodic h.base_per) ((ref_cd h).at trivial).continuousAt

lemma param [CableAPI] (k : d.Forecast W ξ u) :
    ‖(d.env ξ u).uncurry x‖ ≲ 1 := by
  have p := h.cable.env_per h.valid (fun _ _ => un_periodic h.base_per _)
  have n := e.map (un_periodic p) (h.cable.env_profile ..).cd.continuous.continuousAt
  exact near_bdd (near_replace n ((transfer_bound (.refl _)
    (.of_forall (norm_sub_rev ..))).trans_strict (env_diff h k x)))

end Echo

lemma lin_eq [Ha.ClipAPI] {η : Dial} {v : Next.State} (sf : Ha.Safe d.γ (v.uncurry y)) :
    (d.lc η v).uncurry y =
      Reduced.form.lin ((d.env η v).uncurry y, j2 v.uncurry y) := by
  show (Ha.clip _).form.lin ((d.env _ _).uncurry y, v.j2.uncurry y) = _
  rw [Ground.uncurry_j2]
  exact Ha.ClipAPI.lin_eq sf

/-! ## Strict sites -/

lemma height (h : d.Firm q b) : Continuous d.h := by
  simpa only [Ground.uncurry_curry] using h.height.cd.continuous

lemma open_active (h : d.Firm q b) : IsOpen d.active :=
  (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const).inter
    (isOpen_lt continuous_const (height h))

structure Site (d : Deck) (q b N : ℕ) (s : Scale) (ξ : Hy Dial) (u : Hy Next.State)
    (r : Hy Rep) (x : Hy Sp) (y : Sp) : Prop where
  firm : d.Firm q b
  forecast : d.Forecast W ξ u
  current : d.Current ξ u
  cert : d.PortalRep s ξ u r N
  active : Ev (x ∈ d.active)
  echo : Echo d x y

variable {r : Hy Rep}

local notation "Msk" => mask d N s
local notation "Z" => glass r s.K Msk
local notation "P" => Ground.uncurry (d.lc ξ u)
local notation "Env" => Ground.uncurry (d.env ξ u)

namespace Site

variable (h : Site d q b N s ξ u r x y)
include h

lemma slow : JetAt .base 6 (small s) (r.g-d.u.uncurry) x :=
  h.cert.slow _ h.active

lemma window : Window d N s x :=
  ⟨h.cert.road,h.cert.large,open_active h.firm,h.active⟩

lemma lane (c : Ev ((Z).r x < 5)) : Lane d N s x := h.window.lane c

lemma g : JetAt .base 6 1 r.g x := recover h.slow (ref_jet h.firm x) small_negl

lemma g_limit : Near (𝓝 (d.u.uncurry y)) (r.g x) :=
  near_replace (h.echo.ref h.firm) (diff_value h.slow small_negl)

lemma slow_pair : Pair (small s) x d.u.uncurry x r.g :=
  .from_error ((ref_jet h.firm x).cd.mono fun c => c.differentiableAt (by decide))
    (h.slow.of_le (filter_all _ => by decide))

variable [Ha.ClipAPI]

lemma good : Reduced.Good (d.u.uncurry y) := Ha.ClipAPI.safe_good (h.firm.safe _ h.echo.mem)

variable [CableAPI]

lemma paint : Glazier.Paint s Env u.uncurry r P x where
  g := h.g.of_le (filter_all _ => by decide)
  warm := ⟨_,h.good,h.g_limit⟩
  param := h.echo.param h.firm h.forecast
  lin_eq := filter_all _ => lin_eq ((¡h.current.safe) _ (subset_closure ¡h.active))
  eval := h.cert.eval _ h.active

lemma backdrop_gap :
    ‖(backdrop r Env x).c - (d.refLC.uncurry x).c‖ ≺ 1 := by
  have diff := diff_jet (h.slow.of_le (filter_all _ => by decide))
    ((ref_jet h.firm x).of_le (filter_all _ => by decide)).cd
  have j : ‖j2 r.g x - j2 d.u.uncurry x‖ ≺ 1 := by
    exact (transfer_bound diff (.of_forall (norm_sub_rev ..))).trans_strict small_negl
  refine Bound.trans_strict (transfer_bound (.refl _) ?_)
    (h.paint.placid.near_c (env_diff h.firm h.forecast x) j)
  filter_upwards [h.active] with i m
  rw [Deck.refLC, lin_eq (h.firm.safe _ (subset_closure m))]
  rfl

end Site

lemma link {E : Type} [NormedAddCommGroup E] {a b c : Hy E}
    (h : ‖a-b‖ ≺ 1) (g : ‖b-c‖ ≺ 1) : ‖a-c‖ ≺ 1 := by
  vgrow [h,g,show Ev (a-c = a-b+(b-c)) from .of_forall (sub_add_sub_cancel ..).symm]

def Quiet (x : Sp) (f : Carrier) := ∀ᶠ z in 𝓝 x, ∀ t, f (z,t) = 0

lemma Quiet.deriv {x : Sp} {f : Carrier} (h : Quiet x f) : Quiet x (dTheta f) := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y e t
  have eq : f =ᶠ[𝓝 (y,t)] 0 :=
    (continuous_fst.continuousAt.eventually e).mono fun z g => g z.2
  rw [dTheta,eq.fderiv_eq]
  simp

structure Dark (r : Rep) (K : ℝ) (m : Scalar) (x : Sp) : Prop where
  eval : r.eval K =ᶠ[𝓝 x] r.g
  B : (glass r K m).B =ᶠ[𝓝 x] 0
  D : (glass r K m).D =ᶠ[𝓝 x] 0

lemma dark {r : Rep} {x : Sp} (h : Quiet x r.amp) (K : ℝ) (m : Scalar) :
    Dark r K m x where
  eval := h.mono fun y g => by
    show r.g y + K⁻¹ • r.amp (y,_) = _
    rw [g,smul_zero,add_zero]
  B := h.deriv.mono fun _ g => g _
  D := h.deriv.deriv.mono fun _ g => g _

namespace Site

variable (h : Site d q b N s ξ u r x y)
include h

section
variable (c : Ev ((glass r s.K (mask d N s)).r x < 5))
include c

lemma wave : JetAt .base 7 (small s) (r.φ-d.beam.φ) x :=
  (h.cert.lane _ (h.lane c).access).1

lemma amp : JetAt .base 3 (small s) r.amp (angleAt r s.K x) :=
  ((h.cert.lane _ (h.lane c).access).2.2 _).1

lemma phase : JetAt .base 7 (rate s) r.φ x :=
  (((h.wave c).mono (by ugrow [small_negl (s := s),rates s])).add
    (h.lane c).phase).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma slope_pair : Pair (small s) x (grad d.beam.φ) x (grad r.φ) := by
  have p : JetAt .base 1 (rate s) (grad d.beam.φ) x :=
    jet_grad ((h.lane c).phase.of_le (filter_all _ => by decide))
  refine .from_error (p.cd.mono fun a => a.differentiableAt (by decide))
    ((jet_grad ((h.wave c).of_le (filter_all _ => by decide))).congr ?_)
  filter_upwards [(h.lane c).phase.cd,(h.phase c).cd] with i a b
  filter_upwards [a.eventually (by decide),b.eventually (by decide)] with z a b
  funext j
  exact (pd_sub (i := j) (b.differentiableAt (by decide)) (a.differentiableAt (by decide))).symm

/-- Also have the bounded curvature hypothesis on shrinking side. -/
lemma west (l : d.rate ≤ 0) :
    JetAt .base 7 1 r.φ x ∧ (1 ≲ ‖waveVec r x‖) := by
  have w := h.firm.west_valid l
  have pf := w.cd_φ _ h.echo.mem
  have j : JetAt .base 7 1 d.beam.φ x :=
    (h.echo.jet w.per_φ pf).of_le (.of_forall (le_trans (by decide) (high_level h.firm)))
  have n := h.echo.map w.per_ρ (w.cd_ρ _ h.echo.mem).continuousAt
  have b : d.beam.ρ y ≤ 3 := n.closed isClosed_Iic ((h.lane c).region.mono (·.2.1))
  have o := w.rays _ h.echo.mem (b.trans_lt (by norm_num))
  have g := near_replace (h.echo.slope h.firm w.per_φ pf)
    ((h.slope_pair c).val.trans_strict small_negl)
  exact ⟨recover (h.wave c) j small_negl,near_nonzero (g.map continuous_sp.continuousAt)
    (null_sp_ne ((symb_eq ..).symm.trans o.null) (left_ne_zero_of_mul o.flight.ne'))⟩

variable [Ha.ClipAPI]

lemma guide : Guide s d.u.uncurry (grad d.beam.φ) x :=
  (h.lane c).guide ⟨_,h.good,h.echo.ref h.firm⟩
    ((ref_jet h.firm x).of_le (filter_all _ => by decide))

lemma ink [CableAPI] : Ink s Env u.uncurry r P x False where
  toPaint := h.paint
  cdg := h.g.cd
  cdφ := (h.phase c).cd
  phase := (h.phase c).of_le (filter_all _ => by decide)
  amp := h.amp c
  del := angle_error (((h.cert.lane _ (h.lane c).access).2.2 _).2)
  eik := (h.cert.lane _ (h.lane c).access).2.1
  nz := ((h.guide c).tracking h.slow_pair (h.slope_pair c)).1
  curvature := False.elim

end

lemma off : Ev (1 < Msk x → Dark r s.K Msk x) := by
  filter_upwards [h.active,h.window.mask_jet.cd,h.cert.support,
    (wide s h.cert.large).1] with i m c support l o
  apply dark
  filter_upwards [(open_active h.firm).eventually_mem m,c.continuousAt.eventually
    (lt_mem_nhds o)] with z a b
  apply support z a
  by_contra! w
  change 1 < shade d (span N s) z at b
  rw [shade_zero l w.1 w.2] at b
  norm_num at b

variable [Ha.ClipAPI] [CableAPI] [Reduced.ReducedAPI]

lemma power_gap :
    Power s P Z x ∧ ‖(P x).c - (Z).spike s.K x - (d.refLC.uncurry x).c‖ ≺ 1 := by
  suffices both : Power s P Z x ∧ ‖(P x).c - (Z).spike s.K x - (backdrop r Env x).c‖ ≺ 1 from
    ⟨both.1,link both.2 h.backdrop_gap⟩
  by_cases l : Ev ((Z).r x < 5)
  · exact ⟨(h.ink l).power _ (h.off.mono fun e b =>
      ⟨(e b).B.eq_of_nhds,(e b).D.eq_of_nhds⟩),(h.ink l).gap _⟩
  have o := ev_imp.mp h.off (
    (ev_not.mpr l).mono fun j => lt_of_lt_of_le (by norm_num) (not_lt.mp j))
  have gap := h.paint.bare
    (filter_all _ => (¡h.paint.g.cd).congr_of_eventuallyEq (¡o).eval)
    (by ugrow [show Ev (‖j2 (r.eval s.K) x - j2 r.g x‖ = 0) from
          o.mono fun e => by rw [j2_congr e.eval, sub_self,norm_zero]])
  have c : ‖(backdrop r Env x).c‖ ≲ 1 := h.paint.placid.c
  refine ⟨Paste.zero_power (o.mono Dark.B) (o.mono Dark.D) (by vgrow! [gap,c]),
    Bound.trans_strict (transfer_bound (.refl _) ?_) gap⟩
  exact o.mono fun e => by rw [Paste.zero_spike e.D.eq_of_nhds,sub_zero]

end Site

/-! ## Dilation -/

def cost (i : Fin 4) : ℝ := if i = 0 then 0 else 1

def crop (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Fin 4 → E) →L[ℝ] (Fin 4 → E) :=
  ContinuousLinearMap.pi fun i => cost i • ContinuousLinearMap.proj i

def cut (e : ℝ) : Sp →L[ℝ] Sp :=
  ContinuousLinearMap.id .. - e • crop ℝ

def factor (e : ℝ) (i : Fin 4) := 1 - e * cost i

lemma cut_apply (e : ℝ) (x : Sp) (i : Fin 4) :
    cut e x i = factor e i * x i := by
  show x i - e * (cost i * x i) = _
  rw [factor, sub_mul, one_mul, mul_assoc]

lemma cut_sp (e : ℝ) (x : Sp) : sp (cut e x) = (1-e) • sp x := by
  ext i
  simpa [sp,factor,cost] using cut_apply e x i.succ

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pd_cut {e : ℝ} {x : Sp} {f : Sp → E} (c : DifferentiableAt ℝ f (cut e x))
    (i : Fin 4) :
    pd i (f ∘ cut e) x = factor e i • pd i f (cut e x) := by
  have w : cut e (Pi.single i 1) = factor e i • Pi.single i 1 := by
    ext j
    rw [cut_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : j = i
    · rw [h]
    · simp [Pi.single_eq_of_ne h]
  rw [pd,pd,fderiv_comp x c (cut e).differentiableAt, (cut e).fderiv,
    ContinuousLinearMap.comp_apply,w,map_smul]

lemma grad_cut {e : ℝ} {x : Sp} {f : Sp → E} (c : DifferentiableAt ℝ f (cut e x)) :
    grad (f ∘ cut e) x = grad f (cut e x) - e • crop E (grad f (cut e x)) := by
  funext i
  change pd i (f ∘ cut e) x = pd i f (cut e x) - e • (cost i • pd i f (cut e x))
  rw [pd_cut c, factor, sub_smul, one_smul, mul_smul]

lemma hess_cut {e : ℝ} {x : Sp} {f : Sp → E} (c : ContDiffAt ℝ 2 f (cut e x)) (i j : Fin 4) :
    hess (f ∘ cut e) x i j = (factor e j * factor e i) • hess f (cut e x) i j := by
  have eq : pd j (f ∘ cut e) =ᶠ[𝓝 x] factor e j • (pd j f ∘ cut e) :=
    ((cut e).continuous.continuousAt.eventually (c.eventually (by decide))).mono
      fun _ g => pd_cut (g.differentiableAt (by decide)) j
  have d := (c.pd j (m := 1) (by decide)).differentiableAt one_ne_zero
  rw [hess,hess,eq.pd_eq,pd_const_smul,pd_cut d,mul_smul]

variable {e : Hy ℝ} {f : Hy (Sp → E)}

lemma grad_delta (c : Ev (ContDiffAt ℝ 2 f (cut e x))) :
    ‖grad (f ∘ cut e) x - grad f (cut e x)‖ ≲ e * ‖grad f (cut e x)‖ := by
  apply transfer_norm (g := -(e • crop E (grad f (cut e x)))) (by vgrow [])
  exact c.mono fun h => by rw [grad_cut (h.differentiableAt (by decide)),sub_sub_cancel_left]

lemma factor_delta (b : e ≲ 1) (i j : Fin 4) :
    factor e j * factor e i - 1 ≲ e := by
  have eq : Ev (factor e j * factor e i - 1 =
      e * (e * cost j * cost i - cost i - cost j)) :=
    filter_all _ => by unfold factor; ring
  ugrow [eq,b]

lemma hess_delta (c : Ev (ContDiffAt ℝ 2 f (cut e x))) (b : e ≲ 1) :
    ‖hess (f ∘ cut e) x - hess f (cut e x)‖ ≲ e * ‖hess f (cut e x)‖ := by
  refine Core.pi_est fun i => Core.pi_est fun j => ?_
  refine transfer_norm (g := (factor e j * factor e i - 1) • hess f (cut e x) i j)
    (by vgrow [factor_delta b i j]) ?_
  exact c.mono fun g => by rw [sub_smul,one_smul,← hess_cut g]; rfl

lemma jet_delta (c : Ev (ContDiffAt ℝ 2 f (cut e x))) (b : e ≲ 1) :
    ‖j2 (f ∘ cut e) x - j2 f (cut e x)‖ ≲ e * ‖j2 f (cut e x)‖ := by
  refine pair_est (pair_est ?_ ((grad_delta c).trans ?_)) ((hess_delta c b).trans ?_)
  · show ‖f (cut e x) - f (cut e x)‖ ≲ _
    simp only [sub_self,norm_zero]
    exact .zero
  · unfold j2 j1; vgrow []
  · unfold j2; vgrow []

end

variable {e : Hy ℝ}

lemma cut_error : ‖1 - cut e‖ ≲ e := by
  change ‖1 - (1 - e • crop ℝ)‖ ≲ e
  simp only [sub_sub_cancel]
  vgrow []

lemma slope_cut {f : Hy (Sp → ℝ)} {M : Hy ℝ}
    (b : ‖cut e‖ ≲ 1) (a : JetAt .base 2 M f (cut e x)) :
    Pair (M*e) (cut e x) (grad f) x (grad (f ∘ cut e)) := by
  have j := jet_grad a
  have k := pull_jet b j
  apply ((pull_pair j).mono (by ugrow [cut_error (e := e)])).trans
  refine .from_error (k.cd.mono fun h => h.differentiableAt (by decide))
    ((((k.map (crop ℝ)).const_smul (c := e) (B := e)
      (by ugrow [])).neg.mono (by ugrow [])).congr ?_)
  exact a.cd.mono fun c => ((cut e).continuous.continuousAt.eventually
    (c.eventually (by decide))).mono fun y d => by
      dsimp
      rw [grad_cut (d.differentiableAt (by decide)),sub_sub_cancel_left]

def pull (e : ℝ) (z : Glass SymIx) : Glass SymIx where
  r := z.r ∘ cut e
  φ := z.φ ∘ cut e
  g := z.g ∘ cut e
  μ := z.μ ∘ cut e
  B := z.B ∘ cut e
  D := z.D ∘ cut e

def cross (w : Mat 4 4 × Sp × Sp) :=
  bil w.1 (crop ℝ w.2.1) w.2.2 + bil w.1 w.2.1 (crop ℝ w.2.1)

lemma cross_cd : ContDiff ℝ 1 cross :=
  let t := (crop ℝ).contDiff.comp contDiff_snd.fst
  (t.dotProduct (contDiff_fst.matrix_mulVec contDiff_snd.snd)).add
    (contDiff_snd.fst.dotProduct (contDiff_fst.matrix_mulVec t))

lemma eik_eq {e : ℝ} {x : Sp} {z : Glass SymIx}
    (c : DifferentiableAt ℝ z.φ (cut e x)) :
    (pull e z).eik x = z.eik (cut e x) - e • cross
      (z.g (cut e x), grad z.φ (cut e x), grad (z.φ ∘ cut e) x) := by
  change bil (z.g _) (grad (z.φ ∘ cut e) x) (grad (z.φ ∘ cut e) x) =
    bil (z.g _) (grad z.φ _) (grad z.φ _) - _
  simp only [cross,grad_cut c,bil_sub_left,bil_sub_right,bil_smul_left,bil_smul_right,
    smul_eq_mul]
  ring

lemma cross_hom (r : ℝ) (v : Mat 4 4 × Sp × Sp) : cross (r • v) = r^3 • cross v := by
  simp only [cross,bil,Prod.smul_fst,Prod.smul_snd,map_smul, Matrix.smul_mulVec,
    Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

lemma eik_pull {z : Hy (Glass SymIx)} (b : ‖cut e‖ ≲ 1) (l : e ≲ dust s)
    (g : JetAt .base 1 1 z.g (cut e x)) (j : JetAt .base 2 (rate s) z.φ (cut e x))
    (t : JetAt .base 1 (dust s) z.eik (cut e x)) :
    JetAt .base 1 (H s / s.K) (pull e z).eik x := by
  have w := homo_cost 3 cross_hom cross_cd
    (((pull_jet b g).mono (Budget.bound_base.mpr (rates s).1)).prodMk
      ((pull_jet b (jet_grad j)).prodMk (jet_grad (pull_jet b j)))) rate_pos
  have budget : (dust s ≲ H s / s.K) ∧ (dust s * rate s ^ 3 ≲ H s / s.K) := by
    unfold dust rate H
    ugrow [s.K_pos,s.K_sub]
  refine (((pull_jet b t).mono (Budget.bound_base.mpr budget.1)).sub
    ((w.const_smul (Budget.bound_base.mpr l)).mono (by ugrow [budget]))).congr ?_
  exact j.cd.mono fun c =>
    ((cut e).continuous.continuousAt.eventually (c.eventually (by decide))).mono
      fun _ h => eik_eq (h.differentiableAt (by decide))

def mismatch (K : ℝ) (z : Glass SymIx) (x : Sp) :=
  grad z.B x - K • (fun i => grad z.φ x i • z.D x)

lemma mismatch_eq {e : ℝ} {x : Sp} {z : Glass SymIx}
    (f : DifferentiableAt ℝ z.φ (cut e x)) (g : DifferentiableAt ℝ z.B (cut e x)) (K : ℝ) :
    mismatch K (pull e z) x =
      mismatch K z (cut e x) - e • crop _ (mismatch K z (cut e x)) := by
  funext i
  change pd i (z.B ∘ cut e) x - K • pd i (z.φ ∘ cut e) x • z.D (cut e x) =
    mismatch K z (cut e x) i - e • cost i • mismatch K z (cut e x) i
  rw [pd_cut f,pd_cut g,smul_eq_mul,mul_smul,smul_comm K,← smul_sub,
    factor,sub_smul,one_smul,mul_smul]
  rfl

lemma resid_both (a b : Hy (LC SymIx ℝ)) (g h : Hy (Jet2 (Ten ℝ))) :
    ‖a.resid g‖ ≲ ‖b.resid h‖ + ‖a-b‖ * ‖h‖ + ‖a‖ * ‖g-h‖ := by
  have eq : Ev (a.resid g = b.resid h + (a-b).resid h + a.resid (g-h)) := by
    apply Ev.of_forall
    intro i
    change LC.residL _ _ a g = LC.residL _ _ b h +
      LC.residL _ _ (a-b) h + LC.residL _ _ a (g-h)
    rw [map_sub,map_sub,sub_apply]
    abel
  vgrow [eq,resid_bound (a-b) h,resid_bound a (g-h)]

lemma resid_move {a b : Hy (LC SymIx ℝ)} {g h : Hy (Jet2 (Ten ℝ))}
    (m : ‖b.resid h‖ ≲ small s) (j : ‖h‖ ≲ s.K^3 * small s)
    (t : ‖g-h‖ ≲ e * ‖h‖) (cost : e * ‖a‖ ≲ dust s) (d : ‖a-b‖ ≲ dust s) :
    ‖a.resid g‖ ≲ small s := by
  apply (resid_both a b g h).trans
  ugrow [m,j,t,cost,d,show s.K^3 * dust s ≲ 1 by unfold dust; ugrow [rates s]]

structure Edge (d : Deck) (q b N : ℕ) (s : Scale) (ξ : Hy Dial) (u : Hy Next.State)
    (r : Hy Rep) (x : Hy Sp) (y : Sp) (e : Hy ℝ) : Prop
    extends Site d q b N s ξ u r (cut e x) y where
  surface : d.Surface ξ u
  tiny : e ≲ dust s
  size : e * ‖(d.lc ξ u).uncurry x‖ ≲ dust s
  delta : ‖(d.lc ξ u).uncurry x - (d.lc ξ u).uncurry (cut e x)‖ ≲ dust s
  delta_ref : ‖(d.refLC.uncurry x).c - (d.refLC.uncurry (cut e x)).c‖ ≲ dust s

local notation "Z'" => pull e Z
local notation "x'" => cut e x

namespace Edge

variable (h : Edge d q b N s ξ u r x y e)
include h

lemma little : e ≺ 1 := h.tiny.trans_strict dust_negl

lemma cost : e ≲ 1 := by ugrow [h.little]

lemma norm_cut : ‖cut e‖ ≲ 1 := by unfold cut; vgrow [h.cost]

lemma west (c : Ev ((Z').r x < 5)) (l : d.rate ≤ 0) :
    JetAt .base 2 1 (Z').φ x ∧ 1 ≲ ‖(Z').k x‖ := by
  obtain ⟨j,n⟩ := h.toSite.west c l
  have t : JetAt .base 2 1 r.φ x' := j.of_le (filter_all _ => by decide)
  have f : Ev ((Z').k x = (1-e) • waveVec r x') := by
    filter_upwards [t.cd] with i a
    funext k
    change pd k.succ (r.φ ∘ cut e) x = (1-e) • pd k.succ r.φ x'
    rw [pd_cut (a.differentiableAt (by decide))]
    simp [factor,Crystal.cost]
  exact ⟨pull_jet h.norm_cut t, by vgrow [f,n,h.little]⟩

variable [Ha.ClipAPI]

lemma travel (c : Ev ((Z').r x < 5)) :
    (1 ≲ H s * ‖(Z').k x‖) ∧
    ∀ ε : ℝ, ε < pace N / 8 →
      Lease s (temper (H s) (pace N) (d.beam.age ∘ cut e) (J d N ∘ cut e)) (ray Z') ε x := by
  have err := cut_error.trans h.tiny
  have diff : Pair (small s) x' d.u.uncurry x (r.g ∘ cut e) :=
    h.toSite.slow_pair.trans ((pull_pair (h.toSite.g.of_le
      (filter_all _ => by decide))).mono (by ugrow [err,budget s]))
  have shift : Pair (small s) x' (grad d.beam.φ) x (grad (Z').φ) :=
    (h.toSite.slope_pair c).trans ((slope_cut h.norm_cut
      ((h.toSite.phase c).of_le (filter_all _ => by decide))).mono
        (by ugrow [h.tiny,budget s]))
  obtain ⟨nz,pair,j⟩ := (h.toSite.guide c).tracking diff shift
  have lane := h.toSite.lane c
  have exact_ray := lane.exact_ray fun z a => Ha.ClipAPI.safe_good
    (h.firm.safe z (subset_closure a))
  exact ⟨nz,fun ε w => lease lane.compass h.norm_cut err j pair
    (filter_all _ => (¡exact_ray).2 (¡pair.df)) (exact_ray.mono And.left) w⟩

variable [CableAPI]

lemma close (c : Ev ((Z').r x < 5)) :
    ‖(Z').g x - (P x).a‖ ≲ H s / s.K := by
  have a : ‖(P x-P x').1‖ ≲ dust s := by vgrow [h.delta]
  have old : ‖(Z').g x - (P x').a‖ ≲ H s / s.K := (h.toSite.ink c).close
  have eq : Ev ((Z').g x - (P x).a = ((Z').g x - (P x').a) - (P x-P x').1) :=
    .of_forall (sub_sub_sub_cancel_right ..).symm
  unfold dust at a
  vgrow [eq,a,old,rates s]

lemma beam {strict : Prop} (g : strict → d.rate ≤ 0) (c : Ev ((Z').r x < 5)) :
    Beam s (P x).a Z' x strict := by
  have i := h.toSite.ink c
  have b := i.beam Msk
  have l : 1 ≲ H s := by ugrow [rates s]
  have j : JetAt .base 2 1 (Z).g x' := i.matrix
  have k := pull_jet h.norm_cut j
  refine ⟨?_,?_,?_,?_,grad_of_jet (k.of_le (filter_all _ => by decide)),
    (j2_of_jet k).trans l,?_, b.good,h.close c,?_,?_,
    fun a y z _ _ => let w := h.west c (g a); angular_regular w.1 w.2 y z⟩
  · exact b.cdφ.mono fun f => f.comp x (cut e).contDiff.contDiffAt
  · exact b.cdg.mono fun f => f.comp x (cut e).contDiff.contDiffAt
  · exact b.cdμ.mono fun f => f.comp x (cut e).contDiff.contDiffAt
  · have f : JetAt .base 3 (rate s) (Z').φ x := pull_jet h.norm_cut i.phase
    exact (j2_of_jet (jet_grad f)).trans (by ugrow [rates s])
  · exact (j2_of_jet (pull_jet h.norm_cut (i.mu_jet Msk))).trans (rates s).2.1
  · exact j1_of_jet (eik_pull h.norm_cut h.tiny (j.of_le (filter_all _ => by decide))
      (i.phase.of_le (filter_all _ => by decide)) (i.eik_jet Msk))
  · exact (h.travel c).1

variable [Reduced.ReducedAPI]

lemma gap : ‖(P x).c - (Z').spike s.K x - (d.refLC.uncurry x).c‖ ≺ 1 := by
  have g : ‖(P x').c - (Z').spike s.K x - (d.refLC.uncurry x').c‖ ≺ 1 :=
    h.toSite.power_gap.2
  refine link ?_ (link g ?_)
  · have a : ‖(P x-P x').2.2‖ ≲ dust s := by vgrow [h.delta]
    exact (transfer_norm a (.of_forall (sub_sub_sub_cancel_right ..))).trans_strict dust_negl
  · exact (transfer_bound h.delta_ref (.of_forall (norm_sub_rev ..))).trans_strict dust_negl

lemma mismatch_bound (c : Ev ((Z').r x < 5)) : ‖mismatch s.K Z' x‖ ≲ small s := by
  have m := h.toSite.power_gap.1
  have eq : Ev (mismatch s.K Z' x =
      mismatch s.K Z x' - e • crop _ (mismatch s.K Z x')) :=
    filter_all _ => mismatch_eq ((¡(h.toSite.phase c).cd).differentiableAt (by decide))
      ((¡m.cd).differentiableAt (by decide)) _
  vgrow [eq,show ‖mismatch s.K Z x'‖ ≲ small s from m.error,h.cost]

lemma wave (c : Ev ((Z').r x < 5)) : ‖wc P (Z').B x‖ ≲ small s := by
  have m := h.toSite.power_gap.1
  have old := m.wave
  unfold wc at *
  have j : ‖j2 (Z).B x'‖ ≲ s.K^3 * small s :=
    carrier_top (h.toSite.amp c) ((h.toSite.phase c).of_le (filter_all _ => by decide)) _
  change ‖(P x).resid (j2 ((Z).B ∘ cut e) x)‖ ≲ _
  exact resid_move old j (jet_delta m.cd h.cost) h.size h.delta

lemma lit {strict : Prop} (g : strict → d.rate ≤ 0) : Lit s P Z' x strict := by
  have a : JetAt .base 6 (H s) (Z').r x :=
    pull_jet h.norm_cut h.toSite.window.mask_jet
  refine ⟨h.surface.substrate _,⟨a.cd,
    j2_of_jet (a.of_le (filter_all _ => by decide)),h.beam g⟩,?_⟩
  have b : ‖(P x).c - (Z').spike s.K x‖ ≲ 1 := by vgrow! [h.gap,h.surface.cost x]
  by_cases l : Ev ((Z').r x < 5)
  · have m := h.toSite.power_gap.1
    exact ⟨m.cd.mono (fun c => c.comp x (cut e).contDiff.contDiffAt),
      m.cont.mono (fun c => c.comp (cut e).continuous.continuousAt),
      m.support,m.B,m.D,h.wave l,h.mismatch_bound l,b⟩
  have o := ev_imp.mp h.toSite.off ((ev_not.mpr l).mono fun j =>
    lt_of_lt_of_le (by norm_num : (1:ℝ) < 5) (not_lt.mp j))
  have dz : Ev ((Z').D =ᶠ[𝓝 x] 0) :=
    o.mono fun t => (cut e).continuous.continuousAt.eventually t.D
  exact Paste.zero_power
    (o.mono fun t => (cut e).continuous.continuousAt.eventually t.B)
    dz (transfer_norm b (dz.mono fun t => by rw [Paste.zero_spike t.eq_of_nhds,sub_zero]))

end Edge

/-! ## Uniform choices -/

lemma cut_epoch (m : ℤ) (p e : ℝ) (x : Sp) :
    cut e (epoch p m x) = epoch p m (cut e x) := by
  have time : cut e (tx p (0 : V 3)) = tx p 0 := by
    ext i
    rw [cut_apply]
    cases i using Fin.cases <;> simp [factor,cost]
  rw [epoch,epoch,map_add,map_zsmul,time]

lemma uniform_move {F : Type} [NormedAddCommGroup F]
    {f : Sp → F} (c : Continuous f)
    {p R r : ℝ} (pos : 0 < p) (per : Function.Periodic f (tx p 0)) (l : 0 < r) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x, outer x ≤ R →
      ‖f x - f (cut e x)‖ < r ∧ e * ‖f x‖ < r := by
  have b : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x ∈ cylinder R 0 p,
      ‖f x - f (cut e x)‖ < r ∧ e * ‖f x‖ < r := by
    apply compact_cylinder.eventually_forall_of_forall_eventually
    intro x _
    have t : Continuous fun z : ℝ × Sp => cut z.1 z.2 :=
      continuous_snd.sub (continuous_fst.smul ((crop ℝ).continuous.comp continuous_snd))
    have s := (c.comp continuous_snd).sub (c.comp t)
    exact (s.norm.continuousAt.eventually (gt_mem_nhds (by simpa [cut]))).and
      ((continuous_fst.mul (c.comp continuous_snd).norm).continuousAt.eventually
        (gt_mem_nhds (by simpa)))
  filter_upwards [b] with e b x h
  obtain ⟨m,k⟩ := periodize pos _ h
  have a := b _ k
  rwa [cut_epoch,epoch,epoch,per.zsmul,per.zsmul] at a

def zone (d : Deck) (x : Sp) := outer x ≤ d.R ∧ -1 ≤ d.h x

lemma replacement (f g : Coeff SymIx) {p : Sp}
    (h : Function.Periodic (fun x => ((f x).a, (f x).b, (g x).c)) p) :
    Function.Periodic (fun x => (g x).c) p :=
  fun x => by have t := congrArg (fun z => z.2.2) (h x); exact t
variable [Ha.ClipAPI] [CableAPI]

lemma ref_cont (h : d.Firm q b) : Continuous (fun x => (d.refLC.uncurry x).c) := by
  have j : Continuous d.u.j2.uncurry := by
    rw [Ground.uncurry_j2]
    exact continuous_iff_continuousAt.mpr fun _ =>
      (j2_cd (m := 0) ((ref_cd h).at trivial) (by decide)).continuousAt
  have c : Continuous d.refLC.uncurry := (Ha.ClipAPI.lin_cd d.γ).continuous.comp
    ((h.cable.env_profile d.ξ d.u).cd.continuous.prodMk j)
  exact c.snd.snd

lemma pick (h : d.Firm q b) {v : Next.State} {η : Dial}
    (c : Continuous (d.lc η v).uncurry)
    (raw : d.Service (d.raw η v)) (mild : d.Service (d.mild η v)) {r : ℝ} (l : 0 < r) :
    ∃ e, (0 < e ∧ e < r) ∧ ∀ x, zone d x → cut e x ∈ d.active ∧
      ‖(d.lc η v).uncurry x - (d.lc η v).uncurry (cut e x)‖ < r ∧
      e * ‖(d.lc η v).uncurry x‖ < r ∧
      ‖(d.refLC.uncurry x).c - (d.refLC.uncurry (cut e x)).c‖ < r := by
  have p := one_pos.trans_le h.period
  have per : Function.Periodic (fun x => (d.refLC.uncurry x).c) (tx d.P 0) :=
    replacement (d.lc η v).uncurry d.refLC.uncurry (by have t := un_periodic mild.periodic.lc; exact t)
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [gt_mem_nhds l, gt_mem_nhds zero_lt_one,
    uniform_move (R := d.R) (height h) p h.echo zero_lt_one,
    uniform_move (R := d.R) c p (un_periodic raw.periodic.lc) l,
    uniform_move (R := d.R) (ref_cont h) p per l] with e t w H C D ep
  change 0 < e at ep
  refine ⟨⟨ep,t⟩,fun x ⟨xr,xh⟩ => ⟨⟨?_,?_⟩,(C x xr).1,(C x xr).2,(D x xr).1⟩⟩
  · show rad (sp (cut e x)) < d.R
    rw [cut_sp,rad_smul,abs_of_pos (sub_pos.mpr w)]
    exact (mul_le_mul_of_nonneg_left xr (sub_pos.mpr w).le).trans_lt
      (mul_lt_of_lt_one_left (by linarith [h.radius.1]) (by linarith))
  · have : d.h x - d.h (cut e x) < 1 := lt_of_le_of_lt (le_abs_self _) (H x xr).1
    linarith [h.deep]

lemma setup [PaladinAPI] (h : d.Firm q b) (k : d.Forecast W ξ u) (p : d.Portal s ξ u) :
    d.Surface ξ u ∧ ∃ (r : Hy Rep) (e : Hy ℝ) (n : ℕ), W ≤ n ∧
      ∀ x : Hy Sp, Ev (zone d x) → ∃ y, Edge d q b n s ξ u r x y e := by
  have ballast := PaladinAPI.ballast h le_rfl (high_far h) k
  obtain ⟨r,n,hp⟩ := p
  have pos : Ev (0 < dust s) := by unfold dust; ugrow [s.K_pos]
  have cd : Ev (Continuous P) := by
    have a := ev_forall.mpr fun x => (ballast.surface.substrate x).cd
    exact a.mono fun f => continuous_iff_continuousAt.mpr fun x => (f x).continuousAt
  obtain ⟨e,w⟩ := ev_exists.mp (filter_all _ =>
    pick h ¡cd ¡ballast.raw ¡ballast.mild ¡pos)
  refine ⟨ballast.surface,r,e,n,hp.large,?_⟩
  intro x z
  have g := (w.and z).mono fun a => a.1.2 x a.2
  have m := g.mono And.left
  obtain ⟨y,n⟩ := echo h m
  exact ⟨y,⟨h,k,ballast.current,hp,m,n⟩,ballast.surface,
    .of_le (w.mono fun a => a.1.1.le) (w.mono fun a => a.1.2.le),
    .of_le (w.mono fun a => mul_nonneg a.1.1.le (norm_nonneg _)) (g.mono fun a => a.2.2.1.le),
    .of_le (.of_forall (norm_nonneg _)) (g.mono fun a => a.2.1.le),
    .of_le (.of_forall (norm_nonneg _)) (g.mono fun a => a.2.2.2.le)⟩

theorem crystal [PaladinAPI] [Reduced.ReducedAPI] (h : d.Firm q b)
    (k : d.Forecast W ξ u) (p : d.Portal s ξ u) :
    ∃ z t, d.Crystal s ξ u z t := by
  obtain ⟨surface,r,e,n,large,w⟩ := setup h k p
  refine ⟨pull e (glass r s.K (mask d n s)),pace n / 8,
    div_pos (pace_pos large) (by norm_num), fun {a b ε} lt low => ?_,
    fun west x m => let ⟨_,edge⟩ := w x m; edge.lit (fun _ => west),
    fun x m => let ⟨_,edge⟩ := w x m; edge.gap⟩
  obtain ⟨δ,l,g⟩ := surface.outside
  have radius : d.R ∈ Ioo 0 (2/5) :=
    ⟨lt_of_lt_of_le (by norm_num) h.radius.1, h.radius.2.trans_lt (by norm_num)⟩
  have m (x : Hy Sp) (a : Ev (x ∈ active d.R a (b+1) d.h)) :
      Ev (zone d x) := a.mono fun b => ⟨b.1.2,b.2⟩
  exact ⟨radius,lt, (fun x _ => surface.rim x),
    (fun x a => surface.inside x (a.mono fun b => ⟨b.1.2,b.2⟩)),
    ⟨δ,l,fun x a => g x (a.mono fun b => ⟨b.2,b.1.2⟩)⟩,
    (fun x a => let ⟨_,edge⟩ := w x (m x a); edge.lit False.elim),
    ⟨temper (H s) (pace n) (d.beam.age ∘ cut e) (J d n ∘ cut e),
      fun x a =>
        let ⟨_,edge⟩ := w x (m x (a.mono And.left))
        (edge.travel (a.mono And.right)).2 ε low⟩⟩

public theorem chamberAPI [PaladinAPI] [Reduced.ReducedAPI] : ChamberAPI :=
  ⟨crystal⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Phase.Crystal.chamberAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Crystal
