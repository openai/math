module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Wizard.Work.Core
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.MoldStencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateCausal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStepDomain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Wizard.Work

open scoped Names

open_stabilization_methods

/-!
# Reverse switching and the shrinking deck

For WKB continuation on the shrinking side, we take the
annulus from the rim of a mold cap to **beyond** the usual
chamber edge. We thus need to transport some properties
back from the expanding field, here at the level of
reference solution and columns.

This file constructs the deck and columns and proves the
geometric properties, jet estimates, equations,
lifetime and stability.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.World

variable {θ : Turf} {s : Run θ} {m : Wedge.Mold} {b : Beam}
variable {k : ℕ} {x y : Sp}

/-! ## The reverse formula and its linearization -/

local notation "G" => Ten ℝ

section
variable {q : G}

lemma pass_diff (h : Portal y q) : DifferentiableAt ℝ (pass y) q :=
  (h.pass_cd.differentiableAt (by decide)).comp q
    ((differentiableAt_const y).prodMk differentiableAt_id)

lemma repass_diff (h : RePortal y q) : DifferentiableAt ℝ (repass y) q :=
  (h.repass_cd.differentiableAt (by decide)).comp q
    ((differentiableAt_const y).prodMk differentiableAt_id)

lemma d_back_forward (h : Portal y q) (δ : G) :
    fderiv ℝ (repass y) (pass y q) (fderiv ℝ (pass y) q δ) = δ := by
  have germ : repass y ∘ pass y =ᶠ[𝓝 q] id :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually).mono
      fun _ hz => hz.repass_pass
  change ((fderiv ℝ (repass y) (pass y q)).comp (fderiv ℝ (pass y) q)) δ = δ
  rw [← fderiv_comp _ (repass_diff h.rePortal_pass) (pass_diff h),
    germ.fderiv_eq, fderiv_id]
  rfl

lemma d_forward_back (h : RePortal y q) (δ : G) :
    fderiv ℝ (pass y) (repass y q) (fderiv ℝ (repass y) q δ) = δ := by
  have germ : pass y ∘ repass y =ᶠ[𝓝 q] id :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually).mono
      fun _ hz => hz.pass_repass
  change ((fderiv ℝ (pass y) (repass y q)).comp (fderiv ℝ (repass y) q)) δ = δ
  rw [← fderiv_comp _ (pass_diff h.portal_repass) (repass_diff h),
    germ.fderiv_eq, fderiv_id]
  rfl

end

def coeff (s : Run θ) (x : Sp) : G →L[ℝ] G :=
  fderiv ℝ (repass (switchI x)) (s.v.uncurry (switchI x))

def dback (s : Run θ) (v : State) (x : Sp) : G :=
  coeff s x (v.uncurry (switchI x))

lemma switchI_cd : ContDiffAt ℝ k switchI x :=
  (contDiff_switchI.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

section

variable (h : Start s m)

include h

lemma back_echo : Function.Periodic (back s) (tx s.P 0) := by
  intro x
  rw [back, back, repass_congr (y := switchI x) (by simp [sp_add, sp_switchI])]
  exact congrArg _ (echoedI h.per_v x)

lemma coeff_echo : Function.Periodic (coeff s) (tx s.P 0) := by
  intro x
  rw [coeff, coeff, repass_congr (y := switchI x) (by simp [sp_add, sp_switchI])]
  exact congrArg _ (echoedI h.per_v x)

lemma dback_echo {v : State} (hv : Function.Periodic v s.P) :
    Function.Periodic (dback s v) (tx s.P 0) := by
  intro x
  rw [dback, dback, coeff_echo h]
  exact congrArg _ (echoedI hv x)

variable (hk : k + 1 ≤ Q θ) (r : RePortal (switchI x) (s.v.uncurry (switchI x)))

include hk r

lemma back_cd : ContDiffAt ℝ k (back s) x :=
  (r.repass_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp x
    (g := fun z : Sp × G => repass z.1 z.2)
    (f := fun y => (switchI y, (s.v.uncurry ∘ switchI) y))
    (switchI_cd.prodMk ((h.cd_v hk).contDiffAt.comp x switchI_cd))

lemma coeff_cd : ContDiffAt ℝ k (coeff s) x :=
  (r.repass_cd.fderiv (f := repass) (h.cd_v hk).contDiffAt
    (WithTop.coe_le_coe.mpr (le_top (a := (k:ℕ∞)+1)))).comp x switchI_cd

end

/-! ## Returning column and field

Use the shrinking expressions strictly under `0.133` and
expand from the other side (via the reverse formula) on
and beyond that edge. They match in the overlap by the
pairing and variation hypotheses.

This is before cutting off (`hem`, only for the field) or
extending to the torus (also only for the field: column
data are tested locally). -/

def ret (s : Run θ) (x : Sp) : G :=
  if rad (sp x) < 0.133 then s.u.uncurry x else back s x

/-- Use the west column inside, and the pulled-back expanding column outside. -/
public def returnCol (s : Run θ) : Album θ →ₗ[ℝ] State where
  toFun a := Ground.curry fun x =>
    if rad (sp x) < 0.133 then a.band.u.uncurry x else dback s a.v x
  map_add' a b := by
    funext t x
    simp only [map_add, Pi.add_apply, Ground.curry]
    split
    · rfl
    · exact map_add _ _ _
  map_smul' r a := by
    funext t x
    simp only [map_smul, Pi.smul_apply, Ground.curry, RingHom.id_apply]
    split
    · rfl
    · exact (coeff s (tx t x)).map_smul r (a.v.uncurry _)

variable {a : Album θ}

lemma returnCol_apply (s : Run θ) (a : Album θ) (x : Sp) :
    (returnCol s a).uncurry x =
      if rad (sp x) < 0.133 then a.band.u.uncurry x else dback s a.v x :=
  by simp [returnCol]

lemma returnCol_in (s : Run θ) (a : Album θ) (hx : rad (sp x) < 0.133) :
    (returnCol s a).uncurry =ᶠ[𝓝 x] a.band.u.uncurry :=
  (rad_sp.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy =>
    (returnCol_apply ..).trans (ite_eq_left hy)

/-- Page equations (no need for estimates here). -/
structure Line (s : Run θ) (a : Album θ) : Prop where
  cd : ContDiff ℝ 3 a.v.uncurry
  west : ∀ t, ∀ x ∈ ki, s.setup.shrink.dF s.u a.band.u t x = 0
  east : Variation s.east s.xi s.cap s.u s.v a.band.u a.v a.xi

lemma Page.lines (h : Start s m) {a : Hy (Album θ)} (p : Page s a) :
    Ev (Line s a) := by
  obtain ⟨_, hv, _⟩ := p.v
  filter_upwards [hv, p.west, p.east] with _ hv hw he
  exact ⟨iso_cd (k := 3) ⟨_, hv⟩ ((by decide : 3+1 ≤ 100*W).trans h.large), hw, he⟩

section

variable (h : Start s m)

include h

lemma ret_echo : Function.Periodic (ret s) (tx s.P 0) := by
  intro x
  simp only [ret, sp_add, sp_tx, add_zero, echo_uncurry h.per_u _, back_echo h _]

lemma returnCol_echo (ha : Echo s a) :
    Function.Periodic (returnCol s a).uncurry (tx s.P 0) := by
  intro x
  rw [returnCol_apply, returnCol_apply, sp_add, sp_tx, add_zero, echo_uncurry ha.1,
    dback_echo h ha.2]

lemma back_rim (hx : rad (sp x) ∈ Icc 0.123 0.133) :
    back s x = s.u.uncurry x := by
  rw [back, h.repass (by rwa [radF_switchI (belt hx)]), switchF_switchI (belt hx)]

lemma ret_in (hx : rad (sp x) ≤ 0.133) :
    ret s x = s.u.uncurry x := by
  rw [ret]
  split
  · rfl
  · exact back_rim h ⟨by linarith, hx⟩

lemma ret_out (hx : 0.123 ≤ rad (sp x)) :
    ret s x = back s x := by
  rw [ret]
  split
  · exact (back_rim h ⟨hx, by linarith⟩).symm
  · rfl

lemma Line.rim (l : Line s a) (hy : radF (sp y) ∈ Icc 0.123 0.133) :
    fderiv ℝ (repass y) (s.v.uncurry y) (a.v.uncurry y) =
      a.band.u.uncurry (switchF y) := by
  conv_lhs =>
    arg 2
    rw [Ground.uncurry, l.east.rim _ _ hy, dAcross, tx_sp]
  rw [h.rim hy, d_back_forward (h.forward hy)]

lemma Line.returnCol_out (l : Line s a) (hx : 0.123 ≤ rad (sp x)) :
    (returnCol s a).uncurry x = dback s a.v x := by
  rw [returnCol_apply]
  split
  · rename_i hh
    have hy : rad (sp x) ∈ Icc 0.123 0.133 := ⟨hx, hh.le⟩
    rw [dback, coeff, l.rim h (by rwa [radF_switchI (belt hy)]), switchF_switchI (belt hy)]
  · rfl

lemma Line.germ (l : Line s a) (hx : 0.123 < rad (sp x)) :
    (returnCol s a).uncurry =ᶠ[𝓝 x] dback s a.v :=
  (rad_sp.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => l.returnCol_out h hy.le

end

/-! ## The deck

Take an edge slightly outside the shrinking chamber; there is
still a margin, for the equation transfer and for extension with
regularity.
-/

def blank (s : Run θ) : Setup :=
  ⟨s.setup.span, 0, 0, 0, s.setup.localS, 0, 0, 0, 0, 0, 0⟩

def level (θ : Turf) := 2 * fuel (West.target θ)

def rimHeight (m : Wedge.Mold) (x : Sp) := 3 * m.f x

/-- Radius choice and overlap margin. -/
structure ReturnBand (s : Run θ) (R ε : ℝ) : Prop where
  radius : R ∈ Ioo 0.133 0.134
  high : R < 0.133 + ε
  small : ε < 0.001
  gates {y : Sp} (hy : radF (sp y) ∈ Icc 0.123 (0.133 + ε)) : Gates s ε y
  settings {y : Sp} (hy : radF (sp y) ∈ Icc 0.123 (0.133 + ε)) :
    s.east.localS.uncurry y = pullS (jacmat switchF y) (hess switchF y)
      (s.setup.localS.uncurry (switchF y))

def raw (s : Run θ) (d : Deck) (x : Sp) : G := d.hem x • ret s x

structure WestDeck (s : Run θ) (m : Wedge.Mold) (b : Beam) (d : Deck) (ε : ℝ) : Prop where
  start : Start s m
  band : ReturnBand s d.R ε
  depth : d.depth = 2
  period : d.P = s.P
  setup : d.setup = blank s
  beam : d.beam = b
  rate : d.rate = -1
  dial : d.ξ = 0
  height : WestHeight d s.P (rimHeight m)
  dressed : Dressed d s.P (level θ) (raw s d)

def layer (d : Deck) : Set Sp := {x | rad (sp x) ≤ d.R ∧ -d.depth ≤ d.h x}

def Clipped (d : Deck) := ∀ x ∈ layer d, Safe d.γ (d.u.uncurry x)

variable {d : Deck} {R ε : ℝ}

lemma Start.band (h : Start s m) : ∃ R ε, ReturnBand s R ε := by
  obtain ⟨a, ap, ha⟩ := h.cipher.compatible
  have l := Ioo_mem_nhdsGT (lt_min (by norm_num : (0:ℝ) < 0.001) ap)
  obtain ⟨ε, hg, hp, hmin⟩ := ((h.margin.filter_mono nhdsWithin_le_nhds).and l).exists
  obtain ⟨hs, he⟩ := lt_min_iff.mp hmin
  refine ⟨0.133 + ε/2, ε, ⟨⟨by linarith, by linarith⟩, by linarith, hs,
    fun hy => hg _ ⟨by linarith [hy.1], hy.2⟩,
    fun hy => ha _ ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩⟩

lemma ReturnBand.belt (w : ReturnBand s R ε) :
    Icc 0.123 (0.133 + ε) ⊆ {r | OnBelt r} :=
  Icc_subset_Ioo (by norm_num) (by linarith [w.small])

lemma ReturnBand.on_belt (w : ReturnBand s R ε) {r : ℝ}
    (lo : 0.123 ≤ r) (hi : r ≤ R) : OnBelt r := w.belt ⟨lo, hi.trans w.high.le⟩

lemma ReturnBand.portal (w : ReturnBand s R ε) (hx : rad (sp x) ∈ Icc 0.123 (0.133 + ε)) :
    RePortal (switchI x) (s.v.uncurry (switchI x)) :=
  (w.gates (by rwa [radF_switchI (w.belt hx)])).2.1

lemma ReturnBand.ret_cd (w : ReturnBand s R ε) (h : Start s m) (hk : k + 1 ≤ Q θ)
    (hx : rad (sp x) ≤ 0.133 + ε) : ContDiffAt ℝ k (ret s) x := by
  rcases lt_or_ge (rad (sp x)) 0.133 with hx'|hx'
  · refine (h.cd_u hk).contDiffAt.congr_of_eventuallyEq ?_
    exact (rad_sp.continuousAt.eventually (gt_mem_nhds hx')).mono fun _ hy => ret_in h hy.le
  · have hl : 0.123 < rad (sp x) := by linarith
    refine (back_cd h hk (w.portal ⟨hl.le, hx⟩)).congr_of_eventuallyEq ?_
    exact (rad_sp.continuousAt.eventually (lt_mem_nhds hl)).mono fun _ hy => ret_out h hy.le

lemma Start.inside (h : Start s m) (hx : m.f x ≤ 2) : rad (sp x) < 0.133 :=
  let ⟨_, r⟩ := h.mantle
  (r.built.inside _ hx).trans_eq r.radius

lemma Start.westDeck [PanelAPI] (h : Start s m)
    (w : ReturnBand s d.R ε) (hd : d.depth = 2) (hp : d.P = s.P)
    (hs : d.setup = blank s) (hb : d.beam = b) (ht : d.rate = -1) (hi : d.ξ = 0)
    (hh : d.h = tiled d.R 0.4 5 (rimHeight m))
    (hu : d.u = dress d.R (0.133 + ε) (raw s d)) :
    WestDeck s m b d ε := by
  have H : WestHeight d s.P (rimHeight m) := by
    obtain ⟨_, r⟩ := h.mantle
    refine tiled_height ⟨by linarith [w.radius.1], by linarith [w.radius.2]⟩
      (contDiff_const.mul r.built.smooth) ?_ ?_ hh
    · rw [← r.period]
      intro x; rw [rimHeight, rimHeight, r.built.periodic]
    · intro x hx
      have hf : 2 < m.f x :=
        lt_of_not_ge fun hf => (h.inside hf).not_ge (w.radius.1.le.trans hx)
      rw [rimHeight]; linarith
  refine ⟨h, w, hd, hp, hs, hb, ht, hi, H, dressed (by linarith [h.period]) H.radius
    w.high (by linarith [w.small]) ?_ ?_ hu⟩
  · intro x hx
    exact H.hem.contDiffAt.smul (w.ret_cd h h.lw.room hx)
  · intro x
    rw [raw, raw, ret_echo h, Deck.hem, Deck.hem, H.echo]

namespace WestDeck

variable (w : WestDeck s m b d ε)
include w

lemma layer_closed : IsClosed (layer d) :=
  (isClosed_le rad_sp continuous_const).inter
    (isClosed_le continuous_const w.height.cd.continuous)

omit w in
lemma within {d : Deck} : d.active ⊆ layer d :=
  fun _ hx => ⟨le_of_lt hx.1, hx.2.le⟩

lemma closed : closure d.active ⊆ layer d := closure_minimal within w.layer_closed

lemma height_eq (hx : rad (sp x) ≤ d.R) : d.h x = 3 * m.f x := w.height.core hx

lemma reference (hx : rad (sp x) ≤ 0.133) :
    d.u.uncurry x = d.hem x • s.u.uncurry x := by
  rw [w.dressed.core (hx.trans w.band.radius.1.le), raw, ret_in w.start hx]

lemma in_layer (hx : x ∈ layer d) :
    d.u.uncurry x = ret s x := by
  rw [w.dressed.core hx.1, raw, hem_one hx.2, one_smul]

lemma inner (hx : x ∈ layer d) (hr : rad (sp x) ≤ 0.133) :
    d.u.uncurry x = s.u.uncurry x :=
  (w.in_layer hx).trans (ret_in w.start hr)

lemma outer (hx : x ∈ layer d) (hr : 0.123 ≤ rad (sp x)) :
    d.u.uncurry x = back s x :=
  (w.in_layer hx).trans (ret_out w.start hr)

lemma gate (hx : x ∈ layer d) (hr : 0.123 ≤ rad (sp x)) :
    Gates s ε (switchI x) :=
  w.band.gates (by
    rw [radF_switchI (w.band.on_belt hr hx.1)]
    exact ⟨hr, hx.1.trans w.band.high.le⟩)

lemma cd : ContDiff ℝ 3 d.u.uncurry :=
  iso_cd (k := 3) w.dressed.ext.iso ((by decide : 3+1 ≤ 100*W).trans w.start.lw.large)

lemma good (hx : x ∈ layer d) : Reduced.Good (d.u.uncurry x) := by
  rcases le_or_gt (rad (sp x)) 0.133 with hr|hr
  · rw [w.inner hx hr]
    exact w.start.good _ _ hr
  · have ha : 0.123 ≤ rad (sp x) := by linarith
    rw [w.outer hx ha]
    exact (w.gate hx ha).2.1.good_repass

lemma safe [ClipAPI] : ∃ γ, ∀ x ∈ layer d, Safe γ (d.u.uncurry x) := by
  have c := (compact_times_space (isCompact_Icc (a := 0) (b := s.P))
    (isCompact_rad_le d.R)).inter_right w.layer_closed
  obtain ⟨γ, hγ⟩ := (ClipAPI.eventually_safe (c.image w.cd.continuous)
    (by rintro _ ⟨x, ⟨-, hx⟩, rfl⟩; exact w.good hx)).exists
  refine ⟨γ, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := compact_shift (by linarith [w.start.period] : 0 < s.P) x
  have hr : rad (sp (x + n • tx s.P 0 : Sp)) ≤ d.R := by rw [sp_shift]; exact hx.1
  exact hγ _ ⟨_, ⟨⟨hn, hr⟩, hr, by rw [w.height.echo.zsmul n]; exact hx.2⟩,
    (echo_uncurry w.dressed.periodic).zsmul n x⟩

end WestDeck

lemma Start.deck [PanelAPI] [ClipAPI] (h : Start s m) :
    ∃ d ε, WestDeck s m b d ε ∧ Clipped d := by
  obtain ⟨R, ε, w⟩ := h.band
  let pre : Deck := ⟨R, tiled R 0.4 5 (rimHeight m), 2, s.P, b, blank s, -1, 0, 0, 0⟩
  let finish := fun γ => { pre with γ, u := dress R (0.133 + ε) (raw s pre) }
  have ok (γ) : WestDeck s m b (finish γ) ε :=
    h.westDeck w rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨γ, hγ⟩ := (ok 0).safe
  exact ⟨_, _, ok γ, hγ⟩

/-! ## Geometric properties -/

/-- Metric on the slightly extended West rim. -/
public structure WestSymbol (s : Run θ) (m : Wedge.Mold) (a : Sp → Mat 4 4) (x : Sp) :
    Prop where
  rim : rad (sp x) < 0.134
  away : -1 ≤ m.f x
  inner : rad (sp x) ≤ 0.133 → a x = Reduced.psym (s.u.uncurry x)
  outer : 0.123 ≤ rad (sp x) →
    RePortal (switchI x) (s.v.uncurry (switchI x)) ∧ a x = Reduced.psym (back s x)

/-- Geometric optics input to West deck configuration. -/
@[expose] public def WestLight (s : Run θ) (m : Wedge.Mold) (b : Beam) :=
  ∀ {q}, q ≤ Q θ → ∀ {A B : Set Sp} {a},
    Function.Periodic (· ∈ A) (tx s.P 0) → B ⊆ A →
    (∀ x ∈ closure A, WestSymbol s m a x) →
    b.Valid A a s.P q ∧ b.Road A B a s.P q (Tiny q)

namespace WestDeck

variable (w : WestDeck s m b d ε)
include w

lemma away (hx : x ∈ layer d) : -1 ≤ m.f x := by
  have hh := hx.2
  rw [w.height_eq hx.1, w.depth] at hh
  linarith

lemma inner_met (hx : x ∈ layer d) (hr : rad (sp x) ≤ 0.133) :
    met d.u x = met s.u x :=
  congrArg _ (w.inner hx hr)

lemma rays (light : WestLight s m b) :
    d.beam.Valid d.active d.baseA d.P (level θ) ∧
    d.beam.Road d.active d.plusCollar d.baseA d.P (level θ) (Tiny (level θ)) := by
  rw [w.period, w.beam]
  refine light ((Nat.le_add_right ..).trans w.start.lw.room) ?_ (fun _ hx => hx.1) ?_
  · intro x
    simp [Deck.active, Deck.field, sp_add, w.height.echo _]
  intro x hc
  have hx := w.closed hc
  exact ⟨hx.1.trans_lt w.band.radius.2, w.away hx,
    fun hr => congrArg Reduced.psym (w.inner hx hr),
    fun hr => ⟨(w.gate hx hr).2.1, congrArg Reduced.psym (w.outer hx hr)⟩⟩

lemma rim_grad (hx : x ∈ d.field) : grad d.h x = (3 : ℝ) • grad m.f x :=
  (grad_congr ((rad_sp.continuousAt.eventually (gt_mem_nhds hx)).mono
    fun _ hy => w.height_eq hy.le)).trans (grad_const_smul ..)

lemma rim_level (hx : x ∈ d.field) (hl : |d.h x| ≤ 1) : |m.f x| ≤ 2 := by
  rw [w.height_eq (le_of_lt hx), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)] at hl
  linarith

lemma spatial_normal (x) (hx : x ∈ d.field) (hl : |d.h x| ≤ 1) :
    sp (grad d.h x) ≠ 0 := by
  obtain ⟨_, r⟩ := w.start.mantle
  have hp := r.built.cap_radial _ (w.rim_level hx hl)
  rw [w.rim_grad hx, sp_smul]
  refine smul_ne_zero (by norm_num) fun hn => ?_
  rw [hn, zero_dotProduct] at hp
  exact lt_irrefl _ hp

lemma radial (hx : x ∈ layer d) (hr : 0.123 ≤ rad (sp x)) :
    (Cone.ofSlice (met d.u x)).temporal (normal x) ∧
    (Cone.ofSlice (met d.u x)).temporal (normal x - ε • Pi.single 0 1) := by
  change flux (d.u.uncurry x) x ε
  have t := (w.gate hx hr).2.2
  rw [switchF_switchI (w.band.on_belt hr hx.1)] at t
  rw [w.outer hx hr]
  exact t

lemma edge (hx : rad (sp x) = d.R) : x ∈ layer d := by
  have hf : 2 < m.f x := lt_of_not_ge fun hf => by
    linarith [w.start.inside hf, w.band.radius.1]
  exact ⟨hx.le, by rw [w.height_eq hx.le, w.depth]; linarith⟩

lemma outflow : d.Outflow (met d.u) := by
  constructor
  · intro _ x hx
    exact (w.radial (w.edge hx) (by linarith [w.band.radius.1])).1
  · intro x hx hl
    obtain ⟨_, r⟩ := w.start.mantle
    have hf := w.rim_level hx hl
    have hr := (w.start.inside (abs_le.mp hf).2).le
    have hz : x ∈ layer d := ⟨le_of_lt hx, by rw [w.depth]; linarith [(abs_le.mp hl).1]⟩
    rw [w.rim_grad hx, w.inner_met hz hr, ← r.ref (show x ∈ sp ⁻¹' ki from hr)]
    exact (r.built.cap_temporal _ hf).smul (by norm_num)

lemma inner_shadow (t : ℝ) :
    d.shop.inner t = Wedge.replicate (m.cap 0) t := by
  refine w.height.copies t fun x => ?_
  change m.f (tx t x) < 0 ↔ _ ∧ 3 * m.f (tx t x) < 0
  constructor
  · intro hx
    have hr := (w.start.inside (x := tx t x) (by linarith)).trans w.band.radius.1
    exact ⟨by simpa using hr, by linarith⟩
  · intro hx
    linarith [hx.2]

lemma west : d.rate ≤ 0 := by rw [w.rate]; norm_num

lemma out : d.shop.out = ball d.R := ite_eq_left w.west

lemma stencil [Wedge.MoldAPI] [Wedge.MoldStencilAPI] : ∃ st, d.shop.Accepts st := by
  obtain ⟨_, r⟩ := w.start.mantle
  obtain ⟨_, hp, fit⟩ := r.built.fit
  obtain ⟨st, _, fb, rep⟩ := Wedge.exists_roomy_stencil hp zero_lt_one
  refine ⟨st, ?_, fun t => ?_⟩
  · rw [w.out]
    exact fb.2 _ w.height.radius
  rw [w.inner_shadow]
  exact rep _ (fit.roomy_cap (by norm_num)) _

end WestDeck

/-! ## Column estimates

We can bound jets of `coeff` on the relevant ring by shifting
in time; similarly for the centered switch map. No shift
assumption is needed on the columns being returned.
-/

lemma compact_ring (a R : ℝ) : IsCompact {x : V 3 | rad x ∈ Icc a R} :=
  (isCompact_rad_le R).inter_left (isClosed_le continuous_const continuous_rad)

lemma ring_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Sp → E} {a P : ℝ}
    (hP : 0 < P) (cd : ∀ x, rad (sp x) ∈ Icc a R → ContDiffAt ℝ k f x)
    (hp : Function.Periodic f (tx P 0)) (x : Hy Sp) (hx : Ev (rad (sp x) ∈ Icc a R)) :
    JetAt .base k 1 f x := by
  let c := compact_times_space (isCompact_Icc (a := 0) (b := P)) (compact_ring a R)
  obtain ⟨C, hC⟩ := c.bddAbove_image (f := jnorm k f)
    (fun _ hy => (cd _ hy.2).continuousAt_jnorm.continuousWithinAt)
  refine JetAt.of_bound (.const C) ?_
  filter_upwards [hx] with i hx
  obtain ⟨n, hn⟩ := compact_shift hP (@x i)
  refine ⟨cd _ hx, hC ⟨_, ⟨hn, ?_⟩, jnorm_per (hp.zsmul n) _⟩⟩
  rw [sp_shift]
  exact hx

lemma jet_switchI {a : ℝ} (x : Hy Sp) (hx : Ev (rad (sp x) ∈ Icc a R)) :
    JetAt .base k 1 (fun y => switchI y - switchI x) x := by
  have g : JetAt .base k 1 (fun y => switchI y + y) x :=
    ring_jet zero_lt_one (fun _ _ => switchI_cd.add contDiffAt_id) (by
      intro y; dsimp only [id]; rw [switchI_add (by simp)]; abel) _ hx
  have i : JetAt .base k 1 (fun y => -x + y) x :=
    JetAt.comp_add_left (f := fun z => z) (-x)
      (.id (by simp only [neg_add_cancel, norm_zero]; exact .zero))
  refine ((g.sub (.const g.val)).sub i).congr (.of_forall ?_)
  intro
  exact Eventually.of_forall fun _ => by abel_nf

lemma ReturnBand.jet (w : ReturnBand s R ε) (h : Start s m) {a : Hy (Album θ)}
    (p : Page s a) (hk : k + 1 ≤ Q θ)
    (x : Hy Sp) (hx : Ev (rad (sp x) ∈ Icc 0.123 (0.133 + ε))) :
    JetAt .base k 1 (dback s a.v) x := by
  have c : JetAt .base k 1 (coeff s) x :=
    ring_jet (by linarith [h.period]) (fun _ hy => coeff_cd h hk (w.portal hy))
      (coeff_echo h) x hx
  unfold dback
  simpa only [one_mul] using c.clm_apply
    (JetAt.comp_centered (f := switchI) (jet_iso p.v hk _) (jet_switchI _ hx) (.const _))
    (.const _)

lemma WestDeck.jets (w : WestDeck s m b d ε) {a : Hy (Album θ)}
    (p : Page s a) :
    JB d.active (fuel (West.target θ)) 1 (returnCol s a).uncurry := by
  have hk : fuel (West.target θ) + 1 ≤ Q θ := by have := w.start.lw.room; omega
  intro x hx
  by_cases hr : Ev (rad (sp x) < 0.133)
  · exact (jet_iso p.u hk x).congr (hr.mono fun hh => returnCol_in _ _ hh)
  · have hl : Ev (0.123 < rad (sp x)) := (ev_not.mpr hr).mono fun hh => by linarith
    refine (w.band.jet w.start p hk x ?_).congr ?_
    · exact (hl.and hx).mono fun ⟨hh, hx⟩ =>
        ⟨hh.le, (le_of_lt hx.1).trans w.band.high.le⟩
    · exact (hl.and (p.lines w.start)).mono fun ⟨hh, l⟩ => l.germ w.start hh

/-! ## Sender-free zones

Here the (possibly linearized) residual is simply the local
operator at preset parameters. -/

def Quiet (c : Scene) (x : Sp) :=
  ∀ z, (c.act z).uncurry x = 0

lemma quiet {c : Scene} (hx : rad (sp x) ≤ 1/2) (ho : x ∉ c.setup.locus)
    (he : c.paint.send = 0) : Quiet c x := by
  have cube : sp x ∈ cube := by
    simpa [cube, Metric.mem_closedBall] using (norm_le_rad _).trans hx
  have hn : x ∉ c.senders := by
    rw [Scene.senders, he, footprint_zero, union_empty]
    exact fun hh => ho (Setup.senders_subset _ hh)
  exact fun z =>
    (eventually_zero_of_notMem_footprint cube (fun h => hn (c.footprint_act z h))).eq_of_nhds

namespace Quiet

variable {c : Scene} {u : State} (q : Quiet c x)
include q

lemma state (D : Doctrine) (u : State) :
    (D.state c u).uncurry x = (c.envBase.uncurry x, u.j2.uncurry x) :=
  Prod.ext ((congrArg (_+·) (q _)).trans (add_zero _)) rfl

lemma equation (u : State) :
    (c.F u).uncurry x = Reduced.form.resid (c.envBase.uncurry x, u.j2.uncurry x) :=
  congrArg Reduced.form.resid (q.state orthodox u)

lemma deval {D : Doctrine} (hd : D.form.smoothAt ((D.env c u).uncurry x, u.uncurry x))
    (v : State) (η : Dial) :
    (D.devalξ c u v η).uncurry x =
      ((D.lc c u).uncurry x).resid (v.j2.uncurry x) := by
  change fderiv ℝ D.form.resid _ ((D.denvξ c u v η).uncurry x, _) = _
  rw [Doctrine.denvξ, q]
  exact (Form.smoothAt.lin_resid (z := (D.state c u).uncurry x) hd _).symm

lemma linear (hg : Reduced.Good (u.uncurry x)) (v : State) (η : Dial) :
    (c.dFξ u v η).uncurry x =
      (Reduced.form.lin (c.envBase.uncurry x, u.j2.uncurry x)).resid (v.j2.uncurry x) := by
  rw [Scene.dFξ, q.deval (Reduced.form_smoothAt hg), ← q.state orthodox]
  rfl

end Quiet

lemma jet_germ {u v : State} (he : u.uncurry =ᶠ[𝓝 x] v.uncurry) :
    u.j2.uncurry x = v.j2.uncurry x := by
  rw [uncurry_j2, uncurry_j2]
  exact j2_congr he

/-! ## The deck equations

* In the deck layer, both the original shrinking setup
  and the deck's blank setup are quiet; on the part under
  `0.133` this lets us read off the equations. No clip
  correction is needed.
* On the rest of the layer use the equations from E.
  The compatibility of residuals goes *forward*
  (`pass_resid`, `pass_lin`), so we argue by applying
  the injective residual change.
-/

namespace WestDeck

variable (w : WestDeck s m b d ε)
include w

lemma smooth {k : ℕ∞} : d.setup.Smooth k := by
  rw [w.setup]
  exact ⟨w.start.cipher.west.smooth.localS.of_le le_top, fun _ => .zero,
    fun _ => .zero, fun _ => .zero, fun _ => .zero, fun _ => .zero, fun _ => .zero⟩

lemma periodic : d.setup.Periodic d.P := by
  have p := w.start.cipher.west.periodic
  rw [w.setup, w.period]
  exact ⟨p.span_pos, p.pos, p.reps, p.localS, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma timed : ∃ pad > 0, d.setup.Timed pad := by
  rw [w.setup]
  exact ⟨1, zero_lt_one, fun _ => .zero, fun _ => .zero, fun _ => .zero, fun _ => .zero,
    fun _ => .zero, fun _ => .zero, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩

lemma valid : d.setup.Valid d.P d.ξ := by
  rw [w.dial]
  exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

lemma locus : d.setup.locus = ∅ := by
  simp [w.setup, blank, Setup.locus, Setup.senders, Setup.sensors, footprint_zero]

lemma scene : d.scene d.ξ = d.setup.shrink := by
  rw [w.dial, Deck.scene, w.rate]
  rfl

lemma params : (d.scene d.ξ).envBase = s.setup.shrink.envBase := by
  rw [w.scene, w.setup]
  rfl

lemma small (hx : x ∈ layer d) : rad (sp x) ≤ 1/2 := by
  linarith [hx.1, w.band.radius.2]

lemma mute (hx : x ∈ layer d) : Quiet (d.scene d.ξ) x := by
  apply quiet (w.small hx) _ rfl
  change x ∉ d.setup.locus
  rw [w.locus]
  exact notMem_empty x

lemma clip_match [ClipAPI] : MatchClip d.γ (d.scene d.ξ) d.u := by
  refine ClipAPI.matchClip fun z hz => ?_
  have he : z ∈ d.setup.locus := Or.inl hz
  rw [w.locus] at he
  exact he.elim

lemma west_quiet (hx : x ∈ layer d) : Quiet s.setup.shrink x :=
  quiet (w.small hx) (fun hz =>
    have hl : m.f x < -2 := w.start.locus hz
    by linarith [w.away hx]) rfl

lemma east_quiet (hy : radF (sp y) ∈ Ioo 0.123 d.R) : Quiet (s.east.expand s.xi) y := by
  apply quiet _ _ rfl
  · exact ((le_radF_iff (by norm_num) (by norm_num)).mp hy.1.le).trans (by norm_num [rflip])
  · intro hz
    linarith [(w.start.cipher.east.supp hz).1, hy.2, w.band.radius.2]

lemma inner_germ (hx : x ∈ d.active) (hr : rad (sp x) < 0.133) :
    d.u.uncurry =ᶠ[𝓝 x] s.u.uncurry :=
  ((w.height.open_active.eventually_mem hx).and
    (rad_sp.continuousAt.eventually (gt_mem_nhds hr))).mono
      fun _ hh => w.inner (within hh.1) hh.2.le

omit w in
/-- In E coordinates, outer part of the deck. -/
structure Cross (d : Deck) (y : Sp) : Prop where
  active : switchF y ∈ d.active
  rad : radF (sp y) ∈ Ioo 0.123 d.R

lemma cross (hx : x ∈ d.active) (hr : 0.133 ≤ rad (sp x)) :
    ∃ y, switchF y = x ∧ Cross d y :=
  have l : 0.123 < rad (sp x) := by linarith
  have belt := w.band.on_belt l.le (le_of_lt hx.1)
  ⟨_, switchF_switchI belt, by rw [switchF_switchI belt]; exact hx,
    by rw [radF_switchI belt]; exact ⟨l, hx.1⟩⟩

lemma cross_belt (hy : Cross d y) : OnBelt (radF (sp y)) :=
  w.band.on_belt hy.rad.1.le hy.rad.2.le

lemma low_edge (hy : Cross d y) : 0.123 < rad (sp (switchF y)) := by
  rw [rad_switchF (w.cross_belt hy)]
  exact hy.rad.1

lemma cross_east (hy : Cross d y) : sp y ∈ ke s.cap :=
  ⟨hy.rad.1.le, by linarith [hy.rad.2, w.band.radius.2, w.start.east.radius.1]⟩

lemma cross_near (hy : Cross d y) : ∀ᶠ z in 𝓝 y, Cross d z :=
  ((continuous_switchF.continuousAt.eventually (w.height.open_active.eventually_mem hy.active)).and
    (radF_sp.continuousAt.eventually (isOpen_Ioo.eventually_mem hy.rad))).mono
      fun _ hz => ⟨hz.1, hz.2⟩

lemma rev (hy : Cross d y) : RePortal y (s.v.uncurry y) :=
  (w.band.gates ⟨hy.rad.1.le, (hy.rad.2.trans w.band.high).le⟩).2.1

lemma reverse (hy : Cross d y) :
    d.u.uncurry (switchF y) = repass y (s.v.uncurry y) := by
  rw [w.outer (within hy.1) (w.low_edge hy).le, back, switchI_switchF (w.cross_belt hy)]

lemma portal (hy : Cross d y) : Portal y (d.u.uncurry (switchF y)) := by
  rw [w.reverse hy]; exact (w.rev hy).portal_repass

lemma across_germ (hy : Cross d y) :
    (across d.u).uncurry =ᶠ[𝓝 y] s.v.uncurry := by
  filter_upwards [w.cross_near hy] with z hz
  rw [Ground.uncurry, across, tx_sp, w.reverse hz, (w.rev hz).pass_repass]

lemma dAcross_germ (hy : Cross d y) (l : Line s a) :
    (dAcross d.u (returnCol s a)).uncurry =ᶠ[𝓝 y] a.v.uncurry := by
  filter_upwards [w.cross_near hy] with z hz
  rw [Ground.uncurry, dAcross, tx_sp, w.reverse hz, l.returnCol_out w.start (w.low_edge hz).le,
    dback, coeff, switchI_switchF (w.cross_belt hz), d_forward_back (w.rev hz)]

lemma cross_cd (hy : Cross d y) (l : Line s a) :
    ContDiffAt ℝ 3 (returnCol s a).uncurry (switchF y) := by
  have hk := (by decide : 3+1 ≤ 100*W).trans w.start.large
  refine ContDiffAt.congr_of_eventuallyEq ?_ (l.germ w.start (w.low_edge hy))
  exact (coeff_cd w.start hk (by rw [switchI_switchF (w.cross_belt hy)]; exact w.rev hy)).clm_apply
    (l.cd.contDiffAt.comp _ (switchI_cd (k := 3)))

lemma compatible (hy : Cross d y) :
    ∀ᶠ z in 𝓝 y, s.east.localS.uncurry z =
      pullS (jacmat switchF z) (hess switchF z) (s.setup.localS.uncurry (switchF z)) :=
  (w.cross_near hy).mono fun _ hz =>
    w.band.settings ⟨hz.rad.1.le, (hz.rad.2.trans w.band.high).le⟩

lemma local_cd : ContDiffAt ℝ 2 s.setup.localS.uncurry x :=
  ((w.start.cipher.west.smooth.localS.of_le (k := ⊤) (j := 2) le_top).cd).contDiffAt

lemma injective (hy : Cross d y) :
    Function.Injective (passMat y (d.u.uncurry (switchF y))).mulVec :=
  Matrix.mulVec_injective_of_isUnit <|
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (w.portal hy).passMat_det)

variable [ConvertAPI]

lemma outer_equation (hy : Cross d y) :
    Reduced.form.resid (s.setup.shrink.envBase.uncurry (switchF y),
      d.u.j2.uncurry (switchF y)) = 0 := by
  apply w.injective hy
  rw [Matrix.mulVec_zero,
    ← (w.portal hy).pass_resid w.cd.contDiffAt w.local_cd (w.compatible hy),
    jet_germ (w.across_germ hy)]
  exact ((w.east_quiet hy.rad).equation s.v).symm.trans
    (w.start.pairing.solves _ _ (w.cross_east hy))

lemma outer_linear (hy : Cross d y) (l : Line s a) :
    (Reduced.form.lin (s.setup.shrink.envBase.uncurry (switchF y),
      d.u.j2.uncurry (switchF y))).resid
      ((returnCol s a).j2.uncurry (switchF y)) = 0 := by
  apply w.injective hy
  rw [Matrix.mulVec_zero,
    ← (w.portal hy).pass_lin w.cd.contDiffAt w.local_cd (w.compatible hy)
      (w.cross_cd hy l) (w.outer_equation hy),
    jet_germ (w.across_germ hy), jet_germ (w.dAcross_germ hy l)]
  exact ((w.east_quiet hy.rad).linear (w.rev hy).good a.v a.xi).symm.trans
    (l.east.solves _ _ (w.cross_east hy))

variable [ClipAPI] (hc : Clipped d)
include hc

lemma equation : EqOn (d.F d.ξ d.u).uncurry 0 d.active := by
  intro x hx
  have hz := within hx
  refine (w.clip_match.eval (hc _ hz)).trans (((w.mute hz).equation d.u).trans ?_)
  rw [w.params]
  rcases lt_or_ge (rad (sp x)) 0.133 with hr|hr
  · rw [jet_germ (w.inner_germ hx hr), ← (w.west_quiet hz).equation]
    exact w.start.west_equation _ _ hr.le
  · obtain ⟨_, rfl, hy⟩ := w.cross hx hr
    exact w.outer_equation hy

lemma linear (l : Line s a) :
    EqOn (d.dF d.ξ d.u (returnCol s a) 0).uncurry 0 d.active := by
  intro x hx
  have hz := within hx
  refine (w.clip_match.deval (hc _ hz)).trans (((w.mute hz).linear (w.good hz) _ _).trans ?_)
  rw [w.params]
  rcases lt_or_ge (rad (sp x)) 0.133 with hr|hr
  · rw [jet_germ (w.inner_germ hx hr), jet_germ (returnCol_in s a hr)]
    exact ((w.west_quiet hz).linear (u := s.u) (w.start.good _ _ hr.le) a.band.u 0).symm.trans
      (l.west _ _ hr.le)
  · obtain ⟨_, rfl, hy⟩ := w.cross hx hr
    exact w.outer_linear hy l

lemma plays :
    Plays s d (West.target θ) (westCol (returnCol s)) := by
  constructor
  · intro a p
    refine ⟨?_, w.jets p, (p.lines w.start).mono (w.linear hc)⟩
    change 0 ≲g[slotsGauge (E := ℝ)] 1
    exact ⟨0, .of_forall ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => (norm_zero (E := ℝ)).le⟩⟩, .zero⟩
  · intro a e
    rw [w.period]
    exact fun x _ => returnCol_echo w.start e x

lemma shrinking [Wedge.MoldAPI] [Wedge.MoldStencilAPI]
    (light : WestLight s m b) (long : d.Lifetime) (stable : d.Stable d.ξ d.u) :
    Shrinking s m b d (returnCol s) := by
  have firm : d.Firm (level θ) (West.reserve θ) := {
    large := w.start.lw.large
    levels := w.start.lw.le
    period := w.period ▸ w.start.period
    radius := w.height.radius
    deep := w.depth.ge
    height := w.height.profile
    echo := w.period ▸ w.height.echo
    contained := fun h => False.elim (h.not_ge w.west)
    inside := fun _ => w.height.inside
    normal := w.spatial_normal
    stencil := w.stencil
    smooth := w.smooth
    periodic := w.periodic
    timed := w.timed
    valid := w.valid
    locus := w.locus ▸ empty_subset _
    ext := w.dressed.ext
    base_per := w.period ▸ w.dressed.periodic
    safe := fun _ hx => hc _ (w.closed hx)
    equation := w.equation hc
    outflow := w.outflow
    road := (w.rays light).2
    west_valid := fun _ => (w.rays light).1
    stable := stable
    climate := .inl long }
  exact ⟨⟨w.start.lw.base, firm⟩, w.band.radius, w.depth, fun _ hx => w.height_eq hx,
    w.period, w.beam, w.rate, w.dial, w.locus, by rw [w.setup]; rfl,
    fun _ hx => w.reference hx.le, fun _ _ hx => (returnCol_in _ _ hx.1).eq_of_nhds⟩

end WestDeck

/-!
## Lifetime and uniqueness in the west chamber

Though we use slightly larger radii in the `Deck`, causal paths still have
uniformly bounded lifetime. Split at a radius in the radial-outflow band:
on the outer part use radial growth, on the inner part use the lifetime
lemma for the mold.

Stability for the west deck is then simple domain-of-dependence uniqueness
(no feedback).
-/

namespace WestDeck

variable (w : WestDeck s m b d ε)

abbrev C (d : Deck) := (Lor.ofSlice (met d.u)).Causal
abbrev innerPart (d : Deck) := layer d ∩ {x | rad (sp x) ≤ 0.133}
abbrev outerPart (d : Deck) := layer d ∩ {x | 0.123 ≤ rad (sp x)}

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

lemma tilt (τ : ℝ) (c : C d (outerPart d) x y)
    (h : ∀ z ∈ outerPart d,
      (Cone.ofSlice (met d.u z)).temporal (normal z - τ • Pi.single 0 1)) :
    rad (sp x) - τ * x 0 ≤ rad (sp y) - τ * y 0 := by
  let L : Sp →L[ℝ] ℝ := τ • ContinuousLinearMap.proj 0
  refine c.temporal_le (f := rad ∘ sp - ⇑L) fun z hz => ?_
  have cd : ContDiffAt ℝ 1 (rad ∘ sp) z :=
    (contDiffAt_rad (rad_pos_iff.mp ((by norm_num : (0:ℝ) < 0.123).trans_le hz.2))).comp z
      contDiff_sp.contDiffAt
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (cd.sub L.contDiff.contDiffAt), ?_⟩
  intro v hv ne
  have dpos := h z hz v hv ne
  rw [sub_dotProduct, smul_dotProduct, single_one_dotProduct, dotProduct_comm] at dpos
  rw [jac_mulVec, fderiv_sub (cd.differentiableAt one_ne_zero) L.differentiableAt,
    L.fderiv, sub_apply, fderiv_apply_eq_sum_pd]
  exact dpos

include w

lemma radial_le (c : C d (outerPart d) x y) :
    rad (sp x) ≤ rad (sp y) := by
  simpa using tilt 0 c (fun z hz => by simpa using (w.radial hz.1 hz.2).1)

abbrev low (x : Sp) := rad (sp x) < 0.130

lemma split (c : C d (layer d) x y) :
    (low y → low x ∧ C d (innerPart d) x y) ∧
    (¬low x → ¬low y ∧ C d (outerPart d) x y) := by
  refine c.of_local (fun p q => (low q → low p ∧ C d (innerPart d) p q) ∧
    (¬low p → ¬low q ∧ C d (outerPart d) p q)) ?_ ?_
  · rintro _ _ _ ⟨a, b⟩ ⟨l, r⟩
    constructor
    · intro h
      obtain ⟨hy, t⟩ := l h
      exact ⟨(a hy).1, (a hy).2.trans t⟩
    · intro h
      obtain ⟨hy, t⟩ := b h
      exact ⟨(r hy).1, t.trans (r hy).2⟩
  intro z _
  rcases lt_trichotomy (rad (sp z)) 0.130 with hz|hz|hz
  · refine ⟨_, rad_sp.continuousAt (gt_mem_nhds hz), fun p q s => ⟨fun _ => ?_, fun hn =>
      (hn s.left_mem.2).elim⟩⟩
    exact ⟨s.left_mem.2, s.mono (inter_subset_inter_right _
      (fun _ h => le_trans (le_of_lt h) (show (0.130:ℝ) ≤ 0.133 by norm_num)))⟩
  · refine ⟨_, rad_sp.continuousAt (Icc_mem_nhds
      (show 0.123 < rad (sp z) by linarith) (show rad (sp z) < 0.133 by linarith)), ?_⟩
    intro p q s
    have a : C d (innerPart d) p q := s.mono (inter_subset_inter_right _ (fun _ h => h.2))
    have b : C d (outerPart d) p q := s.mono (inter_subset_inter_right _ (fun _ h => h.1))
    have h : low q → low p := fun h => (w.radial_le b).trans_lt h
    exact ⟨fun hq => ⟨h hq, a⟩, fun hp => ⟨mt h hp, b⟩⟩
  · refine ⟨_, rad_sp.continuousAt (le_mem_nhds hz), fun p q s => ?_⟩
    have hq : ¬low q := not_lt.mpr s.right_mem.2
    exact ⟨fun hn => (hq hn).elim, fun _ => ⟨hq, s.mono (inter_subset_inter_right _
      (fun _ h => le_trans (show (0.123:ℝ) ≤ 0.130 by norm_num) h))⟩⟩

def Bound (d : Deck) (U : Set Sp) :=
  ∃ T : ℝ, ∀ x y, C d U x y → y 0 - x 0 ≤ T

lemma outer_bound : Bound d (outerPart d) := by
  have he : 0 < ε := by linarith [w.band.radius.1, w.band.high]
  refine ⟨d.R/ε, fun x y c => (le_div_iff₀ he).mpr ?_⟩
  have hr : rad (sp y) ≤ d.R := c.right_mem.1.1
  linarith [tilt ε c (fun _ h => (w.radial h.1 h.2).2), rad_nonneg (sp x)]

variable [Wedge.MoldAPI]

lemma inner_bound : Bound d (innerPart d) := by
  obtain ⟨r, h⟩ := w.start.mantle
  obtain ⟨δ, hδ, gap⟩ := h.built.margin
  have sub : innerPart d ⊆ r.chamber := fun x hx => ⟨rad_nonneg _, hx.2.trans h.radius.ge⟩
  have app (x : Hy Sp) (hx : Ev (x ∈ innerPart d)) : Wedge.Approx r (met d.u) x := by
    refine ⟨?_, .of_forall (Reduced.decode_sym _)⟩
    apply little_one_iff.mp
    intro t ht
    refine hx.mono ?_
    intro i hx
    change |‖met d.u x - r.g x‖| ≤ t * |1|
    rw [w.inner_met hx.1 hx.2, h.ref hx.2]
    simpa using ht.le
  obtain ⟨T, _, _, hT⟩ := h.built.ok.lifetime hδ (ev_const.mpr sub) app
  refine ⟨T, fun x y c => (ev_const.mp hT _ _ ?_ c).2⟩
  exact le_of_not_gt fun hx => by linarith [gap x hx.le, w.away c.left_mem.1]

lemma bound : Bound d (layer d) := by
  obtain ⟨T, t⟩ := w.inner_bound
  obtain ⟨S, r⟩ := w.outer_bound
  refine ⟨max (T+S) (max T S), fun x y c => ?_⟩
  by_cases hy : low y
  · exact le_sup_of_le_right <| le_sup_of_le_left <| t _ _ ((w.split c).1 hy).2
  by_cases hx : ¬low x
  · exact le_sup_of_le_right <| le_sup_of_le_right <| r _ _ ((w.split c).2 hx).2
  have o : IsOpen {p | low p} := isOpen_lt rad_sp continuous_const
  obtain ⟨z, hz, xz, zy⟩ := c.exit o (not_not.mp hx) hy
  have k : ¬low z := by
    simpa only [o.interior_eq, mem_ofPred] using hz.2
  have sub : closure {p | low p} ⊆ {p | rad (sp p) ≤ 0.133} :=
    closure_minimal (fun _ e => (le_of_lt e).trans (show (0.130:ℝ) ≤ 0.133 by norm_num))
      (isClosed_le rad_sp continuous_const)
  refine le_sup_of_le_left ?_
  linarith only [t _ _ (xz.mono (inter_subset_inter_right _ sub)), r _ _ ((w.split zy).2 k).2]

lemma lifetime : d.Lifetime := by
  obtain ⟨T, t⟩ := w.bound
  exact ⟨w.west, T, fun _ _ c => t _ _ (c.mono fun x h => ⟨h.1,
    le_trans (by rw [w.depth]; norm_num) h.2⟩)⟩

end WestDeck

/-!
## Linearized equation
-/

lemma wave_control {I : Type} [Fintype I] {u : Sp → I → ℝ} {l : LC I ℝ}
    {g : Mat 4 4} {p : ℝ} (ha : g = p • l.a) (pos : 0 < p)
    (h : l.resid (WJ.j2 u x) = 0) :
    ‖wavePrincipal g u x‖ ≤ p * ‖LC.residL _ _ l‖ * ‖(u x, grad u x)‖ := by
  let j := WJ.j1 u x
  change -(wavePrincipal l.a u x + l.lower j) = 0 at h
  have eqn := eq_neg_of_add_eq_zero_left (neg_eq_zero.mp h)
  have lc : wavePrincipal l.a u x = LC.residL _ _ l (j, 0) := by
    rw [LC.residL_apply, eqn, LC.resid]
    simp [boxJet]
  have scale : wavePrincipal g u x = p • wavePrincipal l.a u x := by
    simp only [ha, wavePrincipal, Matrix.smul_apply, Finset.smul_sum, smul_assoc]
  rw [scale, lc, norm_smul, Real.norm_of_nonneg pos.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ pos.le
  have st := (LC.residL _ _ l).le_opNorm (j, 0)
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at st
  exact st

namespace WestDeck

variable (w : WestDeck s m b d ε)

def system (d : Deck) (x : Sp) :=
  Reduced.form.lin ((d.scene d.ξ).envBase.uncurry x, WJ.j2 d.u.uncurry x)

def factor (d : Deck) (x : Sp) := -(met d.u x)⁻¹ 0 0

def cost (d : Deck) (x : Sp) := factor d x * ‖LC.residL _ _ (system d x)‖

include w

lemma sliced (hx : x ∈ layer d) : Sliced (met d.u x) :=
  (Reduced.sliced_decode _).mpr (w.good hx)

lemma met_cd (x : Sp) : ContDiffAt ℝ 1 (met d.u) x :=
  Reduced.decode_cd (w.cd.contDiffAt.of_le (by decide))

lemma system_cont (hx : x ∈ layer d) : ContinuousAt (system d) x := by
  have h : (d.scene d.ξ).Smooth (0+1) := ⟨w.smooth, Paint.basic_smooth _⟩
  refine ContinuousAt.comp (g := Reduced.form.lin) ?_
    (h.envBase.cd.continuous.continuousAt.prodMk
      (j2_cd w.cd.contDiffAt (m := 0) (by decide)).continuousAt)
  exact (Reduced.lin_cd (w.good hx)).continuousAt

lemma cost_cont (hx : x ∈ layer d) : ContinuousAt (cost d) x :=
  ((((w.met_cd x).continuousAt.matrix_inv (w.sliced hx).det_ne).matrix_elem _ _).neg).mul
    ((LC.residL _ _).continuous.continuousAt.comp (w.system_cont hx)).norm

lemma control [ClipAPI] (hc : Clipped d) (hx : x ∈ layer d)
    {v : State} (eqn : (d.dF d.ξ d.u v 0).uncurry x = 0) :
    ‖wavePrincipal (met d.u x)⁻¹ v.uncurry x‖ ≤ cost d x * ‖(v.uncurry x, grad v.uncurry x)‖ := by
  have pos : 0 < factor d x := neg_pos.mpr (w.sliced hx).inv_neg
  refine wave_control (l := system d x) ?_ pos ?_
  · have e : (system d x).a = (factor d x)⁻¹ • (met d.u x)⁻¹ := Reduced.psym_decode _
    rw [e, smul_inv_smul₀ pos.ne']
  · have t := (w.mute hx).linear (w.good hx) v 0
    rw [uncurry_j2, uncurry_j2] at t
    exact t.symm.trans ((w.clip_match.deval (hc x hx)).symm.trans eqn)

lemma radius_step {R : ℝ} (hr : 0.123 ≤ R) (rx : rad (sp x) ≤ R) (hx : x ∈ layer d) :
    PDE.PastStep (met d.u) {y | rad (sp y) ≤ R} x := by
  refine .sublevel rx rad_sp.continuousAt fun he => ⟨?_, fun v hv ht => ?_⟩
  · exact ((contDiffAt_rad (rad_pos_iff.mp (he.symm ▸ ((by norm_num :
        (0:ℝ) < 0.123).trans_le hr)))).comp x contDiff_sp.contDiffAt).differentiableAt one_ne_zero
  · rw [fderiv_apply_eq_sum_pd]
    have h := (w.sliced hx).good.temporal_dot_pos (w.radial hx (he.symm ▸ hr)).1
      (v := v) ⟨ht, hv⟩
    rw [dotProduct_comm] at h
    exact h

/-!
## Domain of dependence

For any endpoint in the active layer, keep just its causal past in the
closed layer, at a slightly reduced outer radius (to keep strictly inside
the field). Use its inner collar for zero data. Thanks to the lifetime
bound we can do the construction entirely in a compact slab.
-/

variable [Wedge.MoldAPI] [Lor.LimitAPI] [Lor.PathCalc]

lemma kernel (hx : x ∈ d.active) :
    ∃ K, x ∈ K ∧ (∀ y ∈ K, y ∈ layer d ∧ y ∈ d.field ∧ y 0 ≤ x 0) ∧
      PDE.Depends (met d.u) K {y | d.h y < 0} := by
  obtain ⟨T, t⟩ := w.bound
  let a := x 0 - |T| - 1
  have ax : a ≤ x 0 := by dsimp [a]; linarith [abs_nonneg T]
  let R := max 0.123 (rad (sp x))
  have small : R < d.R := max_lt (by linarith [w.band.radius.1]) hx.1
  let H : Set Sp := {y | -d.depth ≤ d.h y}
  let S : Set Sp := {y | y 0 ∈ Icc a (x 0) ∧ rad (sp y) ≤ R} ∩ H
  have sub : S ⊆ layer d := fun _ h => ⟨h.1.2.trans small.le, h.2⟩
  have cont := w.height.cd.continuous
  have cp : IsCompact S :=
    (compact_times_space isCompact_Icc (isCompact_rad_le R)).inter_right
      (isClosed_le continuous_const cont)
  have bx : x ∈ S := ⟨⟨⟨ax, le_rfl⟩, le_max_right ..⟩, hx.2.le⟩
  refine ⟨{y | C d S y x}, Lor.Causal.refl bx, ?_, PDE.Depends.causal cp
    (fun _ _ => (w.met_cd _).continuousAt.continuousWithinAt)
    (fun _ hy => w.sliced (sub hy)) ?_⟩
  · intro y c
    have hy := Lor.Causal.left_mem c
    exact ⟨sub hy, hy.1.2.trans_lt small, hy.1.1.2⟩
  intro y c
  have hy := c.left_mem
  rcases lt_or_ge (d.h y) 0 with hn|hn
  · exact Or.inr hn
  have gt : a < y 0 := by
    dsimp [a]; linarith [t y x (c.mono sub), le_abs_self T]
  exact Or.inl (((PDE.PastStep.times gt hy.1.1.2).inter
    (w.radius_step (le_max_left ..) hy.1.2 (sub hy))).inter
      (.of_mem_nhds (cont.continuousAt (le_mem_nhds
        (show -d.depth < d.h y by linarith [w.depth])))))

variable [PDE.FinitePropagation] [ClipAPI]

lemma zero (hc : Clipped d) {v : State} (hv : v.Class 2 (Iic 0))
    (fits : d.shop.FitsOn (Iic 0) v)
    (eqn : ∀ t ≤ 0, ∀ z ∈ d.center, d.dF d.ξ d.u v 0 t z = 0)
    (hx : x ∈ d.field) (ht : x 0 < 0) : v.uncurry x = 0 := by
  have shadow (z : Sp) (hz : z 0 < 0) (hd : d.h z < 0) : v.uncurry z = 0 :=
    (fits _ hz.le).1.2 _ (by change d.h (tx _ _) < 0; rwa [tx_sp])
  rcases lt_or_ge (d.h x) 0 with hn|hn
  · exact shadow x ht hn
  obtain ⟨K, bx, sub, dep⟩ := w.kernel ⟨hx, by linarith [w.depth]⟩
  have t y hy := (sub y hy).2.2.trans_lt ht
  refine (dep.zero (fun _ _ => w.met_cd _) (fun _ hy => w.sliced (sub _ hy).1)
    (fun y hy => ?_) (fun _ hy => (w.cost_cont (sub _ hy).1).continuousWithinAt)
    (fun y hy => w.control hc (sub _ hy).1 (eqn _ (t y hy).le _ (sub _ hy).2.1))
    ?_ x bx).1
  · simpa using hv _ (t y hy).le (sp y)
  · intro y hy
    have e : v.uncurry =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [w.height.cd.continuous.continuousAt (gt_mem_nhds hy.2),
        (continuous_apply _).continuousAt (gt_mem_nhds (t y hy.1))]
      exact fun z a b => shadow z b a
    exact ⟨e.eq_of_nhds, (grad_congr e).trans (grad_const ..)⟩

lemma stable [PanelAPI] (hc : Clipped d) : d.Stable d.ξ d.u := by
  rintro v ⟨A, ha⟩ hv fits eqn t ht
  have inner : EqOn (v t) 0 d.center := by
    intro z hz
    have at_tx (s : ℝ) : tx s z ∈ d.field := show sp _ ∈ d.center by rwa [sp_tx]
    rw [← uncurry_tx v]
    have st : Tendsto (fun s => tx s z) (𝓝[<] t) (𝓝 (tx t z)) :=
      (continuousAt_id.tx continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((hv t ht z).continuousAt.tendsto.comp st) ?_
    refine tendsto_const_nhds.congr' (mem_of_superset self_mem_nhdsWithin ?_)
    intro s hs
    exact (w.zero hc hv fits eqn (at_tx s) (lt_of_lt_of_le hs ht)).symm
  have slice : Micro.TorBall (Micro.sob 32) (v t) A := (WaveBall.pair ha t ht).1
  have c := inner.closure slice.continuous continuous_const
  have cl : closure d.center = _ := closure_rad_lt (by linarith [w.band.radius.1] : 0 < d.R)
  rw [cl] at c
  have cut : d.shop.cut (v t) = d.shop.cut 0 := by
    rw [Shop.cut, w.out]
    exact (PanelAPI.projects_ball w.height.radius).ext slice.per slice.continuous
      (fun _ _ => rfl) continuous_const c
  exact (fits t ht).1.1.symm.trans (cut.trans (map_zero _))

end WestDeck

/-! ## Obtaining the shrinking license -/

public lemma Start.shrinking [ConvertAPI] [ClipAPI] [PanelAPI]
    [Wedge.MoldAPI] [Wedge.MoldStencilAPI]
    [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]
    (h : Start s m) (light : WestLight s m b) :
    ∃ d, Shrinking s m b d (returnCol s) ∧
      Plays s d (West.target θ) (westCol (returnCol s)) := by
  obtain ⟨d, ε, w, hc⟩ := h.deck (b := b)
  exact ⟨d, w.shrinking hc light w.lifetime (w.stable hc), w.plays hc⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Wizard.Work
