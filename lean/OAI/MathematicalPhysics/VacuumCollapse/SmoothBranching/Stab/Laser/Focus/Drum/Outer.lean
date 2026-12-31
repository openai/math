module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Supply
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Algebra

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WKB
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserNormal

/-!
# The outer field and joining

First record the calculus of products of fields in the measurements
of `Beam`: prices of the wave operator, the normalized jet, and the
interaction. `paint` is the normalized jet for fields still to be
multiplied by `W.a` at the end; `wash` is the corresponding interaction.

The basic wave calculation (`wc_loft`) passes from the assumed transport
law on the beam amplitude to information on the wave operator applied
to the carrier. Multiply by the transport profile from `Supply`. In
`Prospect.wave` the product rule and the profile's own transport then
give the desired oscillatory forcing. Meanwhile the leading jets have
the "ideal" form controlling the interaction.

Finally package field data, including amplitude and divergence
representatives, into a `Panel`. With a panel on the inner region
meeting the specifications of `Insert`, the outer and inner fields
can be joined using a radial cutoff subject to our estimates. This
reduces diffraction to that specification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix Ultra.Grow

open WJ Ultra
open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {I : Type} [Fintype I]
local notation "V₀" => I → ℝ

variable {W : Scale} {B : Hy (Beam I)} {δ d s L m : Hy ℝ}
variable {clock : Hy (X → ℝ)} {w : Hy (X → I → ℝ)} {χ : Hy (X → ℝ)}
variable {x : Hy X} {z : Hy Z}

/-! ## Jet bookkeeping -/

def paint (K : ℝ) (f : X → E) (x : X) :=
  rr K x • scaleJ K⁻¹ (j2 f x)

def wash (B : Beam I) (K : ℝ) (f : X → V₀) (x : X) :=
  (B.H x).resid (paint K f x)

def daub (K : ℝ) (c : X → ℝ) (x : X) : Cov :=
  (K⁻¹ • grad c x, K⁻¹^2 • hess c x)

section
variable {x : X} {K : ℝ} {f g : X → E} {c : X → ℝ}

lemma paint_congr (e : f =ᶠ[𝓝 x] g) :
    paint K f x = paint K g x := by rw [paint,paint,j2_congr e]

lemma paint_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    paint K (f+g) x = paint K f x + paint K g x := by
  rw [paint,j2_add (hf.of_le (by decide)) (hg.of_le (by decide)),scaleJ_add,smul_add]
  rfl

lemma paint_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    paint K (f-g) x = paint K f x - paint K g x := by
  rw [paint,j2_sub (hf.of_le (by decide)) (hg.of_le (by decide)),scaleJ_sub,smul_sub]
  rfl

lemma jcomm_eq (k : Jet2 ℝ) (l : Jet1 E) :
    jcomm k l = crossJet k.cov l := by
  unfold jcomm crossJet Jet2.cov
  exact Prod.ext rfl (funext fun _ => funext fun _ => by dsimp only; abel)

lemma paint_smul (hc : ContDiffAt ℝ ∞ c x) (hf : ContDiffAt ℝ ∞ f x) :
    paint K (c • f) x =
      c x • paint K f x + crossJet (daub K c x) (paint K f x).1 := by
  unfold paint
  rw [j2_smul (hc.of_le (by decide)) (hf.of_le (by decide)),jcomm_eq,
    scaleJ_add,scaleJ_smul,smul_add,smul_comm _ (c x),add_comm]
  congr 1
  ext <;>
    simp [scaleJ,crossJet,Jet2.cov,j2,j1,modGrad,daub,
      smul_add,smul_smul,sq,mul_comm,mul_left_comm,mul_assoc]

lemma resid_sub (l : LC I ℝ) (u v : Jet2 (V₀)) :
    l.resid (u-v) = l.resid u - l.resid v :=
  map_sub (LC.residL _ _ l) u v

variable {f g : X → I → ℝ} {B : Beam I}

lemma wash_congr (e : f =ᶠ[𝓝 x] g) : wash B K f x = wash B K g x :=
  congrArg (B.H x).resid (paint_congr e)

lemma wash_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    wash B K (f+g) x = wash B K f x + wash B K g x := by
  simp [wash,paint_add hf hg,LC.resid_add]

lemma wash_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    wash B K (f-g) x = wash B K f x - wash B K g x := by
  simp [wash,paint_sub hf hg,resid_sub]

lemma transport_bias (l : LC I ℝ) (s : l.a.IsSymm) (ξ : Cov) (u : Jet1 (V₀))
    (q : X) (v : V₀) :
    l.transport ξ u =
      l.transport ξ (u.1, u.2 - modGrad q v) -
        (2 * ((l.a *ᵥ q) ⬝ᵥ ξ.1)) • v := by
  classical
  rw [dotProduct_comm,mv_swap s]
  simp only [LC.transport_eq_vec,LC.vec_eq _ s,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    smul_sub,Finset.sum_sub_distrib]
  have e : (∑ i, (-2 * (l.a *ᵥ ξ.1) i) • modGrad q v i) =
      -((2 * (q ⬝ᵥ (l.a *ᵥ ξ.1))) • v) := by
    simp [dotProduct,Finset.mul_sum,Finset.sum_smul,modGrad,smul_smul,mul_assoc,
      mul_comm]
  rw [e]
  abel

lemma stitch_eq (hc : ContDiffAt ℝ ∞ c x) (hf : ContDiffAt ℝ ∞ f x)
    (s : (B.G x).IsSymm) (q : X) (v : V₀) :
    wc B.Q (c • f) x - c x • wc B.Q f x +
        (2 * ((B.G x *ᵥ q) ⬝ᵥ grad c x)) • v =
      (B.Q x).transport (jCov c x) (f x,grad f x - modGrad q v) := by
  rw [wc_smul _ (hc.of_le (by decide)) (hf.of_le (by decide)),jcomm_eq,add_sub_cancel_right]
  change (B.Q x).transport (jCov c x) (j1 f x) + _ = _
  exact add_eq_of_eq_sub (transport_bias _ s _ _ q v)
end

lemma cost_mv' (g : Hy (Matrix I I ℝ)) (u : Hy (V₀)) :
    ‖g *ᵥ u‖ ≲ ‖g‖ * ‖u‖ := by fvgrow []

omit [NormedSpace ℝ E] in
lemma sum_cost (f : Hy (Fin 4 → E)) : ∃ i, ‖∑ j, f j‖ ≲ ‖f i‖ := by
  have h : Ev (‖∑ j, f j‖ ≤ ∑ j, ‖f j‖) := .of_forall (norm_sum_le _ _)
  obtain ⟨i,k⟩ := sum_rep (fun j => ‖f j‖)
  exact ⟨i,by ugrow [h,k]⟩

lemma cost_lower (l : Hy (LC I ℝ)) (u : Hy (Jet1 (V₀))) :
    ‖l.lower u‖ ≲ ‖l.2‖ * ‖u‖ := by
  unfold LC.lower
  obtain ⟨i,k⟩ := sum_cost (fun i => l.b i *ᵥ u.2 i)
  fvgrow [k]

lemma cost_box (g : Hy Mat4) (h : Hy (Hess (V₀))) :
    ‖boxJet g h‖ ≲ ‖g‖ * ‖h‖ := by fvgrow []

lemma transport_exact {l : LC I ℝ} (s : l.a.IsSymm) (ξ : Cov) (u : Jet1 (V₀)) :
    l.transport ξ u = (∑ i, (-2 * (l.a *ᵥ ξ.1) i) • u.2 i)
      - (boxJet l.a ξ.2 • u.1 + ∑ i, ξ.1 i • (l.b i *ᵥ u.1)) := by
  classical
  simp [LC.transport_eq_vec,LC.vec_eq _ s,LC.phasePot,Matrix.add_mulVec,
    Matrix.smul_mulVec,Matrix.sum_mulVec]

lemma cost_transport {l : Hy (LC I ℝ)} (h : Ev l.a.IsSymm) (ξ : Hy Cov)
    (u : Hy (Jet1 (V₀))) :
    ‖l.transport ξ u‖ ≲
      ‖l.a‖ * ‖ξ.1‖ * ‖u.2‖ + (|boxJet l.a ξ.2| + ‖l.2‖ * ‖ξ.1‖)*‖u.1‖ := by
  have e := h.mono fun s => transport_exact s ξ u
  obtain ⟨i,a⟩ := sum_cost (fun i => (-2 * (l.a *ᵥ ξ.1) i) • u.2 i)
  obtain ⟨j,b⟩ := sum_cost (fun i => ξ.1 i • (l.b i *ᵥ u.1))
  fvgrow [e,a,b]

lemma cost_cross (ξ : Hy Cov) (v : Hy (Jet1 (V₀))) :
    ‖crossJet ξ v‖ ≲ ‖ξ‖ * ‖v‖ := by
  simp only [← crossJetL_apply]; vgrow []

def pitch (W : Scale) (x : Hy X) : Hy ℝ := (W.K * rr W.K x)⁻¹
lemma pitches (W : Scale) (x : Hy X) :
    Ev (0 < rr W.K x ∧ 0 < pitch W x) ∧ pitch W x ≲ 1 := by
  unfold pitch
  constructor <;> ugrow [axes W,rr_size W x]

local notation "R₀" => rr W.K x
local notation "p₀" => pitch W x

structure Booth (W : Scale) (B : Hy (Beam I)) (x : Hy X) : Prop
    extends Beam.At W B x where
  little : rr W.K x ≺ 1

lemma Studio.booth (p : Studio W B δ d s clock w) (u : Page δ x) : Booth W B x :=
  ⟨p.page_data u,by unfold Page at u; ugrow [u,p.patch.small,rr_size W x,radius_le x,axes W]⟩

abbrev CD (x : Hy X) (f : Hy (X → E)) := Ev (ContDiffAt ℝ ∞ f x)

variable {A C M : Hy ℝ} {c : Hy (X → ℝ)} {f : Hy (X → I → ℝ)}

/-- The scalar multiplier allows poorer Hessian control off its box. -/
structure Needle (W : Scale) (B : Hy (Beam I)) (x : Hy X) (c : Hy (X → ℝ)) (C : Hy ℝ) :
    Prop where
  cd : CD x c
  grad : rr W.K x * ‖grad c x‖ ≲[W.sub] C
  box : rr W.K x^2 * boxJet (B.G x) (hess c x) ≲[W.sub] C
  hess : rr W.K x^2 * ‖hess c x‖ ≲[W.sub] W.K*rr W.K x*C

omit [Fintype I] in
lemma Needle.daub_cost (k : Needle W B x c C) :
    ‖daub W.K c x‖ ≲[W.sub] p₀*C := by
  unfold daub pitch
  vgrow [k.grad,k.hess,pitches W x]

lemma Needle.paint_cost (k : Needle W B x c C) (sm : CD x f) :
    ‖paint W.K (c • f) x - c x • paint W.K f x‖
      ≲[W.sub] p₀*C*‖paint W.K f x‖ := by
  have e := (k.cd.and sm).mono fun h => show paint W.K (c • f) x - c x • paint W.K f x =
      crossJet (daub W.K c x) (paint W.K f x).1 from by
    rw [paint_smul h.1 h.2,add_sub_cancel_left]
  vgrow [e,cost_cross (daub W.K c x) (paint W.K f x).1,k.daub_cost]

namespace Booth
variable (o : Booth W B x)
include o

lemma principal : ‖(B.Q x).a‖ ≲[W.sub] 1 := by
  change ‖B.G x‖ ≲[_] _
  have a : ‖fault (B.G x)‖ ≲[W.sub] R₀ + W.a^2 := o.metric.value
  ugrow [cost_fault (B.G x),a,o.little,axes W]

lemma other : R₀ * ‖(B.Q x).2‖ ≲[W.sub] 1 := by
  ugrow [o.low.value,o.little,axes W]

lemma stitch (k : Needle W B x c C) (sm : CD x f)
    {q : Hy X} {v : Hy (V₀)}
    (low : R₀ * ‖f x‖ ≲[W.sub] A)
    (err : R₀^2 * ‖grad f x - modGrad q v‖ ≲[W.sub] A) :
    R₀^3 * ‖wc B.Q (c • f) x - c x • wc B.Q f x +
      (2 * ((B.G x *ᵥ q) ⬝ᵥ grad c x)) • v‖ ≲[W.sub] C*A := by
  have e := (k.cd.and (sm.and o.symm)).mono fun h =>
    congrArg norm (stitch_eq (B := B) h.1 h.2.1 h.2.2 q v)
  have a := cost_transport (l := B.Q x) o.symm (jCov c x) (f x,grad f x - modGrad q v)
  have b : R₀^2 * boxJet (B.Q x).a (hess c x) ≲[W.sub] C := k.box
  unfold jCov at a e
  dsimp only at a
  ugrow [e,a,k.grad,b,low,err,o.principal,o.other]

lemma screen_cost {u : Hy (X → E)} (k : Screen W x A u) :
    CD x u ∧ (R₀ * ‖grad u x‖ ≲[W.sub] A) ∧
    R₀^2 * ‖hess u x‖ ≲[W.sub] A := by
  have t : Ev ((1:ℝ) ≠ 0) := by ugrow []
  have l : R₀ ≲[W.sub] 1 := by ugrow [o.little]
  exact ⟨k.cd t (rr_ne ..),
    by ugrow [(k.grad t (rr_ne ..) l).value],
    by ugrow [(k.hess t (rr_ne ..) l).value]⟩

lemma needle (k : Screen W x C c) : Needle W B x c C := by
  obtain ⟨d,g,h⟩ := o.screen_cost k
  refine ⟨d,g,?_,by ugrow [h,axes W,rr_size W x]⟩
  change R₀^2 * boxJet (B.Q x).a _ ≲[_] _
  fvgrow [h,o.principal]

lemma screen_wc (k : Screen W x A f) :
    R₀^2 * ‖wc B.Q f x‖ ≲[W.sub] A := by
  obtain ⟨_,g,h⟩ := o.screen_cost k
  have v := cost_lower (B.Q x) (j1 f x)
  unfold wc LC.resid j2 j1
  dsimp only
  unfold j1 at v
  fvgrow [v,k.value,g,h,o.principal,o.other,o.little]

lemma op : CD x B.Q := by
  have a := (o.screen_cost o.metric).1
  have b := (o.screen_cost o.low).1
  filter_upwards [a,b] with i a b
  have c : ContDiffAt ℝ ∞ B.G x := by
    simpa using (a.add (contDiffAt_const (c := eta 4)))
  exact c.prodMk b

lemma test (v : Hy (Jet2 (V₀))) :
    ‖(B.H x).resid v‖ ≲[W.sub] ‖v‖ := by
  fvgrow [o.hnorm.2]

lemma wash_lip (v : Hy (Jet2 (V₀))) :
    ‖wash B W.K f x - (B.H x).resid v‖ ≲[W.sub] ‖paint W.K f x - v‖ := by
  simp only [wash,← resid_sub]
  exact o.test _

end Booth

lemma screen_loupe {f : Hy (X → E)} (k : Screen W x A f) : Loupe W x A f :=
  k.shrink (by ugrow []) (rr_ne ..) (by ugrow [axes W]) (by ugrow [axes W, rr_size W x])

/-! ## The carrier -/

section
variable (B : Beam I) (K : ℝ) (i : Bool)

def flagAmp (x : X) := (radius x)⁻¹ • B.amp i x
def quarter (x : X) := π/2 + K * cone i x
def loft (x : X) := wavelet (flagAmp B i x) (quarter K i x)
def glance (x : X) := ideal K i x (B.amp i x)
def kick (x : X) := (-K) • B.coneAmp i (K*cone i x) x
def turnBack (x : X) := π/2 + K * (sign i * radius x)
def lowering (x : X) : (V₀) × (V₀) :=
  (B.coneAmp i (turnBack K i x) x, B.coneAmp i (turnBack K i x + π/2) x)

lemma flag_call (x : X) (θ : ℝ) :
    B.coneAmp i θ x = wavelet (flagAmp B i x) θ := (wavelet_smul ..).symm

lemma low_call (x : X) :
    loft B K i x = wavelet (lowering B K i x) (K*x 0) := by
  rw [loft,lowering,flag_call,flag_call,← wavelet_shift]
  unfold quarter cone turnBack
  congr 1
  ring

variable {x : X}

omit [Fintype I] in
lemma quarter_sm (hx : 0 < radius x) :
    ContDiffAt ℝ 2 (quarter K i) x :=
  contDiffAt_const.add (contDiffAt_const.mul (cd_cone hx i))

lemma jCov_quarter (hx : 0 < radius x) :
    jCov (quarter K i) x = K • jCov (cone i) x := by
  have e := congrArg Jet2.cov (j2_add (g := K • cone i) (contDiffAt_const (c := π/2))
    ((cd_cone hx i).const_smul K))
  rw [j2_const_smul] at e
  change jCov (quarter K i) x = _ at e
  rw [e]
  simp [j2,j1,Jet2.cov,jCov]
  constructor <;> ext <;> simp only [grad,hess] <;> unfold pd <;> simp

lemma wc_loft (hx : 0 < radius x)
    (opt : symb (B.G x) (grad (cone i) x) = 0)
    (ha : ContDiffAt ℝ 2 (flagAmp B i) x) :
    wc B.Q (loft B K i) x =
      wc B.Q (B.coneAmp i (quarter K i x)) x +
      K • (B.Q x).transport (jCov (cone i) x) (j1 (B.coneAmp i (quarter K i x + π/2)) x) := by
  have j := jCov_quarter K i hx
  have zero (v : V₀) :
      (B.Q x).resid (0,topHess (grad (quarter K i) x) v) = 0 := by
    have e : grad (quarter K i) x = K • grad (cone i) x := congrArg Prod.fst j
    unfold Beam.G at opt
    rw [symb_eq] at opt
    simp [LC.resid,LC.lower,boxJet_topHess,e,symb_eq,Matrix.mulVec_smul,
      smul_dotProduct,dotProduct_smul,opt]
  unfold loft
  rw [wc,j2_wavelet ha (quarter_sm K i hx),resid_sub,zero,sub_zero,LC.resid_add,j]
  simp only [← flag_call]
  rw [← crossJetL_apply,map_smul,smul_apply,LC.resid_smul]
  rfl

lemma grad_loft (hx : 0 < radius x) (ha : ContDiffAt ℝ 2 (flagAmp B i) x) :
    grad (loft B K i) x - modGrad (grad (cone i) x) (kick B K i x) =
      grad (B.coneAmp i (quarter K i x)) x := by
  have d := ha.differentiableAt (by decide)
  have g : grad (quarter K i) x = K • grad (cone i) x :=
    congrArg Prod.fst (jCov_quarter K i hx)
  have e : quarter K i x + π/2 = K * cone i x + π := by unfold quarter; ring
  unfold loft
  simp only [kick, show B.coneAmp i =
    (fun θ x => wavelet (flagAmp B i x) θ) by funext θ x; exact flag_call ..]
  funext j
  have p : pd j (quarter K i) x = K * grad (cone i) x j := congrFun g j
  simp only [Pi.sub_apply,modGrad]
  change pd j _ x - _ = pd j _ x
  rw [pd_wavelet d ((quarter_sm K i hx).differentiableAt (by decide)),
    pd_wavelet_fixed d,p,e,wavelet_add_pi]
  simp [smul_smul,mul_comm]

end

structure Viewpoint (W : Scale) (B : Hy (Beam I)) (x : Hy X) : Prop
    extends Booth W B x where
  exterior : Exterior W x

namespace Viewpoint
variable (o : Viewpoint W B x) (i : Bool)
include o

lemma pos : Ev (0 < radius x) := (rim o.exterior).mono And.left

lemma flag : Screen W x R₀⁻¹ (flagAmp B i) := by
  have e := rim o.exterior
  have r : Screen W x R₀ radius :=
    (mag_radius _ o.pos (by ugrow [e])).mono (by ugrow [e])
  refine ((r.inv ?_ ?_).smul (o.amp o.exterior i)).mono (by ugrow [])
  all_goals simp only [zoom_zero]; ugrow [e]

lemma amp_sm : Ev (ContDiffAt ℝ 2 (flagAmp B i) x) :=
  (o.screen_cost (o.flag i)).1.mono fun h => h.of_le (by decide)

lemma loft_sm : CD x (loft B W.K i) := by
  filter_upwards [o.pos,(o.screen_cost (o.flag i)).1] with j hx ha
  exact cd_wavelet ha (contDiffAt_const.add (contDiffAt_const.mul (cd_cone hx i)))

lemma call (θ : Hy ℝ) : Screen W x R₀⁻¹ (B.coneAmp i θ) := by
  unfold Screen Magnify
  simp only [flag_call]
  exact sj_wavelet (o.flag i) (JAt.const (by ugrow []))

lemma lowering_loupe : Loupe W x R₀⁻¹ (lowering B W.K i) := by
  have r : Loupe W x (W.K⁻¹^2) (fun y => radius y - radius x) :=
    mag_radius_var _ o.pos (by ugrow [rim o.exterior,axes W])
  have k : Loupe W x 1 (fun y => turnBack W.K i y - turnBack W.K i x) := by
    simp only [turnBack,add_sub_add_left_eq_sub,← mul_sub]
    exact ((JAt.const (A := W.K) (by ugrow [])).mul
      ((JAt.const (A := 1) (by ugrow [])).mul r)).mono (by ugrow [axes W])
  unfold Loupe Magnify lowering
  simp only [flag_call]
  refine (sj_wavelet (screen_loupe (o.flag i)) ?_).prodMk
    (sj_wavelet (screen_loupe (o.flag i)) ?_)
  · simp only [zoom_zero]; exact k
  · simp only [zoom_zero,add_sub_add_right_eq_sub]; exact k

lemma loft_value : R₀ * ‖loft B W.K i x‖ ≲[W.sub] 1 := by
  simp only [loft,← flag_call]
  ugrow [(o.call i (quarter W.K i x)).value]

lemma loft_err : R₀^2 *
    ‖grad (loft B W.K i) x - modGrad (grad (cone i) x) (kick B W.K i x)‖ ≲[W.sub] 1 := by
  have e := (o.pos.and (o.amp_sm i)).mono fun h =>
    congrArg norm (grad_loft B W.K i h.1 h.2)
  ugrow [e,(o.screen_cost (o.call i (quarter W.K i x))).2.1]

lemma loft_cost : R₀^3 * ‖wc B.Q (loft B W.K i) x‖ ≲[W.sub] 1 + R₀*W.K*W.a^2 := by
  have e := (o.pos.and (o.optical.and (o.amp_sm i))).mono fun h =>
    wc_loft B W.K i h.1 (h.2.1 h.1 i) h.2.2
  vgrow [e,o.screen_wc (o.call i (quarter W.K i x)),
    o.transport o.exterior i (quarter W.K i x + π/2),pitches W x,W.K_pos]

lemma loft_paint : ‖paint W.K (loft B W.K i) x - glance B W.K i x‖ ≲[W.sub] p₀ := by
  have r := rim o.exterior
  have v : Stage.Valid (W := W) ⟨x,R₀,1,cone i⟩ :=
    Stage.valid_cone (by ugrow [o.little]) (by ugrow [r,W.K_pos]) o.pos (by ugrow [r]) i
  have cost : ‖scaleJ W.K⁻¹ (j2 (loft B W.K i) x) -
      carrier (grad (cone i) x) (flagAmp B i x) (quarter W.K i x)‖
      ≲[W.sub] R₀⁻¹ / (W.K*R₀) := by
    refine (Stage.Pan.carrier_estimate (θ := π/2)
      (f := fun φ y => wavelet (flagAmp B i y) (φ + W.K * cone i y))
      v (o.flag i) (by ugrow []) ?_).value
    unfold Stage.Pan
    simp only [sub_self]
    exact JAt.zero
  have e : Ev (paint W.K (loft B W.K i) x - glance B W.K i x =
      R₀ • (scaleJ W.K⁻¹ (j2 (loft B W.K i) x) -
        carrier (grad (cone i) x) (flagAmp B i x) (quarter W.K i x))) := by
    filter_upwards [r] with j r
    rw [paint,glance,ideal_carrier,flagAmp,carrier_smul,smul_sub,r.2.2,
      smul_smul,mul_inv_cancel₀ r.1.ne',one_smul,quarter,add_comm (π/2)]
  unfold pitch
  vgrow [e,cost]
end Viewpoint

lemma wavelet_cost (A : Hy (E × E)) (θ : Hy ℝ) : ‖wavelet A θ‖ ≲ ‖A‖ := by
  unfold wavelet
  vgrow [(sj_trig θ).1.val,(sj_trig θ).2.val]

lemma carrier_cost [FiniteDimensional ℝ E] {ξ : Hy X} (h : ‖ξ‖ ≲ 1) (A : Hy (E × E))
    (θ : Hy ℝ) : ‖carrier ξ A θ‖ ≲ ‖A‖ := by
  unfold carrier
  fvgrow [h,wavelet_cost A θ,wavelet_cost A (θ + π/2)]

lemma cone_grad_cost (hx : Ev (0 < radius x)) (i : Bool) :
    ‖grad (cone i) x‖ ≲ 1 := by
  have e := hx.mono fun h => congrArg norm (eye_grad h i)
  ugrow [e,Q_cost (hx.mono fun h => eye_round h i)]

namespace Viewpoint
variable (o : Viewpoint W B x) (i : Bool)
include o

lemma glance_cost : ‖glance B W.K i x‖ ≲[W.sub] 1 := by
  simp only [glance,ideal_carrier]
  ugrow [carrier_cost (cone_grad_cost o.pos i) (B.amp i x) (W.K*cone i x + π/2),
    (o.amp o.exterior i).value]

lemma loft_jet : ‖paint W.K (loft B W.K i) x‖ ≲[W.sub] 1 := by
  vgrow! [o.glance_cost i,o.loft_paint i,pitches W x]
end Viewpoint

/-! ## The outer solution -/

section

variable (B : Beam I) (K d : ℝ) (w : X → I → ℝ) (χ : X → ℝ)
local notation "Y" => earing B d w χ

def aim (i : Bool) (x : X) :=
  (K * χ x * (B.coeff i x ⬝ᵥ w x)) • B.coneAmp i (K*cone i x) x

def target (x : X) := (K * χ x) • B.forcing K w x

def outside (i : Bool) := Y i • loft B K i
def outer := outside B K d w χ true + outside B K d w χ false

def lowered := Y true • lowering B K true + Y false • lowering B K false

def scan (i : Bool) := Y i • glance B K i
def sketch := scan B K d w χ true + scan B K d w χ false

lemma low_outer (x : X) :
    outer B K d w χ x = wavelet (lowered B K d w χ x) (K*x 0) := by
  simp only [lowered,outer,outside,Pi.add_apply,Pi.smul_apply',low_call,wavelet_add,wavelet_smul]

lemma aim_total (x : X) :
    target B K w χ x = aim B K w χ true x + aim B K w χ false x := by
  simp [target,Beam.forcing,aim,smul_add,smul_smul,add_comm]

end

structure Print (W : Scale) (B : Hy (Beam I)) (s : Hy ℝ) (x : Hy X)
    (M : Hy ℝ) (f : Hy (X → V₀)) (v : Hy (V₀)) (j : Hy (Jet2 (V₀))) : Prop where
  jet : ‖paint W.K f x‖ ≲[W.sub] s*M
  sketch : ‖paint W.K f x - j‖ ≲[W.sub] W.a^2*s*M
  wave : W.a^2 * rr W.K x^2 * ‖wc B.Q f x - v‖ ≲[W.sub] s*M
  far : ‖wash B W.K f x‖ ≲[W.sub] W.a^2*s*M
  near : Ev (radius x ≤ Beam.seam W s / 2) →
    W.K * rr W.K x * ‖wash B W.K f x‖ ≲[W.sub] s*M

lemma Print.add {g : Hy (X → V₀)} {v v' : Hy (V₀)} {j j' : Hy (Jet2 (V₀))}
    (a : Print W B s x M f v j) (b : Print W B s x M g v' j')
    (cf : CD x f) (cg : CD x g) :
    Print W B s x M (f+g) (v+v') (j+j') := by
  have h := cf.and cg
  have e := h.mono fun k => paint_add (K := W.K) k.1 k.2
  have l := h.mono fun k => wash_add (K := W.K) (B := B) k.1 k.2
  constructor
  · vgrow [a.jet,b.jet,e]
  · have k := e.mono fun e => (congrArg (· - (j+j')) e).trans (add_sub_add_comm ..)
    vgrow [k,a.sketch,b.sketch]
  · have k := h.mono fun h => (congrArg (· - (v+v')) (wc_add B.Q (h.1.of_le (by decide))
        (h.2.of_le (by decide)))).trans (add_sub_add_comm ..)
    vgrow [k,a.wave,b.wave]
  · vgrow [l,a.far,b.far]
  · intro n; vgrow [l,a.near n,b.near n]

lemma Spacing.pitch_low (P : Spacing W d s L m) (n : Ev (m ≤ radius x)) :
    p₀ * (L + R₀) ≲[W.sub] W.a^2 * s := by
  unfold pitch
  ugrow [P.waist,n,P.gain,axes W,P.seam,rr_size W x]

lemma Spacing.pitch_high (P : Spacing W d s L m)
    (n : Ev (radius x ≤ Beam.seam W s / 2)) :
    (R₀ ≲[W.sub] s) ∧ W.a^2*s ≲[W.sub] p₀ := by
  have k : Ev (0 ≤ radius x) := .of_forall (radius_nonneg _)
  unfold pitch
  unfold Beam.seam at n
  constructor <;> ugrow [n,k,P.gain,axes W,rr_size W x]

lemma Piece.early_cost (p : Piece W B δ d s L m clock w χ)
    (n : Ev (m ≤ radius x)) (t : Ev (radius x ≤ Beam.seam W s / 2)) :
    L + R₀ ≲[W.sub] s := by
  have k : L ≲[W.sub] s := p.short.resolve_right fun a => by
    obtain ⟨_,h,b,c,d⟩ := (a.and (t.and (n.and p.P.seam.1))).exists
    linarith
  ugrow [k,(p.P.pitch_high t).1]

/-- Pricing one summand; the useful bounds on the multiplier. -/
structure Prospect (W : Scale) (B : Hy (Beam I)) (δ d s L m : Hy ℝ)
    (clock : Hy (X → ℝ)) (w : Hy (X → V₀)) (χ : Hy (X → ℝ))
    (x : Hy X) (M : Hy ℝ) (i : Bool) : Prop where
  p : Piece W B δ d s L m clock w χ
  page : Page δ x
  yard : Ev (m ≤ radius x)
  k : EaringCost W s L (B.G x) x M (earing B d w χ i)

lemma Piece.view (p : Piece W B δ d s L m clock w χ)
    (u : Page δ x) (n : Ev (m ≤ radius x)) : Viewpoint W B x :=
  ⟨p.booth u,spaced_rim p.P (by ugrow [n,p.P.seam])⟩

namespace Prospect
variable {i : Bool} (t : Prospect W B δ d s L m clock w χ x M i)
include t

local notation "Y" => earing B d w χ i
local notation "G" => loft B W.K i
local notation "F" => outside B W.K d w χ i

lemma o : Viewpoint W B x := t.p.view t.page t.yard

lemma needle : Needle W B x Y ((L + R₀)*M) :=
  ⟨t.p.earing_sm t.o.pos i,t.k.grad,t.k.wave,t.k.hess⟩

lemma heights :
    ((L + R₀)*M ≲[W.sub] M) ∧
    (p₀ * (L + R₀) ≲[W.sub] W.a^2 * s) ∧
    (Y x ≲[W.sub] (L + R₀)*M) ∧
    Y x ≲[W.sub] s^8*M := by
  refine ⟨?_,t.p.P.pitch_low t.yard,?_,?_⟩
  all_goals ugrow [t.k.low,t.o.little,t.p.P.extent,t.p.P.gain,pitches W x]

lemma wave :
    W.a^2*R₀^2 * ‖wc B.Q F x - aim B W.K w χ i x‖ ≲[W.sub] s*M := by
  have st := t.o.stitch t.needle (t.o.loft_sm i) (t.o.loft_value i) (t.o.loft_err i)
  have e : Ev (wc B.Q F x - aim B W.K w χ i x =
      (wc B.Q (Y • G) x - Y x • wc B.Q G x +
        (2 * ((B.G x *ᵥ grad (cone i) x) ⬝ᵥ grad Y x)) • kick B W.K i x) +
      Y x • wc B.Q G x) := by
    filter_upwards [t.p.earing_law t.page t.o.pos i] with j h
    rw [add_right_comm,sub_add_cancel,Beam.G,h,kick,smul_smul,
      mul_neg,mul_comm _ W.K,← mul_assoc,neg_smul]
    rfl
  have k := t.heights
  unfold pitch at k
  vgrow [st,e,k,axes W,t.p.P.gain,t.o.loft_cost i,pitches W x]

lemma err :
    ‖paint W.K F x - Y x • glance B W.K i x‖ ≲[W.sub] p₀*(L + R₀)*M := by
  unfold outside
  have e : Ev (paint W.K (Y • G) x - Y x • glance B W.K i x =
      paint W.K (Y • G) x - Y x • paint W.K G x +
        Y x • (paint W.K G x - glance B W.K i x)) :=
    .of_forall (fun [_] => by rw [smul_sub, sub_add_sub_cancel])
  vgrow [e,t.needle.paint_cost (t.o.loft_sm i),t.o.loft_jet i,
    t.o.loft_paint i,t.heights.2.2.1]

lemma splash :
    ‖wash B W.K F x - Y x • (B.H x).resid (glance B W.K i x)‖ ≲[W.sub]
      p₀*(L + R₀)*M := by
  simp only [← LC.resid_smul]
  ugrow [t.o.wash_lip (f := F) (Y x • glance B W.K i x),t.err]

lemma bounds : Print W B s x M F (aim B W.K w χ i x) (scan B W.K d w χ i x) := by
  have e : ‖paint W.K F x - Y x • glance B W.K i x‖ ≲[W.sub] W.a^2*s*M := by
    ugrow [t.err,t.heights.2.1]
  have a : ‖(B.H x).resid (glance B W.K i x)‖ ≲[W.sub] W.a^2+p₀ :=
    t.o.ideal t.o.exterior i
  refine ⟨?_,e,t.wave,?_,?_⟩
  · vgrow! [e,t.o.glance_cost i,t.heights.2.2.2,t.p.P.gain,axes W]
  · vgrow! [t.splash,a,t.heights.2,t.p.P.gain]
  · intro n
    have h := t.p.P.pitch_high n
    have l := t.splash
    unfold pitch at h l a
    vgrow! [h,l,a,t.p.early_cost t.yard n,t.p.P.gain,t.heights.2.2.2]
end Prospect

namespace Piece
variable (p : Piece W B δ d s L m clock w χ)
include p

lemma out_cd (u : Page δ x) (n : Ev (m ≤ radius x)) (i : Bool) :
    CD x (Drum.outside B W.K d w χ i) := by
  have t := p.view u n
  exact ((p.earing_sm t.pos i).and (t.loft_sm i)).mono fun h => h.1.smul h.2

lemma outer_cd (u : Page δ x) (n : Ev (m ≤ radius x)) :
    CD x (outer B W.K d w χ) :=
  ((p.out_cd u n true).and (p.out_cd u n false)).mono fun h => h.1.add h.2

lemma outer_past (u : Page δ x) (n : Ev (m ≤ radius x)) :
    Ev (clock x ≤ 0 → outer B W.K d w χ x = 0) := by
  have k := p.earing_past u (p.view u n).pos
  filter_upwards [k true,k false] with i a b h
  simp [outer,Drum.outside,Pi.smul_apply',a h,b h]

lemma outer_lower :
    ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ x : Hy X, Page δ x → Ev (m ≤ radius x) →
      Loupe W x A (lowered B W.K d w χ) := by
  obtain ⟨C,h,k⟩ := p.earing_zoom
  refine ⟨C*W.K,by ugrow [h,W.K_poly],fun x u n => ?_⟩
  have v := p.view u n
  exact (((k _ u v.exterior true).smul (v.lowering_loupe true)).add
    ((k _ u v.exterior false).smul (v.lowering_loupe false))).mono
      (by ugrow [rr_size W x,axes W])

lemma outer_disk :
    Disk W (fun z M => Page δ (ray z) → Ev (m ≤ radius (ray z)) →
      Print W B s (ray z) M (outer B W.K d w χ)
        (target B W.K w χ (ray z)) (sketch B W.K d w χ (ray z))) := by
  drum [p.earing_disk true,p.earing_disk false] with z M a b u n
  have e := (p.view u n).exterior
  have t : Prospect W B δ d s L m clock w χ (ray z) M true := ⟨p,u,n,a u e⟩
  have v : Prospect W B δ d s L m clock w χ (ray z) M false := ⟨p,u,n,b u e⟩
  simp only [aim_total]
  exact t.bounds.add v.bounds (p.out_cd u n _) (p.out_cd u n _)

end Piece

/-! ## Assembling the fields -/

structure Panel (I : Type) where
  field : X → I → ℝ
  base : X → (I → ℝ) × (I → ℝ)
  ink : Idx → X → I → ℝ

def Panel.plus (a b : Panel I) : Panel I :=
  ⟨a.field+b.field,a.base+b.base,a.ink+b.ink⟩
def Panel.mul (a : Panel I) (c : X → ℝ) : Panel I :=
  ⟨c • a.field,c • a.base,fun i => c • a.ink i⟩
def Panel.neg (a : Panel I) := a.mul (fun _ => -1)
def Panel.mark (a : Panel I) (x : X) :=
  ∑ i, rot (nxt i) (prv i) (a.ink i) x
def Panel.noise (a : Panel I) (B : Beam I) (K : ℝ) (x : X) :=
  (K*rr K x) • wash B K a.field x - a.mark x
def Panel.Fits (a b : Panel I) (x : X) :=
  a.field =ᶠ[𝓝 x] b.field ∧ a.base =ᶠ[𝓝 x] b.base ∧ ∀ i, a.ink i =ᶠ[𝓝 x] b.ink i

structure Fresh (W : Scale) (clock : Hy (X → ℝ)) (x : Hy X) (a : Hy (Panel I))
    (A : Hy ℝ) : Prop where
  cd : CD x a.field
  past : Ev (clock x ≤ 0 → a.field x = 0)
  call : Ev (a.field x = wavelet (a.base x) (W.K*x 0))
  base : Loupe W x A a.base
  ink i : CD x (a.ink i)

variable {a b : Hy (Panel I)}

namespace Fresh
variable (ha : Fresh W clock x a A)
include ha

lemma mono (h : A ≲[W.sub] C) : Fresh W clock x a C :=
  { ha with base := ha.base.mono h }

lemma plus (hb : Fresh W clock x b A) : Fresh W clock x (a.plus b) A where
  cd := (ha.cd.and hb.cd).mono fun h => h.1.add h.2
  past := (ha.past.and hb.past).mono fun h k => by simp [Panel.plus,h.1 k,h.2 k]
  call := (ha.call.and hb.call).mono fun h => by simp [Panel.plus,h,wavelet_add]
  base := ha.base.add hb.base
  ink i := ((ha.ink i).and (hb.ink i)).mono fun h => h.1.add h.2

lemma mul (k : Loupe W x 1 c) : Fresh W clock x (a.mul c) A where
  cd := (k.sm.and ha.cd).mono fun h => h.1.smul h.2
  past := ha.past.mono fun h e => by simp [Panel.mul,Pi.smul_apply',h e]
  call := ha.call.mono fun h => by simp [Panel.mul,Pi.smul_apply',h,wavelet_smul]
  base := (k.smul ha.base).mono (by ugrow [])
  ink i := (k.sm.and (ha.ink i)).mono fun h => h.1.smul h.2

lemma neg : Fresh W clock x a.neg A :=
  ha.mul (JAt.const (by ugrow []))

lemma congr (e : Ev (b.Fits a x)) : Fresh W clock x b A where
  cd := (ha.cd.and e).mono fun h => h.1.congr_of_eventuallyEq h.2.1
  call := (ha.call.and e).mono fun h => by
    rw [h.2.1.self_of_nhds,h.2.2.1.self_of_nhds,h.1]
  past := (ha.past.and e).mono fun h k => h.2.1.self_of_nhds.trans (h.1 k)
  base := ha.base.local_eq (e.mono fun k => k.2.1)
  ink i := ((ha.ink i).and e).mono fun h => h.1.congr_of_eventuallyEq (h.2.2.2 i)

lemma mark_plus (hb : Fresh W clock x b C) :
    Ev ((a.plus b).mark x = a.mark x + b.mark x) := by
  have h : Ev (∀ i, rot (nxt i) (prv i) ((a.plus b).ink i) x =
      rot (nxt i) (prv i) (a.ink i) x + rot (nxt i) (prv i) (b.ink i) x) :=
    ev_each fun i => ((ha.ink i).and (hb.ink i)).mono fun k =>
      rot_add _ _ (k.1.differentiableAt (by decide)) (k.2.differentiableAt (by decide))
  exact h.mono fun k => by simp [Panel.mark,k,Finset.sum_add_distrib]

lemma mark_mul (hc : CD x c) (r : Ev (∀ i j, rot i j c x = 0)) :
    Ev ((a.mul c).mark x = c x • a.mark x) := by
  have h : Ev (∀ i, rot (nxt i) (prv i) ((a.mul c).ink i) x =
      c x • rot (nxt i) (prv i) (a.ink i) x) := by
    apply ev_each; intro i
    filter_upwards [ha.ink i,hc,r] with j h k e
    exact (rot_smul _ _ (k.differentiableAt (by decide)) (h.differentiableAt (by decide))).trans
      (by rw [e,zero_smul,zero_add])
  exact h.mono fun k => by simp [Panel.mark,k,Finset.smul_sum]
end Fresh

abbrev Far (W : Scale) (s : Hy ℝ) (x : Hy X) := Ev (Beam.seam W s / 4 ≤ radius x)
abbrev Nearer (W : Scale) (s : Hy ℝ) (x : Hy X) := Ev (radius x ≤ Beam.seam W s / 2)

structure Clean (W : Scale) (B : Hy (Beam I)) (s : Hy ℝ) (x : Hy X) (M : Hy ℝ)
    (a : Hy (Panel I)) (v : Hy (V₀)) : Prop where
  jet : ‖paint W.K a.field x‖ ≲[W.sub] s*M
  wave : W.a^2*rr W.K x^2 * ‖wc B.Q a.field x - v‖ ≲[W.sub] s*M
  far : Far W s x → ‖wash B W.K a.field x‖ ≲[W.sub] W.a^2*s*M
  ink : Nearer W s x → ∀ i, ‖a.ink i x‖ ≲[W.sub] s*M
  noise : Nearer W s x → ‖a.noise B W.K x‖ ≲[W.sub] s*M

variable {v v' : Hy (I → ℝ)}

namespace Clean
variable (p : Clean W B s x M a v)
include p

lemma mono {N : Hy ℝ} (le : M ≲[W.sub] N) : Clean W B s x N a v :=
  ⟨by ugrow [le,p.jet],by ugrow [le,p.wave],fun h => by ugrow [le,p.far h],
    fun h i => by ugrow [le,p.ink h i],fun h => by ugrow [le,p.noise h]⟩

lemma eq (e : Ev (v = v')) : Clean W B s x M a v' := by
  have h := e.mono fun e => congrArg (fun w => ‖wc B.Q a.field x - w‖) e
  exact { p with wave := by ugrow [h,p.wave] }

lemma congr (e : Ev (b.Fits a x)) : Clean W B s x M b v := by
  constructor
  · have h := e.mono fun e => congrArg norm (paint_congr (K := W.K) e.1)
    ugrow [h,p.jet]
  · have h := e.mono fun e => congrArg (fun w => ‖w-v‖) (wc_congr (P := B.Q) (Q := B.Q) rfl e.1)
    ugrow [h,p.wave]
  · intro l
    have h := e.mono fun e => congrArg norm (wash_congr (B := B) (K := W.K) e.1)
    ugrow [h,p.far l]
  · intro l i
    have h := e.mono fun e => congrArg norm (e.2.2 i).self_of_nhds
    ugrow [h,p.ink l i]
  · intro l
    have h : Ev (‖b.noise B W.K x‖ = ‖a.noise B W.K x‖) := by
      filter_upwards [e] with j h
      have k : b.mark x = a.mark x := Finset.sum_congr rfl fun i _ =>
        rot_congr _ _ (h.2.2 i)
      rw [Panel.noise,Panel.noise,k,wash_congr h.1]
    ugrow [h,p.noise l]

lemma plus (q : Clean W B s x M b v') (ha : Fresh W clock x a A) (hb : Fresh W clock x b C) :
    Clean W B s x M (a.plus b) (v+v') := by
  have h := ha.cd.and hb.cd
  have e : Ev (wash B W.K (a.plus b).field x =
      wash B W.K a.field x + wash B W.K b.field x) :=
    h.mono fun k => wash_add k.1 k.2
  constructor
  · have k : Ev (paint W.K (a.plus b).field x =
        paint W.K a.field x + paint W.K b.field x) :=
      h.mono fun k => paint_add k.1 k.2
    vgrow [k,p.jet,q.jet]
  · have k : Ev (wc B.Q (a.plus b).field x - (v+v') =
        (wc B.Q a.field x-v)+(wc B.Q b.field x-v')) :=
      h.mono fun k => (congrArg (· - (v+v')) (wc_add _ (k.1.of_le (by decide))
        (k.2.of_le (by decide)))).trans (add_sub_add_comm ..)
    vgrow [k,p.wave,q.wave]
  · intro l; vgrow [e,p.far l,q.far l]
  · intro l i; change ‖a.ink i x + b.ink i x‖ ≲[_] _; vgrow [p.ink l i,q.ink l i]
  · intro l
    have k : Ev ((a.plus b).noise B W.K x = a.noise B W.K x + b.noise B W.K x) := by
      filter_upwards [e,ha.mark_plus hb] with i e k
      unfold Panel.noise
      rw [e,k,smul_add,add_sub_add_comm]
    vgrow [k,p.noise l,q.noise l]
end Clean

lemma paint_raw (W : Scale) (x : Hy X) (f : Hy (X → E)) :
    (rr W.K x * ‖f x‖ ≲ ‖paint W.K f x‖) ∧
    rr W.K x * ‖grad f x‖ ≲ W.K * ‖paint W.K f x‖ := by
  unfold paint scaleJ j2 j1
  dsimp only
  constructor <;> vgrow [axes W]

lemma Booth.tailor (o : Booth W B x) (k : Needle W B x c C)
    (cf : CD x f) (gap : C * ‖paint W.K f x‖ ≲[W.sub] W.a^2*A) :
    W.a^2*R₀^2 * ‖wc B.Q (c • f) x - c x • wc B.Q f x‖ ≲[W.sub] A := by
  have h := o.stitch k cf (A := W.K*R₀*‖paint W.K f x‖) (q := 0) (v := 0)
    (by ugrow [paint_raw W x f,axes W,rr_size W x])
    (by
      have e : modGrad 0 (0 : V₀) = 0 := by ext; simp [modGrad]
      simp only [e,sub_zero]
      ugrow [paint_raw W x f])
  simp only [smul_zero,add_zero] at h
  ugrow [h,gap,axes W,pitches W x]

lemma Booth.speck (o : Booth W B x) (k : Needle W B x c C)
    (cf : CD x f) (gap : C * ‖paint W.K f x‖ ≲[W.sub] A) :
    ‖wash B W.K (c • f) x - c x • wash B W.K f x‖ ≲[W.sub] p₀*A := by
  simp only [wash,← LC.resid_smul,← resid_sub]
  ugrow [o.test (paint W.K (c • f) x - c x • paint W.K f x),k.paint_cost cf,gap]

lemma Clean.mul (p : Clean W B s x M a v)
    (o : Booth W B x) (ha : Fresh W clock x a A) (k : Needle W B x c C)
    (val : c x ≲[W.sub] 1) (r : Ev (∀ i j, rot i j c x = 0))
    (gap : C * ‖paint W.K a.field x‖ ≲[W.sub] W.a^2*(s*M)) :
    Clean W B s x M (a.mul c) (c x • v) := by
  have sp : ‖wash B W.K (a.mul c).field x - c x • wash B W.K a.field x‖ ≲[W.sub]
      p₀*(W.a^2*(s*M)) := o.speck k ha.cd gap
  constructor
  · change ‖paint W.K (c • a.field) x‖ ≲[_] _
    vgrow! [k.paint_cost ha.cd,gap,pitches W x,axes W,val,p.jet]
  · change _ * ‖wc B.Q (c • a.field) x - _‖ ≲[_] _
    have e : Ev (wc B.Q (c • a.field) x - c x • v =
        wc B.Q (c • a.field) x - c x • wc B.Q a.field x + c x • (wc B.Q a.field x - v)) :=
      .of_forall (fun [_] => by rw [smul_sub,sub_add_sub_cancel])
    vgrow [e,o.tailor k ha.cd gap,p.wave,val]
  · intro l
    vgrow! [sp,pitches W x,val,p.far l]
  · intro l i
    change ‖c x • a.ink i x‖ ≲[_] _
    vgrow [val,p.ink l i]
  · intro l
    have e : Ev ((a.mul c).noise B W.K x =
        (W.K*R₀) • (wash B W.K (a.mul c).field x - c x • wash B W.K a.field x) +
        c x • a.noise B W.K x) := by
      filter_upwards [ha.mark_mul k.cd r] with i m
      rw [Panel.noise,Panel.noise,m,smul_sub,smul_sub,smul_comm (c x) (W.K*R₀),
        sub_add_sub_cancel]
    unfold pitch at sp
    vgrow [sp,e,p.noise l,val,axes W]

lemma Clean.neg (p : Clean W B s x M a v)
    (o : Booth W B x) (ha : Fresh W clock x a A) :
    Clean W B s x M a.neg (-v) := by
  have g : ∀ x : X, grad (fun _ => (-1:ℝ)) x = 0 := by intro; ext; simp [grad,pd]
  have h : ∀ x : X, hess (fun _ => (-1:ℝ)) x = 0 := by
    intro; ext; unfold hess pd; simp
  have n : Needle W B x (fun _ => -1) 0 := by
    constructor
    · exact .of_forall contDiffAt_const
    · simp only [g,norm_zero]; ugrow []
    · simp only [h,← boxJetL_apply,map_zero]; ugrow []
    · simp only [h,norm_zero]; ugrow []
  exact (p.mul o ha n (by ugrow []) (.of_forall (by simp [rot,pd])) (by ugrow [])).eq
    (.of_forall (by simp))

def Panel.mix (c : X → ℝ) (a b : Panel I) := a.plus ((b.plus a.neg).mul c)

lemma Fresh.mix (ha : Fresh W clock x a A) (hb : Fresh W clock x b A) (k : Loupe W x 1 c) :
    Fresh W clock x (Panel.mix c a b) A :=
  ha.plus ((hb.plus ha.neg).mul k)

lemma Clean.mix (p : Clean W B s x M a v) (q : Clean W B s x M b v)
    (o : Booth W B x) (ha : Fresh W clock x a A) (hb : Fresh W clock x b A)
    (k : Screen W x 1 c) (r : Ev (∀ i j, rot i j c x = 0))
    (gap : ‖paint W.K b.field x - paint W.K a.field x‖ ≲[W.sub] W.a^2*s*M) :
    Clean W B s x M (Panel.mix c a b) v := by
  have h := q.plus (p.neg o ha) hb ha.neg
  refine (p.plus (h.mul o (hb.plus ha.neg) (o.needle k)
      (by ugrow [k.value]) r ?_) ha
        ((hb.plus ha.neg).mul (screen_loupe k))).eq (.of_forall (by simp))
  have e : Ev (‖paint W.K (b.plus a.neg).field x‖ =
      ‖paint W.K b.field x - paint W.K a.field x‖) := by
    filter_upwards [ha.cd,hb.cd] with i ca cb
    have t : (b.plus a.neg).field = b.field - a.field := by
      funext z; simp [Panel.plus,Panel.neg,Panel.mul,Pi.smul_apply',sub_eq_add_neg]
    rw [t,paint_sub cb ca]
  ugrow [e,gap]

section
variable (a b : Panel I) {c : X → ℝ} {x : X}

lemma Panel.mix_zero (h : c =ᶠ[𝓝 x] fun _ => 0) : (mix c a b).Fits a x := by
  refine ⟨?_,?_,fun i => ?_⟩ <;> filter_upwards [h] with y e <;>
    simp [mix,plus,mul,Pi.smul_apply',e]

lemma Panel.mix_one (h : c =ᶠ[𝓝 x] fun _ => 1) : (mix c a b).Fits b x := by
  refine ⟨?_,?_,fun i => ?_⟩ <;> filter_upwards [h] with y e <;>
    simp [mix,plus,neg,mul,Pi.smul_apply',e]

end

/-! ## Joining to an inner solution -/

/-- Convert disk budget to effective budget for Cartesian estimates. -/
def ringside (W : Scale) (z : Hy Z) (M : Hy ℝ) : Hy ℝ :=
  R W z.1 * M / z.1

structure ProofSheet (W : Scale) (B : Hy (Beam I)) (δ s : Hy ℝ)
    (clock : Hy (X → ℝ)) (a : Hy (Panel I)) (q : Hy (X → V₀)) : Prop where
  fresh : ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ x : Hy X, Page δ x → Fresh W clock x a A
  clean : Disk W fun z M => Page δ (ray z) →
    Clean W B s (ray z) (ringside W z M) a (q (ray z))

lemma ProofSheet.plus {u v q : Hy (X → V₀)}
    (p : ProofSheet W B δ s clock a u)
    (n : ProofSheet W B δ s clock b v)
    (h : Ev (∀ x, u x + v x = q x)) :
    ProofSheet W B δ s clock (a.plus b) q := by
  obtain ⟨A,hA,f⟩ := p.fresh
  obtain ⟨C,hC,g⟩ := n.fresh
  refine ⟨⟨|A|+|C|,by ugrow [hA,hC],fun x u =>
    ((f x u).mono (by ugrow [])).plus ((g x u).mono (by ugrow []))⟩,?_⟩
  drum [p.clean,n.clean] with z M k l y
  exact ((k y).plus (l y) (f _ y) (g _ y)).eq (h.mono fun t => t _)

abbrev Dock (m : Hy ℝ) (x : Hy X) := Ev (radius x ≤ 2*m)
abbrev Sea (m : Hy ℝ) (x : Hy X) := Ev (m ≤ radius x)

lemma Spacing.screen (P : Spacing W d s L m) (x : Hy X) :
    Screen W x 1 (shell m) := mag_shell _ P.seam.1 (by ugrow [rr_size W x,P.seam,axes W])

lemma Spacing.trident (P : Spacing W d s L m) (x : Hy X) (a b : Hy (Panel I)) :
    (Dock m x ∧ Ev ((Panel.mix (shell m) a b).Fits a x)) ∨
    (Sea m x ∧ Ev ((Panel.mix (shell m) a b).Fits b x)) ∨
    (Dock m x ∧ Sea m x) := by
  by_cases k : Dock m x
  · by_cases l : Sea m x
    · exact .inr (.inr ⟨k,l⟩)
    refine .inl ⟨k,?_⟩
    filter_upwards [P.seam.1,ev_not.mpr l] with i h l
    apply Panel.mix_zero
    filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge l))]
      with y r using shell_zero h r.le
  · refine .inr (.inl (ev_and.mp ?_))
    filter_upwards [P.seam.1,ev_not.mpr k] with i h k
    refine ⟨by linarith,Panel.mix_one _ _ ?_⟩
    filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge k))]
      with y r using shell_one h r.le

/-- Desired properties on the inner region. -/
structure Insert (W : Scale) (B : Hy (Beam I)) (δ d s m : Hy ℝ)
    (clock : Hy (X → ℝ)) (w : Hy (X → V₀)) (χ : Hy (X → ℝ))
    (a : Hy (Panel I)) : Prop where
  fresh : ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ x : Hy X, Page δ x → Dock m x →
    Fresh W clock x a A
  clean : Disk W fun z M => Page δ (ray z) → Dock m (ray z) →
    Clean W B s (ray z) (ringside W z M) a 0 ∧
    (Sea m (ray z) → ‖paint W.K a.field (ray z) - sketch B W.K d w χ (ray z)‖
      ≲[W.sub] W.a^2*s*M)

def spread (B : Beam I) (K d : ℝ) (w : X → V₀) (χ : X → ℝ) : Panel I :=
  ⟨outer B K d w χ,lowered B K d w χ,0⟩

namespace Piece
variable (p : Piece W B δ d s L m clock w χ)
include p
local notation "out" => spread B W.K d w χ
local notation "goal" => target B W.K w χ

lemma spread_fresh :
    ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ x : Hy X, Page δ x → Sea m x →
      Fresh W clock x out A := by
  obtain ⟨A,h,k⟩ := p.outer_lower
  exact ⟨A,h,fun x u n => ⟨p.outer_cd u n,p.outer_past u n,.of_forall (low_outer ..),
    k x u n,fun _ => .of_forall contDiffAt_const⟩⟩

omit p in
lemma spread_clean (k : Print W B s x M (outer B W.K d w χ)
    (goal x) (sketch B W.K d w χ x)) :
    Clean W B s x M out (goal x) := by
  refine ⟨k.jet,k.wave,fun _ => k.far,fun _ i => ?_,fun l => ?_⟩
  · simp only [spread,Pi.zero_apply,norm_zero]; ugrow []
  · simp [spread,Panel.noise,Panel.mark,rot,pd]
    vgrow [k.near l]

lemma not_active (u : Dock m x) : ¬Active w χ x := by
  intro h
  obtain ⟨_,r,t,e⟩ := ((p.reach x h).1.and (u.and p.P.seam.1)).exists
  linarith

omit p in
lemma target_off (h : ¬Active w χ x) :
    Ev (goal =ᶠ[𝓝 x] 0) := by
  filter_upwards [ev_not.mpr h] with i h
  rcases not_and_or.mp h with a|a
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp a] with y k
    simp [target,Beam.forcing,k]
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp a] with y k
    simp [target,k]

omit p [NormedSpace ℝ E] in
lemma continuousSum {ι : Type} (s : Finset ι) {f : ι → X → E} {x : X}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x :=
  tendsto_finsetSum _ h

lemma target_cont (u : Page δ x) : Ev (ContinuousAt goal x) := by
  by_cases h : Active w χ x
  swap
  · exact (target_off h).mono fun e => continuousAt_const.congr e.symm
  have v : Viewpoint W B x := ⟨p.booth u,p.outside h⟩
  have e : Ev (∀ i, ContinuousAt (B.coeff i) x ∧ ContinuousAt (flagAmp B i) x) :=
    ev_each fun i => ((v.screen_cost (v.coeff v.exterior i)).1.and (v.amp_sm i)).mono
      fun k => ⟨k.1.continuousAt,k.2.continuousAt⟩
  filter_upwards [(v.screen_cost (p.cut x)).1,p.input.sm,v.pos,e] with j c sm hx e
  refine (continuousAt_const.mul c.continuousAt).smul
    (continuousSum _ (fun i _ => ContinuousAt.fun_smul ?_ ?_))
  · exact continuousSum _ fun _ _ =>
      (continuousAt_pi.mp (e i).1 _).mul (continuousAt_pi.mp sm.1.continuous.continuousAt _)
  · simp only [flag_call]
    have h := continuousAt_const (y := W.K) |>.mul
      (cd_cone (n := ∞) hx i).continuousAt
    exact ((Real.continuous_cos.continuousAt.comp h).smul (e i).2.fst).add ((Real.continuous_sin.continuousAt.comp h).smul (e i).2.snd)

lemma join (h : Insert W B δ d s m clock w χ a) :
    ProofSheet W B δ s clock (Panel.mix (shell m) a out) goal := by
  obtain ⟨A,hA,f⟩ := h.fresh
  obtain ⟨C,hC,g⟩ := p.spread_fresh
  let N : Hy ℝ := |A|+|C|
  have f' := fun x u l => (f x u l).mono (C := N) (by unfold N; ugrow [])
  have g' := fun x u l => (g x u l).mono (C := N) (by unfold N; ugrow [])
  refine ⟨⟨N,by unfold N; ugrow [hA,hC],fun x u => ?_⟩,?_⟩
  · rcases p.P.trident x a out with ⟨l,e⟩ | ⟨n,e⟩ | ⟨l,n⟩
    · exact (f' x u l).congr e
    · exact (g' x u n).congr e
    · exact (f' x u l).mix (g' x u n) (screen_loupe (p.P.screen x))
  drum [disk_round,disk_ne,h.clean,p.outer_disk] with z M hz ne i o u
  have size : M ≲ ringside W z M := by
    unfold ringside
    ugrow [Rprops W z.1,ne,axes W]
  have k := fun l => ((i u l).1.eq (v' := goal (ray z))
    ((target_off (p.not_active l)).mono fun e => e.self_of_nhds.symm))
  have r := fun n => (spread_clean (o u n)).mono (by ugrow [size] : M ≲[W.sub] ringside W z M)
  rcases p.P.trident (ray z) a out with ⟨l,e⟩ | ⟨n,e⟩ | ⟨l,n⟩
  · exact (k l).congr e
  · exact (r n).congr e
  refine (k l).mix (r n) (p.booth u) (f' _ u l) (g' _ u n)
    (p.P.screen _) (.of_forall (fun i j => congrFun ((shell_info _).2.2 i j) _)) ?_
  change ‖paint W.K (outer B W.K d w χ) _ - _‖ ≲[_] _
  have e := fun (x y j : Hy (Jet2 (I → ℝ))) =>
      show Ev (x-y = (x-j) - (y-j)) from .of_forall (by simp)
  vgrow [e (paint W.K (outer B W.K d w χ) (ray z)) (paint W.K a.field (ray z))
    (sketch B W.K d w χ (ray z)), (i u l).2 n,(o u n).sketch,size]
end Piece

/-! ## Reading the sheet -/

def total (B : Beam I) (K : ℝ) (w : X → V₀) (x : X) :=
  K • B.forcing K w x

lemma combine (W : Scale) (B : Hy (Beam I)) (s : Hy ℝ) (w : Hy (X → V₀)) :
    Ev (∀ x, target B W.K w (nearCut W s) x + target B W.K w (farCut W s) x =
      total B W.K w x) :=
  .of_forall (fun x => by rw [target,target,← add_smul,← mul_add]; simp [nearCut,farCut,total])

structure Ready (W : Scale) (B : Hy (Beam I)) (δ d s : Hy ℝ)
    (clock : Hy (X → ℝ)) (w : Hy (X → V₀)) (a : Hy (Panel I)) : Prop where
  p : Studio W B δ d s clock w
  sheet : ProofSheet W B δ s clock a (total B W.K w)

section
variable (K : ℝ) (B : Beam I) {x : X}

lemma paint_cd {f : X → E} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (paint K f) x := by
  have j := j2_cd h (m := ∞) (by decide)
  exact (rr_info K).1.contDiffAt.smul ((j.fst.fst.prodMk
    (j.fst.snd.const_smul K⁻¹)).prodMk (j.snd.const_smul (K⁻¹^2)))

lemma wash_cd {f : X → V₀} (h : ContDiffAt ℝ ∞ f x) (k : ContDiffAt ℝ ∞ B.H x) :
    ContDiffAt ℝ ∞ (wash B K f) x := by
  unfold wash
  simp only [← LC.residL_apply]
  exact ((LC.residL I ℝ).contDiff.contDiffAt.fun_comp x k).clm_apply (paint_cd K h)

lemma mark_cd {a : Panel I} (k : ∀ i, ContDiffAt ℝ ∞ (a.ink i) x) :
    ContDiffAt ℝ ∞ a.mark x :=
  ContDiffAt.sum fun i _ => cd_rot _ _ (k i) (by decide)

def Panel.showInk (a : Panel I) (i j : Idx) :=
  if j = nxt i then a.ink (prv i) else 0

lemma rot_nil (x : X) (i j : Idx) : rot i j (fun _ => (0 : E)) x = 0 := by simp [rot,pd]

lemma Panel.showMark (a : Panel I) (x : X) :
    ∑ i, ∑ j, rot i j (a.showInk i j) x = a.mark x := by
  have e (i) : ∑ j, rot i j (a.showInk i j) x =
      rot i (nxt i) (a.ink (prv i)) x := by
    rw [Finset.sum_eq_single_of_mem (nxt i) (Finset.mem_univ _)]
    · simp [showInk]
    · intro j _ h
      rw [showInk,ite_eq_right h]
      exact rot_nil ..
  simp only [e,mark]
  rw [cycle_sum (nxt 0),cycle_sum 0]
  rfl
end

lemma ring_mono {P Q : Hy X → Hy ℝ → Prop}
    (h : RingMajor W P) (k : ∀ x M, P x M → Q x M) : RingMajor W Q :=
  h.mono fun x _ => k x _

lemma ring_and {P Q : Hy X → Hy ℝ → Prop} (h : RingMajor W P) (k : RingMajor W Q) :
    RingMajor W (fun x M => P x M ∧ Q x M) :=
  h.and k

lemma ring_all {P : Hy X → Hy ℝ → Idx → Prop}
    (h : ∀ i, RingMajor W (fun x M => P x M i)) :
    RingMajor W (fun x M => ∀ i, P @x @M i) :=
  Major.all h

namespace Ready
variable (r : Ready W B δ d s clock w a)
include r

lemma total_ct (u : Page δ x) : Ev (ContinuousAt (total B W.K w) x) := by
  filter_upwards [r.p.near.target_cont u,r.p.far.target_cont u,combine W B s w] with i h k e
  rw [← show _ = total B W.K w from funext e]
  exact h.add k

lemma regular (u : Page δ x) : Ev (
    ContinuousAt (paint W.K a.field) x ∧
    ContinuousAt (wash B W.K a.field) x ∧
    ContinuousAt (wc B.Q a.field) x ∧
    ContinuousAt (a.noise B W.K) x ∧
    ∀ i, ContinuousAt (a.ink i) x) := by
  obtain ⟨_,_,k⟩ := r.sheet.fresh
  have o := r.p.booth u
  filter_upwards [(k x u).cd,ev_each (k x u).ink,o.op,o.hnorm.1] with i c d q h
  have l := (wash_cd W.K B c h).continuousAt
  exact ⟨(paint_cd _ c).continuousAt,l,(wc_cd q c (by decide)).continuousAt,
    ((continuousAt_const.mul (rr_info _).1.continuous.continuousAt).smul l).sub
      (mark_cd d).continuousAt,fun j => (d j).continuousAt⟩

lemma deliver {S : Hy (Set X)} {f : Hy (X → ℝ)}
    (hs : Ev (IsClosed S))
    (cf : ∀ x : Hy X, Page δ x → Ev (ContinuousAt f x))
    (k : ∀ (x : Hy X) (M : Hy ℝ), Ev (x ∈ S) → Clean W B s x M a (total B W.K w x) →
      f x ≲[W.sub] s*M*A) :
    RingMajor W fun x M => Page δ x → Ev (x ∈ S) → f x ≺₀[W.sub] M*A := by
  let l : Hy (Set X) := {x | ‖x‖ ≤ δ} ∩ S
  have c : Ev (IsCompact l) := hs.mono fun h => by
    have q := (isCompact_closedBall (0:X) δ).inter_right h
    simpa [Metric.closedBall,l] using q
  have t : Ev (ContinuousOn f l) :=
    ev_forall.mpr fun x => ev_imp.mpr fun u =>
      (cf x (u.mono And.left)).mono fun h => h.continuousWithinAt
  refine ring_mono (cart_out (A := s*A) (b := W.sub) (c.and t) ?_)
    (fun _ _ h u e => by ugrow [h (u.and e),r.p.patch.gain])
  drum [r.sheet.clean] with z M g p
  have h := k _ _ (p.mono fun p => p.2.2) (g (p.mono fun p => p.2.1))
  unfold ringside at h
  ugrow [h,r.p.patch.gain]

lemma plain {f : Hy (X → ℝ)} (cf : ∀ x : Hy X, Page δ x → Ev (ContinuousAt f x))
    (k : ∀ (x : Hy X) (M : Hy ℝ), Clean W B s x M a (total B W.K w x) → f x ≲[W.sub] s*M) :
    RingMajor W fun x M => Page δ x → f x ≺₀[W.sub] M := by
  refine ring_mono (r.deliver (A := 1) (.of_forall isClosed_univ) cf
    (fun x M _ h => by ugrow [k x M h])) (fun x M h u => ?_)
  ugrow [h u (.of_forall trivial)]

lemma sight {f : Hy (X → ℝ)} (cf : ∀ x : Hy X, Page δ x → Ev (ContinuousAt f x))
    (k : ∀ (x : Hy X) (M : Hy ℝ), Nearer W s x →
      Clean W B s x M a (total B W.K w x) → f x ≲[W.sub] s*M) :
    RingMajor W fun x M => Page δ x → Nearer W s x → f x ≺₀[W.sub] M := by
  refine ring_mono (r.deliver (A := 1) (S := {x | radius x ≤ Beam.seam W s / 2})
    (.of_forall (isClosed_le continuous_radius continuous_const)) cf
    (fun x M n h => by ugrow [k x M n h])) (fun x M h u n => ?_)
  ugrow [h u n]

lemma paint_result : RingMajor W fun x M => Page δ x →
    ‖paint W.K a.field x‖ ≺₀[W.sub] M :=
  r.plain (fun _ u => (r.regular u).mono fun h => h.1.norm) (fun _ _ k => k.jet)

lemma wash_result : RingMajor W fun x M => Page δ x → Far W s x →
    ‖wash B W.K a.field x‖ ≺₀[W.sub] M*W.a^2 :=
  r.deliver (S := {x | Beam.seam W s / 4 ≤ radius x})
    (.of_forall (isClosed_le continuous_const continuous_radius))
    (fun _ u => (r.regular u).mono fun h => h.2.1.norm) (fun _ _ n k => by ugrow [k.far n])

lemma wave_result : RingMajor W fun x M => Page δ x →
    W.a^2*rr W.K x^2 * ‖wc B.Q a.field x - total B W.K w x‖ ≺₀[W.sub] M := by
  refine r.plain (f := fun x => W.a^2*rr W.K x^2 * ‖wc B.Q a.field x - total B W.K w x‖)
    (fun _ u => ?_) (fun _ _ k => k.wave)
  filter_upwards [r.regular u,r.total_ct u] with i k t
  exact (continuousAt_const.mul ((rr_info _).1.continuous.continuousAt.pow 2)).mul
    (k.2.2.1.sub t).norm

lemma noise_result : RingMajor W fun x M => Page δ x → Nearer W s x →
    (∀ i j, ‖a.showInk i j x‖ ≺₀[W.sub] M) ∧ ‖a.noise B W.K x‖ ≺₀[W.sub] M := by
  have h : RingMajor W fun x M => ∀ i, Page δ x → Nearer W s x →
      ‖a.ink i x‖ ≺₀[W.sub] M := by
    apply ring_all
    exact fun i => r.sight (fun _ u => (r.regular u).mono fun k => (k.2.2.2.2 i).norm)
      (fun _ _ n k => k.ink n i)
  have k : RingMajor W fun x M => Page δ x → Nearer W s x →
      ‖a.noise B W.K x‖ ≺₀[W.sub] M :=
    r.sight (fun _ u => (r.regular u).mono fun k => k.2.2.2.1.norm) (fun _ _ n k => k.noise n)
  refine ring_mono (ring_and h k) (fun x M l u n => ⟨fun i j => ?_,l.2 u n⟩)
  by_cases e : j = nxt i
  · simp only [Panel.showInk,ite_eq_left e]; exact l.1 _ u n
  · simp only [Panel.showInk,ite_eq_right e,Pi.zero_apply,norm_zero]; ugrow []

lemma output : Beam.Output W B δ s clock w (W.a • a.field) := by
  obtain ⟨A,hA,k⟩ := r.sheet.fresh
  have pj (x : Hy X) : Ev (Beam.wavJet W (W.a • a.field) x = paint W.K a.field x) := by
    filter_upwards [W.a_pos] with i h
    rw [Beam.wavJet,j2_const_smul,scaleJ_smul,smul_smul,div_mul_cancel₀ _ h.ne']
    rfl
  have it (x : Hy X) : Ev (Beam.interaction W B (W.a • a.field) x =
      wash B W.K a.field x) :=
    (pj x).mono fun h => congrArg (B.H x).resid h
  constructor
  · refine ⟨A,hA,W.a • a.base,fun x h => ?_⟩
    have f := k x (h.mono fun h => h.le)
    refine ⟨((JAt.const (A := 1) (by ugrow [axes W])).smul f.base).mono (by ugrow []),?_⟩
    exact f.call.mono fun h => by simp only [Pi.smul_apply,h,wavelet_smul]
  · intro x h
    have f := k x (h.mono fun h => h.le)
    filter_upwards [f.cd,f.past] with i c l
    exact ⟨c.const_smul W.a,fun u => by rw [Pi.smul_apply,l u,smul_zero]⟩
  · refine ring_mono r.paint_result (fun x M h u => ?_)
    vgrow [pj x,h (u.mono fun k => k.le)]
  · refine ring_mono r.wave_result (fun x M h u => ?_)
    have e : Ev ((B.Q x).resid (j2 (W.a • a.field) x) - (W.a * W.K) • B.forcing W.K w x =
        W.a • (wc B.Q a.field x - total B W.K w x)) :=
      .of_forall (fun [_] => by rw [smul_sub,total,smul_smul,← wc_const_smul]; rfl)
    vgrow [e,h (u.mono fun k => k.le),axes W]
  · refine ring_mono r.wash_result (fun x M h u => ?_)
    vgrow [it x,h (u.mono fun k => k.1.le) (u.mono And.right)]
  · refine ⟨a.showInk, fun i j x u => ?_, ring_mono r.noise_result (fun x M h u => ?_)⟩
    · filter_upwards [(k x (u.mono fun h => h.1.le)).ink (prv i)] with l c
      rw [Panel.showInk]
      split
      · exact c.of_le (by decide)
      · exact contDiffAt_const
    · obtain ⟨h₁,h₂⟩ := h (u.mono fun k => k.1.le) (u.mono fun k => k.2.le)
      refine ⟨h₁,?_⟩
      simp only [Panel.showMark]
      have e := (it x).mono fun h => congrArg (fun v => ‖(W.K * rr W.K x) • v - a.mark x‖) h
      unfold Panel.noise at h₂
      ugrow [e,h₂]

end Ready

/-- The reduction to the inner region. -/
lemma finish (patch : Beam.Patch W B δ s clock) (input : Beam.Input W B δ s clock w)
    (insert : ∀ {d L m : Hy ℝ} {χ : Hy (X → ℝ)}, Piece W B δ d s L m clock w χ →
      ∃ a, Insert W B δ d s m clock w χ a) :
    ∃ v, Beam.Output W B δ s clock w v := by
  obtain ⟨d,p⟩ := room patch input
  obtain ⟨a,h⟩ := insert p.near
  obtain ⟨b,k⟩ := insert p.far
  exact ⟨_,Ready.output ⟨p,(p.near.join h).plus (p.far.join k) (combine ..)⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum
