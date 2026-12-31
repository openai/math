module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Linearized residual and constraints

Implementation of linearizations, using only first jets and differentiation of
finite-dimensional maps. We will use these both for free fields and at
the approximate background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped PolyFamily

open Action CEFE Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-! ## Differentiating the frame jet -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ESU} {a b : ESU → E}

def jet (a : ESU → E) (p : ESU) := (a p, Ed a p)

lemma jet_cmAt (h : CmAt ESU ∞ a p) :
    CmAt ESU ∞ (jet a) p :=
  h.prodMk (Ed_cmAt h)

lemma jet_germ (e : a =ᶠ[𝓝 p] b) : jet a p = jet b p :=
  Prod.ext e.eq_of_nhds (Ed_germ e)

lemma jet_zero : jet (0 : ESU → E) p = 0 :=
  Prod.ext rfl (funext fun i => frD_const ESU.frame i _ p)

lemma jet_add (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    jet (a + b) p = jet a p + jet b p :=
  Prod.ext rfl (funext fun i => frD_add _ ha hb i)

lemma jet_sub (ha : CmAt ESU 1 a p) (hb : CmAt ESU 1 b p) :
    jet (a - b) p = jet a p - jet b p := by
  rw [eq_sub_iff_add_eq, ← jet_add (a := a-b) (ha.sub hb) hb, sub_add_cancel]

lemma jet_smul (t : ℝ) (ha : CmAt ESU 1 a p) :
    jet (t • a) p = t • jet a p :=
  Prod.ext rfl (funext fun i => frD_const_smul _ ha t i)

variable {t : ℝ} {f : ℝ × ESU → E}

local notation "M" => line ×ᵐ ESU
local notation "d" => frD M (prodFrame lineFrame ESU.frame)
local notation "τ" => (Fin.castAdd 4 (0 : Fin 1))

lemma param_deriv (hf : CmAt M 1 f (t,p)) :
    HasDerivAt (fun s => f (s,p)) (d τ f (t,p)) t := by
  rw [frD_prod_left _ _ reg_line hf, frD_line]
  exact (((cmAt_iff_contDiffAt line).mp
    (hf.slice_left reg_line)).differentiableAt (by simp)).hasDerivAt

private lemma space_eq (hf : CmAt M 1 f (t,p)) (i : Fin 4) :
    frD ESU ESU.frame i (fun x => f (t, x)) p = d (i.natAdd 1) f (t,p) :=
  (frD_prod_right _ _ ESU.reg hf i).symm

lemma joint_e (hf : CmAt M ∞ f (t,p)) (i : Fin 4) :
    CmAt M ∞ (fun z => Ederiv i (fun x => f (z.1, x)) z.2) (t,p) := by
  apply (hf.frD (isDFrame_line.prod ESU.isDFrame) (i.natAdd 1) le_rfl).congr_of_eventuallyEq
  have h1 : CmAt M 1 f (t,p) := hf.of_le (by decide)
  filter_upwards [h1.eventually (reg_line.prod ESU.reg) (by decide)] with ⟨s,q⟩ h
  exact space_eq h _

lemma swap_e (hf : CmAt M ∞ f (t,p))
    (ha : ∀ᶠ y in 𝓝 p, HasDerivAt (fun s => f (s,y)) (a y) t) (i : Fin 4) :
    HasDerivAt (fun s => Ederiv i (fun x => f (s, x)) p) (Ederiv i a p) t := by
  have g (j) : CmAt M 1 (d j f) (t,p) :=
    hf.frD (isDFrame_line.prod ESU.isDFrame) _ (by decide)
  have h1 : CmAt M 1 f (t,p) := hf.of_le (by decide)
  have e : a =ᶠ[𝓝 p] (fun x => d τ f (t,x)) := by
    filter_upwards [ha, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (h1.eventually (reg_line.prod ESU.reg) (by decide))] with x hx gx
    exact hx.unique (param_deriv gx)
  unfold Ederiv
  rw [frD_congr _ i e, space_eq (g τ) i,
      ← frD_prod_comm isDFrame_line ESU.isDFrame (hf.of_le (by decide)) 0 i]
  refine (param_deriv (g _)).congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (h1.eventually (reg_line.prod ESU.reg) (by decide))] with s hs
  exact space_eq hs i

lemma jet_deriv (hf : CmAt M ∞ f (t,p))
    (ha : ∀ᶠ y in 𝓝 p, HasDerivAt (fun s => f (s,y)) (a y) t) :
    HasDerivAt (fun s => jet (fun x => f (s, x)) p) (jet a p) t :=
  ha.self_of_nhds.prodMk (hasDerivAt_pi.mpr (swap_e hf ha))

lemma jet_linear (ha : CmAt ESU 1 a p) {g : E → F} (hg : IsLinearMap ℝ g)
    [FiniteDimensional ℝ E] (i : Fin 4) :
    Ederiv i (fun x => g (a x)) p = g (Ederiv i a p) := by
  let l := hg.mk'.toContinuousLinearMap
  exact (frD_postcomp _ ha l.hasFDerivAt.differentiableAt i).trans
    (DFunLike.congr_fun l.hasFDerivAt.fderiv _)

end

/-! ## Locally the residual is a smooth function of the jet -/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def connectionD (u : Frm E) (du : Frm (Frm E)) : Frm (Frm E) :=
  fun i j => du i j - sum4 fun k => ESU.gamma i j k • u k

def curl (u : Frm E) (du : Frm (Frm E)) : Two E :=
  d₁ (connectionD u du)

def cycl (v : Two E) (dv : Frm (Two E)) : Tri E :=
  d₂ (fun i => dv i - two fun j k => sum4 fun l =>
    ESU.gamma i j l • v.get l k + ESU.gamma i k l • v.get j l)

end

abbrev Jet := Phase × Frm Phase
abbrev Stick := Tcr × Frm Tcr

def splitValue (i : Tcr) (u : Phase) : Split := (i, ESU.A₀ + u.a, u.F, u.c)

def fromJet (j : Stick) (z : Jet) : Res :=
  (splitValue j.1 z.1).resDiv
    (j.2,
     curl (ESU.A₀ + z.1.a) (fun i => (z.2 i).a),
     cycl z.1.F (fun i => (z.2 i).F),
     curl z.1.c (fun i => (z.2 i).c)) 0

lemma smooth_fromJet : ContDiff ℝ ∞ (Function.uncurry fromJet) := by
  unfold Function.uncurry fromJet splitValue curl cycl connectionD
  poly_fam

def stick := jet ESU.I₀

variable {p : ESU} {u v : ESU → Phase}

lemma residual_jet (hu : CmAt ESU 1 u p) :
    residual u p = fromJet (stick p) (jet u p) := by
  let a (x : ESU) := ESU.A₀ + (u x).a
  let f (x : ESU) := (u x).F
  let c (x : ESU) := (u x).c
  unfold Action.residual fromJet
  refine congrArg (fun d => (toSplit u p).resDiv d 0) ?_
  change
    ((stick p).2,
     curl (a p) (Ed a p),
     cycl (f p) (Ed f p),
     curl (c p) (Ed c p)) = _
  have a' : Ed a p = fun i => ((jet u p).2 i).a := by
    funext i
    have h : CmAt ESU 1 (fun x => (u x).a) p := hu.fst
    change frD ESU ESU.frame i _ p = _
    rw [frD_add _ cmAt_const h, frD_const, zero_add]
    exact jet_linear hu (g := Phase.a) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
  have f' : Ed f p = fun i => ((jet u p).2 i).F :=
    funext (jet_linear hu (g := Phase.F) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
  have c' : Ed c p = fun i => ((jet u p).2 i).c :=
    funext (jet_linear hu (g := Phase.c) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
  rw [a', f', c']
  rfl

attribute [local irreducible] fromJet

def slopeJet (j : Stick) (z : Jet) : Jet →L[ℝ] Res :=
  fderiv ℝ (fromJet j) z

def fault (P v : ESU → Phase) (q : ESU) :=
  slopeJet (stick q) (jet P q) (jet v q)

variable {P : ESU → Phase}

lemma fault_zero : fault P 0 p = 0 := by rw [fault, jet_zero, map_zero]

lemma fault_add (hu : CmAt ESU 1 u p) (hv : CmAt ESU 1 v p) :
    fault P (u+v) p = fault P u p + fault P v p := by
  rw [fault, jet_add hu hv, map_add]
  rfl

lemma fault_sub (hu : CmAt ESU 1 u p) (hv : CmAt ESU 1 v p) :
    fault P (u-v) p = fault P u p - fault P v p := by
  rw [fault, jet_sub hu hv, map_sub]
  rfl

lemma fault_smul (hu : CmAt ESU 1 u p) (c : ℝ) :
    fault P (c • u) p = c • fault P u p := by
  rw [fault, jet_smul _ hu, map_smul]
  rfl

lemma fault_germ (e : u =ᶠ[𝓝 p] v) : fault P u p = fault P v p :=
  congrArg _ (jet_germ e)

lemma smooth_slopeJet : ContDiff ℝ ∞ (Function.uncurry slopeJet) := by
  let A : Stick × Jet → Stick := Prod.fst
  let B : Stick × Jet → Jet := Prod.snd
  change ContDiff ℝ ∞ (fun x => fderiv ℝ (fromJet (A x)) (B x))
  exact ContDiff.fderiv (f := fun x => fromJet (A x))
    (smooth_fromJet.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl

lemma stick_cm : Cm ESU ∞ stick := fun p => jet_cmAt (I₀_cm p)

lemma fault_cmAt (hP : CmAt ESU ∞ P p) (hv : CmAt ESU ∞ v p) :
    CmAt ESU ∞ (fault P v) p :=
  (((stick_cm p).prodMk (jet_cmAt hP)).postcomp smooth_slopeJet.contDiffAt).clm_apply
    (jet_cmAt hv)

lemma fault_deriv {t : ℝ} {f : ℝ → ESU → Phase}
    (hf : CmAt (line ×ᵐ ESU) ∞ (Function.uncurry f) (t,p))
    (he : f t =ᶠ[𝓝 p] P)
    (hv : ∀ᶠ y in 𝓝 p, HasDerivAt (fun s => f s y) (v y) t) :
    HasDerivAt (fun s => residual (f s) p) (fault P v p) t := by
  have h : ContDiff ℝ ∞ (fromJet (stick p)) :=
    smooth_fromJet.comp ((contDiff_const (c := stick p)).prodMk contDiff_id)
  rw [fault, ← jet_germ he]
  refine ((h.contDiffAt.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
    (jet_deriv hf hv)).congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)).eventually
      (reg_line.prod ESU.reg) (by decide))] with s hs
  exact residual_jet (hs.slice_right ESU.reg)

lemma fault_variation {f r}
    (h : Geo.Variation P f v p r) : fault P v p = r :=
  (fault_deriv h.smooth h.zero h.derives).unique h.slope

lemma fault_line (hP : CmAt ESU ∞ P p) (hv : CmAt ESU ∞ v p) (t : ℝ) :
    HasDerivAt (fun s => residual (P + s • v) p) (fault (P + t • v) v p) t := by
  refine fault_deriv ?_ .rfl (.of_forall fun y => ?_)
  · exact (hP.comp (M := line ×ᵐ ESU) (p := Prod.snd) (t,p) (cd_snd ESU.reg _)).add
      (((cd_fst reg_line).cm.cmAt).smul (hv.comp (M := line ×ᵐ ESU) (p := Prod.snd) (t,p) (cd_snd ESU.reg _)))
  · exact (ContinuousLinearMap.toSpanSingleton ℝ (v y)).hasFDerivAt.const_add (P y)

lemma fault_line_cts (hP : Cm ESU ∞ P) (hv : Cm ESU ∞ v) :
    Continuous (fun z : ℝ × ESU => fault (P + z.1 • v) v z.2) := by
  have jP : Continuous (jet P) := continuous_iff_continuousAt.mpr fun p =>
    (jet_cmAt (hP p)).continuousAt
  have jv : Continuous (jet v) := continuous_iff_continuousAt.mpr fun p =>
    (jet_cmAt (hv p)).continuousAt
  have e (t : ℝ) p : jet (P + t • v) p = jet P p + t • jet v p := by
    have vp : CmAt ESU 1 v p := (hv p).of_le (by decide)
    have tv : CmAt ESU 1 (t • v) p := (cmAt_const (y := t)).smul vp
    rw [jet_add ((hP p).of_le (by decide)) tv, jet_smul _ vp]
  simp only [fault, e]
  exact (smooth_slopeJet.continuous.comp ((stick_cm.continuous.comp continuous_snd).prodMk
    ((jP.comp continuous_snd).add (continuous_fst.smul (jv.comp continuous_snd))))).clm_apply
      (jv.comp continuous_snd)

/-! ## The dual variable -/

def hand (I : Tcr) (A : Frm TAlg) (x : Phase) : Two TAlg :=
  Generator.bCoord I (pair₂ x.F (kinetic (legs A) x.c))

def foot (I : Tcr) (A : Frm TAlg) (c : Frm LorAlg) : Two TAlg :=
  Generator.bCoord I (pair₂ 0 (kinetic (legs A) c))

lemma hand_lin (I A) : IsLinearMap ℝ (hand I A) := by poly_fam

lemma hands_lin (I) : IsLinearMap ℝ (fun z : Two LorAlg × Two HP =>
    Generator.bCoord I (pair₂ z.1 z.2)) := by poly_fam

lemma foot_lin (I) : IsLinearMap ℝ (fun z => Generator.bCoord I (pair₂ 0 z)) := by
  exact ((hands_lin I).mk'.comp (LinearMap.inr ℝ _ _)).isLinear

lemma foot_smul (I A c) (t : ℝ) :
    foot I (t • A) (t • c) = t • t • foot I A c := by
  have k : IsBilinearMap ℝ (fun a => kinetic (legs a)) := by poly_fam
  rw [foot, k.smul_left, k.smul_right, (foot_lin I).map_smul, (foot_lin I).map_smul]
  rfl

lemma foot_cd :
    ContDiff ℝ ∞ (fun z : Tcr × Frm TAlg × Frm LorAlg => foot z.1 z.2.1 z.2.2) := by
  poly_fam

lemma hand_add (I A B x) :
    hand I (A+B) x = hand I A x + foot I B x.c := by
  have k : IsLinearMap ℝ (fun a => kinetic (legs a) x.c) := by poly_fam
  have w := hands_lin I
  rw [hand, k.map_add]
  simpa only [Prod.fst_add, Prod.snd_add, add_zero, hand, foot] using
    w.map_add (x.F, kinetic (legs A) x.c) (0, kinetic (legs B) x.c)

def wrist (p : ESU) (y : Phase) : Phase →L[ℝ] Two TAlg :=
  (hand_lin (ESU.I₀ p) (ESU.A₀ + y.a)).mk'.toContinuousLinearMap

def kick (p : ESU) (x : Phase) : Phase :=
  (0, foot (ESU.I₀ p) x.a x.c, 0, 0)

lemma wrist_diag (p : ESU) (x : Phase) :
    conjugateB (x.split p) = wrist p x x := rfl

attribute [local irreducible] hand foot

lemma wrist_expand {p : ESU} {y : Phase} (h : y.c = 0) (x : Phase) (t : ℝ) :
    wrist p (y+t•x) (y+t•x) =
      wrist p y y + t • wrist p y x + t • t • (kick p x).b := by
  let I := ESU.I₀ p
  change hand I (ESU.A₀ + (y.a + t • x.a)) (y+t•x) = _
  rw [← add_assoc, hand_add]
  change wrist p y (y+t•x) + foot I (t • x.a) (y.c + t • x.c) = _
  rw [map_add, map_smul, h, zero_add,
    foot_smul]
  rfl

lemma wrist_deriv {p : ESU} {y : Phase} (h : y.c = 0) :
    HasFDerivAt (fun x => wrist p x x) (wrist p y) y := by
  have hc : ContDiff ℝ ∞ (fun x => wrist p x x) := by
    simp only [← wrist_diag]
    poly_fam
  have d := hc.differentiable (by decide) y
  convert! d.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro x
  have k : HasDerivAt (fun t : ℝ => y + t • x) x 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ x).hasFDerivAt.const_add y
  have j := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 k (by simp)
  simp only [Function.comp_def, wrist_expand h] at j
  refine HasDerivAt.unique ?_ j
  have dt := hasDerivAt_id' (0 : ℝ)
  simpa using! ((hasDerivAt_const 0 (wrist p y y)).add
    (dt.smul (hasDerivAt_const 0 (wrist p y x)))).add
      (dt.smul (dt.smul (hasDerivAt_const 0 (kick p x).b)))

/-- Linear constraints at a phase with vanishing potential. -/
structure Dawn (p : ESU) (y x : Phase) : Prop where
  adm : Admissible p x
  wall : ESU.z p = 0 → Edge p x
  dual : x.b = wrist p y x

section

variable [StabilizerAPI] [EdgeAPI] {x x' y : Phase}

lemma Dawn.zero (p : ESU) (y) : Dawn p y 0 :=
  ⟨StabilizerAPI.zero p, fun _ => EdgeAPI.edge_zero _, (map_zero _).symm⟩

lemma Dawn.add (h : Dawn p y x) (h' : Dawn p y x') : Dawn p y (x+x') where
  adm := StabilizerAPI.add h.adm h'.adm
  wall hz := EdgeAPI.edge_add (h.wall hz) (h'.wall hz)
  dual := by rw [map_add, ← h.dual, ← h'.dual]; rfl

lemma Dawn.sub (h : Dawn p y x) (h' : Dawn p y x') : Dawn p y (x-x') where
  adm := StabilizerAPI.sub h.adm h'.adm
  wall hz := EdgeAPI.edge_sub (h.wall hz) (h'.wall hz)
  dual := by rw [map_sub, ← h.dual, ← h'.dual]; rfl

lemma Dawn.smul (h : Dawn p y x) (c : ℝ) : Dawn p y (c•x) where
  adm := StabilizerAPI.smul _ h.adm
  wall hz := EdgeAPI.edge_smul _ (h.wall hz)
  dual := by rw [map_smul, ← h.dual]; rfl

lemma dawn_deriv {f : ℝ → Phase} (h : HasDerivAt f x 0)
    (hc : (f 0).c = 0)
    (hg : ∀ᶠ t in 𝓝 0, (f t).Good p)
    (he : ∀ᶠ t in 𝓝 0, ESU.z p = 0 → Edge p (f t - f 0)) :
    Dawn p (f 0) x := by
  let S : Submodule ℝ Phase := {
    carrier := {u | Admissible p u ∧ (ESU.z p = 0 → Edge p u)}
    zero_mem' := ⟨StabilizerAPI.zero p, fun _ => EdgeAPI.edge_zero _⟩
    add_mem' := fun ha hb => ⟨StabilizerAPI.add ha.1 hb.1,
      fun hz => EdgeAPI.edge_add (ha.2 hz) (hb.2 hz)⟩
    smul_mem' := fun _ _ ha => ⟨StabilizerAPI.smul _ ha.1,
      fun hz => EdgeAPI.edge_smul _ (ha.2 hz)⟩ }
  have hx : x ∈ S := by
    apply S.closed_of_finiteDimensional.mem_of_tendsto h.tendsto_slope
    filter_upwards [(hg.and he).filter_mono nhdsWithin_le_nhds] with t ⟨g,e⟩
    exact S.smul_mem _ ⟨StabilizerAPI.sub (StabilizerAPI.good_admissible g)
      (StabilizerAPI.good_admissible hg.self_of_nhds), e⟩
  refine ⟨hx.1, hx.2, ?_⟩
  have w := (wrist_deriv (p := p) hc).comp_hasDerivAt 0 h
  have hb : HasDerivAt (fun t => (f t).b) x.b 0 := h.snd.fst
  exact hb.unique (w.congr_of_eventuallyEq (hg.mono fun _ g => g.dual.trans (wrist_diag _ _)))

lemma dawn_variation {f r} (h : Geo.Variation P f v p r) :
    Dawn p (P p) (v p) := by
  rw [← h.zero.eq_of_nhds]
  have t : Tendsto (fun t => (t,p)) (𝓝 (0 : ℝ)) (𝓝 (0,p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact dawn_deriv h.derives.self_of_nhds h.good.self_of_nhds.2
    (t.eventually (h.good.mono fun _ => And.left))
    (by simpa only [h.zero.eq_of_nhds] using t.eventually h.wall)

end

lemma kick_a (p : ESU) (x : Phase) (t : ℝ) : (x + t • kick p x).a = x.a := by
  change x.a + t • 0 = _; rw [smul_zero, add_zero]

lemma kick_c (p : ESU) (x : Phase) (t : ℝ) : (x + t • kick p x).c = x.c := by
  change x.c + t • 0 = _; rw [smul_zero, add_zero]

lemma kick_f (p : ESU) (x : Phase) (t : ℝ) : (x + t • kick p x).F = x.F := by
  change x.F + t • 0 = _; rw [smul_zero, add_zero]

lemma kick_split (p : ESU) (x y : Phase) (t : ℝ) :
    (y + t • (x + t • kick p x)).split p = (y + t • x).split p := by
  change (_, _ + (y.a + t • (x + t • kick p x).a), y.F + t • (x + t • kick p x).F,
    y.c + t • (x + t • kick p x).c) = _
  rw [kick_a, kick_c, kick_f]
  rfl

lemma kick_cm {u : ESU → Phase} (hu : Cm ESU ∞ u) :
    Cm ESU ∞ (fun p => kick p (u p)) :=
  cm_const.prodMk (((I₀_cm.prodMk (hu.fst.prodMk hu.snd.snd.fst)).postcomp foot_cd).prodMk
    (cm_const.prodMk cm_const))

/-- Turning a variation into an actual pencil of phases by
restoring the exact dual component. -/
lemma Dawn.kick_good [StabilizerAPI] {x y : Phase}
    (h : Dawn p y x) (hy : y.Good p) (hc : y.c = 0) (t : ℝ) :
    (y + t • (x + t • kick p x)).Good p := by
  constructor
  · change ∀ i, ((y.a + t • (x + t • kick p x).a) i).act _ = _
    rw [kick_a]
    exact (StabilizerAPI.add (StabilizerAPI.good_admissible hy)
      (StabilizerAPI.smul t h.adm)).a
  · change y.b + t • (x.b + t • (kick p x).b) = _
    rw [hy.dual, h.dual, wrist_diag, kick_split, wrist_diag, wrist_expand hc, smul_add, ← add_assoc]

/-! ## Time shifts -/

lemma Dawn.move (s : ℝ) {x y : Phase} (h : Dawn (ESU.shift s p) y x) :
    Dawn p y x where
  adm := ⟨h.adm.a, h.adm.b⟩
  wall hz := ⟨(h.wall hz).vanishes, (h.wall hz).c, (h.wall hz).f⟩
  dual := h.dual

lemma jet_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (u : ESU → E) (p) :
    jet (u ∘ ESU.shift s) p = jet u (ESU.shift s p) :=
  Prod.ext rfl (funext fun i => Ederiv_shift s i u p)

lemma fault_shift (s : ℝ) (P u : ESU → Phase) :
    fault (P ∘ ESU.shift s) (u ∘ ESU.shift s) = fault P u ∘ ESU.shift s := by
  funext p
  simp only [Function.comp_apply, fault, stick]
  rw [jet_shift s P, jet_shift s u, ← jet_shift s ESU.I₀]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
