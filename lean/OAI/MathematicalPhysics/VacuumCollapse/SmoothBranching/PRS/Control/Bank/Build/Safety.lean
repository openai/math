module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSpot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build.Inflate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build.Prolongation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build.Frame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCollared
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Safety of exterior wave normalization

## Halo estimate

Suppose the raw parameter is near a standard sound one, at level 1.
Then near the raw zero wave jet we have uniform smooth bounds for
the exterior acceleration with eikonal deleted (`Reserve.halo`).
This works also in a bigger budget and around *large phase covectors*
within that budget (as may be needed e.g. late in a path). The latter
freedom comes from an exact wavelength scaling symmetry: rescale
the covector down to bounded size at level 1 and the wave up by the
same factor. We only need smallness of the wave at the larger budget.

## Quote and restoration

With good raw parameters we get a variety of smooth bounds in
chamber (`Quote`). Also the identities converting acceleration into
Cartesian gauged stress remain usable for linearized residuals:
precise errors in `Restore`.

We also pay for cylindrical smooth bounds (`Paid`) given a good
station. The first-shock estimate (`gust`) survives decoding:
if the input disturbance is tiny in value and tiny in first jet
after multiplication by a weight, so is the output disturbance.
Rather than a chain of inequalities on expanded derivatives we
apply ordinary smooth maps to weighted jets with good shadows.

## Station shadow and cylinder prices

Finally feed the estimates from the raw house and its weather.
All the prices we require on chamber data and the parameter
are automatic (level 1). For near-standard bounds, use rephasing
of chamber points to locate a *safe anchor* of the parameter:
the anchor has, in its geometrically important slots, actual data
from the shadow geometry.

## Zooms of an online station

At every live focus the zoom satisfies a canonical equation, with
absolute prices on its parameters. Other prices (on the links, for
example) are good at level 1. Echoes and reuse in the mixed site give
literally identical through-equations: they only require germ agreement
of the chamber data on a closed tile.

This file proves `SafeAPI` and `SpotAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open _root_.Matrix WJ EAlg House
open Render (VField)
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "G" => Ten ℝ

open Cyl Ultra
open Function (uncurry)
open scoped Topology

local notation "L₁" => Budget.level 1
local notation "Jets" => SmoothJetAt (Budget.level 1) 1
local notation "J" => QForm.Args Param SymIx
local notation "Cd" => ContDiffAt ℝ ∞

section
open scoped SmoothAt

variable {B : Budget} {k : ℕ}

/-! ## Estimates near a standard point -/

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {f : E → F} {x y z a : Hy E}

theorem all_near (hx : NearStd k a x) (hf : Ev (Cd f a)) :
    AllJetAt (Budget.level k) 1 f x :=
  fun n => (hx.nearJet (.const n) (.const f)
    (hf.mono fun h => h.of_le (by rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top))).jet

theorem jets_near (hx : NearStd k a x) (hf : Ev (Cd f a)) (hg : Ev (Cd f x)) :
    SmoothJetAt (Budget.level k) 1 f x :=
  ⟨all_near hx hf, fun _ => hg⟩

omit [NormedSpace ℝ E] in
theorem near_zero (hx : ‖x‖ ≺[Budget.level k] 1) : NearStd k 0 x := by
  simpa only [NearStd.iff_dist (.const _), dist_zero_right] using hx

theorem near_segment (hx : NearStd k a x) (hy : NearStd k a y)
    (hz : Ev (z ∈ segment ℝ x y)) : NearStd k a z := by
  refine hy.of_close ?_
  have e : Ev (0 ≤ dist z y ∧ dist z y ≤ dist x a + dist y a) :=
    hz.mono fun h => ⟨dist_nonneg, (Metric.mem_closedBall.mp
      (segment_subset_closedBall_right _ _ h)).trans (dist_triangle_right _ _ _)⟩
  ugrow [e, hx.close, hy.close]

-- We can always feed a value into the smooth-jet estimate algebra
-- (including bilinear bounds and first difference bounds).

theorem fee {w : Hy ℝ} (hx : ‖x‖ ≲[B] w) :
    SmoothJetAt B w (fun _ : ℝ => x) 0 :=
  .const hx

theorem cost_sub_near [CompleteSpace F] (hx : NearStd k a x) (hy : NearStd k a y)
    (hf : Ev (Cd f a)) : ‖f x - f y‖ ≲[Budget.level k] ‖x - y‖ := by
  have g := (fee (.refl ‖x - y‖)).jet.comp_sub
    (fee hx.bound_norm).jet (fee hy.bound_norm).jet
    (fun _ hz => all_near (near_segment hx hy hz) hf)
  simpa only [one_mul] using g.val

theorem tiny_sub_near [CompleteSpace F] (hb : Budget.level k ≤ B)
    (hy : NearStd k a y) (hf : Ev (Cd f a))
    (h : ‖x - y‖ ≺[B] 1) : ‖f x - f y‖ ≺[B] 1 :=
  let hx := hy.of_close (by simpa only [dist_eq_norm] using h.antitone hb)
  ((cost_sub_near hx hy hf).mono hb).trans_strict h

omit [NormedSpace ℝ E] in
theorem cost_eq (h : Ev (x = y)) : ‖x‖ ≲[B] ‖y‖ :=
  .of_ev_eq (h.mono (congrArg _))

theorem tiny_snd {u v : Hy F} (x : Hy E) (h : ‖u - v‖ ≺[B] 1) :
    ‖(x, u) - (x, v)‖ ≺[B] 1 := by
  have z : SmoothJetAt B ‖u - v‖ (fun _ : ℝ => (0 : E)) 0 := .zero
  have : ‖((0 : E), u - v)‖ ≺[B] 1 :=
    (z.prodMk (fee (.refl _))).val.trans_strict h
  simpa only [Prod.mk_sub_mk, sub_self] using this

end

/-! ## Large-covector halo -/

-- Exit the large-phase regime. Exact invariance for Del; this lets
-- us use standard neighborhood estimates even on large phases.

def calm (c : ℝ) (z : J) : J :=
  ((c⁻¹ * z.1.1, z.1.2), c⁻¹ • z.2.1, c • z.2.2)

section

variable {c : ℝ}

theorem calm_cross (hc : c ≠ 0) (ξ : Cov) (v : Jet1 G) :
    crossJet (c⁻¹ • ξ) (c • v) = crossJet ξ v := by
  simp only [← crossJetL_apply, map_smul, _root_.smul_apply, smul_inv_smul₀ hc]

theorem symb_scale (c : ℝ) (a : M) (ξ : X) : symb a (c • ξ) = c ^ 2 * symb a ξ := by
  rw [symb_bil, symb_bil, bil, bil, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, pow_two, mul_assoc]

theorem calm_del (hc : c ≠ 0) (z : J) :
    qform.Del (calm c z) = qform.Del z := by
  simp only [calm, QForm.Del, QForm.del, beat, Prod.smul_fst, Prod.smul_snd,
    calm_cross hc]
  rw [smul_smul, mul_right_comm, inv_mul_cancel₀ hc, one_mul,
    show ((0 : Param), c • z.2.2.1.1.1) = c • (0, z.2.2.1.1.1)
      from Prod.ext (smul_zero c).symm rfl,
    stepDiff_smul, mul_inv_cancel_left₀ hc, symb_smul, symb_scale, smul_smul]
  have h (x : ℝ) : c * (c⁻¹ ^ 2 * x) * c = x := by field_simp
  rw [h]

theorem calm_eik (hc : c ≠ 0) (z : J) :
    c ^ 2 * Eik (calm c z) = Eik z := by
  simp only [calm, Eik, Prod.smul_fst, symb_scale]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

end

def rootJet (p : Param) (ξ : Cov) : J := ((0, p, 0), ξ, 0)

section

variable {c : Hy ℝ}

theorem calm_cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → J)} {x : Hy E} {w : Hy ℝ} (h : SmoothJetAt B w f x)
    (hc : ‖c‖ ≲[B] 1) (hi : ‖c⁻¹‖ ≲[B] 1) :
    SmoothJetAt B w (fun y => calm c (f y)) x := by
  have g : 1 * w ≲[B] w := .of_ev_eq (.of_forall (one_mul _))
  exact ((((JAt.const hi).mul h.fst.fst).mono g).prodMk h.fst.snd).prodMk
    ((((JAt.const hi).smul h.snd.fst).mono g).prodMk
      (((JAt.const hc).smul h.snd.snd).mono g))

theorem calm_tiny {z y : Hy J} (hc : ‖c‖ ≲[B] 1) (hi : ‖c⁻¹‖ ≲[B] 1)
    (h : ‖z - y‖ ≺[B] 1) :
    ‖calm c z - calm c y‖ ≺[B] 1 := by
  refine (cost_eq ?_).trans_strict
    ((calm_cost (fee (.refl _)) hc hi).val.trans_strict h)
  apply Ev.of_forall
  intro
  simp only [calm, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub, mul_sub, smul_sub]

def crest (z : J) : G :=
  z.1.2.2.1.1 + z.1.1 • z.2.2.1.1.1

theorem ev_del {q ξ} (h : Sound q 0) :
    ∀ᶠ z in 𝓝 (rootJet q ξ), Cd qform.Del z ∧ Cd Eik z := by
  have p : Continuous (fun z : J => z.1.2.1) := continuous_id.fst.snd.fst
  have u : Continuous (fun z : J => z.1.2.2.1.1) := continuous_id.fst.snd.snd.fst.fst
  have v : Continuous crest :=
    u.add (continuous_id.fst.fst.smul continuous_id.snd.snd.fst.fst.fst)
  have a := (isOpen_sound.preimage (p.prodMk u)).eventually_mem
    (x := rootJet q ξ) h
  have b := (isOpen_sound.preimage (p.prodMk v)).eventually_mem
    (x := rootJet q ξ) (by
      change Sound q (0 + (0 : ℝ) • 0)
      rw [zero_smul, add_zero]; exact h)
  filter_upwards [a, b] with z a b
  exact ⟨qform.cd_Del _ _ _ _ (smooth a) (smooth b), Eik_cd (smooth a)⟩

theorem jets_del {q : Hy Param} {ξ : Hy Cov} {z : Hy J}
    (h : Ev (Sound q 0)) (n : NearStd k (rootJet q ξ) z) :
    SmoothJetAt (Budget.level k) 1 qform.Del z ∧ SmoothJetAt (Budget.level k) 1 Eik z :=
  have s := h.mono (ev_del (ξ := ξ))
  have a := s.mono Filter.Eventually.self_of_nhds
  have b := n.ev (.const _) s
  ⟨jets_near n a.left b.left, jets_near n a.right b.right⟩

theorem cool {ξ : Hy Cov} (hξ : ‖ξ‖ ≲[B] 1) (k : ℕ) :
    ∃ c : Hy ℝ, Ev (c ≠ 0) ∧ ‖c‖ ≲[B] 1 ∧ ‖c⁻¹‖ ≲[B] 1 ∧
      ∃ η : Hy Cov, NearStd k η (c⁻¹ • ξ) := by
  have r : ‖(‖ξ‖ + 1)⁻¹ • ξ‖ ≲[Budget.level k] 1 := by
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow []
  refine ⟨‖ξ‖ + 1, ?_, ?_, ?_, NearStd.of_bounded r⟩
  · ugrow []
  · simp only [Real.norm_eq_abs]; ugrow [hξ]
  · simp only [Real.norm_eq_abs]; ugrow []

theorem root_bound {p : Hy Param} {ξ : Hy Cov} {z : Hy J}
    (hp : ‖p‖ ≲[B] 1) (hξ : ‖ξ‖ ≲[B] 1)
    (hz : ‖z - rootJet p ξ‖ ≺[B] 1) : ‖z‖ ≲[B] 1 :=
  have g : SmoothJetAt B 1 (fun _ : ℝ => rootJet p ξ) 0 :=
    .prodMk (.prodMk .zero (.prodMk (fee hp) .zero)) (.prodMk (fee hξ) .zero)
  (cost_eq (.of_forall (sub_add_cancel z (rootJet p ξ)).symm)).trans
    (((fee hz.bound).add g).val)

theorem halo {p q : Hy Param} (h : Ev (Sound q 0)) (hp : NearStd k q p)
    (hb : Budget.level k ≤ B)
    {ξ : Hy Cov} (hξ : ‖ξ‖ ≲[B] 1)
    {z : Hy J} (hz : ‖z - rootJet p ξ‖ ≺[B] 1) :
    SmoothJetAt B 1 qform.Del z ∧ SmoothJetAt B 1 Eik z := by
  obtain ⟨c, hc, hc₁, hi, η, n⟩ := cool hξ k
  have r : NearStd k (rootJet q η) (rootJet p (c⁻¹ • ξ)) :=
    .prod (.prod (.const _) (.prod hp (.const _))) (.prod n (.const _))
  have w : NearStd k (rootJet q η) (calm c (rootJet p ξ)) :=
    r.congr (.of_forall (by intro; simp only [calm, rootJet, mul_zero, smul_zero]))
  have a : NearStd k (rootJet q η) (calm c z) :=
    w.of_close (by simpa only [dist_eq_norm] using (calm_tiny hc₁ hi hz).antitone hb)
  have ⟨d, e⟩ := jets_del h a
  have f := calm_cost (JAt.id (root_bound (hp.bound_norm.mono hb) hξ hz)) hc₁ hi
  constructor
  · exact (f.comp_left (d.mono_budget hb)).congr (hc.mono fun h' =>
      Filter.Eventually.of_forall fun _ => (calm_del h' _).symm)
  · have g := (JAt.const hc₁).pow 2 |>.mul (f.comp_left (e.mono_budget hb))
    simp only [one_pow, one_mul] at g
    exact g.congr (hc.mono fun h' =>
      Filter.Eventually.of_forall fun _ => (calm_eik h' _).symm)

end

/-! ## Fiber margins -/

local notation "Z" => Param × G

theorem near_val {p q : Hy Param} (h : NearStd k q p) : NearStd k q.val p.val := h

theorem near_frame {p q : Hy Param} (h : NearStd k q p) :
    NearStd k q.frame p.frame :=
  (near_val h).fst.fst.fst

theorem near_charge {p q : Hy Param} (h : NearStd k q p) :
    NearStd k q.charge p.charge :=
  (near_val h).snd.fst.snd

theorem sound_near {z y : Hy Z} (h : Ev (Sound z.1 z.2)) (n : NearStd k z y) :
    Ev (Sound y.1 y.2) :=
  n.ev (.const (fun z => Sound z.1 z.2))
    (h.mono isOpen_sound.eventually_mem)

theorem triple_cd {z : Cell × Charge × G}
    (h : Sliced (mat (decode z.1 z.2.2))) : Cd tripleBack z :=
  backing_cd contDiffAt_id.fst contDiffAt_id.snd.fst contDiffAt_id.snd.snd h

theorem viaInv_cd {z : Z} (h : Sound z.1 z.2) :
    Cd (fun z : Z => (via z.1 z.2)⁻¹) z := by
  smooth_at [via_cd]
  · exact h
  · exact via_det h

theorem jets_sound {z y : Hy Z}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Ev (Sound z.1 z.2)) (s : Ev (Sound y.1 y.2))
    (π : Z → E) {f : E → F} (n : NearStd k (π z) (π y))
    (hf : ∀ w : Z, Sound w.1 w.2 → Cd f (π w)) :
    SmoothJetAt (Budget.level k) 1 f (π y) :=
  jets_near n (h.mono (hf _)) (s.mono (hf _))

theorem encode_joint {z : Frame × G} (s : Sliced (localMetric z.1 z.2)) :
    Cd (uncurry encode) z :=
  encode_cd contDiffAt_id.fst contDiffAt_id.snd s

theorem ratio_joint {z : Z} (s : Sound z.1 z.2) : Cd (uncurry ratio) z :=
  ratio_cd contDiffAt_id.fst contDiffAt_id.snd s

theorem margin {z y : Hy Z} (h : Ev (Sound z.1 z.2)) (n : NearStd 1 z y) :
    Margin y.1 y.2 := by
  have s := sound_near h n
  have f := near_frame n.fst
  have c := f.fst.prod n.snd
  have e := (f.prod n.snd).map (.const (uncurry encode))
    (h.mono fun h => (encode_joint (z := (z.1.frame, z.2)) h.sliced).continuousAt)
  have r := n.map (.const (uncurry ratio)) (h.mono fun h => (ratio_joint (z := z) h).continuousAt)
  exact
    { sound := s
      near_code := ⟨_, h.mono Sound.good, e⟩
      psym := jets_sound h s (fun w => encode w.1.frame w.2) e
        (fun _ h => Reduced.psym_cd contDiffAt_id h.good)
      decoding := jets_sound h s (fun w => (w.1.cell, w.2)) c
        (fun _ _ => decode_cd contDiffAt_id.fst contDiffAt_id.snd)
      grad := jets_sound h s (fun w => (w.1.cell, w.2)) c
        (fun _ _ => gradDecode_cd contDiffAt_id.fst contDiffAt_id.snd)
      back := jets_sound h s (fun w => (w.1.cell, w.1.charge, w.2))
        (f.fst.prod ((near_charge n.fst).prod n.snd)) (fun _ h => triple_cd h.cart)
      encoding := jets_sound h s (fun w => (w.1.frame, w.2)) (f.prod n.snd)
        (fun _ h => encode_joint h.sliced)
      link := jets_sound h s (fun w => (w.1.frame, w.2)) (f.prod n.snd)
        (fun _ h => link_cd contDiffAt_id.fst contDiffAt_id.snd h.sliced)
      via := jets_sound h s id n (fun _ => via_cd contDiffAt_id.fst contDiffAt_id.snd)
      a := jets_sound h s id n (fun _ h => (smooth h).1)
      viaInv := jets_sound h s id n (fun _ => viaInv_cd)
      ratio_jets := jets_sound h s id n (fun _ => ratio_joint)
      ratio_lb := (r.order_one (h.mono fun h => (ratio_pos h).ne')).2 }

theorem reserve {p q : Hy Param} (h : Ev (Sound q 0)) (n : NearStd 1 q p) :
    Reserve p where
  near := ⟨_, h, n⟩
  margin hu := margin h (n.prod (near_zero hu))
  halo {_} hb {_} hξ {_} hz := halo h n hb hξ hz

/-! ## Quote from raw bounds -/

variable {m : Hy Mint} {b : Hy Bool} {y : Hy (V 4)}
local notation "x₀" => putAt b y

-- Quote by composition, once we have an anchor and can budget the
-- parameter function itself.

theorem make_quote {q : Hy Param} (h : Ev (m.Here b y))
    (s : Ev (Sound q 0)) (n : NearStd 1 q (m.par b y))
    (hp : Jets (m.par b) y) (hd : ‖m.d x₀‖ ≲[L₁] 1) :
    Quote m b y := by
  have r := sound_near s (n.prod (.const 0))
  have j {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Param → E) (hf : ∀ p, Sound p 0 → Cd f p) :
      Jets (fun t => f (m.par b t)) y :=
    hp.comp_left (jets_near n (s.mono (hf _)) (r.mono (hf _)))
  have t p (s : Sound p 0) : Cd (fun p : Param => link p.frame 0) p :=
    link_cd (frame_cd contDiffAt_id) contDiffAt_const s.sliced
  have g : Ev (m.T b =ᶠ[𝓝 y] fun z => link (m.frame b z) 0) := by
    filter_upwards [r, hp.sm] with _ s a using T_germ s a
  have d p (s : Sound p 0) : Cd (fun p => ratio p 0) p :=
    ratio_cd contDiffAt_id contDiffAt_const s
  refine
    { toReserve := reserve s n
      here := h
      frame := j Param.frame (fun _ _ => frame_cd contDiffAt_id)
      base := ?_
      par := hp
      T := (j _ t).congr g
      Tinv := ?_
      via := j (fun p => via p 0) (fun _ => via_cd contDiffAt_id contDiffAt_const)
      viaInv := j (fun p => (via p 0)⁻¹) (fun p s =>
        (viaInv_cd (z := (p, 0)) s).fun_comp (f := fun p => (p, 0)) p
          (contDiffAt_id.prodMk contDiffAt_const))
      D := j _ d
      Dinv := j (fun p => (ratio p 0)⁻¹) (fun _ s => (d _ s).inv (ratio_pos s).ne')
      localOp := j (fun p => form.lin (p, 0)) (fun _ => lin_zero_cd)
      damping := hd }
  · refine (j (fun p => encode p.frame 0) (fun _ s =>
      encode_cd (frame_cd contDiffAt_id) contDiffAt_const s.sliced)).congr ?_
    exact .of_forall (Filter.Eventually.of_forall fun _ => (encode_zero m b _).symm)
  · refine (j (fun p => (link p.frame 0)⁻¹) ?_).congr (g.mono fun h => h.fun_inv)
    intro p s
    have k := t p s
    smooth_at
    exact s.det

/-! ## Restoration -/

section

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ E] in
theorem tiny_sub {u v : Hy E} (hu : ‖u‖ ≺[B] 1) (hv : ‖v‖ ≺[B] 1) :
    ‖u - v‖ ≺[B] 1 := by
  have h : Ev (‖u - v‖ ≤ ‖u‖ + ‖v‖) := .of_forall (norm_sub_le ..)
  ugrow [hu, hv, h]

theorem tiny_bilin (L : E →L[ℝ] F →L[ℝ] H)
    {u : Hy E} {v : Hy F} (hu : ‖u‖ ≲[B] 1) (hv : ‖v‖ ≺[B] 1) :
    ‖L u v‖ ≺[B] 1 :=
  ((fee hu).bilinear L (fee (.refl ‖v‖))).val.trans_strict
    (by simpa only [one_mul] using hv)

end

/-- Gauge error as operator in metric variation. When the constraint
jet is tiny the operator itself is tiny; we need no smallness assumption
on metric variations. -/
def curve (z : X × X × G × Jet1 X) : G →L[ℝ] G :=
  fderiv ℝ (fun g => cutFiber z.1 z.2.1 g z.2.2.2) z.2.2.1

theorem curve_cd {ξ d g c} (s : Sliced (mat g)) :
    Cd curve (ξ, d, g, c) := by
  unfold curve
  refine ContDiffAt.fderiv (n := ∞) ?_ contDiffAt_id.snd.snd.fst (by simp)
  exact cutFiber_cd contDiffAt_fst.fst contDiffAt_fst.snd.fst
    contDiffAt_snd contDiffAt_fst.snd.snd.snd s.det_ne

theorem curve_zero (ξ d g) : curve (ξ, d, g, 0) = 0 := by
  have e : (fun g => cutFiber ξ d g 0) = (fun _ => 0) :=
    funext fun _ => (cutFiber_linear ..).map_zero
  simp only [curve, e, fderiv_fun_const, Pi.zero_apply]

theorem bend_tiny (hb : L₁ ≤ B)
    {ξ d : Hy X} {g g' h : Hy G} {c : Hy (Jet1 X)}
    (hξ : ‖ξ‖ ≲[L₁] 1) (hd : ‖d‖ ≲[L₁] 1)
    (hg : NearStd 1 g' g) (s : Ev (Sliced (mat g')))
    (hh : ‖h‖ ≲[B] 1) (hc : ‖c‖ ≺[B] 1) :
    ‖bend ξ d g h c‖ ≺[B] 1 := by
  obtain ⟨_, nξ⟩ := NearStd.of_bounded hξ
  obtain ⟨_, nd⟩ := NearStd.of_bounded hd
  have a : ‖c - 0‖ ≺[B] 1 := by simpa only [sub_zero]
  have t := tiny_sub_near (f := curve) hb (nξ.prod (nd.prod (hg.prod (.const 0))))
    (s.mono curve_cd) (tiny_snd _ (tiny_snd _ (tiny_snd _ a)))
  simp only [curve_zero, sub_zero] at t
  exact tiny_bilin (ContinuousLinearMap.id ℝ (G →L[ℝ] G)).flip hh t

section

variable (q : Quote m b y)
include q

local notation "P" => m.par b y

theorem differential_cost (hb : L₁ ≤ B)
    {u h : Hy G} (hu : ‖u‖ ≺[L₁] 1) (hh : ‖h‖ ≲[B] 1) :
    ‖fderiv ℝ (backing (m.cell x₀) (charge x₀)) u h‖ ≲[B] 1 := by
  obtain ⟨_, _, n⟩ := q.near
  have a : Jets (fun v => ((P).cell, (P).charge, v)) u :=
    .prodMk (.const (near_frame n).fst.bound_norm)
      (.prodMk (.const (near_charge n).bound_norm) (.id hu.bound))
  have j : Jets (backing (P).cell (P).charge) u :=
    a.comp_left (q.margin hu).back
  exact ((j.fderiv.mono_budget hb).clm_apply (.const hh)).val.trans
    (.of_ev_eq (.of_forall (one_mul _)))

theorem bend_here (hb : L₁ ≤ B)
    {u h : Hy Fabric} {c : Hy (Jet1 X)}
    (hu : ‖u x₀‖ ≺[L₁] 1) (hh : ‖h x₀‖ ≲[B] 1)
    (hc : ‖c‖ ≺[B] 1) :
    ‖bend (dir x₀) (m.d x₀) (m.metric u x₀) (m.dMetric u h x₀) c‖ ≺[B] 1 := by
  obtain ⟨p, s, n⟩ := q.near
  have g := ((near_frame n).fst.prod (near_zero hu)).map (.const (uncurry decode))
    (.of_forall fun [_i : UIdx] => (decode_cd contDiffAt_id.fst contDiffAt_id.snd).continuousAt)
  refine bend_tiny hb ?_ q.damping (g.congr ?_) (s.mono Sound.cart) ?_ hc
  · have e : Ev (‖dir x₀‖ ≤ 1) :=
      .of_forall ((norm_le_rad _).trans_eq (rad_dir (putAt_ne b y)))
    ugrow [e]
  · exact .of_forall (by intro; rw [Mint.metric, puncture_eq _ (putAt_ne b y)]; rfl)
  · have j := (fee ((q.margin hu).grad.val.mono hb)).bilinear mulVecB (fee hh)
    refine (cost_eq ?_).trans (j.val.trans (.of_ev_eq (.of_forall (one_mul _))))
    exact .of_forall (by intro; rw [Mint.dMetric, puncture_eq _ (putAt_ne b y)]; rfl)

omit q in
theorem rebalance {a b c d : G} (h : a + b = c + d) : c - a = b - d :=
  sub_eq_sub_iff_add_eq_add.mpr (h.symm.trans (add_comm _ _))

theorem restore [API] : Restore m b y where
  back hu := by
    refine (cost_eq ?_).trans (q.margin hu).back.val
    exact .of_forall (by intro; rw [Mint.back, puncture_eq _ (putAt_ne b y)]; rfl)
  pay := by
    intro B hb u hu
    obtain ⟨p, s, n⟩ := q.near
    have hu' : ‖u x₀ - 0‖ ≺[B] 1 := by simpa only [sub_zero]
    have t := tiny_sub_near (f := fun z : Z => (via z.1 z.2)⁻¹) hb (n.prod (.const 0))
      (s.mono (viaInv_cd (z := (p, 0)))) (tiny_snd _ hu')
    refine (cost_eq ?_).trans_strict (tiny_bilin matrixMulB (q.via.val.mono hb) t)
    filter_upwards [q.here, (q.margin (hu.antitone hb)).sound] with _ h g
    rw [h.laws.back_via g]
    change _ = m.via b y * ((via P (u x₀))⁻¹ - (m.via b y)⁻¹)
    rw [Matrix.mul_sub, mul_inv_mat h.laws.via_det]
  core := by
    intro hy u hu
    filter_upwards [q.here, (q.margin hu).sound, hy] with _ h g hy
    rw [h.laws.back_via g, via, h.laws.ratio_core hy g, one_smul,
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr g.det)]
    exact h.laws.link_core hy _
  dresid := by
    intro B hb u h β γ τ hu hh hβ hγ sm poly goodC goodR r
    refine (cost_eq ?_).trans_strict (tiny_sub
      (tiny_bilin mulVecB (differential_cost q hb sm poly) goodR)
      (bend_here q hb (u := u) (h := h) sm poly goodC))
    filter_upwards [q.here, (q.margin sm).sound, hu, hh, hβ, hγ]
      with _ g s hu hh hβ hγ
    exact rebalance (g.laws.dresid hu hh hβ hγ τ r s)

end

/-! ## Cylindrical bounds -/

open Render (rj1)

section

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Unit-picture control. `s` tracks internal smoothness, which is
sometimes needed (while the prices only ask for ordinary orders). -/
structure Surface (s : Prop) (B : Budget) (f : Hy (X → E)) : Prop where
  zero : Ev (f 0 = 0)
  unit {x : Hy X} (hx : Ev (x ≠ 0)) :
    JAt s B 1 (fun t => f (rad x • t)) (dir x)

namespace Surface

variable {s : Prop} {f : Hy (V 4 → E)}

theorem init (hf : CdAll B f) (cd : s → Ev (IsCd ∞ f)) :
    Surface s B f where
  zero := (hf 0).tiny_isCd.mono IsCd.at_zero
  unit hx :=
    ⟨fun j =>
      ⟨hx.mp ((hf j).tiny_isCd.mono fun h => h.unit), (hf j).tiny_cnorm hx⟩,
    fun hs => hx.mp ((cd hs).mono fun h => h.unit)⟩

theorem unit_cd {k : ℕ∞ω} {x : X} (hx : x ≠ 0)
    {g : X → E} (h : ContDiffAt ℝ k (fun t => g (rad x • t)) (dir x)) :
    ContDiffAt ℝ k g x := by
  have e : (fun t => g (rad x • ((rad x)⁻¹ • t))) = g :=
    funext fun t => congrArg g (smul_inv_smul₀ (rad_pos_iff.mpr hx).ne' t)
  rw [← e]
  exact h.fun_comp (f := fun t : X => (rad x)⁻¹ • t) x
    (contDiffAt_const.fun_smul contDiffAt_id)

theorem of_unit_cd (h : Surface s B f) {k : ℕ∞ω}
    (hd : ∀ x : Hy X, Ev (x ≠ 0) → Ev (ContDiffAt ℝ k (fun t => f (rad x • t)) (dir x))) :
    Ev (IsCd k f) := by
  have c : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ k f x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => by
      filter_upwards [hx, hd x hx] with _ hx h using unit_cd hx h
  filter_upwards [h.zero, c] with _ z c using ⟨z, fun hx => c _ hx⟩

theorem isCd (h : Surface s B f) (hs : s) : Ev (IsCd ∞ f) :=
  h.of_unit_cd fun _ hx => (h.unit hx).sm_if hs

theorem cost (h : Surface s B f) : CdAll B f :=
  fun j => .tiny_of_cnorm (h.of_unit_cd fun _ hx => ((h.unit hx).jet j).cd)
    fun _ hx => ((h.unit hx).jet j).bound

theorem prod {g : Hy (X → F)} (hf : Surface s B f) (hg : Surface s B g) :
    Surface s B (fun x => (f x, g x)) where
  zero := by filter_upwards [hf.zero, hg.zero] with _ h g using Prod.ext h g
  unit hx := (hf.unit hx).prodMk (hg.unit hx)

theorem cross {f : Hy (X → E)} {h : Hy (X → H)}
    {Φ : E → H}
    (hf : Surface s B f) (hzero : Ev (h 0 = 0))
    (he : Ev (∀ x, x ≠ 0 → h x = Φ (f x)))
    (hg : ∀ x : Hy X, Ev (x ≠ 0) → SmoothJetAt B 1 Φ (f x)) :
    Surface s B h := by
  refine ⟨hzero, ?_⟩
  intro x hx
  refine ((hf.unit hx).comp_left
    (((hg x hx).mono_s (fun _ => trivial)).congr_point
      (.of_forall (congrArg f (rad_smul_dir x).symm)))).congr ?_
  filter_upwards [hx, he] with _ hx he
  have c : ContinuousAt (fun t => rad x • t) (dir x) :=
    continuousAt_const.smul continuousAt_id (f := fun _ => rad x)
  exact (c.eventually_ne (by rwa [rad_smul_dir])).mono fun _ hz => he _ hz

theorem map_punch (hf : Surface s B f) {Φ : E → F}
    (hg : ∀ x : Hy X, Ev (x ≠ 0) → SmoothJetAt B 1 Φ (f x)) :
    Surface s B (puncture fun x => Φ (f x)) :=
  hf.cross (.of_forall (puncture_at_zero _)) (.of_forall fun _ hx => puncture_eq _ hx) hg

theorem bilin (L : E →L[ℝ] F →L[ℝ] H) {g : Hy (X → F)} (hf : Surface s B f)
    (hg : Surface s B g) :
    Surface s B (fun x => L (f x) (g x)) where
  zero := hg.zero.mono fun h => by rw [h, map_zero]
  unit hx := by simpa only [one_mul] using (hf.unit hx).bilinear L (hg.unit hx)

end Surface

theorem wrapped {f : Hy (X → E)} (hf : CdAll B f) : Surface False B f :=
  .init hf False.elim

theorem surface_upgrade {f : Hy (X → E)} {s : Prop} (hb : L₁ ≤ B)
    (hf : CdAll L₁ f) (h : Ev (IsCd ∞ f)) : Surface s B f :=
  .init (fun j => (hf j).mono hb) (fun _ => h)

end

def drive (m : Mint) (u : Fabric) : X → N :=
  puncture fun x => gradDecode (m.cell x) (u x)

theorem drive_eq (m : Mint) (u h) :
    m.dMetric u h = fun x => drive m u x *ᵥ h x := by
  funext x
  by_cases hx : x = 0 <;> simp [Mint.dMetric, drive, puncture, hx]

theorem paid [API] (hd : Ev m.Domain)
    (hc : CdAll L₁ m.cell) (hq : CdAll L₁ charge)
    (cover : ∀ x : Hy X, Ev (x ≠ 0) → ∃ (b : Hy Bool) (y : Hy X),
      Ev (putAt b y = x) ∧ Quote m b y)
    (hb : L₁ ≤ B) {u : Hy Fabric} (hu : CdAll B u)
    (sm : ∀ x : Hy X, ‖u x‖ ≺[L₁] 1) : Paid B m u := by
  let s := Ev (IsCd ∞ u)
  have c : Surface s B m.cell := surface_upgrade hb hc (hd.mono API.cell_isCd)
  have q : Surface s B charge := surface_upgrade hb hq (.of_forall charge_isCd)
  have u' : Surface s B u := .init hu id
  have r (x : Hy X) (hx : Ev (x ≠ 0)) :
      Jets (uncurry decode) (m.cell x, u x) ∧
      Jets (uncurry gradDecode) (m.cell x, u x) ∧
      Jets tripleBack (m.cell x, charge x, u x) := by
    obtain ⟨b, y, hy, a⟩ := cover x hx
    have j := a.margin (sm x)
    have e : Ev ((m.cell (putAt b y), u x) = (m.cell x, u x)) :=
      hy.mono fun h => by rw [h]
    exact ⟨j.decoding.congr_point e, j.grad.congr_point e,
      j.back.congr_point (show Ev ((m.cell (putAt b y), charge (putAt b y), u x) = _)
        from hy.mono fun h => by rw [h])⟩
  have f := (c.prod u').map_punch (Φ := uncurry decode)
    (fun x hx => (r x hx).1.mono_budget hb)
  have a := (c.prod (q.prod u')).map_punch (Φ := tripleBack)
    (fun x hx => (r x hx).2.2.mono_budget hb)
  have d : Surface s B (drive m u) :=
    (c.prod u').map_punch (Φ := uncurry gradDecode)
      (fun x hx => (r x hx).2.1.mono_budget hb)
  refine ⟨f.cost, f.isCd, a.cost, a.isCd, ?_, ?_⟩
  · intro h hh
    simp only [drive_eq]
    exact ((wrapped d.cost).bilin mulVecB (wrapped hh)).cost
  · intro hs h hh
    filter_upwards [d.isCd hs, hh] with _ k l
    rw [drive_eq]
    exact k.bilinear mulVecB l

/-! ## Gust: first-jet sensitivity -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem j1_cost {s : Prop} {A : Hy ℝ} {x : Hy X} {f : Hy (X → E)}
    (h : JAt s B A f x) :
    JAt s B A (j1 f) x :=
  h.prodMk (.pi fun i => h.pd i)

theorem rj1_bound {f : Hy (X → E)} (h : CdAll B f)
    {x : Hy X} (hx : Ev (x ≠ 0)) :
    ‖rj1 f x‖ ≲[B] 1 :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_rj1_le_cnorm f x))).trans
    ((h 1).tiny_cnorm hx)

variable {R : Hy ℝ} {j : Hy (Jet1 E)}

theorem scale_bound (hr : R ≲[B] 1) (hj : ‖j‖ ≲[B] 1) :
    ‖scaleJet1 R j‖ ≲[B] 1 := by
  have h : ‖R‖ ≲[B] 1 := by simp only [Real.norm_eq_abs]; ugrow [hr]
  have a := (fee h).smul (fee hj).snd
  simp only [one_mul] at a
  exact ((fee hj).fst.prodMk a).val

theorem weighted_iff (hr : R ≲[B] 1) :
    ‖scaleJet1 R j‖ ≺[B] 1 ↔ ‖j.1‖ ≺[B] 1 ∧ R * ‖j‖ ≺[B] 1 := by
  have h (u : Hy (Jet1 E)) : ‖u‖ ≐[B] ‖u.1‖ + ‖u.2‖ := by
    have a := (fee (B := B) (.refl ‖u‖))
    have g : Ev (‖u‖ ≤ ‖u.1‖ + ‖u.2‖) := .of_forall (by
      intro; rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _)))
    exact ⟨by ugrow [g], a.fst.val.add a.snd.val⟩
  have p := h (scaleJet1 R j)
  change ‖scaleJet1 R j‖ ≐[B] ‖j.1‖ + ‖R • j.2‖ at p
  simp only [norm_smul, Real.norm_eq_abs] at p
  constructor
  · intro g; ugrow [g, h j, p, hr]
  · intro g; ugrow [g, h j, p]

end

/-- Decode a first jet, which may already include a cost weight. -/
def lead (z : Jet1 Cell × Jet1 G) : Jet1 G :=
  (decode z.1.1 z.2.1, fun i =>
    fderiv ℝ (uncurry decode) (z.1.1, z.2.1) (z.1.2 i, z.2.2 i))

theorem lead_cd (z) : Cd lead z := by
  have h : Cd (uncurry decode) (z.1.1, z.2.1) :=
    decode_cd contDiffAt_id.fst contDiffAt_id.snd
  unfold lead
  smooth_at [decode_cd]

theorem lead_eq {m : Mint} {u : Fabric} {x : X} (hx : x ≠ 0)
    (hc : DifferentiableAt ℝ m.cell x)
    (hu : DifferentiableAt ℝ u x) (r : ℝ) :
    lead (scaleJet1 r (rj1 m.cell x), scaleJet1 r (rj1 u x)) =
      scaleJet1 r (rj1 (m.metric u) x) := by
  have h : m.metric u =ᶠ[𝓝 x] (uncurry decode) ∘ (fun y => (m.cell y, u y)) :=
    puncture_ev _ hx
  have d : DifferentiableAt ℝ (uncurry decode) (m.cell x, u x) :=
    (decode_cd contDiffAt_id.fst contDiffAt_id.snd).differentiableAt (by simp)
  refine Prod.ext h.self_of_nhds.symm (funext fun i => ?_)
  change fderiv ℝ (uncurry decode) (m.cell x, u x) (r • rad x • (pd i m.cell x, pd i u x)) =
    r • rad x • pd i (m.metric u) x
  rw [h.pd_eq, pd_comp (f := fun y => (m.cell y, u y)) d (hc.prodMk hu),
    pd_prodMk hc hu, map_smul, map_smul]

theorem lead_diff [API] {m : Mint} {u : Fabric} {x : X} (hx : x ≠ 0)
    (h : m.Domain) (hu : IsCd 1 u) (r : ℝ) :
    lead (scaleJet1 r (rj1 m.cell x), scaleJet1 r (rj1 u x)) -
      lead (scaleJet1 r (rj1 m.cell x), 0) =
      scaleJet1 r (rj1 (m.metric u) x - rj1 m.g x) := by
  have c := (h.cell_isCd.contDiffAt hx).differentiableAt (by simp)
  have g := lead_eq hx c (u := 0) (differentiableAt_const _) r
  have e : scaleJet1 r (rj1 (0 : Fabric) x) = 0 := by
    refine Prod.ext rfl (funext fun i => ?_)
    change r • rad x • pd i (0 : Fabric) x = 0
    simp [pd]
  rw [e, h.metric_zero] at g
  rw [g, lead_eq hx c ((hu.contDiffAt hx).differentiableAt (by simp))]
  simp only [scaleJet1, Prod.fst_sub, Prod.snd_sub, smul_sub, Prod.mk_sub_mk]

theorem weight_decode [API] {p : Hy ℕ} (s : Safe m p) (hb : L₁ ≤ B)
    {x : Hy X} (hx : Ev (x ≠ 0)) {R : Hy ℝ} (hr : R ≲[L₁] 1)
    {u : Hy Fabric} (hu : Ev (IsCd 1 u)) (sm : ‖u x‖ ≺[B] 1)
    (w : R * ‖rj1 u x‖ ≺[B] 1) :
    ‖m.metric u x - m.g x‖ ≺[B] 1 ∧
    R * ‖rj1 (m.metric u) x - rj1 m.g x‖ ≺[B] 1 := by
  obtain ⟨_, n⟩ := NearStd.of_bounded (scale_bound hr (rj1_bound s.cell hx))
  have a : ‖scaleJet1 R (rj1 u x) - 0‖ ≺[B] 1 := by
    simp only [sub_zero]
    exact (weighted_iff (hr.mono hb)).mpr ⟨sm, w⟩
  have t := tiny_sub_near (f := lead) hb (n.prod (.const 0))
    (.of_forall (lead_cd _)) (tiny_snd _ a)
  refine (weighted_iff (j := rj1 (m.metric u) x - rj1 m.g x)
    (hr.mono hb)).mp ((cost_eq ?_).trans_strict t)
  filter_upwards [hx, s.domain, hu] with _ hx d hu
  exact (lead_diff hx d hu _).symm

theorem echo_metric [API] {m : Mint} {p u} (h : m.Echo p) (hu : Echo p u) :
    Echo p (m.metric u) := by
  intro x
  by_cases hx : x = 0
  · rw [(dy_eq_zero _).mpr hx, hx]
  rw [Mint.metric, puncture_eq _ ((dy_eq_zero _).not.mpr hx),
    puncture_eq _ hx, h.echoes.cell x, hu x]

theorem gust_close [API] {p : Hy ℕ} (s : Safe m p) (hb : L₁ ≤ B)
    {u : Hy Fabric} (hu : Ev (IsCd 1 u))
    (hg : Ev (IsCd 1 (m.metric u))) (sm : ∀ x : Hy X, ‖u x‖ ≺[B] 1) :
    m.metric u - m.g ≺₀g[B, cdGauge 0] 1 := by
  apply GBound.tiny_of_cnorm
  · filter_upwards [s.domain, hg] with _ d g
    exact (g.of_le (by simp)).sub (d.g_cd.of_le (by simp))
  · intro x hx
    simp only [cnorm_zero]
    exact .inr (weight_decode s hb hx (R := 0) (by ugrow []) hu (sm x) (by ugrow [])).1

theorem gust [API]
    {D : Desk} (h : D.RawOK) (s : Safe (deposit D) D.p)
    {R : Bool → Hy (X → ℝ)} (c : Desk.Cover R)
    {u : Hy Fabric} (hu : CdPoly D.K u) (he : Ev (Echo D.p u))
    (sm : ∀ x : Hy X, ‖u x‖ ≺[Budget.subpow 0 D.K] 1)
    (weight : ∀ (b : Bool) (y : Hy X), Ev (rad (sp y) ≤ 0.139) →
      R b y * ‖rj1 u (putAt b y)‖ ≺[Budget.subpow 0 D.K] 1) :
    D.Gust ((deposit D).metric u) R := by
  have b₀ := (Budget.level_le_subpow 1 _).trans (h.huge.subpow_anti (Nat.zero_le _))
  have a := s.paid (b₀.trans (Budget.subpow_le_poly _ _)) hu
    (fun x => (sm x).antitone b₀)
  have u' : Ev (IsCd 1 u) := by simpa using (hu 1).tiny_isCd
  have g : Ev (IsCd 1 ((deposit D).metric u)) := by simpa using (a.metric 1).tiny_isCd
  exact
    { echo := by filter_upwards [s.echo, he] with _ i j using echo_metric i j
      cd := g
      close := gust_close s b₀ u' g sm
      weight := fun b y hy =>
        (weight_decode s b₀ (.of_forall (putAt_ne b y)) (c b y) u' (sm _) (weight b y hy)).2
      poly := a.metric }

/-! ## Station shadow and cylinder prices -/

namespace Safety

open House.Desk (fieldOfView)

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {D : Desk} {x z : Hy (V 4)}

/-! ### Chamber phase -/

theorem cover (hx : Ev (x ≠ 0)) :
    ∃ (c : Bool) (y : Hy X), Ev (putAt c y = x) ∧ fieldOfView y := by
  obtain ⟨b, hb⟩ := ev_exists.mp (hx.mono zone_cover)
  obtain ⟨c, hc⟩ := Narrow.bool_fixed b
  have i : Ev (x ∈ zone c 0.125) := filter_all _ => ¡hc ▸ ¡hb
  obtain ⟨y, hy⟩ := ev_exists.mp i
  exact ⟨c, y, hy.right, hy.left.mono
    (fun h => (show rad (sp y) ≤ _ from h).trans (by norm_num))⟩

theorem echo_cost {f : X → E} (s : IsCd ∞ f) (e : Echo 1 f) :
    CdAll B f := by
  intro j
  obtain ⟨a, ha⟩ := e.cd_mem (by decide) (s.of_le
    (show (j : ℕ∞ω) ≤ ∞ from by
      rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top))
  exact ⟨a, .of_forall ha, .const a⟩

theorem echo_near {f : X → E} (s : IsCd ∞ f) (e : ∀ p, Echo p f)
    (v : D.View y z) (c : Bool) :
    NearStd 1 (f (putAt c z)) (f (putAt c y)) := by
  obtain ⟨j, hj⟩ := v.phase
  have h : Continuous (f ∘ putAt c) := continuous_iff_continuousAt.mpr fun t =>
    (s.contDiffAt (putAt_ne c t)).continuousAt.comp (put_cd c t).continuousAt
  refine (hj.map (.const (f ∘ putAt c)) (.of_forall fun [_i : UIdx] => h.continuousAt)).congr ?_
  exact .of_forall (by
    intro
    rw [Function.comp_apply, Desk.P, ← shift_mul, putAt_dy]
    exact (e _).int_mul _ _)

theorem near_clock (v : D.View y z) (c : Bool) :
    NearStd 1 (clock c z) (clock c y) := by
  obtain ⟨j, hj⟩ := v.phase
  exact (hj.map (.const (clock c)) (.of_forall fun [_i : UIdx] => (clock_cd c z).continuousAt)).congr
    (.of_forall (clock_shift c y _))

/-! ### Price of the cell -/

def source (g : Fabric) (t : X) : Cell := (braid t, g t)

theorem live {g : Hy Fabric} (s : Ev (outSlice g)) (hx : Ev (x ≠ 0)) :
    Ev (Cd (uncurry init) (source g x)) :=
  filter_all _ => init_cd (braid_pos ¡s ¡hx)

theorem anchor (h : D.Report) {g : Hy Fabric} (w : D.Warm g)
    (hx : Ev (x ≠ 0)) :
    ∃ a : Hy Cell, NearStd 1 a (source g x) ∧ Ev (Cd (uncurry init) a) := by
  obtain ⟨c, y, e, hy⟩ := cover hx
  obtain ⟨z, v⟩ := h.view hy
  have n := (echo_near braid_isCd braid_echo v c).prod (w.put v c)
  exact ⟨_, n.congr (e.mono (congrArg (source g))),
    live h.raw.slice (.of_forall (putAt_ne c z))⟩

theorem cell_cost (h : D.Report) (w : D.Film B m.g) : CdAll B m.cell := by
  have f : Surface False B (source m.g) :=
    (wrapped (echo_cost braid_isCd (braid_echo 1))).prod (wrapped w.cost)
  refine (f.cross (Φ := uncurry init) ?_ (.of_forall fun _ _ => rfl) ?_).cost
  · filter_upwards [f.zero] with _ i
    change uncurry init (source m.g 0) = 0
    rw [i]
    exact Prod.ext rfl (smul_zero _)
  · intro x hx
    obtain ⟨_, n, s⟩ := anchor h w.toWarm hx
    exact (jets_near n s (live w.slice hx)).mono_budget w.level

theorem cell_fade (h : D.Report) {m' : Hy Mint} (w : D.Fade B m'.g m.g) :
    CdTiny B (m'.cell - m.cell) := by
  have f : CdAll B (m'.cell - m.cell) :=
    fun j => (Tiny.cdn j).sub (cell_cost h w.left j) (cell_cost h w.right j)
  refine fun j => (f (j + 1)).tiny_interp ?_ j.lt_succ_self
  intro x
  by_cases hx : Ev (x = 0)
  · left
    filter_upwards [hx, (f 0).tiny_isCd] with _ hx g
    rw [hx, g.at_zero, norm_zero]
  obtain ⟨_, n, s⟩ := anchor h w.right.toWarm (ev_not.mpr hx)
  have a : ‖m'.g x - m.g x‖ ≺[B] 1 := Tiny.strict_one ((w.cost 0).tiny_eval x)
  have g : ‖source m'.g x - source m.g x‖ ≺[B] 1 := tiny_snd _ a
  have t := tiny_sub_near w.right.level n s g
  right
  change ‖m'.cell x - m.cell x‖ ≺[B] 1
  exact t

/-! ### Price of the parameters -/

theorem put_cost {f : Hy (X → E)} {a : Hy ℝ}
    (hf : f ≲g[B, cdGauge k] a)
    (c : Bool) (hy : fieldOfView y) :
    JetAt B k a (f ∘ putAt c) y :=
  hf.put c (hy.mono fun h => h.trans (by norm_num))

theorem put_all {f : Hy (X → E)} (hf : CdAll B f)
    (c : Bool) (hy : fieldOfView y) :
    AllJetAt B 1 (f ∘ putAt c) y := fun j => put_cost (hf j) c hy

theorem cost_j2 {f : Hy (X → E)} {a : Hy ℝ}
    (h : JetAt B (k + 2) a f y) :
    JetAt B k a (j2 f) y :=
  have t (n : ℕ) : Ev (n ≤ n+1) := .of_forall n.le_succ
  have g := h.of_le (t (k + 1))
  ((g.of_le (t k)).prodMk (.pi fun i : Fin 4 => g.pd i)).prodMk
    (.pi fun i : Fin 4 => .pi fun j : Fin 4 => (h.pd j).pd i)

def select : M →L[ℝ] X :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A.row 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem calib_cost (w : D.Film B m.g) (hd : CdAll B m.d) :
    CdAll B m.calib := fun j => (Tiny.cdn j).neg (w.gau hd j)

theorem frame_cost (h : D.Report) (w : D.Film B m.g)
    (c : Bool) (hy : fieldOfView y) :
    AllJetAt B 1 (m.frame c) y :=
  (put_all (cell_cost h w) c hy).prodMk ((h.J c hy).mono_budget w.level)

theorem charge_cost [API] : CdAll B charge :=
  echo_cost charge_isCd (charge_echo 1)

local notation "R" => deposit D

theorem domain (h : D.Report) : Ev (R).Domain :=
  filter_all _ => ⟨¡(h.rawOK.cd_base), ¡(h.rawOK.cd_d), ¡(h.base.good), ¡(h.base.slice)⟩

theorem here (h : D.Report) (b : Hy Bool) (hy : fieldOfView y) :
    Ev ((R).Here b y) :=
  filter_all _ => ⟨¡(domain h), ¡hy⟩

theorem param_cost [API] (h : D.Report) (c : Bool) (hy : fieldOfView y) :
    Jets ((R).par c) y := by
  have j : AllJetAt L₁ 1 (j2 ((R).frame c)) y :=
    fun k => cost_j2 (frame_cost (m := R) h h.base c hy (k + 2))
  have l : AllJetAt L₁ 1 (clock c) y := (h.Xinv c hy).map select
  have a : AllJetAt L₁ 1 ((R).canon c) y :=
    h.param le_rfl h.d (calib_cost (m := R) h.base h.d) h.base.grav c hy
  exact ⟨j.prodMk ((l.prodMk (put_all charge_cost c hy)).prodMk a),
    fun _ => (here h c hy).mono (fun g => g.laws.par_cd)⟩

theorem same {α : Type} [TopologicalSpace α] [T2Space α] {a a' w : Hy α}
    (h : NearStd k a w) (g : NearStd k a' w) : Ev (a = a') :=
  nearAt_unique h.1 g.1 h.2 g.2

-- A shadow of the parameter exists since its cost is limited.
-- Uniqueness of shadows identifies enough of its slots (all those
-- needed in `raw_sound`) to certify safety.

theorem sound_shadow [API] (h : D.Report) {c : Bool} (hy : fieldOfView y)
    {p : Hy Param} (n : NearStd 1 p ((R).par c y)) :
    Ev (Sound p 0) := by
  obtain ⟨z, v⟩ := h.view hy
  have g := same (near_frame n).fst.fst (h.base.put v c)
  have j := same (near_frame n).snd (v.J c)
  have t := same (near_val n).snd.fst.fst (near_clock v c)
  have q := same (near_charge n) (echo_near charge_isCd charge_echo v c)
  exact filter_all _ =>
    raw_sound ¡(h.raw.good) ¡(h.raw.slice) ¡(v.hz) p ¡g ¡j ¡t ¡q

theorem chamber [API] (h : D.Report) (b : Hy Bool) (hy : fieldOfView y) :
    Quote R b y := by
  obtain ⟨c, e⟩ := Narrow.bool_fixed b
  have f := param_cost h c hy
  obtain ⟨_, n⟩ := NearStd.of_bounded f.val
  refine make_quote (here h b hy) (sound_shadow h hy n) (n.congr ?_) (f.congr ?_)
    ((h.d 0).tiny_eval _)
  · exact e.mono fun i => by rw [i]
  · exact e.mono fun i => by rw [i]

/-! ### Negligible changes in station data

`Fade` stability; we use interpolation for `cell_fade` above and now
directly budget the parameter difference through the jets. -/

variable {f : Hy (V 4 → E)}

theorem save_iff :
    JetTinyAt B f y ↔ ∀ j : ℕ, ∃ a : Hy ℝ, a ≺[B] 1 ∧ JetAt B j a f y := by
  refine forall_congr' fun j => ⟨fun ⟨c, h⟩ => ⟨_, h, c, .refl _⟩, ?_⟩
  rintro ⟨_, a, h⟩
  exact ⟨h.cd, h.bound.trans_strict a⟩

theorem save_congr {g : Hy (X → E)} (h : JetTinyAt B f y) (e : Ev (g =ᶠ[𝓝 y] f)) :
    JetTinyAt B g y := by
  refine save_iff.mpr fun j => ?_
  obtain ⟨_, a, j⟩ := save_iff.mp h j
  exact ⟨_, a, j.congr e⟩

theorem save_zero : JetTinyAt B (fun _ => (0 : E)) y :=
  save_iff.mpr fun _ => ⟨0, by ugrow [], .zero⟩

theorem save_prod {g : Hy (X → F)} (hf : JetTinyAt B f y) (hg : JetTinyAt B g y) :
    JetTinyAt B (fun z => (f z, g z)) y := by
  refine save_iff.mpr fun j => ?_
  obtain ⟨a, ha, h⟩ := save_iff.mp hf j
  obtain ⟨d, hd, k⟩ := save_iff.mp hg j
  exact ⟨|a| + |d|, by ugrow [ha, hd], (h.mono (by ugrow [])).prodMk (k.mono (by ugrow []))⟩

theorem save_pair {g : Hy (X → F)} {f' : Hy (X → E)} {g' : Hy (X → F)}
    (hf : JetTinyAt B (f' - f) y) (hg : JetTinyAt B (g' - g) y) :
    JetTinyAt B ((fun z => (f' z, g' z)) - (fun z => (f z, g z))) y :=
  save_prod hf hg

theorem save_self (f : Hy (X → E)) : JetTinyAt B (f - f) y := by
  simp only [sub_self]
  exact save_zero

theorem save_j2 {g : Hy (X → E)} (hf : AllJetAt B 1 f y)
    (h : JetTinyAt B (g - f) y) :
    JetTinyAt B (j2 g - j2 f) y := by
  have a : JetTinyAt B (j2 (g - f)) y := by
    refine save_iff.mpr fun j => ?_
    obtain ⟨_, a, k⟩ := save_iff.mp h (j + 2)
    exact ⟨_, a, cost_j2 k⟩
  have d : Ev (ContDiffAt ℝ 2 (g - f) y) := by simpa using (h 2).1
  have e : Ev (ContDiffAt ℝ 2 f y) := by simpa using (hf 2).cd
  refine save_congr a ?_
  filter_upwards [d, e] with _ d e
  filter_upwards [d.eventually (by decide), e.eventually (by decide)] with z d e
  rw [Pi.sub_apply, sub_eq_iff_eq_add, ← j2_add d e, sub_add_cancel]

theorem save_put (hf : CdTiny B f) (c : Bool) (hy : fieldOfView y) :
    JetTinyAt B (f ∘ putAt c) y := by
  refine save_iff.mpr fun j => ?_
  obtain ⟨_, a, h⟩ := hf j
  exact ⟨_, Tiny.strict_one h, put_cost ⟨_, a, .refl _⟩ c hy⟩

theorem fade (h : D.Report) (w : D.Film B m.g) (cost : CdAll B m.d)
    {m' : Hy Mint} (hg : CdTiny B (m'.g - m.g)) (hd : CdTiny B (m'.d - m.d)) :
    Fade B m' m := by
  have t := h.fade w hg
  have s : CdTiny B (m'.cell - m.cell) := cell_fade h t
  have a : CdTiny B (m'.calib - m.calib) := fun j =>
    ((Tiny.cdn j).neg (t.gau cost hd j)).congr (.of_forall (neg_sub' ..))
  refine ⟨s, ?_⟩
  intro b y hy
  obtain ⟨c, e⟩ := Narrow.bool_fixed b
  have l : JetTinyAt B (m'.canon c - m.canon c) y :=
    h.param_tiny w.level cost hd (calib_cost w cost) a t.grav c hy
  have g : JetTinyAt B (m'.cell ∘ putAt c - m.cell ∘ putAt c) y := save_put s c hy
  have j : JetTinyAt B (m'.frame c - m.frame c) y := save_pair g (save_self _)
  have k := save_j2 (frame_cost h w c hy) j
  have p : JetTinyAt B (m'.par c - m.par c) y :=
    save_pair k (save_pair (save_self _) l)
  exact save_congr p (e.mono fun i => by rw [i])

theorem safe [API] (h : D.Report) : Safe R D.p := by
  have d := domain h
  have k : CdAll L₁ (R).cell := cell_cost h h.base
  refine
    { domain := d
      echo := filter_all _ => ⟨¡(h.rawOK.echo_base), ¡(h.rawOK.echo_d)⟩
      cell := k
      charge := charge_cost
      chamber := fun b _ => chamber h b
      paid := fun hb => paid d k charge_cost ?_ hb
      fade := fun hb => fade h (h.enlarge h.base hb) (fun j => (h.d j).mono hb) }
  intro x hx
  obtain ⟨c, y, e, hy⟩ := cover hx
  exact ⟨_, _, e, chamber h c hy⟩

/-! ### Pulse estimates -/

theorem dp_cost (h : Desk.FrameReport) (hb : L₁ ≤ B)
    {a : Hy ℝ} {β : Hy VField} {τ : Hy Fabric}
    (hy : fieldOfView y)
    (hβ : SmoothJetAt B a (β ∘ putAt b) y)
    (hτ : SmoothJetAt B a (τ ∘ putAt b) y) :
    SmoothJetAt B a (dp b β τ) y := by
  obtain ⟨c, e⟩ := Narrow.bool_fixed b
  have j : Jets (lensX (putAt b)) y :=
    ⟨(h.X c hy).congr (e.mono fun i => by rw [i]),
      fun _ => .of_forall (contDiff_outX b).contDiffAt⟩
  have s : Jets (fun z => stressMat (lensX (putAt b) z)) y :=
    ⟨(h.stress c hy).congr (e.mono fun i => by rw [i]),
      fun _ => .of_forall (stressMat_cd (contDiff_outX b).contDiffAt (outX_det b y))⟩
  have j' : Jets (fun z => (lensX (putAt b) z)ᵀ) y :=
    j.map (transposeLinearEquiv ..).toLinearMap.toContinuousLinearMap
  have l : SmoothJetAt B (1 * a) (lensCov (putAt b) β) y :=
    (j'.mono_budget hb).bilinear mulVecB hβ
  have t : SmoothJetAt B (1 * a) (lensStress (putAt b) τ) y :=
    (s.mono_budget hb).bilinear mulVecB hτ
  simp only [one_mul] at l t
  exact ((j1_cost l).prodMk t).map pulseL

end Safety

public theorem makeSafe [API] [WeatherAPI] : SafeAPI where
  safe h := Safety.safe h.report
  restore q := restore q
  dp_jets {_} hb {_ _ _ _ _} hy := Safety.dp_cost WeatherAPI.frame hb hy
  gust h := gust h (Safety.safe h.report)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Bank.Build.makeSafe

end

/-! ## Zooms of an online station -/

namespace Spots

open Narrow

/-! ### Strict copying -/

section

variable {W W' : Way} {d d' : VField} {i i' : UnitID} {z : V 4}

/-- Chamber parameter sampled in zoom variables, untruncated. -/
def readout (W : Way) (d : VField) (i : UnitID) : X → Param :=
  (W.bank d).par i.origin ∘ W.blow i

theorem coeff (hb : W.basis i = W'.basis i') (hr : W.ζ i = W'.ζ i')
    (hp : readout W d i =ᶠ[𝓝 z] readout W' d' i') :
    W.zoomCoeff d i z = W'.zoomCoeff d' i' z := by
  rw [zoomCoeff, zoomCoeff, hb, hr]
  exact refract_congr _ _ (hp.mono fun _ h => congrArg Param.canon h)

theorem tie (hb : W.basis i = W'.basis i')
    (hp : readout W d i z = readout W' d' i' z) :
    W.link i z = W'.link i' z := by
  rw [Way.link, Way.link, Way.H, Way.H, hb]
  have k := congrArg (fun p : Param => coatMat p.frame.2 p.cell.1) hp
  unfold outL
  exact congrArg (_ * ·) k

theorem param (hb : W.basis i = W'.basis i') (hr : W.ζ i = W'.ζ i')
    (hp : ∀ z : X, ‖z‖ ≤ 1 → readout W d i =ᶠ[𝓝 z] readout W' d' i') :
    W.zoomParam d i = W'.zoomParam d' i' := by
  funext z
  rw [Way.zoomParam, Way.zoomParam, hr]
  split
  · next hz => rw [coeff hb hr (hp z hz)]
  · rfl

theorem echo [API] (h : W.Good) (e : (W.bank d).Echo W.ticks)
    (hi : W.has i) (n : ℤ) :
    readout W d (i.shift (n * W.ticks)) = readout W d i := by
  funext z
  rw [readout, readout, Function.comp_apply, Function.comp_apply, (h.repeat_echo n).blow hi]
  have p : Function.Periodic ((W.bank d).par i.origin) (tx (shift W.ticks) 0) :=
    e.echoes.par i.origin
  rw [shift_mul, show tx ((n : ℝ) * shift W.ticks) (0 : V 3) =
    n • tx (shift W.ticks) 0 by
      funext j; cases j using Fin.cases <;> simp]
  exact p.zsmul n _

theorem copy [API] (h : W.Good) {r : ℝ} (s : W.Stitch W' i r)
    (hd : ∀ x ∈ W.range i r, d =ᶠ[𝓝 x] d') :
    W.zoomParam d i = W'.zoomParam d' i ∧
    (∀ z : X, ‖z‖ ≤ 1 → W.link i z = W'.link i z) ∧
    W.here i = W'.here i := by
  have he : W.event i = W'.event i := by rw [Way.event, Way.event, s.node]
  have ht : W.event i ∈ W.tile i := by
    change ‖W.zoom i (W.event i)‖ ≤ 1
    simp
  have hb : W.basis i = W'.basis i := by
    unfold Way.basis Way.met gout met
    rw [← he, (s.germ _ (Way.tile_range ht r)).self_of_nhds]
  have hr : W.ζ i = W'.ζ i := by rw [Way.ζ, Way.ζ, s.width]
  have e : W.blow i = W'.blow i := by funext z; rw [Way.blow, Way.blow, he, hr, hb]
  have p (z) (hz : ‖z‖ ≤ 1) : readout W d i =ᶠ[𝓝 z] readout W' d' i := by
    have a := Way.tile_range ((h.blow_mem_tile_iff s.has z).mpr hz) r
    rw [readout, readout, ← e]
    exact ((put_cd i.origin _).continuousAt.comp (W.cd_blow i).continuous.continuousAt |>.eventually
      ((s.germ _ a).eventuallyEq_nhds.and (hd _ a).eventuallyEq_nhds)).mono
      fun _ x => par_local x.1 x.2
  exact ⟨param hb hr p, fun z hz => tie hb (p z hz).self_of_nhds,
    by funext z; rw [Way.here, Way.here, e]⟩

theorem effective (h : W.Good) (g : (W.bank d).Domain) (hi : W.has i) :
    W.Effective d i where
  domain := g
  w_pos := h.w_pos hi
  core z hz :=
    (h.near hi _ (by rw [h.zoom_blow hi]; exact hz.le.trans (by norm_num))).le.trans
      (by norm_num)

theorem wet [ZoomAPI] (g : W.Effective d i) : W.Wet i (W.zoomParam d i) where
  cd hz := (g.laws hz).zoomParam_cd
  wave hz := (g.laws hz).raw_resid
  scale hz := Inflate.scale _ _ _ hz.le

end

theorem equip [API] [ZoomAPI] {s : Site}
    (h : s.way.Good) (g : (s.way.bank s.T).Domain)
    (e : (s.way.bank s.T).Echo s.way.ticks) :
    Equipped s where
  effective hi := effective h g hi
  wet hi := wet (effective h g hi)
  param_echo hi n := param ((h.repeat_echo n).basis hi) ((h.repeat_echo n).ζ hi)
    (fun _ _ => (echo h e hi n).eventuallyEq)
  link_echo hi n := funext fun z =>
    tie ((h.repeat_echo n).basis hi) (congrFun (echo h e hi n) z)
  here_echo {i} hi n z :=
    (congrArg (putAt i.origin) ((h.repeat_echo n).blow hi z)).trans (putAt_dy ..)

theorem reuse [API] {s t : Site} (h : s.way.Good) (c : s.Copies t) :
    Reused s t where
  param hi := (copy h (c.stitch _ hi) (c.germ _ hi)).1
  link {_} hi {_} hz := (copy h (c.stitch _ hi) (c.germ _ hi)).2.1 _ hz
  here hi := (copy h (c.stitch _ hi) (c.germ _ hi)).2.2

/-! ### Paying for zooms -/

variable {W : Hy Way} {d : Hy Render.VField} {i : Hy UnitID}

local notation "mint" => W.bank d
local notation "b" => i.origin

theorem h_price [Way.API] (q : Quote mint b (W.event i)) :
    ‖W.H i‖ ≲[L₁] 1 ∧ ‖(W.H i)⁻¹‖ ≲[L₁] 1 := by
  obtain ⟨p, s, n⟩ := q.near
  have g : NearStd 1 (localMetric p.frame 0) (W.met b (W.event i)) :=
    ((near_frame n).map (.const (fun f => localMetric f 0)) (.of_forall fun [_i : UIdx] =>
      (localMetric_cd contDiffAt_id contDiffAt_const).continuousAt)).congr
        (.of_forall (local_zero mint b _))
  have l := (g.map (.const Way.basisMatrix)
    (s.mono fun h => (Way.basisMatrix_cd h.sliced).continuousAt)).map
    (.const Way.affineLink) (s.mono fun h => (Inflate.affine_ok h.sliced).1.continuousAt)
  have r := l.map (.const (fun x => x⁻¹))
    (s.mono fun h => continuousAt_id.matrix_inv (Inflate.affine_ok h.sliced).2)
  exact ⟨l.bound_norm, r.bound_norm⟩

theorem center (f : Way.Fare W i) {z : Hy X} (hz : Ev (‖z‖ < 1)) :
    Jets (fun y => W.blow i y - W.blow i z) z := by
  have j := f.blow (show ‖z‖ ≲[L₁] 1 by ugrow [hz])
  exact (j.sub (.const j.val)).congr (.of_forall
    (Filter.Eventually.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm))

theorem matmul {A B : Hy (X → N)} {z : Hy X} (a : Jets A z) (h : Jets B z) :
    Jets (fun y => A y * B y) z :=
  (a.bilinear matrixMulB h).mono (.of_ev_eq (.of_forall (one_mul _)))

theorem seat [API] [Way.API] [ZoomAPI] {p : Hy ℕ}
    (s : Safe mint p) (t : Way.Tiny W d) (hi : Ev (W.has i)) (f : Way.Fare W i)
    (g : Ev (W.Effective d i)) : Seat W d i := by
  have core (z : Hy X) (hz : Ev (‖z‖ < 1)) : Desk.fieldOfView (W.blow i z) :=
    filter_all _ => ((¡g).core z ¡hz).trans (by norm_num)
  have q (z : Hy X) (hz : Ev (‖z‖ < 1)) := s.chamber b (core z hz)
  have c : Desk.fieldOfView (W.event i) := by
    simpa only [Way.blow_zero] using core 0 (.of_forall (by intro; simp))
  have ⟨l, r⟩ := h_price (s.chamber b c)
  refine
    { H := l
      Hinv := r
      span := f.span
      link := fun hz => matmul (.const l) ((q _ hz).T.comp_centered (center f hz))
      param := ?_
      linkInv := ?_
      eik := ?_ }
  · intro z hz
    have h : Ev (Cd (W.zoomParam d i) z) := filter_all _ => ((¡g).laws ¡hz).zoomParam_cd
    exact ⟨fun j => ⟨h.mono (fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)),
      Budget.bound_base.mpr (((t.small i hi z hz j).trans f.narrow).bound)⟩, fun _ => h⟩
  · intro z hz
    simp only [Way.link, Matrix.mul_inv_rev]
    exact matmul ((q _ hz).Tinv.comp_centered (center f hz)) (.const r)
  · intro z hz φ hφ u hu
    have h := ((q z hz).margin hu).sound
    exact filter_all _ => Inflate.On.chamber_symbol ¡g ¡hz ¡h ¡hφ

variable [API] [ZoomAPI] [SafeAPI]

theorem all_equipped {w : Theater} (hw : w.Online) : Ev (Equipped w.site) :=
  filter_all _ => equip ¡(hw.climate.rig.good) ¡(hw.safe.domain) ¡(hw.safe.echo)

public theorem makeSpot [Way.API] : SpotAPI where
  equipped := all_equipped
  reused h hw _ := filter_all _ => reuse ¡(hw.climate.rig.good) ¡(h.inheritRows)
  seat {_} hw {_} hi := seat hw.safe hw.climate.tiny hi (hw.climate.rig.fare hi)
    (filter_all _ => (¡(all_equipped hw)).effective ¡hi)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Bank.Build.Spots.makeSpot

end Spots

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build
