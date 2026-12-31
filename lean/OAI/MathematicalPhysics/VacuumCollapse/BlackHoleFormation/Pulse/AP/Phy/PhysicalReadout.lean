module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy.PhysicalConnection
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy.PhysicalCarry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemDTurn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# Extraction: frame and curvature readout

Defines `extr` and proves equivariance, regularity and continuous
dependence (formulated here as preservation of local Cᵏ convergence, allowing
power reparametrization). Verification of the equations is in `Physical.Proof`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-!
## Read off the candidate fields

Pass from the coordinate tractor connection to the radially parallel
frame defined by `carry`. The connection form `current` should now
take values in the Poincaré algebra. We algebraically project it there
and restrict to horizontal tangent components at constant depth.
This gives five rows in the AP ansatz (the other row y is fixed).
From the rescaled Weyl tensor we read the curvature spinor in the
`dress` frame.

These projections ensure global spin equivariance, regardless of whether
the field equations or even smoothness hypotheses hold.
-/

section Readout

open Bundle

/-- Horizontal projection tangent to the constant-depth leaf. -/
def leaf (p d : Pt) : Pt := ((d.v, 0), d.u - vertForm p.u d.u • p.u)

lemma leaf_linear (p) : IsLinearMap ℝ (leaf p) := by
  constructor
  · intros
    simp [leaf, Pt.v, Pt.u, add_smul, add_sub_add_comm]
  · intros
    simp [leaf, Pt.v, Pt.u, -Complex.real_smul, smul_assoc, smul_sub]

lemma leaf_dw (p : Pt) : leaf p dw = 0 := by
  refine Prod.ext rfl ?_
  change 0 - vertForm p.u 0 • p.u = 0
  rw [map_zero, zero_smul, sub_zero]

lemma leaf_vertical {p : Pt} (hu : p.u ≠ 0) (z) : leaf p (vertical p z) = 0 := by
  refine Prod.ext rfl ?_
  change z • p.u - vertForm p.u (z • p.u) • p.u = 0
  rw [vertForm_vertical hu, sub_self]

lemma leaf_eq (p d : Pt) :
    leaf p d = d - d.w • dw - vertical p (vertForm p.u d.u) := by
  simp [leaf, dw, vertical, Pt.v, Pt.w, Pt.u, Prod.ext_iff]

lemma leaf_turn (p d : Pt) {c : ℂ} (hc : c ≠ 0) :
    leaf (p.turn c) (d.turn c) = (leaf p d).turn c := by
  refine Prod.ext rfl ?_
  change c • d.u - vertForm (c • p.u) (c • d.u) • c • p.u =
    c • (d.u - vertForm p.u d.u • p.u)
  rw [vertForm_smul hc, smul_sub, smul_comm]

variable (b : BondiChart) (p : Pt)

/-- Matrix connection changed to the radially parallel frame. -/
def current (d : Pt) : Mat 6 6 :=
  (carry b p * Cartan.evalOne (nominal b.h (event p)) (fderiv ℝ event p d)
    - fderiv ℝ (carry b) p d) * back (b.h (event p)) (carry b p)

lemma current_linear : IsLinearMap ℝ (current b p) := by
  constructor <;> intros <;> unfold current
  · rw [map_add, (evalOne_linear _).map_add, mul_add, map_add, add_sub_add_comm, add_mul]
  · rw [map_smul, (evalOne_linear _).map_smul, mul_smul_comm, map_smul, ← smul_sub, smul_mul_assoc]

/-- Current on horizontal vectors tangent to the leaf, projected to Poincaré. -/
def horizGen (d : Pt) : Gen := readPn (current b p (leaf p d))

lemma readPn_linear : IsLinearMap ℝ readPn := readPnL.toLinearMap.isLinear

/-- A scalar component of the horizontally projected current, as a form. -/
def horizForm (L : Gen →L[ℝ] ℂ) : Form :=
  have h : IsLinearMap ℝ (fun d => L (horizGen b p d)) :=
    L.toLinearMap.isLinear.comp (readPn_linear.comp ((current_linear b p).comp (leaf_linear p)))
  fdCLM (fun d => L (horizGen b p d)) h.map_add h.map_smul

def row (L : Gen →L[ℝ] ℂ) : Row :=
  readRow p (horizForm b p L)

def psi : Spinor :=
  project (pull4 (b.d (event p)) (Cartan.quotientMap
    (back (b.h (event p)) (dress b p))))

/-- Our candidate for `extract`. -/
def extr : State :=
  State.mk (row b p ga) (row b p gb) (row b p gc) (row b p gt) (row b p gq) (psi b p)

lemma extr_psi : (extr b p).psi = psi b p := rfl

lemma extr_zero (hd : b.d (event p) = 0) : (extr b p).ψ = 0 := by
  have hp (M : Mat 4 4) : pull4 0 M = 0 := by funext i j k l; simp [pull4, eval4]
  have e : (extr b p).psi = 0 := by
    rw [extr_psi, psi, hd, hp]
    exact projectL.map_zero
  funext i
  simp [State.ψ, e]

lemma horizForm_zero (L) {d} (hd : leaf p d = 0) : horizForm b p L d = 0 := by
  change L (horizGen b p d) = _
  rw [horizGen, hd, (current_linear b p).map_zero, readPn_linear.map_zero, map_zero]

lemma row_three (L) : row b p L 3 = 0 := horizForm_zero b p L (leaf_dw p)

lemma extr_a : (extr b p).a = row b p ga := State.mk_a (row_three ..)
lemma extr_b : (extr b p).b = row b p gb := State.mk_b (row_three ..)
lemma extr_c : (extr b p).c = row b p gc := State.mk_c (row_three ..)
lemma extr_t : (extr b p).t = row b p gt := State.mk_t (row_three ..)

variable {p}

/-- The row read from a horizontal form indeed represents it, on any tangent. -/
lemma form_row (hu : p.u ≠ 0) (L) (d) : form p (row b p L) d = L (horizGen b p d) := by
  rw [row, form_readRow hu]; rfl
  exact fun _ => horizForm_zero b p _ (leaf_vertical hu _)

lemma extr_q (hu : p.u ≠ 0) : (extr b p).q = row b p gq := by
  refine State.mk_q (row_three ..) (form_injective hu (ContinuousLinearMap.ext fun d => ?_))
  rw [form_rc, cc_apply, form_row b hu]
  exact Complex.conj_ofReal _

end Readout

/-!
## Equivariance without regularity assumptions
-/

section Equiv
open scoped SmoothBranching.VRing

open _root_.Filter _root_.Matrix SmoothBranching.Cartan Bundle
open scoped Topology

lemma spin6_mul (ρ σ : ℂ) : spin6 ρ * spin6 σ = spin6 (ρ * σ) := by
  apply ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec, spin6_vec, spin6_vec, spin6_vec]
  simp only [rotate6, Complex.mul_re, Complex.mul_im]
  vring

lemma back_spin (ρ : ℂ) (g : Mat 4 4) (T : Mat 6 6) :
    back g (spin6 ρ * T) = back g T * spin6 (conj ρ) := by
  simp only [back, transpose_mul, spin6_transpose, Matrix.mul_assoc]
  rw [spin6_tau]

lemma quotient_spin (ρ : ℂ) (T : Mat 6 6) :
    quotientMap (T * spin6 ρ) = quotientMap T * spin4 ρ := by
  apply ext_of_mulVec_single
  intro
  rw [quotientMap_mulVec, ← mulVec_mulVec, spin6_mid, ← quotientMap_mulVec, mulVec_mulVec]

variable (b : BondiChart) {p : Pt} (hu : p.u ≠ 0) {c : ℂ} (hc : c ≠ 0)

include hu hc

lemma psi_turn (j) :
    psi b (p.turn c) j = rot c ^ ((j.val : ℤ) - 2) * psi b p j := by
  rw [psi, event_turn hc, dress_turn b hu hc, back_spin, quotient_spin, pull4_mul,
    project_spin (rot_unit hc)]
  rfl

/-- Since both actions are by linear isomorphisms, `fderiv` transforms as desired. -/
lemma fd_carry_turn (d) :
    fderiv ℝ (carry b) (p.turn c) (d.turn c) = spin6 (rot c) * fderiv ℝ (carry b) p d := by
  let U := spin6 (rot c)
  let V := spin6 (conj (rot c))
  have uv : U * V = 1 := by rw [spin6_mul, rot_unit hc, spin6_one]
  let L : Mat 6 6 ≃L[ℝ] Mat 6 6 := .equivOfInverse (matMul U) (matMul V)
    (fun T => show V * (U * T) = T by rw [← mul_assoc, mul_eq_one_comm.mp uv, one_mul])
    (fun T => show U * (V * T) = T by rw [← mul_assoc, uv, one_mul])
  have e : (fun q => carry b (q.turn c)) =ᶠ[𝓝 p] L ∘ carry b :=
    (continuousAt_snd.eventually_ne hu).mono fun _ hq => carry_turn b hq hc
  rw [← fderiv_comp_turn _ hc, e.fderiv_eq, L.comp_fderiv]
  rfl

lemma current_turn (d) :
    current b (p.turn c) (d.turn c) =
      spin6 (rot c) * current b p d * spin6 (conj (rot c)) := by
  have e : (fun q => event (q.turn c)) = event :=
    funext fun _ => event_turn hc
  rw [current, carry_turn b hu hc, event_turn hc,
    fd_carry_turn b hu hc, ← fderiv_comp_turn _ hc, e,
    back_spin, Matrix.mul_assoc (spin6 _) (carry _ _), ← mul_sub, current]
  simp only [Matrix.mul_assoc]

lemma horizGen_turn (d) :
    horizGen b (p.turn c) (d.turn c) = spinGen (rot c) (horizGen b p d) := by
  rw [horizGen, leaf_turn _ _ hc, current_turn b hu hc]
  exact readPn_spin (rot_unit hc) _

lemma row_turn (k : ℤ) (L : Gen →L[ℝ] ℂ)
    (h : ∀ g, L (spinGen (rot c) g) = rot c ^ k * L g) :
    row b (p.turn c) L = turn k c (row b p L) := by
  have hu' : (p.turn c).u ≠ 0 := smul_ne_zero hc hu
  refine turn_of_form hu k hc fun d => ?_
  rw [form_row b hu', form_row b hu, horizGen_turn b hu hc, h]

omit hu hc

lemma extr_equiv : IsEquiv (extr b) := by
  intro p hu c hc
  change extr b (p.turn c) = State.mk
    (turn 0 c (extr b p).a) (turn 1 c (extr b p).b) (turn (-1) c (extr b p).c)
    (turn 1 c (extr b p).t) (turn 0 c (extr b p).q)
    (fun j => rot c ^ ((j.val : ℤ) - 2) * psi b p j)
  rw [extr_a, extr_b, extr_c, extr_t, extr_q b hu, ← funext (psi_turn b hu hc), extr]
  congr 1 <;> apply row_turn b hu hc <;> intro g <;>
    simp only [zpow_zero, zpow_one, _root_.zpow_neg, ← conj_rot, one_mul] <;> rfl

end Equiv

/-!
## Family estimates through reparametrizations

We package our continuous dependence statements using `TendsCAt` for local
convergence up to k derivatives. The input is `Drive` along a ray, i.e.
essentially convergence of the coordinate tractor connection down the ray
after composition with a depth reparametrization. The transport step below
yields `Track` at the end point: the transported frame converges after the
same reparametrization. We keep ambient differentiability as well, to read
tangential derivatives in the next step.
-/

section Track

open BondiChart _root_.Filter _root_.Set
open scoped Topology

/-- Allowed depth changes; for us these will be positive integral powers. -/
structure Axis where
  r : ℝ → ℝ
  zero : r 0 = 0
  reg : ContDiff ℝ ω r

namespace Axis

def straight : Axis := ⟨id, rfl, contDiff_id⟩

variable (a : Axis)

def act (p : Pt) : Pt := atDepth p (a.r p.w)

def rescale (b : BondiChart) (p : Pt) : Mat 6 6 :=
  deriv a.r p.w • coeff b (a.act p)

variable {k : ℕ∞ω}

lemma cd : ContDiff ℝ k a.r := a.reg.of_le le_top

lemma cd_act : ContDiff ℝ k a.act :=
  (contDiff_fst.fst.prodMk (a.cd.comp contDiff_fst.snd)).prodMk contDiff_snd

lemma continuous_act (p : Pt) : ContinuousAt a.act p :=
  (a.cd_act (k := 0)).continuous.continuousAt

private lemma tan_act (p : Pt) {d : Pt} (hd : d.w = 0) : HasTan p d a.act d := by
  have h := HasTan.id p d
  have hr : HasTan p.w d.w a.r d.w :=
    ⟨a.cd.differentiable one_ne_zero _, by rw [hd, map_zero]⟩
  exact (h.fst.fst.prod (h.fst.snd.comp hr)).prod h.snd

/-- Reparametrize the fundamental matrix, and ensure ambient regularity as well. -/
lemma transport {p : Pt} {b : BondiChart} (hu : p.u ≠ 0)
    (h : ∀ t ∈ uIcc 0 p.w, ContDiffAt ℝ 1 (coeff b) (a.act (atDepth p t))) :
    convey (a.rescale b) p = carry b (a.act p) ∧ DifferentiableAt ℝ (carry b) (a.act p) := by
  constructor
  · have hf := fund_reparam (A := coeff b ∘ atDepth p) (t := p.w) a.cd a.zero
      (fun t ht => (h t ht).comp (f := atDepth p) (a.r t) (cd_atDepth_right p).contDiffAt)
    exact congrArg (split (bare (atDepth p 0)) * ·) hf
  · refine (cd_carry (p := a.act p) le_rfl (by decide) hu ?_).differentiableAt one_ne_zero
    intro s hs
    have hs' : s ∈ uIcc (a.r 0) (a.r p.w) := by rw [a.zero]; exact hs
    obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc a.reg.continuous.continuousOn hs'
    exact h t ht

end Axis

variable {ι : Type*}

/-- Input convergence for transport. -/
structure Drive (a : Axis) (k : ℕ∞ω) (l : Filter ι) (bs : ι → BondiChart)
    (b : BondiChart) (p : Pt) : Prop where
  hu : (a.act p).u ≠ 0
  hw : (a.act p).w < 2
  hd : (b.h (event (a.act p))).det ≠ 0
  gh : TendsCAt (k + 1) l (fun i => (bs i).h ∘ event ∘ a.act) (b.h ∘ event ∘ a.act) p
  conn : TendsCAt (k + 1) l (fun i => nominal (bs i).h ∘ event ∘ a.act)
    (nominal b.h ∘ event ∘ a.act) p
  curvature : TendsCAt k l (fun i => (bs i).d ∘ event ∘ a.act) (b.d ∘ event ∘ a.act) p
  cd : ContDiffAt ℝ 1 (coeff b) (a.act p)
  cds : ∀ᶠ y in l ×ˢ 𝓝 p, ContDiffAt ℝ 1 (coeff (bs y.1)) (a.act y.2)

/-- Output convergence for transport. -/
structure Track (a : Axis) (k : ℕ∞ω) (l : Filter ι) (bs : ι → BondiChart)
    (b : BondiChart) (p : Pt) : Prop extends Drive a k l bs b p where
  frame : TendsCAt (k + 1) l (fun i => carry (bs i) ∘ a.act) (carry b ∘ a.act) p
  diff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (carry b) (a.act q)
  diffs : ∀ᶠ y in l ×ˢ 𝓝 p, DifferentiableAt ℝ (carry (bs y.1)) (a.act y.2)

variable {a : Axis} {k : ℕ∞ω} {l : Filter ι} {bs : ι → BondiChart} {b : BondiChart} {p : Pt}

lemma Drive.rescale (h : Drive a k l bs b p) :
    TendsCAt (k + 1) l (fun i => a.rescale (bs i)) (a.rescale b) p := by
  have hf : ContDiffAt ℝ (k + 1) (fun p : Pt => deriv a.r p.w) p :=
    a.cd.deriv'.comp_contDiffAt p contDiffAt_fst.snd
  have hv : ContDiffAt ℝ (k + 1) (depthVec ∘ event ∘ a.act) p :=
    (cd_depthVec (x_event_lt h.hu h.hw)).comp p ((cd_event h.hu).comp p a.cd_act.contDiffAt)
  exact hf.tendsCAt.smul ((h.conn.prodMk hv.tendsCAt).post
    (Cartan.cd_evalOne contDiffAt_fst contDiffAt_snd))

private lemma transport_near (hu : p.u ≠ 0)
    (h : ∀ t ∈ uIcc 0 p.w, ∀ᶠ y in l ×ˢ 𝓝 (atDepth p t),
      ContDiffAt ℝ 1 (coeff (bs y.1)) (a.act y.2)) :
    ∀ᶠ y in l ×ˢ 𝓝 p,
      convey (a.rescale (bs y.1)) y.2 = carry (bs y.1) (a.act y.2) ∧
      DifferentiableAt ℝ (carry (bs y.1)) (a.act y.2) := by
  apply Eventually.mp (tendsto_snd.eventually (continuousAt_snd.eventually_ne hu))
  have hc : ∀ᶠ y in l ×ˢ 𝓝 p, ∀ t ∈ uIcc 0 y.2.w,
      ContDiffAt ℝ 1 (coeff (bs y.1)) (a.act (atDepth y.2 t)) := by
    refine Evolution.eventually_uIcc tendsto_const_nhds tendsto_snd.fst_nhds.snd_nhds fun t ht => ?_
    have i := tendsto_fst (f := l ×ˢ 𝓝 p) (g := 𝓝 t)
    exact (i.fst.prodMk (((cd_atDepth (k := 1)).continuous.tendsto (p, t)).comp
      (i.snd.prodMk_nhds tendsto_snd))).eventually (h t ht)
  exact hc.mono fun _ hy hu => a.transport hu hy

lemma track (hk : k ≤ ∞) (h : ∀ t ∈ uIcc 0 p.w, Drive a k l bs b (atDepth p t)) :
    Track a k l bs b p := by
  have hp : Drive a k l bs b p := h _ right_mem_uIcc
  have hu : p.u ≠ 0 := hp.hu
  have hk' : k + 1 ≠ ω := (WithTop.add_lt_top.mpr
    ⟨hk.trans_lt (by decide), by decide⟩).ne
  have hs := transport_near hu fun t ht => (h t ht).cds
  have h₀ := transport_near (a := a) (bs := fun _ => b) (l := pure ()) hu fun t ht =>
    tendsto_snd.eventually ((a.continuous_act _).eventually
      ((h t ht).cd.eventually (by decide)))
  have ht : Tendsto (fun q => ((), q)) (𝓝 p) (pure () ×ˢ 𝓝 p) :=
    tendsto_const_pure.prodMk tendsto_id
  have h₀' := ht.eventually h₀
  have hf := tends_convey le_add_self hk' hu fun t ht => (h t ht).rescale
  exact ⟨hp, hf.congr (hs.mono fun _ => And.left) (h₀'.mono fun _ => And.left),
    h₀'.mono (fun _ => And.right), hs.mono fun _ => And.right⟩

end Track

/-!
## Continuous dependence of extracted fields

In reading off the candidate field from the transported frame, we
differentiate it only at constant depth. Such derivatives before composition
match the ones after composition even at critical depths of our reparametrization
(see `Axis.tan_act`). This yields `Track.extracted` and as a special case
(using constant family, no reparametrization) `cd_extr`.
-/

section Convergence

open BondiChart _root_.Filter _root_.Set Bundle SmoothBranching.Cartan
open scoped Topology

variable {k : ℕ∞ω}

private lemma cd_back {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    {g : E → Mat 4 4} {T : E → Mat 6 6}
    (hg : ContDiffAt ℝ k g z) (hd : (g z).det ≠ 0) (ht : ContDiffAt ℝ k T z) :
    ContDiffAt ℝ k (fun q => back (g q) (T q)) z :=
  (((cd_block hg).matrix_inv (det_block hd)).matrix_mul ht.matrix_transpose).matrix_mul
    contDiffAt_const

variable {ι : Type*} {a : Axis} {l : Filter ι} {bs : ι → BondiChart} {b : BondiChart} {p : Pt}

namespace Track
open scoped AP.Reg

variable (h : Track a k l bs b p)
include h

lemma spinor : TendsCAt k l (fun i => psi (bs i) ∘ a.act) (psi b ∘ a.act) p := by
  have ht : TendsCAt k l (fun i => dress (bs i) ∘ a.act) (dress b ∘ a.act) p :=
    tends_mm (cd_G ((a.cd_act.contDiffAt (x := p)).fst.snd.neg)).tendsCAt
      (h.frame.of_le le_self_add)
  have hm := ((h.gh.of_le le_self_add).prodMk ht).post
    (cd_quotientMap (cd_back contDiffAt_fst h.hd contDiffAt_snd))
  exact ((h.curvature.prodMk hm).post (cd_pull4 contDiffAt_fst contDiffAt_snd)).clm projectL

lemma tends_current {v : Pt → Pt} (hv : ContDiffAt ℝ k v p) (hw : ∀ q, (v q).w = 0) :
    TendsCAt k l (fun i q => current (bs i) (a.act q) (v q))
      (fun q => current b (a.act q) (v q)) p := by
  have ht := h.frame.of_le le_self_add
  have hb := ((h.gh.of_le le_self_add).prodMk ht).post
    (cd_back contDiffAt_fst h.hd contDiffAt_snd)
  have he : ContDiffAt ℝ k (fun q => fderiv ℝ event (a.act q) (v q)) p :=
    (((cd_event h.hu).fderiv_right le_rfl).comp p a.cd_act.contDiffAt).clm_apply hv
  have hc := ((h.conn.of_le le_self_add).prodMk he.tendsCAt).post
    (cd_evalOne contDiffAt_fst contDiffAt_snd)
  have hd : TendsCAt k l (fun i q => fderiv ℝ (carry (bs i)) (a.act q) (v q))
      (fun q => fderiv ℝ (carry b) (a.act q) (v q)) p :=
    ((h.frame.fderiv_right le_rfl).clm_apply hv.tendsCAt).congr
      (h.diffs.mono fun _ hy => ((a.tan_act _ (hw _)).comp (.of_diff hy)).eq)
      (h.diff.mono fun _ hq => ((a.tan_act _ (hw _)).comp (.of_diff hq)).eq)
  exact tends_mm ((tends_mm ht hc).sub hd) hb

lemma horizForm_eval (L : Gen →L[ℝ] ℂ) {v : Pt → Pt} (hv : ContDiffAt ℝ k v p) :
    TendsCAt k l (fun i q => horizForm (bs i) (a.act q) L (v q))
      (fun q => horizForm b (a.act q) L (v q)) p := by
  have hu := (a.cd_act (k := k)).contDiffAt (x := p) |>.snd
  have hz := (contDiffAt_vertForm h.hu).comp p hu
  have hw : ContDiffAt ℝ k (fun q => leaf (a.act q) (v q)) p := by
    unfold leaf Pt.v Pt.u
    ap_reg
  exact ((h.tends_current hw (fun _ => rfl)).clm readPnL).clm L

lemma rows (L : Gen →L[ℝ] ℂ) :
    TendsCAt k l (fun i q => row (bs i) (a.act q) L) (fun q => row b (a.act q) L) p := by
  have hu : ContDiffAt ℝ k (fun q => horiz (a.act q).u) p :=
    contDiff_horiz.comp_contDiffAt p a.cd_act.contDiffAt.snd
  have h1 := h.horizForm_eval L (contDiffAt_const (c := dv))
  have h2 := h.horizForm_eval L ((contDiffAt_const (c := 0)).prodMk hu)
  have h3 := h.horizForm_eval L ((contDiffAt_const (c := 0)).prodMk
    ((contDiffAt_const (c := Complex.I)).smul hu))
  have h4 := h.horizForm_eval L (contDiffAt_const (c := dw))
  have h3' := (tendsCAt_fixed (c := Complex.I)).mul h3
  exact h1.ap_quad (Reg.tends_div_const (h2.sub h3') (Real.sqrt 2 : ℂ))
    (Reg.tends_div_const (h2.add h3') (Real.sqrt 2 : ℂ)) h4

lemma extracted : TendsCAt k l (fun i => extr (bs i) ∘ a.act) (extr b ∘ a.act) p :=
  (h.rows ga).state_mk (h.rows gb) (h.rows gc) (h.rows gt) (h.rows gq) h.spinor

end Track

lemma cd_extr (hk : k ≤ ∞) (hu : p.u ≠ 0) (hw : p.w < 2)
    (hn : ∀ w ∈ uIcc 0 p.w, (b.h (event (atDepth p w))).det ≠ 0)
    (hc : ∀ w ∈ uIcc 0 p.w, ContDiffAt ℝ (k + 3) b.h (event (atDepth p w)))
    (hd : ∀ w ∈ uIcc 0 p.w, ContDiffAt ℝ k b.d (event (atDepth p w))) :
    ContDiffAt ℝ k (extr b) p := by
  refine (Track.extracted (a := Axis.straight) (bs := fun _ => b) (b := b) (p := p)
    (l := pure ()) (track hk fun w hm => ?_)).contDiffAt
  have hu' : (atDepth p w).u ≠ 0 := hu
  have hw' : (atDepth p w).w < 2 := hm.2.trans_lt (max_lt zero_lt_two hw)
  have h := hc w hm
  have he : ContDiffAt ℝ 1 (coeff b) (atDepth p w) :=
    cd_coeff hu' hw' (h.of_le le_add_self) (hn w hm)
  rw [show k + 3 = k + 1 + 2 by rw [add_assoc]; rfl] at h
  exact ⟨hu', hw', hn w hm,
    ((h.of_le le_self_add).comp _ (cd_event hu')).tendsCAt,
    ((cd_nominal h (hn w hm)).comp _ (cd_event hu')).tendsCAt,
    ((hd w hm).comp _ (cd_event hu')).tendsCAt,
    he, tendsto_snd.eventually (he.eventually (by decide))⟩

lemma Ray.extr_cd (h : Ray b p) : ContDiffAt ℝ 3 (extr b) p := by
  have hg w (hw : w ∈ uIcc 0 p.w) := (h.depth ((uIcc_of_le h.nonneg) ▸ hw)).good
  exact cd_extr (by decide) h.hu h.hw (fun w hw => (hg w hw).metric.det_ne)
    (fun w hw => (hg w hw).metric.contDiffAt)
    (fun w hw => (hg w hw).cd)

lemma Ray.ram_depth {m : ℕ} {w : ℝ} (h : Ray b (Pt.power m p)) (hw : w ∈ uIcc 0 p.w) :
    Ray b (Pt.power m (atDepth p w)) := by
  have hn : 0 ≤ p.w ^ m := h.nonneg
  refine h.depth (t := w ^ m) ?_
  rw [← segment_eq_uIcc] at hw
  obtain ⟨v, c, hv, hc, e, rfl⟩ := hw
  rw [smul_zero, zero_add, smul_eq_mul, mul_pow]
  have hc' : c ≤ 1 := e ▸ le_add_of_nonneg_left hv
  exact ⟨mul_nonneg (pow_nonneg hc _) hn, mul_le_of_le_one_left hn (pow_le_one₀ hc hc')⟩

end Convergence

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy
