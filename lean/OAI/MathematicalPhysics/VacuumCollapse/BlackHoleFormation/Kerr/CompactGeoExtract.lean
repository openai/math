module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactGeoBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.Geo
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactJetsRaw
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.BillSmooth

/-!
# Extracting the trapping geometry

The soft estimates give the needed geometric hypotheses. For the
loss bounds we must compare at *instantaneous* Kerr parameters,
not at the Schwarzschild limit. We compare physical frame fields,
stationary compositions (localized for smoothness), and the first
derivatives of the latter, costing tiny at the given soft scale.

As only covariant derivatives of frame components are needed, this
argument doesn't require comparisons for derivatives of the frame
fields (validity of the frame is used for the bracket).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter

open C Jet

namespace C.Tracing
open SmoothBranching

/-! ## Comparison calculus -/

/-- Actual and reference quantities, both bounded and differing
negligibly at the soft scale. -/
structure Close (r : Hy ℝ) {E : Type} [NormedAddCommGroup E] (x y : Hy E) : Prop where
  left : ‖x‖ ≲ 1
  right : ‖y‖ ≲ 1
  gap : ‖x - y‖ ≺₀ r

namespace Close

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G]
  {x x' y y' : Hy E} {z z' : Hy F} {r : Hy ℝ}

lemma refl (hx : ‖x‖ ≲ 1) : Close r x x := ⟨hx, hx, Rel.gap_self (b := true)⟩

lemma const (a : E) : Close r a a := refl (Bound.const _)

lemma congr (h : Close r x y) (he : Ev (x' = x ∧ y' = y)) : Close r x' y' :=
  ⟨Rel.norm_evEq (b := false) (he.mono And.left) h.left,
    Rel.norm_evEq (b := false) (he.mono And.right) h.right,
    Rel.norm_evEq (b := true) (he.mono fun e => congrArg₂ (·-·) e.1 e.2) h.gap⟩

lemma tiny (h : Close r x y) (he : Ev (y = 0)) : ‖x‖ ≺₀ r :=
  Rel.of_gap (b := true) h.gap (Rel.norm_evEq he Rel.norm_zero)

lemma add (h : Close r x x') (g : Close r y y') : Close r (x+y) (x'+y') :=
  ⟨Rel.norm_add (b := false) h.left g.left, Rel.norm_add (b := false) h.right g.right,
    Rel.norm_evEq (b := true) (.of_forall (sub_add_sub_comm ..).symm) (Rel.norm_add h.gap g.gap)⟩

lemma sub (h : Close r x x') (g : Close r y y') : Close r (x-y) (x'-y') :=
  ⟨Rel.norm_sub (b := false) h.left g.left, Rel.norm_sub (b := false) h.right g.right,
    Rel.norm_evEq (b := true) (.of_forall (sub_sub_sub_comm ..)) (Rel.norm_sub h.gap g.gap)⟩

lemma pair (h : Close r x x') (g : Close r z z') : Close r (x,z) (x',z') :=
  ⟨Rel.norm_pair (b := false) h.left g.left, Rel.norm_pair (b := false) h.right g.right,
    Rel.norm_pair (b := true) h.gap g.gap⟩

lemma pi {a b : Hy (Fin 4 → E)} (h : ∀ i, Close r (a i) (b i)) : Close r a b :=
  ⟨Rel.norm_pi (b := false) fun i => (h i).left,
    Rel.norm_pi (b := false) fun i => (h i).right,
    Rel.norm_pi (b := true) fun i => (h i).gap⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

lemma ap {L L' : Hy (E →L[ℝ] F)} (h : Close r L L') (g : Close r x x') :
    Close r (L x) (L' x') := by
  refine ⟨Rel.norm_eval (b := false) (Rel.mul_unit h.left g.left),
    Rel.norm_eval (b := false) (Rel.mul_unit h.right g.right), ?_⟩
  refine Rel.gap_trans (b := true) (Rel.gap_eval h.left g.gap) ?_
  exact Rel.norm_eval (b := true) (Rel.mul_unit' h.gap g.right)

lemma map (L : E →L[ℝ] F) (h : Close r x x') : Close r (L x) (L x') := (const L).ap h

lemma bilin (B : E →L[ℝ] F →L[ℝ] G) (h : Close r x x') (g : Close r z z') :
    Close r (B x z) (B x' z') := (h.map B).ap g

lemma smul {a a' : Hy ℝ} (h : Close r a a') (g : Close r x x') :
    Close r (a • x) (a' • x') :=
  h.bilin (.lsmul ℝ ℝ) g

end Close

/-! ## Stationary input and base estimates -/

def input (c : Ctx) : Jet c.d.zone (V 4 × V 4) :=
  c.s.p.pair (base _)

variable {c : Ctx} {p : Probe c.d.zone} {r : Hy ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : V 4 → V 4 → E}

local notation "q" => input c p.x
local notation "q₀" => ((0 : V 4), p.pole)
local notation "unc" => Function.uncurry

/-- Field compared to an instantaneous stationary formula. -/
structure Readout (r : Hy ℝ) (p : Probe c.d.zone)
    (Z : Jet c.d.zone E) (g : V 4 → V 4 → E) : Prop where
  cap : PCap p.x 3 false Z 1
  lim : Near (𝓝 (g 0 p.pole)) (Z p.x)
  close : Close r (Z p.x) (unc g (input c p.x))

/-- A compact probe with soft estimates. -/
structure Case (r : Hy ℝ) (p : Probe c.d.zone) : Prop where
  h : c.Tame p.x r

lemma Case.q_lim (k : Case r p) : Near (𝓝 q₀) q :=
  (lead_one.mp (Lead.of_little (.of_forall one_pos) (k.h.param 0).val)).prodMk p.near_pole

lemma Case.q_cap (k : Case r p) : PCap p.x 3 false (input c) 1 :=
  (k.h.param 3).of_little.pair (base_pCap p.x 3)

/-- Differentiating the input: only a slow drift term distinguishes
this from the stationary computation. -/
lemma Case.q_P (k : Case r p) (i : Fin 4) :
    Close r (P i (input c) p.x) ((0 : V 4), baseCL (e4 i)) := by
  have hp : Close r (P i c.s.p p.x) 0 :=
    ⟨((k.h.param 1).D i).val.bound, Rel.norm_zero (b := false),
      by simp only [sub_zero]; exact (k.h.P_param 0 i).val⟩
  simp only [P, input, D_pair, D_base]
  exact hp.pair (Close.const (baseCL (e4 i)))

lemma Case.rad_pos (k : Case r p) : 0 < p.rad := p.rad_pos.mpr k.h.far

lemma Case.here (k : Case r p) : Geo.Here 0 p.pole :=
  ⟨by rw [norm_zero]; norm_num, p.x_pole.symm ▸ k.rad_pos,
    p.x_pole.symm ▸ p.rad_le.trans_lt (by norm_num)⟩

lemma room (c : Ctx) : 3 ≤ c.N - 25 := by have := c.large; omega

lemma Case.frame (k : Case r p) {Z K : Jet c.d.zone E}
    (hg : ContDiffAt ℝ ∞ (unc g) q₀)
    (hstatic : ∀ a z t, g a (tx t (sp z)) = g a z)
    (hc : PCap p.x (c.N - 25) false Z 1)
    (hr : PCap p.x (c.N - 25) true (Z-K) r)
    (h1 : PCap p.x (c.N - 25) true (Z-K) 1)
    (hK : ∀ [UIdx], g (c.s.p p.x) p.x.val = K p.x) :
    Readout r p Z g := by
  have e : ∀ [UIdx], unc g q = K p.x := fun [_] =>
    (hstatic (c.s.p p.x) p.x.val 0).trans hK
  have hg' := lead_one.mpr (k.q_lim.map_nhds hg.continuousAt)
  refine ⟨hc.mono (room c), lead_one.mp (hg'.congr_little ?_),
    hc.val, hg'.bound, ?_⟩
  · simp only [e]
    exact Rel.gap_symm (b := true) h1.val
  · simp only [e]
    exact hr.val

lemma Case.θ (k : Case r p) : Readout r p c.s.frame.θ Geo.θ :=
  k.frame k.here.cθ Geo.static_θ
    k.h.frame.θ k.h.frame.diffθ k.h.one.frame.diffθ (fun [_] => rfl)

lemma Case.e (k : Case r p) : Readout r p c.s.frame.e Geo.e :=
  k.frame k.here.ce Geo.static_e
    k.h.frame.e k.h.frame.diffe k.h.one.frame.diffe (fun [_] => rfl)

lemma Case.Γ (k : Case r p) : Readout r p c.s.frame.Γ Geo.Γ :=
  k.frame k.here.cΓ Geo.static_Γ
    k.h.frame.Γ k.h.frame.diffΓ k.h.one.frame.diffΓ (fun [_] => rfl)

lemma Case.dens (k : Case r p) : Near (𝓝 (vol (Geo.θ 0 p.pole))) (c.s.frame.dens p.x) :=
  k.θ.lim.map_nhds (f := vol) continuous_id.matrix_det.abs.continuousAt

/-! ## Localized compositions -/

structure Out (r : Hy ℝ) (p : Probe c.d.zone) : Prop extends Case r p where
  ext : Geo.Ext 0 p.pole

lemma Case.out (k : Case r p) (he : p.rad < 1/2) : Out r p :=
  ⟨k, Geo.ext_zero k.here.hx (p.x_pole.symm ▸ he)⟩

def Regular (g : V 4 → V 4 → E) : Prop :=
  ∀ {a z}, Geo.Ext a z → ContDiffAt ℝ ∞ (unc g) (a,z)

lemma Out.nhds (k : Out r p) : ∀ᶠ y in 𝓝 q₀, Geo.Ext y.1 y.2 := by
  have hc := (continuous_x.comp continuous_snd).continuousAt (x := q₀)
  filter_upwards [
    continuous_fst.norm.continuousAt.eventually (gt_mem_nhds k.ext.hp),
    hc.eventually (lt_mem_nhds k.ext.hx), hc.eventually (gt_mem_nhds k.ext.hx'),
    k.here.cΔ.continuousAt.eventually (lt_mem_nhds k.ext.pos)]
    with y h1 h2 h3 h4
  exact ⟨⟨h1,h2,h3⟩,h4⟩

lemma Out.ext_q (k : Out r p) : Ev (Geo.Ext q.1 q.2) := k.q_lim.ev k.nhds

lemma Out.regular (k : Out r p) (hg : Regular g) :
    ∀ᶠ y in 𝓝 q₀, ContDiffAt ℝ ∞ (unc g) y :=
  k.nhds.mono fun _ h => hg h

lemma Out.read (k : Out r p) (hg : Regular g) :
    Readout r p (c.s.composeLocal g) g := by
  have he := (input c).localize_eq (unc g) (k.regular hg) k.q_lim
  have hm := k.q_lim.map_nhds (hg k.ext).continuousAt
  refine ⟨k.q_cap.local_post k.q_lim (k.regular hg) he,
    hm.congr (he.mono fun e => e.self_of_nhds.symm),
    (Close.refl (lead_one.mpr hm).bound).congr (he.mono fun e => ⟨e.self_of_nhds,rfl⟩)⟩

structure Static (g : V 4 → V 4 → E) : Prop where
  reg : Regular g
  fixed : ∀ a z t, g a (tx t (sp z)) = g a z

lemma Static.chain (hg : Static g) {a z} (hz : Geo.Ext a z) (hb : baseCL z = z)
    (i : Fin 4) :
    pd i (g a) z = fderiv ℝ (unc g) (a,z) (0, baseCL (e4 i)) := by
  let F (v : V 4) := (a, baseCL v)
  let L := (0 : V 4 →L[ℝ] V 4).prod baseCL
  have eF : F z = (a,z) := congrArg (Prod.mk _) hb
  have hF : HasFDerivAt F L z :=
    (hasFDerivAt_const a z).prodMk baseCL.hasFDerivAt
  have h : HasFDerivAt (unc g) (fderiv ℝ (unc g) (a,z)) (F z) := by
    rw [eF]
    exact ((hg.reg hz).differentiableAt (by simp)).hasFDerivAt
  have he := (h.comp z hF).fderiv
  have e : unc g ∘ F = g a := funext fun v => hg.fixed a v 0
  rw [e] at he
  change fderiv ℝ (g a) z (e4 i) = _
  rw [he]; rfl

/-- Coordinate derivatives inherit the comparison by the chain rule. -/
lemma Out.parts (k : Out r p) (hg : Static g) :
    Close r (fun i => P i (c.s.composeLocal g) p.x)
      (fun i => pd i (g q.1) q.2) := by
  have hj := (input c).localize_jac (unc g) (k.regular hg.reg) k.q_lim
  have hc : ContDiffAt ℝ ∞ (fderiv ℝ (unc g)) q₀ := (hg.reg k.ext).fderiv_right_succ
  have hd := k.q_lim.map_nhds hc.continuousAt
  refine Close.pi fun i =>
    ((Close.refl (lead_one.mpr hd).bound).ap (k.q_P i)).congr ?_
  filter_upwards [hj, k.ext_q] with j he hx
  constructor
  · change ((input c).localize (unc g)).jac p.x (e4 i) = _
    rw [he]; rfl
  · apply hg.chain hx _ i
    change baseCL (tx 0 (sp _)) = _
    rw [baseCL_apply, sp_tx]
    rfl

lemma Out.cov (k : Out r p) {G : V 4 → V 4 → V 4} (hg : Static G) :
    Close r (c.s.frame.cov lor (c.s.composeLocal G) p.x)
      (Geo.nabla q.1 q.2 (G q.1)) := by
  have hΓ := k.Γ.close.bilin (actFrm lor) (k.read hg.reg).close
  exact k.e.close.bilin changeFrm ((k.parts hg).add hΓ)

/-! ## The individual fields -/

lemma staticX : Static Geo.Xi :=
  ⟨fun h => h.cXi, Geo.static_Xi⟩

lemma staticY : Static Geo.Yi :=
  ⟨fun h => h.cYi, Geo.static_Yi⟩

lemma staticL : Static Geo.Li :=
  ⟨fun h => h.cLi, Geo.static_Li⟩

lemma staticf : Static Geo.f :=
  ⟨fun h => h.cf, Geo.static_f⟩

variable (l : Level) {m : ℕ} (hi : 999 ≤ m)
local notation "S" => c.trunc l m hi

lemma Out.X (k : Out r p) : Readout r p (S).X Geo.Xi :=
  k.read staticX.reg

lemma Out.Y (k : Out r p) : Readout r p (S).Y Geo.Yi :=
  k.read staticY.reg

lemma Out.L (k : Out r p) : Readout r p (S).L Geo.Li :=
  k.read staticL.reg

lemma Out.f (k : Out r p) : Readout r p (S).f Geo.f :=
  k.read staticf.reg

lemma Out.A (k : Out r p) : Readout r p (S).A Geo.Ai :=
  k.read Geo.Ext.cAi

lemma Out.B (k : Out r p) : Readout r p (S).B Geo.Bi :=
  k.read Geo.Ext.cBi

lemma Out.α (k : Out r p) : Readout r p (S).α Geo.α :=
  k.read Geo.Ext.cα

lemma Out.b (k : Out r p) : Readout r p (S).b Geo.b :=
  k.read Geo.Ext.cb

lemma Out.κinv (k : Out r p) : Readout r p (S).κinv (fun a z => (Geo.κ a z)⁻¹) :=
  k.read (g := fun a z => (Geo.κ a z)⁻¹)
    (fun h => h.cκ.inv h.κ_pos.ne')

theorem Case.geoOK (k : Case r p) : (S).GeoOK p where
  rad_pos := k.rad_pos
  wt_bd := k.h.wt l
  θ_lim := k.θ.lim
  e_lim := k.e.lim
  Γ_lim := k.Γ.lim
  dens_lim := k.dens
  θ_cap := k.θ.cap
  e_cap := k.e.cap
  Γ_cap := k.Γ.cap
  dens_cap := k.h.frame.dens.mono (room c)
  X_lim he := ((k.out he).X l hi).lim
  X_cap he := ((k.out he).X l hi).cap
  Y_lim he := ((k.out he).Y l hi).lim
  Y_cap he := ((k.out he).Y l hi).cap
  L_lim he := ((k.out he).L l hi).lim
  L_cap he := ((k.out he).L l hi).cap
  f_lim he := ((k.out he).f l hi).lim
  f_cap he := ((k.out he).f l hi).cap
  A_lim he := ((k.out he).A l hi).lim
  A_cap he := ((k.out he).A l hi).cap
  B_lim he := ((k.out he).B l hi).lim
  B_cap he := ((k.out he).B l hi).cap
  α_cap he := ((k.out he).α l hi).cap
  b_lim he := ((k.out he).b l hi).lim
  b_cap he := ((k.out he).b l hi).cap
  κinv_cap he := ((k.out he).κinv l hi).cap

/-! ## Perturbative deformation and bracket identities -/

namespace Out

variable (k : Out r p)
include k

lemma grad :
    ‖(S).fr.grad (S).f p.x - (S).b p.x • (S).X p.x‖ ≺₀ r := by
  have hd := k.e.close.bilin gradL (k.parts staticf)
  refine (hd.sub ((k.b l hi).close.smul (k.X l hi).close)).tiny ?_
  exact k.ext_q.mono fun h => sub_eq_zero.mpr h.grad_f

variable [CartanAPI] [Model.Solution]

lemma errX : ‖(S).cX.error (S).fr p.x‖ ≺₀ r := by
  have ha := (k.α l hi).close.smul (Close.const e4)
  have hb := (k.A l hi).close.bilin rankOne (k.Y l hi).close
  exact (((k.cov staticX).sub (ha.add hb)).map symPart).tiny
    (k.ext_q.mono fun h => h.deform_X h.tor)

lemma errY : ‖(S).cY.error (S).fr p.x‖ ≺₀ r := by
  have ha := (k.B l hi).close.bilin rankOne (k.X l hi).close
  change ‖symPart ((S).fr.cov lor (S).Y p.x -
    ((0:ℝ) • e4 + rankOne ((S).B p.x) ((S).X p.x)))‖ ≺₀ r
  simp only [zero_smul, zero_add]
  exact (((k.cov staticY).sub ha).map symPart).tiny
    (k.ext_q.mono fun h => h.deform_Y h.tor)

lemma errL : ‖(S).cL.error (S).fr p.x‖ ≺₀ r := by
  change ‖symPart ((S).fr.cov lor (S).L p.x -
    ((0:ℝ) • e4 + rankOne 0 0))‖ ≺₀ r
  simp only [zero_smul, zero_add, map_zero, sub_zero]
  exact ((k.cov staticL).map symPart).tiny (k.ext_q.mono fun h => h.deform_L h.tor)

omit k [CartanAPI] [Model.Solution] in
private lemma bracket_eq {s : Scene} (hv : s.fr.Valid) [UIdx] (x : s.d.zone.Loc) :
    s.κinv x • s.bracket x - s.fr.lower s.L x =
      mvL (s.fr.e x)
        (s.κinv x •
          (evalFrm (s.X x) (s.fr.cov lor s.Y x) -
            evalFrm (s.Y x) (s.fr.cov lor s.X x)) -
        s.L x) := by
  rw [hv.bracket, map_sub, map_smul, mvL_apply, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp (hv.inv x), Matrix.one_mulVec]
  rfl

lemma bracket (hv : (S).fr.Valid) :
    ‖(S).κinv p.x • (S).bracket p.x - (S).fr.lower (S).L p.x‖ ≺₀ r := by
  have hx := (k.X l hi).close.bilin evalFrm (k.cov staticY)
  have hy := (k.Y l hi).close.bilin evalFrm (k.cov staticX)
  have hz := ((k.κinv l hi).close.smul (hx.sub hy)).sub (k.L l hi).close
  refine Rel.norm_evEq (b := true) (.of_forall (bracket_eq hv p.x)) ?_
  refine (k.e.close.bilin mvL hz).tiny ?_
  filter_upwards [k.ext_q] with i ext
  simp only [Function.uncurry, ext.bracketXY ext.tor,
    inv_smul_smul₀ ext.κ_pos.ne', sub_self, map_zero]

end Out
end C.Tracing

namespace Ctx.Tame

open C.Tracing

variable {c : Ctx} {p : Probe c.d.zone} {r : Hy ℝ}

public theorem geoOK (h : c.Tame p.x r) (l : Level) {m : ℕ} (hi : 999 ≤ m) :
    (c.trunc l m hi).GeoOK p :=
  Case.geoOK (p := p) l hi ⟨h⟩

public theorem geoLoss [CartanAPI] [Model.Solution] (h : c.Tame p.x r) {l : Level} {m : ℕ}
    {hi : 999 ≤ m} (hv : (c.trunc l m hi).fr.Valid)
    (hr : r * ‖(c.trunc l m hi).F (c.trunc l m hi).n p.x‖ ^ 2 ≲ p.A ^ 2)
    (hw : (c.trunc l m hi).Loss p ‖(c.trunc l m hi).wt p.x‖) :
    (c.trunc l m hi).GeoLoss p := by
  have k : Case r p := ⟨h⟩
  have loss {a : Hy ℝ} (ha : a ≺₀ r) : (c.trunc l m hi).Loss p a :=
    (ha.mul_bound .rfl).trans_bound hr
  exact {
    wt_loss := hw
    X_loss := fun he => loss ((k.out he).errX l hi)
    Y_loss := fun he => loss ((k.out he).errY l hi)
    L_loss := fun he => loss ((k.out he).errL l hi)
    grad_loss := fun he => loss ((k.out he).grad l hi)
    bracket_loss := fun he => loss ((k.out he).bracket l hi hv)
  }

end Ctx.Tame

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
