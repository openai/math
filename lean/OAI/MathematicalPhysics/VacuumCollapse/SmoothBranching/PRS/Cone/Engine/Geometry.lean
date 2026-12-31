module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Profile
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# Weighted operator on jets

As in the unweighted engine, separate positive derivatives on the metric
unknown to be identified with the spliced patch operators. Conjugation by
the weight leaves the principal coefficient unchanged and adds a first-order
coefficient; the zero-order terms are kept only implicitly. Computations
here also show that, though the operator is defined by conjugation,
all local coefficients depend only on low jets, including of the logarithmic
derivative of the weight. This is useful for passage to limits.

The second part treats shifted profiles; see heading there.
Key entries:

* `Works.expand`: local expression.
* `Lineup`: geometry profiles for high frequencies; `Zone` provides
  compact range and `album` compact limiting pages.
* `Lineup.roster`: applies the weighted conservation law (third part).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section

open Render Render.High Ultra Micro Cyl _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Micro.FastC
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache

open Render.Gravity _root_.Matrix WJ

local notation "T" => V 4
local notation "G" => EAlg.Ten ℝ

/-- Parameters of the background differential operator. The last
slot on the outside is the principal metric increment. -/
abbrev PointData := (T × Jet2 G × Jet2 Block × Jet1 T) × G

abbrev Jets := Jet2 G × Jet1 T

/-! Optional instance cache; as in `Render.Ops`. -/
namespace JetCache

local macro "stashJet " X:term : command =>
  `(
    @[reducible] scoped instance (priority := 1002) : NormedAddCommGroup $X := by infer_instance
    @[reducible] scoped instance (priority := 1002) : NormedSpace ℝ $X := by infer_instance
    @[reducible] scoped instance (priority := 1002) : AddCommGroup $X := by infer_instance
    @[reducible] scoped instance (priority := 1002) : Module ℝ $X := by infer_instance
    @[reducible] scoped instance (priority := 1002) : TopologicalSpace $X := by infer_instance
    scoped instance (priority := 1002) : FiniteDimensional ℝ $X := by infer_instance)

stashJet (Jet1 Block)
stashJet (Jet2 Block)
stashJet (Jet2 G)
set_option synthInstance.maxSize 1024 in
stashJet PointData
stashJet Jets
stashJet (Jets →L[ℝ] G)

end JetCache

open scoped JetCache

def reading (p : Body) (j : Tensor) (x : T) : PointData :=
  ((dir x, rj2 p.1 x, rj2 p.2.1 x, rj1 p.2.2 x), j x)

lemma scroll_reading (p : Body) (j : Tensor) (i : ℤ) :
    scroll i (reading p j) = reading (scroll i p) (scroll i j) := by
  have hi : 0 < (2:ℝ) ^ i := by positivity
  funext x
  change reading p j ((2^i : ℝ) • x) =
    reading (dilate _ p.1, dilate _ p.2.1, dilate _ p.2.2) _ x
  simp only [reading, dir_smul hi, rj1_dilate hi.le, rj2_dilate hi.le]
  rfl

namespace PointData
variable (z : PointData)

abbrev n := z.1.1
abbrev gj := z.1.2.1
abbrev bj := z.1.2.2.1
abbrev wj := z.1.2.2.2
abbrev gv := z.gj.1.1
abbrev bv := z.bj.1.1
abbrev w := z.wj.1
abbrev met := z.gv + z.2

def Regular : Prop :=
  (EAlg.mat z.gv).det ≠ 0 ∧ (EAlg.mat z.met).det ≠ 0

abbrev a := linA z.met z.bv
abbrev b := linB z.gj.1 z.bj.1
abbrev c := linC z.n z.gj z.bj

def first (i : Slot) : RM :=
  z.b i + ∑ j, z.w j • (z.a i j + z.a j i)

end PointData

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def plus1 (w : T) : Jet1 E →ₗ[ℝ] Jet1 E where
  toFun h := (h.1, fun i => h.2 i + w i • h.1)
  map_add' _ _ := Prod.ext rfl (funext fun i => by simp; abel)
  map_smul' r _ := Prod.ext rfl (funext fun i => by simp [smul_comm _ r])

def hess (n : T) (w : Jet1 T) (i j : Slot) : ℝ :=
  w.2 i j + (w.1 i - n i) * w.1 j

def plus2 (n : T) (w : Jet1 T) : Jet2 E →ₗ[ℝ] Jet2 E where
  toFun h := (plus1 w.1 h.1, fun i j =>
    h.2 i j + w.1 i • h.1.2 j + w.1 j • h.1.2 i + hess n w i j • h.1.1)
  map_add' _ _ := Prod.ext (map_add ..) (funext₂ fun i j => by simp; abel)
  map_smul' r _ := Prod.ext (map_smul ..) (funext₂ fun i j => by simp [smul_comm _ r])

end

def noDer : G →L[ℝ] Jets :=
  LinearMap.toContinuousLinearMap {
    toFun h := (((h, 0), 0), 0)
    map_add' := by simp
    map_smul' := by simp
  }

def PointData.motor (z : PointData) : Jets →L[ℝ] G :=
  LinearMap.toContinuousLinearMap {
    toFun u :=
      Page.comb z.a z.b (plus2 z.n z.wj u.1) - z.c *ᵥ u.1.1.1 -
      zJet z.n z.bv (plus1 z.w u.2)
    map_add' _ _ := by
      simp only [Prod.fst_add, Prod.snd_add, map_add, mulVec_add, (zJet_linear _ _).map_add]
      abel
    map_smul' _ _ := by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, mulVec_smul,
        (zJet_linear _ _).map_smul, smul_sub, RingHom.id_apply]
  }

private lemma motor_eq (z : PointData) (u : Jets) :
    z.motor u = Page.comb z.a z.b (plus2 z.n z.wj u.1) - z.c *ᵥ u.1.1.1 -
      zJet z.n z.bv (plus1 z.w u.2) := rfl

attribute [irreducible] PointData.motor

/-! ## Conjugation of the jet operators -/

section
variable {Ω : Weight} {x : T}

private lemma firstΩ (h : Ω.Proper) (i : Slot) (hx : x ≠ 0) :
    rad x * pd i Ω.val x = Ω x * Ω.omega x i :=
  h.rpd_val i hx

private lemma secondΩ (h : Ω.Proper) (i j : Slot) (hx : x ≠ 0) :
    rad x ^ 2 * pd i (pd j Ω.val) x =
      Ω x * hess (dir x) (rj1 Ω.omega x) i j := by
  have hf := h.smooth_val hx
  have hw := (h.smooth_omega hx).differentiableAt (by decide)
  have e : rad * pd j Ω.val =ᶠ[𝓝 x] Ω.val * fun y => Ω.omega y j :=
    (eventually_ne_nhds hx).mono (fun _ => firstΩ h j)
  have he := e.pd_eq (i := i)
  have dr := (contDiffAt_rad (k := 1) hx).differentiableAt (by decide)
  have dj := (hf.pd (m := 1) j (by decide)).differentiableAt (by decide)
  rw [pd_mul dr dj, pd_rad i hx,
    pd_mul (hf.differentiableAt (by decide)) (differentiableAt_pi.mp hw j),
    pd_apply hw] at he
  change _ = Ω x * (rad x * pd i Ω.omega x j + (Ω.omega x i - dir x i) * Ω.omega x j)
  linear_combination rad x * he - dir x i * firstΩ h j hx + Ω.omega x j * firstΩ h i hx

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : T → E}

lemma weight_cd {k : ℕ∞ω} (hk : k ≤ ∞) (h : Ω.Proper) (hf : IsCd k f) :
    IsCd k (Ω.val • f) :=
  ⟨by simp [hf.at_zero], fun hx => ((h.smooth_val hx).of_le hk).smul (hf.contDiffAt hx)⟩

lemma jet1 (h : Ω.Proper) (hf : IsCd 1 f) (hx : x ≠ 0) :
    rj1 (Ω.val • f) x = Ω x • plus1 (Ω.omega x) (rj1 f x) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change rad x • pd i (Ω.val • f) x =
    Ω x • (rad x • pd i f x + Ω.omega x i • f x)
  rw [pd_smul ((h.smooth_val hx).differentiableAt (by decide))
    ((hf.contDiffAt hx).differentiableAt (by decide)),
    smul_add, ← mul_smul, firstΩ h i hx]
  module

lemma jet2 (h : Ω.Proper) (hf : IsCd 2 f) (hx : x ≠ 0) :
    rj2 (Ω.val • f) x =
      Ω x • plus2 (dir x) (rj1 Ω.omega x) (rj2 f x) := by
  refine Prod.ext (jet1 h (hf.of_le (by decide)) hx) (funext₂ fun i j => ?_)
  change rad x ^ 2 • pd i (pd j (Ω.val • f)) x =
    Ω x • (rad x ^ 2 • pd i (pd j f) x +
      Ω.omega x i • rad x • pd j f x + Ω.omega x j • rad x • pd i f x +
      hess (dir x) (rj1 Ω.omega x) i j • f x)
  have d₁ {y} (hy : y ≠ 0) := (h.smooth_val hy).differentiableAt (by decide)
  have d₂ {y} (hy : y ≠ 0) := (hf.contDiffAt hy).differentiableAt (by decide)
  have a := ((h.smooth_val hx).pd (m := 1) j (by decide)).differentiableAt (by decide)
  have b := ((hf.contDiffAt hx).pd (m := 1) j (by decide)).differentiableAt (by decide)
  have e : pd j (Ω.val • f) =ᶠ[𝓝 x] pd j Ω.val • f + Ω.val • pd j f :=
    (eventually_ne_nhds hx).mono fun _ hy => pd_smul (d₁ hy) (d₂ hy)
  rw [e.pd_eq, pd_add (a.smul (d₂ hx)) ((d₁ hx).smul b), pd_smul a (d₂ hx), pd_smul (d₁ hx) b]
  simp only [smul_add, ← mul_smul, secondΩ h i j hx]
  simp only [sq, mul_assoc (rad x), firstΩ h _ hx]
  module

end

/-! ## Local operator and gas -/

def coef (p : Body) (j : Tensor) : T → (Jets →L[ℝ] G) :=
  puncture fun x => (reading p j x).motor

def inputs (u : Ctrl) (x : T) : Jets :=
  (rj2 u.1.1 x, rj1 u.2.2 x)

def localTerm (p : Body) (j : Tensor) (u : Ctrl) : Tensor :=
  fun x => coef p j x (inputs u x)

lemma scroll_coef (p : Body) (j : Tensor) (i : ℤ) :
    scroll i (coef p j) = coef (scroll i p) (scroll i j) := by
  funext x
  rw [scroll, dilate_apply, coef, coef, ← scroll_reading]
  by_cases hx : x = 0
  · simp [hx]
  rw [puncture_eq _ hx, puncture_eq _ (smul_ne_zero (by positivity) hx)]
  rfl

lemma scroll_inputs (u : Ctrl) (i : ℤ) :
    scroll i (inputs u) = inputs (scroll i u) := by
  have hi : 0 ≤ (2:ℝ) ^ i := by positivity
  funext x
  change _ = (rj2 (dilate _ u.1.1) x, rj1 (dilate _ u.2.2) x)
  rw [rj1_dilate hi, rj2_dilate hi]; rfl

lemma scroll_local (p : Body) (j : Tensor) (u : Ctrl) (i : ℤ) :
    scroll i (localTerm p j u) = localTerm (scroll i p) (scroll i j) (scroll i u) := by
  funext x
  change localTerm p j u ((2 ^ i : ℝ) • x) = _
  rw [localTerm, localTerm, ← scroll_coef, ← scroll_inputs]
  rfl

structure Works (P : Pattern) : Prop where
  proper : P.Ω.Proper
  good : Good P.g
  block : IsCd 2 P.b

variable {P : Pattern} {j : Tensor} {u : Ctrl}

structure Usable (u : Ctrl) : Prop where
  met : IsCd 2 u.1.1
  gauge : IsCd 1 u.2.2

theorem Works.expand [Gravity.API] (h : Works P) (hu : Usable u) (j : Tensor) :
    P.M j u = (localTerm P.body j u - P.gas u.1, 0) := by
  have hm := weight_cd (by decide) h.proper hu.met
  have hg := weight_cd (by decide) h.proper hu.gauge
  have hgrav := gravity_drift (d := P.d) (j := j) h.good h.block hm
  rw [Pattern.M, Pattern.L, (gaugeZ_linear _).sub (gaugeC_isCd (k := 1) h.block hm) hg,
    ← add_sub_assoc, Prod.mk_add_mk, add_zero, ← add_sub_right_comm, ← smul_add,
    ← add_sub_right_comm, hgrav]
  suffices e : P.Ω.val⁻¹ •
      ((basePage P.d j).drift (P.Ω.val • u.1.1) - haze P.d (P.Ω.val • u.1.1) -
        gaugeZ P.b (P.Ω.val • u.2.2)) = localTerm P.body j u from by rw [e]
  funext x
  by_cases hx : x = 0
  · simp [hx, Page.drift_origin, haze, hu.met.at_zero, localTerm, coef]
  have sm (f : T → ℝ) (g : Tensor) : (f • g) x = f x • g x := rfl
  rw [sm, Pi.inv_apply, inv_smul_eq_iff₀ (P.Ω.pos x).ne',
    Pi.sub_apply, Pi.sub_apply, Page.drift, haze, gaugeZ, puncture_eq _ hx,
    jet1 h.proper hu.gauge hx, jet2 h.proper hu.met hx,
    sm, mulVec_smul, map_smul, (zJet_linear _ _).map_smul, ←smul_sub, ←smul_sub,
    localTerm, coef, puncture_eq _ hx, motor_eq]
  rfl

/-! ## Sewing identity -/

private lemma comb_high (z : PointData) (h : Jet2 G) (hh : h.1.1 = 0) :
    z.motor (h, 0) = Page.comb z.a z.first h := by
  rw [motor_eq, map_zero, (zJet_linear _ _).map_zero, hh, mulVec_zero, sub_zero, sub_zero]
  simp only [Page.comb, LinearMap.coe_mk, AddHom.coe_mk, plus2, plus1, PointData.first,
    hh, smul_zero, add_zero, mulVec_add, mulVec_smul, add_mulVec, sum_mulVec, smul_mulVec,
    smul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => z.w j • (z.a j i *ᵥ h.1.2 i))]
  abel

private lemma motor_high (z : PointData) (h : Jet2 G) :
    z.motor (h, 0) = Page.comb z.a z.first h + z.motor (noDer h.1.1) := by
  let h' : Jet2 G := ((0, h.1.2), h.2)
  have e : (h, 0) = (h', 0) + noDer h.1.1 := by
    change _ = _ + (((h.1.1, 0), 0), 0)
    simp [h']
  rw [e, map_add, comb_high _ _ rfl]
  rfl

def panel (p : Body) (j : Tensor) : Page where
  g := p.1
  h := j
  b := p.2.1
  replaceB := some fun x => (reading p j x).first

def card (P : Pattern) (j : Tensor) : SceneCard :=
  ⟨panel P.body j, P.M j⟩

lemma card_focus (P : Pattern) (j : Tensor) (i : ℤ) :
    (card P j).focus i = panel (scroll i P.body) (scroll i j) := by
  rw [panel, ← scroll_reading]
  rfl

def tail (p : Body) (j h : Tensor) : Tensor :=
  fun x => coef p j x (noDer (h x))

lemma Works.injection [Gravity.API] (hw : Works P)
    (j : Tensor) {h : Tensor} (hh : IsCd 2 h) (v : Tensor) :
    P.M j (inject (h, v)) =
      ((panel P.body j).drift h + tail P.body j h - P.gas (h, 0), 0) := by
  rw [inject_apply, hw.expand ⟨hh, IsCd.zero⟩]
  suffices localTerm P.body j ((h, 0), v, 0) =
      (panel P.body j).drift h + tail P.body j h from by rw [this]
  funext x
  by_cases hx : x = 0
  · simp [hx, Page.drift_origin, tail, localTerm, coef]
  rw [Pi.add_apply, tail, localTerm, coef, puncture_eq _ hx]
  change (PointData.motor _) (rj2 h x, rj1 0 x) = _
  rw [rj1_linear.zero, Pi.zero_apply, motor_high]
  rfl

/-! ## Smoothness of local coefficients -/

section
open scoped SmoothAt
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

private lemma plus1_cd {w : E → T} {u : E → Jet1 F}
    (hw : ContDiffAt ℝ ∞ w x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => plus1 (w y) (u y)) x := by
  simp only [plus1, LinearMap.coe_mk, AddHom.coe_mk]
  smooth_at

private lemma plus2_cd {n : E → T} {w : E → Jet1 T} {u : E → Jet2 F}
    (hn : ContDiffAt ℝ ∞ n x) (hw : ContDiffAt ℝ ∞ w x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => plus2 (n y) (w y) (u y)) x := by
  simp only [plus2, LinearMap.coe_mk, AddHom.coe_mk, hess]
  smooth_at [plus1_cd]

private lemma comb_cd {a : E → Slot → Slot → RM} {b : E → Slot → RM} {u : E → Jet2 G}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => Page.comb (a y) (b y) (u y)) x := by
  simp only [Page.comb, LinearMap.coe_mk, AddHom.coe_mk]
  smooth_at

namespace PointData

private lemma motor_cd_aux {z : E → PointData} {u : E → Jets}
    (hz : ContDiffAt ℝ ∞ z x) (hu : ContDiffAt ℝ ∞ u x) (hx : (z x).Regular) :
    ContDiffAt ℝ ∞ (fun y => (z y).motor (u y)) x := by
  simp only [motor_eq, a, b, c, met, bv, n, gv, w, gj, bj, wj]
  smooth_at [comb_cd, linA_cd, linB_cd, plus2_cd, zJet_cd, linC_cd, plus1_cd] <;>
    first | exact hx.1 | exact hx.2

lemma first_cd {z : PointData} (h : z.Regular) :
    ContDiffAt ℝ ∞ first z := by
  unfold first b a met gv bv w gj bj wj
  smooth_at [linA_cd, linB_cd] <;> first | exact h.1 | exact h.2

lemma motor_cd {z : PointData} (h : z.Regular) :
    ContDiffAt ℝ ∞ motor z := by
  have hd : ContDiffAt ℝ ∞ (fun y : PointData => fderiv ℝ (motor y) 0) z :=
    ContDiffAt.fderiv (f := fun y => motor y)
      (motor_cd_aux contDiffAt_fst contDiffAt_snd h) contDiffAt_const (by decide)
  simpa using hd

lemma gv_cd : ContDiff ℝ ∞ gv :=
  contDiff_fst.snd.fst.fst.fst

lemma met_cd : ContDiff ℝ ∞ met :=
  gv_cd.add contDiff_snd

lemma a_cd {z : PointData} (h : z.Regular) :
    ContDiffAt ℝ ∞ a z :=
  linA_cd met_cd.contDiffAt contDiffAt_fst.snd.snd.fst.fst.fst h.2

lemma isOpen : IsOpen {z | Regular z} := by
  have h : Continuous (fun x : G => (EAlg.mat x).det) := by fun_prop
  exact (isOpen_ne_fun (h.comp gv_cd.continuous) continuous_const).inter
    (isOpen_ne_fun (h.comp met_cd.continuous) continuous_const)

end PointData
end

end

/-!
# All shifted profiles for the high-frequency argument

`Stock` gives shifts on an integer lattice. Finite recentring
supplies all shifts; for this purpose we need only profiles of the
geometry, not convergence of gas. We also package the case of a
single periodic system, as needed in testing a frozen low-frequency
prescription.
-/

section

open Render Render.High Ultra Micro Cyl _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Micro.FastC
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache JetCache

variable {c : Mode} {p k n m : ℕ} {P : Hy Pattern} {Q : Pattern}
  {i i₀ : Hy ℤ}

lemma body_solid : Solid (bodyC n) :=
  cdGauge_solid.prod (cdGauge_solid.prod cdGauge_solid)

lemma body_drop (h : m ≤ n) : Drop (bodyC n) (bodyC m) :=
  (cdGauge_drop h).prod ((cdGauge_drop h).prod (cdGauge_drop h))

lemma reg_large (c : Mode) (h : 100 + densityLevel ≤ k) :
    3000 + baseLevel ≤ baseReg c k := by
  rw [densityLevel_eq'] at h
  rw [baseReg]
  split <;> omega

structure ImageOf (c : Mode) (k : ℕ) (P : Hy Pattern) (i : Hy ℤ)
    (Q : Pattern) : Prop where
  proper : Q.Ω.Proper
  reg : (bodyC (baseReg c k)).mem Q.body
  good : Good Q.g
  pos : Q.b.Pos
  slant : Slant k Q.Ω Q.g
  near : Near (𝓝 Q.body) (scroll i P.body)

lemma Sample.image (h : Sample c k P i Q) : ImageOf c k P i Q :=
  ⟨h.proper, h.reg, h.good, h.pos, h.slant, h.near⟩

structure Lineup (c : Mode) (k : ℕ) (P : Hy Pattern) : Prop where
  hα : c.α = 2
  hk : 100 + densityLevel ≤ k
  reg : P.body ≲g[bodyC (baseReg c k)] 1
  control : ∃ C : ℝ, Ev (P.Ω.Control 3 C)
  cool : Cool k P.gas
  image (i : Hy ℤ) : ∃ Q, ImageOf c k P i Q

lemma Lineup.regular (h : Lineup c k P) (hn : n ≤ 3000 + baseLevel) :
    P.body ≲g[bodyC n] 1 :=
  (body_drop (hn.trans (reg_large c h.hk))).gbound h.reg

private def turned (Q : Pattern) (j : ℤ) : Pattern where
  d := scroll j Q.d
  Ω := Q.Ω.roll j
  gas := Q.gas

private lemma turned_body (Q : Pattern) (j : ℤ) :
    (turned Q j).body = scroll j Q.body :=
  Prod.ext rfl (Prod.ext rfl (Q.Ω.roll_omega _))

lemma ImageOf.g_regular (h : ImageOf c k P i Q) :
    (cdGauge 3).mem Q.g :=
  (cdGauge_drop (show 3 ≤ baseReg c k by rw [baseReg]; split <;> omega)).mem
    ⟨_, h.reg.choose_spec.1⟩

private lemma shifted [SlantAPI] (h : ImageOf c k P i₀ Q) (r : ℤ)
    (he : Ev (r + i₀ = i)) :
    ∃ Q', ImageOf c k P i Q' := by
  have hv {x : V 4} (hx : x ≠ 0) : (2^r : ℝ) • x ≠ 0 := smul_ne_zero (by positivity) hx
  refine ⟨turned Q r, h.proper.roll r, ?_, fun x hx => h.good _ (hv hx),
    fun _ hx => h.pos (hv hx), SlantAPI.roll h.g_regular h.good h.proper h.slant r, ?_⟩
  · rw [turned_body]
    exact ⟨_, body_solid.scroll _ h.reg.choose_spec⟩
  · rw [turned_body]
    refine (h.near.map ((body_solid (n := 0)).continuous_scroll r).continuousAt).tendsto.congr' ?_
    filter_upwards [he] with _ he
    rw [← scroll_add, he]

def Abroad (j : Hy ℤ) : Prop :=
  ∀ n : ℕ, Ev (n < j.natAbs)

lemma abroad_or (j : Hy ℤ) : Abroad j ∨ ∃ r : ℤ, Ev (j = r) := by
  refine or_iff_not_imp_right.mpr fun h n => ?_
  have he : Ev (∀ r ∈ Set.Icc (-(n:ℤ)) n, j ≠ r) :=
    (Set.finite_Icc _ _).eventually_all.mpr fun r _ =>
      ev_not.mpr fun hr => h ⟨_, hr⟩
  have aux (j : ℤ) (hh : ∀ r ∈ Set.Icc (-(n:ℤ)) n, j ≠ r) : n < j.natAbs :=
    lt_of_not_ge fun _ => hh j ⟨by omega, by omega⟩ rfl
  exact he.mono (aux j)

lemma Stock.lineup [SlantAPI] (h : Stock c p k i₀ P) : Lineup c k P := by
  refine ⟨h.hα, h.hk, h.reg, h.control, h.cool, fun i => ?_⟩
  obtain ⟨r, _, j, hj⟩ := Tracks.residue h.hp (i - i₀)
  rcases abroad_or j with hu | ⟨l, hl⟩
  · obtain ⟨Q, hq, _⟩ := h.abroad j hu
    exact shifted hq.image r (hj.mono fun _ => by omega)
  · obtain ⟨Q, hq, _⟩ := h.central
    refine shifted hq.image (r + l * p) ?_
    filter_upwards [hl, hj] with _ hl hj
    rw [← hl, hj]
    abel

lemma Season.lineup [SlantAPI] (h : Season c p k Q) (hq : ImageOf c k P i Q)
    (hα : c.α = 2) (hp : 0 < p) (hk : 100 + densityLevel ≤ k) :
    Lineup c k Q := by
  obtain ⟨C, hc⟩ := hq.proper.control 3
  refine ⟨hα, hk, ⟨_, .of_forall hq.reg.choose_spec, .const _⟩, ⟨C, .of_forall hc⟩, h.cool, fun i => ?_⟩
  obtain ⟨r, _, j, hj⟩ := Tracks.residue hp i
  refine shifted (Q := Q) ⟨hq.proper, hq.reg, hq.good, hq.pos, hq.slant, ?_⟩ r hj
  simp only [h.coherent.1.scroll_mul]
  exact tendsto_const_nhds

/-! ## Reading full jets -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {f : UIdx → V 4 → E} {f₀ : V 4 → E}

lemma tracks_jet2 (hf : TracksField uf (n+2) f f₀) :
    TracksField uf n (fun i => rj2 (f i)) (rj2 f₀) := by
  refine ⟨fun {x} hx => ?_, hf.ev.mono fun _ h _ hx =>
    rj2_cd hx (h _ hx) (by simp)⟩
  apply TendsCAt.prodMk (((hf.of_le (Nat.le_succ (n+1))).jet).tends hx)
  apply TendsCAt.pi
  intro i
  apply TendsCAt.pi
  intro j
  have hj : TendsCAt (↑n+1) uf (fun k => pd j (f k)) (pd j f₀) x :=
    ((hf.tends hx).fderiv_right (by simp; exact le_of_eq (by ring))).clm_apply
      contDiffAt_const.tendsCAt
  exact TendsCAt.smul ((contDiffAt_rad hx).pow 2).tendsCAt
    ((hj.fderiv_right le_rfl).clm_apply contDiffAt_const.tendsCAt)

end

structure Follows (n : ℕ) (p : Hy Body) (q : Body) : Prop where
  g : TracksField uf n (fun _ => p.1) q.1
  b : TracksField uf n (fun _ => p.2.1) q.2.1
  w : TracksField uf n (fun _ => p.2.2) q.2.2

variable {b : Hy Body} {q : Body} {j : Hy Tensor}

lemma follows_of_near (hp : b ≲g[bodyC (n+1)] 1) (hq : Near (𝓝 q) b) :
    Follows n b q := by
  have ht : Tendsto @b uf (𝓝 q) := hq
  exact ⟨.ascoli (hp.map (.of_forall fun _ h => h.1)) ht.fst_nhds,
    .ascoli (hp.map (.of_forall fun _ h => h.2.1)) ht.snd_nhds.fst_nhds,
    .ascoli (hp.map (.of_forall fun _ h => h.2.2)) ht.snd_nhds.snd_nhds⟩

lemma Lineup.follows (h : Lineup c k P) (hq : ImageOf c k P i Q)
    (hn : n < 3000 + baseLevel) :
    Follows n (scroll i P.body) Q.body :=
  follows_of_near (body_solid.gbound_scroll (h.regular hn) _) hq.near

lemma Follows.tracks (h : Follows (n+2) b q) (hj : TracksField uf n @j 0) :
    TracksField uf n (fun _ => reading b j) (reading q 0) :=
  ((TracksField.fixed (fun _ hx => contDiffAt_dir hx)).prod
    ((tracks_jet2 h.g).prod ((tracks_jet2 h.b).prod
      (h.w.of_le (Nat.le_succ (n+1))).jet))).prod hj

/-- Smallness of the metric increment in the parametrix. -/
abbrev Tiny (j : Hy Tensor) := j ≺₀g[metricH baseLevel] 1

lemma tiny_zero : Tiny 0 := hLoc_valid.evValid.zero

lemma Tiny.scroll_tracks [SpaceHAPI] (hj : Tiny j) (i : Hy ℤ) (hn : n + 4 ≤ baseLevel) :
    TracksField uf n (fun _ => scroll i j) 0 := by
  have h := cdGauge_solid.gbound_scroll ((drop_hLoc_cd (k := n+1)
    (by exact_mod_cast show n+1+4 ≤ baseLevel+1 by omega)).gbound hj) i
  exact .ascoli h.bound (cdGauge_solid.near_zero h)

/-- All points of a set are shadows of an internal collection,
and all elements of the collection have a shadow in the set.
A sequential diagonal then gives compactness. -/
lemma shadows_compact {A E : Type} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E]
    (p : Hy (A → Prop)) (f : Hy (A → E)) (S : Set E)
    (hits : ∀ y ∈ S, ∃ a : Hy A, Ev (p a) ∧ Near (𝓝 y) (f a))
    (limited : ∀ a : Hy A, Ev (p a) → ∃ y ∈ S, Near (𝓝 y) (f a)) :
    IsCompact S := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  refine isCompact_iff_isSeqCompact.mpr fun y hy => ?_
  obtain ⟨n, hn, he⟩ := overspill
    (fun n => ∃ a, p a ∧ dist (f a) (y n) < 1 / (n+1 : ℝ)) (fun n => by
      obtain ⟨a, hp, ht⟩ := hits _ (hy n)
      exact ev_exists.mpr ⟨a, ev_and.mpr ⟨hp, ht (Metric.ball_mem_nhds _ (by positivity))⟩⟩)
  obtain ⟨a, ha⟩ := ev_exists.mp he
  obtain ⟨z, hz, ht⟩ := limited a ha.left
  have h : Tendsto (y ∘ @n) uf (𝓝 z) :=
    ht.tendsto.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (ha.right.mono fun h => h.le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn.tendsto))
  exact ⟨z, hz, (MapClusterPt.of_comp hn.tendsto h.mapClusterPt).tendsto_subseq⟩

/-! ## Safe compact range -/

namespace PointData

def pixel (z : PointData) : Pixel := (z.gv, z.2, z.bv)

lemma pixel_cts : Continuous pixel := by
  unfold pixel gv bv gj bj
  fun_prop

def Safe (z : PointData) : Prop :=
  Sliced (EAlg.mat z.gv) ∧ Color z.pixel

lemma safe_isOpen : IsOpen {z | Safe z} := by
  have h := isOpen_sliced.preimage (EAlg.mat.continuous.comp gv_cd.continuous)
  simp only [Set.preimage_ofPred_eq, Function.comp_apply, EAlg.isSymm_mat, true_implies] at h
  exact h.inter (isOpen_color.preimage pixel_cts)

lemma Safe.regular {z : PointData} (h : z.Safe) : z.Regular :=
  ⟨h.2.1.det_ne, h.2.2.1.det_ne⟩

end PointData

lemma ImageOf.safe (hq : ImageOf c k P i Q) {x : V 4} (hx : x ≠ 0) :
    (reading Q.body 0 x).Safe := by
  have h := hq.good x hx
  refine ⟨h, h.toLorentz, ?_, hq.pos hx⟩
  change Lorentz (EAlg.mat (_ + 0))
  rw [add_zero]
  exact h.toLorentz

def table (c : Mode) (k : ℕ) (P : Hy Pattern) : Set PointData :=
  {z | ∃ (i : Hy ℤ) (Q : Pattern), ImageOf c k P i Q ∧
    ∃ x, x ≠ 0 ∧ reading Q.body 0 x = z}

structure Zone (c : Mode) (k : ℕ) (P : Hy Pattern) (S : Set PointData) : Prop where
  compact : IsCompact S
  safe {z} : z ∈ S → z.Safe
  contains : table c k P ⊆ interior S

variable {S : Set PointData}

lemma Zone.swatch (h : Zone c k P S) : Swatch (PointData.pixel '' S) :=
  ⟨h.compact.image PointData.pixel_cts, by rintro _ ⟨_, hz, rfl⟩; exact (h.safe hz).2⟩

lemma ImageOf.zone (hq : ImageOf c k P i Q) (h : Zone c k P S)
    {x : V 4} (hx : x ≠ 0) : reading Q.body 0 x ∈ S :=
  interior_subset (h.contains ⟨i, Q, hq, x, hx, rfl⟩)

namespace Lineup
variable [SpaceHAPI]
variable (h : Lineup c k P)
include h

lemma read_tracks (hq : ImageOf c k P i Q) (hj : Tiny j) (hn : n+4 ≤ baseLevel) :
    TracksField uf n (fun _ => scroll i (reading P.body j)) (reading Q.body 0) := by
  simp only [scroll_reading]
  exact (h.follows hq (by omega)).tracks (hj.scroll_tracks i hn)

lemma read_near (hj : Tiny j) {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    ∃ z ∈ table c k P, Near (𝓝 z) (reading P.body j x) := by
  obtain ⟨m, hm⟩ := ev_exists.mp (hx.mono fun h => exists_dy_mem_band h 0 zero_lt_one)
  obtain ⟨y, hy, ht⟩ := cluster (isCompact_band ..) hm
  obtain ⟨Q, hq⟩ := h.image (-(m*1))
  have hy' := (mem_band.mp hy).1
  refine ⟨_, ⟨_, Q, hq, y, hy', rfl⟩, ?_⟩
  have ht' := ((h.read_tracks hq hj (n := 0)
    (by rw [baseLevel_eq]; decide)).tends hy').tendsto_apply ht
  change Near (𝓝 _) (reading P.body j (dy (-(m*1)) (dy (m*1) x))) at ht'
  simp only [dy_neg_dy] at ht'
  exact ht'

lemma zone : ∃ S, Zone c k P S := by
  have hc : IsCompact (table c k P) := by
    refine shadows_compact (fun x => x ≠ 0) (reading P.body 0) _ ?_
      (fun _ => h.read_near tiny_zero)
    rintro _ ⟨i, Q, hq, x, hx, rfl⟩
    exact ⟨dy i x, .of_forall (by intro; simpa),
      ((h.read_tracks hq tiny_zero (n := 0)
        (by rw [baseLevel_eq]; decide)).tends hx).tendsto_apply tendsto_const_nhds⟩
  obtain ⟨S, hc, ht, hs⟩ := exists_compact_between hc PointData.safe_isOpen
    (by rintro _ ⟨_, _, hq, x, hx, rfl⟩; exact hq.safe hx)
  exact ⟨S, hc, fun hx => hs hx, ht⟩

lemma in_zone (hs : Zone c k P S) (hj : Tiny j) :
    Ev (∀ x, x ≠ 0 → reading P.body j x ∈ S) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨z, hz, ht⟩ := h.read_near hj hx
  exact ht (mem_interior_iff_mem_nhds.mp (hs.contains hz))

lemma in_zone_scroll (hs : Zone c k P S) (hj : Tiny j) (i : Hy ℤ) :
    Ev (∀ x, x ≠ 0 → reading (scroll i P.body) (scroll i j) x ∈ S) := by
  filter_upwards [h.in_zone hs hj] with _ hh x hx
  rw [← scroll_reading]
  exact hh (dy i x) (by simpa)

omit [SpaceHAPI] in
lemma proper : Ev P.Ω.Proper :=
  h.control.choose_spec.mono fun h => h.proper

lemma works : Ev (Works P) := by
  obtain ⟨S, hs⟩ := h.zone
  filter_upwards [h.proper, h.in_zone hs tiny_zero,
    (h.regular (n := 2) (by omega)).mem] with _ hp hz hr
  exact ⟨hp, fun x hx => (hs.safe (hz x hx)).1, CdBall.isCd hr.choose_spec.2.1⟩

end Lineup

/-! ## Sequential compactness of images

Use countable coordinates for profiling a second time: equality on them
suffices for matching bodies, and on them we have the two-sided shadow
criterion for compactness.
-/

open TopologicalSpace

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma cd_inherit {f : Hy (V 4 → E)} {g : V 4 → E} {C : ℝ}
    [FiniteDimensional ℝ E]
    (hf : Ev (cdGauge (n+1) f C)) (ht : Near (𝓝 g) f) :
    cdGauge n g C :=
  cdBall_of_tendsCOn (cd_ascoli ht hf)
    (tendsto_nhds_unique ((tendsto_pi_nhds.mp ht) 0)
      (tendsto_const_nhds.congr' (hf.mono fun h => h.1.at_zero.symm)))
    (hf.mono fun h => CdBall.lower h (Nat.le_succ _))

lemma cd_ext {f g : V 4 → E} (hf : (cdGauge 0).mem f) (hg : (cdGauge 0).mem g)
    (he : ∀ i, f (denseSeq _ i) = g (denseSeq _ i)) :
    f = g := by
  funext x
  by_cases hx : x = 0
  · rw [hx, hf.choose_spec.1.at_zero, hg.choose_spec.1.at_zero]
  by_contra hn
  have h := ((hf.choose_spec.1.contDiffAt hx).continuousAt.prodMk
    (hg.choose_spec.1.contDiffAt hx).continuousAt)
    (isClosed_diagonal.isOpen_compl.mem_nhds hn)
  obtain ⟨i, hi⟩ := (denseRange_denseSeq (V 4)).mem_nhds h
  exact hi (he i)
end

private abbrev Stamp := ℕ → EAlg.Ten ℝ × Block × V 4

private def stamp (q : Body) : Stamp :=
  fun i => (q.1 (denseSeq _ i), q.2.1 (denseSeq _ i), q.2.2 (denseSeq _ i))

private lemma stamp_cts : Continuous stamp := by
  unfold stamp
  fun_prop

private lemma stamp_inj {p : Body} (hp : (bodyC 0).mem p) (hq : (bodyC 0).mem q)
    (he : stamp p = stamp q) : p = q := by
  obtain ⟨_, hpg, hpb, hpw⟩ := hp
  obtain ⟨_, hqg, hqb, hqw⟩ := hq
  exact Prod.ext
    (cd_ext ⟨_, hpg⟩ ⟨_, hqg⟩ fun i => congrArg Prod.fst (congrFun he i))
    (Prod.ext
      (cd_ext ⟨_, hpb⟩ ⟨_, hqb⟩ fun i => congrArg (fun p => p.2.1) (congrFun he i))
      (cd_ext ⟨_, hpw⟩ ⟨_, hqw⟩ fun i => congrArg (fun p => p.2.2) (congrFun he i)))

def archive (c : Mode) (k : ℕ) (P : Hy Pattern) : Set Body :=
  {q | ∃ (i : Hy ℤ) (Q : Pattern), ImageOf c k P i Q ∧ q = Q.body}

lemma archive_in (hq : q ∈ archive c k P) (hs : Zone c k P S)
    {x : V 4} (hx : x ≠ 0) : reading q 0 x ∈ S := by
  obtain ⟨_, _, hq, rfl⟩ := hq
  exact hq.zone hs hx

namespace Lineup
variable (h : Lineup c k P)
include h

lemma archive_bound (hn : n < baseReg c k) :
    ∃ C : ℝ, ∀ q ∈ archive c k P, bodyC n q C := by
  obtain ⟨C, _, hc⟩ := body_solid.valid.evValid.bound_one.mp ((body_drop hn).gbound h.reg)
  refine ⟨C, ?_⟩
  rintro _ ⟨i, Q, hq, rfl⟩
  have hr : Ev (bodyC (n+1) (scroll i P.body) C) := hc.mono (body_solid.scroll _)
  have ht := hq.near.tendsto
  exact ⟨cd_inherit (hr.mono fun h => h.1) ht.fst_nhds,
    cd_inherit (hr.mono fun h => h.2.1) ht.snd_nhds.fst_nhds,
    cd_inherit (hr.mono fun h => h.2.2) ht.snd_nhds.snd_nhds⟩

private lemma compact_stamps : IsCompact (stamp '' archive c k P) := by
  refine shadows_compact (fun _ => True) (fun i : ℤ => stamp (scroll i P.body)) _ ?_ ?_
  · rintro _ ⟨_, ⟨i, _, hq, rfl⟩, rfl⟩
    exact ⟨i, .of_forall trivial, hq.near.map stamp_cts.continuousAt⟩
  · intro i _
    obtain ⟨Q, hq⟩ := h.image i
    exact ⟨_, ⟨_, ⟨i, Q, hq, rfl⟩, rfl⟩, hq.near.map stamp_cts.continuousAt⟩

lemma follows_again (hb : Ev (b ∈ archive c k P)) (hn : n+1 < baseReg c k) :
    ∃ q ∈ archive c k P, Follows n b q := by
  obtain ⟨C, hc⟩ := h.archive_bound hn
  have hf : b ≲g[bodyC (n+1)] 1 := ⟨C, hb.mono (hc _), .const _⟩
  have hl : LocalPair (bodyC (n+1)) (bodyC 0) :=
    (cdGauge_localPair (by omega)).prod
      ((cdGauge_localPair (by omega)).prod (cdGauge_localPair (by omega)))
  obtain ⟨q, hq, ht⟩ := hl.extract hf
  obtain ⟨_, ⟨q', hm, rfl⟩, hs⟩ :=
    cluster h.compact_stamps (hb.mono fun h => Set.mem_image_of_mem stamp h)
  have he := stamp_inj hq
    ((body_drop (Nat.zero_le _)).mem ⟨_, hc _ hm⟩)
    (tendsto_nhds_unique (ht.map stamp_cts.continuousAt).tendsto hs)
  exact ⟨q, he ▸ hm, follows_of_near hf ht⟩

lemma follows_constant (hq : q ∈ archive c k P) (hn : n+1 < baseReg c k) :
    Follows n q q :=
  let ⟨_, hc⟩ := h.archive_bound hn
  follows_of_near ⟨_, .of_forall (hc q hq), .const _⟩ tendsto_const_nhds

end Lineup

/-! ## Album of pages from images -/

section

private lemma panel_lit (hq : ∀ x, x ≠ 0 → (reading q 0 x).Safe) : (panel q 0).Lit :=
  fun _ hx => (hq _ hx).2

private lemma panel_tracks (hf : Follows (n+2) b q) (hj : TracksField uf n @j 0)
    (hq : ∀ x, x ≠ 0 → (reading q 0 x).Safe)
    (hb : Ev (∀ x, x ≠ 0 → (reading b j x).Safe)) :
    Page.Tracks uf n (fun _ => panel b j) (panel q 0) := by
  have hl : Ev (panel b j).Lit := hb.mono fun h x hx => (h x hx).2
  refine Page.Tracks.of_coeffB (hf.g.of_le (Nat.le_succ _)) hj
    (hf.b.of_le (Nat.le_succ _)) (panel_lit hq).aligned
    (hl.mono Page.Lit.aligned) (fun i => ?_)
  exact (hf.tracks hj).post PointData.Safe (fun z => z.first i)
    (fun _ hz => contDiffAt_pi.mp
      ((PointData.first_cd hz.regular).of_le (WithTop.coe_le_coe.mpr le_top)) i) hq hb

def album (c : Mode) (k : ℕ) (P : Hy Pattern) : Set Page :=
  (fun q => panel q 0) '' (archive c k P)

variable [SpaceHAPI]
namespace Lineup
variable (h : Lineup c k P)
include h

lemma album_tracks (hj : Tiny j) (i : Hy ℤ) (hn : n+4 ≤ baseLevel) :
    ∃ F ∈ album c k P, Page.Tracks uf n (fun _ => (card P j).focus i) F := by
  obtain ⟨S, hs⟩ := h.zone
  obtain ⟨Q, hq⟩ := h.image i
  refine ⟨_, ⟨_, ⟨i, Q, hq, rfl⟩, rfl⟩, ?_⟩
  simp only [card_focus]
  exact panel_tracks (h.follows hq (by omega)) (hj.scroll_tracks i hn)
    (fun _ => hq.safe)
    ((h.in_zone_scroll hs hj i).mono fun h x hx => hs.safe (h x hx))

omit [SpaceHAPI] in
lemma slanted [SlantAPI] :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (i : Hy ℤ) (Q : Pattern), ImageOf c k P i Q →
      WDZ.HamiltonBound Q.Ω.val a C k Q.g := by
  have hg : P.g ≲g[cdGauge 3] 1 := (h.regular (n := 3) (by omega)).map
    (.of_forall fun _ h => h.1)
  have ha {i : Hy ℤ} {Q} (hq : ImageOf c k P i Q) :
      SlantProfile k P.g P.Ω i Q.g Q.Ω :=
    ⟨hq.g_regular, hq.good, hq.proper, hq.slant,
      hq.near.tendsto.fst_nhds, hq.near.tendsto.snd_nhds.snd_nhds⟩
  obtain ⟨_, hc⟩ := h.control
  obtain ⟨a, ha', C, hc', hh⟩ := SlantAPI.uniform hg (hc.mono fun h => h.lower (by decide))
    (fun i => let ⟨_, hq⟩ := h.image i; ⟨_, _, ha hq⟩)
  exact ⟨a, C, ha', hc', fun _ _ hq => hh _ _ _ (ha hq)⟩

open Render.High.Page

lemma fixed {F : Page} (hf : F ∈ album c k P) (hl : n+2+1 < baseReg c k) :
    Page.Tracks uf n (fun _ => F) F := by
  obtain ⟨q, hq, rfl⟩ := hf
  obtain ⟨S, hs⟩ := h.zone
  have safe := fun x hx => hs.safe (archive_in hq hs (x := x) hx)
  exact panel_tracks (h.follows_constant hq hl)
    (.fixed (fun _ _ => contDiffAt_const)) safe (.of_forall safe)

lemma roster_of [SlantAPI]
    (insured : ∀ {a C : ℝ} {i Q}, ImageOf c k P i Q →
      WDZ.HamiltonBound Q.Ω.val a C k Q.g → Insured (panel Q.body 0) k a C Q.Ω.val) :
    Roster k (album c k P) := by
  obtain ⟨S, hs⟩ := h.zone
  have safe {q} (hq : q ∈ archive c k P) := fun x hx => hs.safe (archive_in hq hs (x := x) hx)
  have hz : TracksField uf 4 (fun _ => (0 : Tensor)) 0 :=
    .fixed (fun _ _ => contDiffAt_const)
  have hl : 4+2+1 < baseReg c k := by unfold baseReg; split <;> omega
  constructor
  · intro u hu
    choose b hb e using hu
    rw [← funext e]
    obtain ⟨q, hq, hf⟩ := h.follows_again (b := b ‹_›) (.of_forall (hb ‹_›)) hl
    exact ⟨_, ⟨q, hq, rfl⟩, panel_tracks hf hz (safe hq) (.of_forall (safe (hb ‹_›)))⟩
  · let f := fun q : PointData => (q.met, q.bv)
    have hc : Continuous f :=
      PointData.met_cd.continuous.prodMk continuous_fst.snd.snd.fst.fst.fst
    refine ⟨f '' S, hs.compact.image hc, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact Fiber.valid (hs.safe hz).2.2.1 (hs.safe hz).2.2.2
    · rintro _ ⟨q, hq, rfl⟩ _ hx
      exact ⟨_, archive_in hq hs hx, rfl⟩
  · exact fun _ hf => h.fixed hf hl
  · obtain ⟨a, C, ha, hc, hh⟩ := h.slanted
    exact ⟨a, C, ha, hc, by rintro _ ⟨_, ⟨_, _, hq, rfl⟩, rfl⟩; exact ⟨_, insured hq (hh _ _ hq)⟩⟩

end Lineup
end

end

/-!
# Conservation with the weight

At a frozen image, start with the Hermitian, unweighted gravity
system: write `L` for the principal symbol, `v` for the residue factor,
`p` for their scalar product (i.e. `Lv = p I`). On conjugating by Ω,
the Weyl subprincipal changes by

  `-i XL`,    `X = (∇ log Ω) · ∂ξ`.

To apply the unweighted conservation law after conjugation, note
that the transport generator changes by `-(XL)v`. On the cone
`p = 0`, differentiating the product gives
`v (XL) v = (Xp) v`. Since `Xp` is the derivative of `log Ω` along
the Hamilton field of `p`, we get a conservation law with
`(Ω^2) v`. We only need this calculation on the interior of
the patch where the weight itself is defined.

This supplies the roster needed to prove uniform transfer bounds
for the spliced parametrix (see `Render.High.Ray`; cf. PRS I.F).
-/

open Render Render.High Ultra Micro Cyl _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Micro.FastC
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache JetCache

variable {z : Phase}

private lemma gen_shift (L₁ A v B : CM) :
    generatorSub (L₁ - Complex.I • A) v B = generatorSub L₁ v B - A * v := by
  rw [generatorSub, generatorSub, sub_mul, smul_mul_assoc, smul_sub, smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  abel

private lemma conjugated {m : Model} {W : Phase → ℝ} (X : Phase) {L₁ : CM}
    (hs : m.Smooth 0) (hz : z.2 ≠ 0) (hc : m.p z = 0)
    (hl : ∀ᶠ y in 𝓝 z, star (m.D.top y) = m.D.top y)
    (hv : ∀ᶠ y in 𝓝 z, star (m.v y) = m.v y)
    (hp : ∀ᶠ y in 𝓝 z, m.D.top y * m.v y = m.p y • 1)
    (h₁ : star L₁ = L₁)
    (hsub : m.D.sub z = L₁ - Complex.I • (fderiv ℝ m.D.top z X))
    (dW : DifferentiableAt ℝ W z)
    (hW : fderiv ℝ W z (hamVF m.p z) = W z * fderiv ℝ m.p z X) :
    m.Current (fun y => (W y)^2 • m.v y) z := by
  have dl := (hs.top.cd hz).differentiableAt (by simp)
  have dv := (hs.v.cd hz).differentiableAt (by simp)
  have dp := (hs.p.cd hz).differentiableAt (by simp)
  let K := generatorSub L₁ (m.v z) (pbracket m.D.top m.v z)
  have hf : fderiv ℝ m.v z (hamVF m.p z) = -(star K * m.v z + m.v z * K) := by
    rw [hamVF_sum]
    exact flux_identity (fun i => (Pi.single i 1, 0)) (fun i => (0, Pi.single i 1))
      dl dv dp hl hv hp h₁
  let G := fderiv ℝ m.D.top z X * m.v z
  have hr : m.rate z = K - G := by rw [Model.rate, hsub, gen_shift]
  have he : m.v z * m.D.top z = 0 := by
    rw [← hl.self_of_nhds, ← hv.self_of_nhds, ← star_mul,
      hp.self_of_nhds, hc, zero_smul, star_zero]
  have hb : m.v z * G = fderiv ℝ m.p z X • m.v z := by
    unfold G
    have aux {a b c : CM} (h : a = b-c) : c = b-a := by rw [h]; abel
    rw [aux (product_diff dl dv dp hp X), mul_sub, ← mul_assoc, he,
      zero_mul, sub_zero, mul_smul_comm, mul_one]
  have ha : star G * m.v z = fderiv ℝ m.p z X • m.v z := by
    rw [← hv.self_of_nhds, ← star_mul, hb, star_smul, star_trivial]
  refine ⟨(dW.fun_pow 2).smul dv, ?_⟩
  rw [fderiv_fun_smul (dW.fun_pow 2) dv, fderiv_fun_pow 2 dW]
  change (W z)^2 • fderiv ℝ m.v z (hamVF m.p z) +
    ((2 • (W z)^1) * fderiv ℝ W z (hamVF m.p z)) • m.v z = _
  rw [hf, hW, hr, star_sub, mul_smul_comm, smul_mul_assoc ((W z)^2), sub_mul, mul_sub, ha, hb]
  rw [nsmul_eq_mul]
  module

private lemma freq_der (D : DiffOp) (u : V 4) (hd : DifferentiableAt ℝ D.top z) :
    fderiv ℝ D.top z (0, u) =
      cpx (∑ i, z.2 i • (∑ j, u j • (D.a i j z.1 + D.a j i z.1))) := by
  let ξ (t : ℝ) := z.2 + t • u
  have hξ : HasDerivAt ξ u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z.2
  have hd' : HasFDerivAt D.top (fderiv ℝ D.top z) (z.1, ξ 0) := by
    simpa [ξ] using hd.hasFDerivAt
  have ht : HasDerivAt (fun t => D.princ (z.1, ξ t))
      (∑ i, ∑ j, (u i * ξ 0 j + ξ 0 i * u j) • D.a i j z.1) 0 :=
    HasDerivAt.fun_sum (fun j _ => HasDerivAt.fun_sum (fun i _ =>
      ((hasDerivAt_pi.mp hξ j).fun_mul (hasDerivAt_pi.mp hξ i)).smul_const (D.a j i z.1)))
  have h := hd'.comp_hasDerivAt 0 ((hasDerivAt_const _ z.1).prodMk hξ)
  have he := cpx.hasFDerivAt.comp_hasDerivAt 0 ht
  rw [h.unique he]
  simp only [ξ, zero_smul, add_zero, add_smul, Finset.smul_sum, smul_add,
    smul_smul, Finset.sum_add_distrib, mul_comm (u _)]
  rw [Finset.sum_comm, add_comm]

private lemma sub_shift (D D₀ : DiffOp) (u : V 4)
    (hd : DifferentiableAt ℝ D.top z)
    (ha : D.a = D₀.a)
    (hb : ∀ i, D.b i z.1 = D₀.b i z.1 + ∑ j, u j • (D.a i j z.1 + D.a j i z.1)) :
    D.sub z = D₀.sub z - Complex.I • fderiv ℝ D.top z (0, u) := by
  rw [freq_der D u hd]
  have e : D.divA = D₀.divA := by unfold DiffOp.divA; rw [ha]
  simp only [DiffOp.sub, hb, e, ← smul_sub, ← map_sub, ← Finset.sum_sub_distrib,
    sub_sub]

private def grad (Ω : Weight) (x : V 4) : V 4 :=
  fun i => (rad x)⁻¹ * Ω.omega x i

private lemma weight_der {Ω : Weight} (h : Ω.Proper) (hx : z.1 ≠ 0) (p : Phase → ℝ) :
    fderiv ℝ (Ω.val ∘ Prod.fst) z (hamVF p z) =
      Ω z.1 * fderiv ℝ p z (0, grad Ω z.1) := by
  have e (u : V 4) : (0, u) = ∑ i, u i • ((0, Pi.single i 1) : Phase) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun i => ?_)
    simp [Prod.snd_sum, Pi.single_apply]
  rw [hamVF_sum, e (grad Ω z.1), map_sum, map_sum, Finset.mul_sum,
    fderiv_comp z ((h.smooth_val hx).differentiableAt (by decide)) differentiableAt_fst,
    fderiv_fst]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_smul, map_smul, map_smul]
  change pξ i p z * pd i Ω.val z.1 - px i p z * fderiv ℝ Ω.val z.1 0 =
    Ω z.1 * (grad Ω z.1 i * pξ i p z)
  have he : pd i Ω.val z.1 = (rad z.1)⁻¹ * (Ω z.1 * Ω.omega z.1 i) :=
    (eq_inv_mul_iff_mul_eq₀ (rad_pos_iff.mpr hx).ne').mpr (h.rpd_val i hx)
  rw [map_zero, grad, he]
  ring

open Render.High.Page

variable {Q : Pattern} {c : Config}

private lemma b_shift (Q : Pattern) (hx : z.1 ∈ box c.w) :
    let D := (panel Q.body 0).diff c
    let D₀ := (basePage Q.d 0).diff c
    ∀ i, D.b i z.1 = D₀.b i z.1 +
      ∑ j, grad Q.Ω z.1 j • (D.a i j z.1 + D.a j i z.1) := by
  let P := panel Q.body 0
  let F := basePage Q.d 0
  have ea : P.coeffA = F.coeffA := rfl
  have eb (x : V 4) (i : Slot) : P.coeffB x i = F.coeffB x i +
      ∑ j, Q.Ω.omega x j • (P.coeffA x i j + P.coeffA x j i) := rfl
  change ∀ i, (P.diff c).b i z.1 = (F.diff c).b i z.1 +
    ∑ j, grad Q.Ω z.1 j • ((P.diff c).a i j z.1 + (P.diff c).a j i z.1)
  intro i
  simp only [Page.diff, box_wrap hx, eb, ea]
  rw [smul_add, add_right_comm, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [grad, ← smul_add, smul_smul, smul_smul]
  congr 1
  ring

variable [Gravity.API] {k : ℕ} {d : Mode} {P : Hy Pattern} {i : Hy ℤ}

lemma ImageOf.insured (h : ImageOf d k P i Q) {a C : ℝ}
    (hd : WDZ.HamiltonBound Q.Ω.val a C k Q.g) :
    Insured (panel Q.body 0) k a C Q.Ω.val := by
  have hm : (panel Q.body 0).met = Q.g := add_zero _
  refine ⟨fun x _ => Q.Ω.pos x, ?_, by rwa [hm]⟩
  intro c z hs hx hz hp
  have h₀ := (Chart.mem_around.mp hx).1
  obtain ⟨_, hg, hb, _⟩ := (body_drop
    (show 1 ≤ baseReg d k by unfold baseReg; split <;> omega)).mem h.reg
  have hf : ((basePage Q.d 0).model c).Flux :=
    Page.flux (fun x hx => Fiber.valid (h.good x hx).toLorentz (h.pos hx))
      (CdBall.isCd hg) (CdBall.isCd hb) c
  have he := continuousAt_snd.eventually_ne hz
  exact conjugated (W := Q.Ω.val ∘ Prod.fst) (0, grad Q.Ω z.1)
    hs hz hp (.of_forall hf.hermTop) (he.mono hf.hermV)
    (he.mono hf.product) (hf.hermSub z)
    (sub_shift _ _ _ ((hs.top.cd hz).differentiableAt (by simp)) rfl (b_shift Q hx))
    (((h.proper.smooth_val h₀).differentiableAt (by decide)).comp z differentiableAt_fst)
    (weight_der h.proper h₀ _)

lemma Lineup.roster [SpaceHAPI] [SlantAPI] (h : Lineup d k P) :
    Roster k (album d k P) :=
  h.roster_of fun hq => hq.insured

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine
