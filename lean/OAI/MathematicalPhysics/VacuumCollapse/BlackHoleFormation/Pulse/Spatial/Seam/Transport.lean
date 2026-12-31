module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Code
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle.Physical
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.WingBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Support
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.SeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAction
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import Mathlib.Analysis.Calculus.Deriv.Inv
import all Mathlib.Basic.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy.PhysicalCoords
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz.Identities

/-!
# Changing AP gauge on a cylinder

After encoding a solution as a `CodeField`, `transport` by a coordinate
map and spin gauge; this preserves the exterior equations.
A `Shoot` pins down the radial column (and some initial data).
This is enough to recover the full AP-gauge conditions `Adapted`, via
the torsion equation.
So we can decode and get an AP solution, provided nondegenerate.
See `Shoot.region`, `Region.works`. The physical metric pullback identity
`Shoot.metric` is automatic by tracking the coframe.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam

set_option autoImplicit false

noncomputable section

open scoped AP.CR AP.Reg

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open AP hiding Pt
open AP.Bundle

/-! ## Transport between spatial gauges -/

@[expose] public section Transport

abbrev CodeField := Pt → Code

def sizeV (p : Pt) := Real.exp p.t
def mass (p : Pt) := Real.exp (-p.t)
def ratio (p q : Pt) := Real.exp (q.t - p.t)

lemma sizeV_ne (p) : sizeV p ≠ 0 := Real.exp_ne_zero _
lemma mass_ne (p) : mass p ≠ 0 := Real.exp_ne_zero _
lemma ratio_ne (p q) : ratio p q ≠ 0 := Real.exp_ne_zero _

lemma mass_eq (p) : mass p = (sizeV p)⁻¹ := Real.exp_neg _

lemma sizeV_ratio (p q) : sizeV p * ratio p q = sizeV q := by
  rw [sizeV, ratio, ← Real.exp_add, add_sub_cancel, sizeV]

lemma mass_ratio (p q) : mass p * (ratio p q)⁻¹ = mass q := by
  rw [mass_eq, mass_eq, ← mul_inv, sizeV_ratio]

attribute [ap_reg] ContDiffAt.exp

breg cd_mass [Pt] : mass := by intros; unfold mass; ap_reg
breg cd_ratio [Pt, Pt] : ratio := by intros; unfold ratio; ap_reg

variable (f : CodeField)

/-- De-normalized fields. -/
def rawA (p : Pt) : MatForm := (f p).1.1
def rawN (p : Pt) : MatForm := sizeV p • (f p).1.2
def rawW (p : Pt) : W := mass p ^ 2 • (f p).2

def Vacuum (p : Pt) : Prop :=
  VacAt (rawA f) (rawN f) (rawW f) p

variable {f} {p : Pt}

lemma Vacuum.congr (h : Vacuum f p) {f' : CodeField} (e : f' =ᶠ[𝓝 p] f) :
    Vacuum f' p := by
  apply VacAt.congr h
  · filter_upwards [e] with q hq
    simp only [rawA, hq]
  · filter_upwards [e] with q hq
    simp only [rawN, hq]
  · simp only [rawW, e.self_of_nhds]

def actA (g dg a : M2) := (g * a.cj - dg) * g.adj
def actN (g n : M2) := -(g * n.cj * g.star)
def actW (g : M2) (w : W) := W.pull g.adj (W.bar w)

/-- Kernel for normalized form transport; L, J are the differentials
of the coordinate map and gauge. -/
def carry (r : ℝ) (g : M2) (L : Pt →L[ℝ] Pt) (J : MatForm) (z : Forms) : Forms :=
  let c := (M2.mulL g).comp M2.cjL
  ((M2.mulL.flip g.adj).comp (c.comp (z.1.comp L) - J),
   r • -((M2.mulL.flip g.star).comp (c.comp (z.2.comp L))))

breg cd_actN [M2, M2] : actN := by intros; unfold actN; ap_reg
breg cd_actW [M2, W] : actW := by intros; unfold actW; ap_reg
breg cd_carry [ℝ, M2, Pt →L[ℝ] Pt, MatForm, Forms] : carry := by
  intros; unfold carry; ap_reg

lemma actN_smul (g : M2) (r : ℝ) (n : M2) : actN g (r • n) = r • actN g n := by
  have hc : (r • n).cj = r • n.cj := M2.cjL.map_smul _ _
  rw [actN, hc, mul_smul_comm, smul_mul_assoc, ← smul_neg, actN]

lemma actW_smul (g : M2) (r : ℝ) (w : W) : actW g (r • w) = r • actW g w := by
  have hc : W.bar (r • w) = r • W.bar w :=
    funext fun j => Complex.conjCLE.map_smul r (w j)
  rw [actW, hc, W.pull_smul, actW]

variable (f) (φ : Pt → Pt) (G : Pt → M2)

def transport (p : Pt) : Code :=
  let r := ratio p (φ p)
  let g := G p
  let z := f (φ p)
  (carry r g (fderiv ℝ φ p) (fderiv ℝ G p) z.1, r⁻¹ ^ 2 • actW g z.2)

lemma transport_A (p d) :
    (transport f φ G p).1.1 d =
      actA (G p) (fderiv ℝ G p d) ((f (φ p)).1.1 (fderiv ℝ φ p d)) := rfl

lemma transport_N (p d) :
    (transport f φ G p).1.2 d =
      ratio p (φ p) • actN (G p) ((f (φ p)).1.2 (fderiv ℝ φ p d)) := rfl

lemma transport_W (p) :
    (transport f φ G p).2 =
      (ratio p (φ p))⁻¹ ^ 2 • actW (G p) (f (φ p)).2 := rfl

lemma rawN_transport (p d) :
    rawN (transport f φ G) p d = actN (G p) (rawN f (φ p) (fderiv ℝ φ p d)) := by
  simp only [rawN, smul_apply, transport_N, actN_smul,
    smul_smul, sizeV_ratio]

lemma rawW_transport (p) :
    rawW (transport f φ G) p = actW (G p) (rawW f (φ p)) := by
  rw [rawW, rawW, transport_W, smul_smul, ← mul_pow, mass_ratio, actW_smul]

variable {f φ G}

lemma Vacuum.transport (h : Vacuum f (φ p))
    (hφ : ContDiffAt ℝ 2 φ p) (hG : ContDiffAt ℝ 2 G p)
    (hd : ∀ᶠ q in 𝓝 p, (G q).det = 1) :
    Vacuum (transport f φ G) p := by
  apply ((VacAt.pullback hφ h).conjugate.gauge hG hd).congr
  · exact Eventually.of_forall fun _ => rfl
  · exact Eventually.of_forall fun q => ContinuousLinearMap.ext (rawN_transport f φ G q)
  · exact rawW_transport f φ G p

lemma cd_transport (hφ : ContDiffAt ℝ ∞ φ p) (hG : ContDiffAt ℝ ∞ G p)
    (hf : ContDiffAt ℝ ∞ f (φ p)) :
    ContDiffAt ℝ ∞ (transport f φ G) p := by
  unfold transport
  ap_reg
  exact ratio_ne _ _

end Transport

/-! ## Coordinate derivative to raw AP -/

@[expose] public section Coord

lemma size_mass (p) : sizeV p * mass p = 1 := by
  rw [mass_eq]
  exact mul_inv_cancel₀ (sizeV_ne p)

@[ap_reg] alias cd_ap := contDiffAt_ap

variable (p : Pt)

lemma ap_w : p.ap.w = p.x * mass p := rfl

lemma ap_w_ne (h : p.x ≠ 0) : p.ap.w ≠ 0 := mul_ne_zero h (mass_ne _)

lemma ap_deriv (d : Pt) :
    fderiv ℝ Pt.ap p d = ((sizeV p * d.t, mass p * (d.x - p.x * d.t)), d.q) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) p
  have ht := hi.fst.fst
  have h := (ht.exp.prodMk (hi.fst.snd.mul ht.neg.exp)).prodMk hi.snd
  rw [show fderiv ℝ Pt.ap p = _ from h.fderiv]
  unfold sizeV mass Pt.t Pt.x
  apring

end Coord

/-! ## Equivariant changes on a strip -/

@[expose] public section Change

def atX (p : Pt) (x : ℝ) : Pt := ((p.t, x), p.q)

/-- An open union of radial segments from x=1. -/
structure Strip (U : Set Pt) : Prop where
  isOpen : IsOpen U
  valid {p} : p ∈ U → Valid p.x p.q
  swing_mem {c : ℂ} {p} : p ∈ U → c ≠ 0 → swing c p ∈ U
  atX_mem {p} {x} : p ∈ U → x ∈ Set.uIcc 1 p.x → atX p x ∈ U

/-- A cylinder field in AP gauge. No determinant condition. -/
structure OnShell (f : CodeField) (p : Pt) : Prop where
  valid : Valid p.x p.q
  cd : ContDiffAt ℝ ∞ f p
  vac : Vacuum f p
  turns {c : ℂ} : c ≠ 0 → Turns c (f p) (f (swing c p))
  adapted : Adapted p.x p.q (f p).1

/-- Smooth, equivariant SL(2,ℂ) gauge change. -/
structure Change (U : Set Pt) (f : CodeField) (φ : Pt → Pt) (G : Pt → M2) : Prop
    extends Strip U where
  past {p} : p ∈ U → OnShell f (φ p)
  cdφ {p} : p ∈ U → ContDiffAt ℝ ∞ φ p
  cdG {p} : p ∈ U → ContDiffAt ℝ ∞ G p
  det {p} : p ∈ U → (G p).det = 1
  turnφ {p c} : p ∈ U → c ≠ 0 → φ (swing c p) = swing c (φ p)
  turnG {p c} : p ∈ U → c ≠ 0 → G (swing c p) = Weight.twist (rot c) (G p)

/-- Gauge fixing conditions that can be verified directly from shooting. -/
structure Shoot (U : Set Pt) (f : CodeField) (φ : Pt → Pt) (G : Pt → M2) : Prop
    extends Change U f φ G where
  radialA {p} : p ∈ U → (transport f φ G p).1.1 dw = 0
  radialN {p} : p ∈ U → (transport f φ G p).1.2 dw = radialN p.x
  initial {p} : p ∈ U → p.x = 1 →
    ∀ d : Pt, d.x = 0 → ((transport f φ G p).1.2 d).a = d.t

lemma atX_self (p) : atX p p.x = p := rfl

lemma atX_deriv (p x) : HasDerivAt (atX p) dw x :=
  ((hasDerivAt_const x p.t).prodMk (hasDerivAt_id x)).prodMk (hasDerivAt_const x p.q)

breg cd_atX [Pt, ℝ] : atX := by intros; unfold atX; ap_reg

lemma deriv_mat {a b c d : ℝ → ℂ} {t : ℝ} {v w y z : ℂ}
    (ha : HasDerivAt a v t) (hb : HasDerivAt b w t) (hc : HasDerivAt c y t)
    (hd : HasDerivAt d z t) :
    HasDerivAt (fun t => mat (a t) (b t) (c t) (d t)) (mat v w y z) t :=
  (ha.prodMk hb).prodMk (hc.prodMk hd)

lemma two_le_infty : 2 ≤ ∞ := WithTop.coe_le_coe.mpr le_top

end Change

section
variable {U : Set Pt} {f : CodeField} {φ : Pt → Pt} {G : Pt → M2}
  {p : Pt} {c : ℂ}

namespace Change

open AP.Bundle.Weight
variable (s : Change U f φ G) (hp : p ∈ U)

include s hp

lemma cd : ContDiffAt ℝ ∞ (transport f φ G) p :=
  cd_transport (s.cdφ hp) (s.cdG hp) (s.past hp).cd

lemma vac : Vacuum (transport f φ G) p :=
  (s.past hp).vac.transport ((s.cdφ hp).of_le two_le_infty) ((s.cdG hp).of_le two_le_infty)
    (eventually_of_mem (s.isOpen.mem_nhds hp) (fun _ => s.det))

lemma d_turn (hc : c ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] E)
    {k : Pt → E} (hk : ∀ q ∈ U, ContDiffAt ℝ ∞ k q)
    (ht : ∀ q ∈ U, k (swing c q) = L (k q)) (d) :
    fderiv ℝ k (swing c p) (swing c d) = L (fderiv ℝ k p d) := by
  have hd (q) (hq : q ∈ U) := ((hk q hq).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hd _ (s.swing_mem hp hc)).comp p (swingL c).hasFDerivAt
  have h₂ := L.hasFDerivAt.comp p (hd p hp)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (eventually_of_mem (s.isOpen.mem_nhds hp) ht))
  exact DFunLike.congr_fun he d

lemma dφ_turn (hc : c ≠ 0) (d) :
    fderiv ℝ φ (swing c p) (swing c d) = swing c (fderiv ℝ φ p d) :=
  s.d_turn hp hc (swingL c) (fun _ => s.cdφ) (fun _ h => s.turnφ h hc) _

lemma dG_turn (hc : c ≠ 0) (d) :
    fderiv ℝ G (swing c p) (swing c d) = twist (rot c) (fderiv ℝ G p d) :=
  s.d_turn hp hc (twistL (rot c)) (fun _ => s.cdG) (fun _ h => s.turnG h hc) _

lemma turns (hc : c ≠ 0) : Turns c (transport f φ G p) (transport f φ G (swing c p)) := by
  have hr : ratio (swing c p) (swing c (φ p)) = ratio p (φ p) := rfl
  have h := (s.past hp).turns hc
  have hu := rot_unit hc
  constructor
  · intro d
    rw [transport_A, transport_A, s.dφ_turn hp hc, s.dG_turn hp hc, s.turnG hp hc,
      s.turnφ hp hc, h.A]
    unfold actA
    rw [act_cj, twist_act _ _ hu, twist_adj, ← twist_sub, twist_twist _ _ hu]
  · intro d
    rw [transport_N, transport_N, s.dφ_turn hp hc, s.turnG hp hc, s.turnφ hp hc,
      hr, h.N]
    unfold actN
    rw [twist_conj_star _ _ hu, ← act_neg]
    exact ((actL _).map_smul _ _).symm
  · rw [transport_W, transport_W, s.turnG hp hc, s.turnφ hp hc, hr, h.W]
    unfold actW
    rw [twist_weyl _ hu]
    exact ((weylL _).map_smul _ _).symm
where
  twist_sub (r x y) : twist r (x - y) = twist r x - twist r y := (twistL r).map_sub _ _
  act_neg (r x) : act r (-x) = -act r x := (actL r).map_neg _

lemma vertical_derivs (c : ℂ) :
    fderiv ℝ φ p (vertical p c) = vertical (φ p) c ∧
    fderiv ℝ G p (vertical p c) = vert c * G p - G p * (vert c).cj := by
  constructor
  · exact vertical_deriv ((s.cdφ hp).differentiableAt (by simp)) (fun _ => s.turnφ hp)
      ((hasDerivAt_const ..).prodMk ((deriv_vertLine c).smul_const _))
  · refine vertical_deriv ((s.cdG hp).differentiableAt (by simp)) (fun _ => s.turnG hp) ?_
    rw [twist_vert, show -(c - conj c) = conj (c - conj c) by apring]
    have hr := vertLine_rot c
    have hc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt _ hr
    exact deriv_mat (hr.mul_const _) (hasDerivAt_const ..) (hasDerivAt_const ..) (hc.mul_const _)

lemma vertical_A (c : ℂ) :
    (transport f φ G p).1.1 (vertical p c) = -vert c := by
  have ht : (f (φ p)).1.1 (vertical (φ p) c) = -vert c :=
    (s.past hp).adapted.vertA c
  obtain ⟨hφ, hG⟩ := s.vertical_derivs hp c
  rw [transport_A, hφ, hG, ht]
  apring [s.det hp]

lemma vertical_N (c : ℂ) :
    (transport f φ G p).1.2 (vertical p c) = 0 := by
  have ht : (f (φ p)).1.2 (vertical (φ p) c) = 0 :=
    (s.past hp).adapted.vertN c
  rw [transport_N, (s.vertical_derivs hp c).1, ht]
  have hz (g) : actN g 0 = 0 := by apring
  rw [hz, smul_zero]

end Change

end

/-! ## Propagation of the remaining gauge condition by torsion

The radial rows of the pulled connection and coframe imply that
the 00 entry of the coframe is radially constant.
-/

section Torsion

public lemma const_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {g : ℝ → E}
    (h : ∀ x ∈ Set.uIcc a b, HasDerivAt g 0 x) : g b = g a := by
  have c : Convex ℝ (Set.uIcc a b) := convex_Icc _ _
  have he := c.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : E)) (fun x hx => (h x hx).hasDerivWithinAt)
    (C := 0) (fun _ _ => by simp) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using he

variable {f : CodeField} {p : Pt}

lemma Vacuum.trace (h : Vacuum f p) (d) : ((f p).1.1 d).tr = 0 :=
  VacAt.trace h d

lemma Vacuum.herm (h : Vacuum f p) (d) : ((f p).1.2 d).star = (f p).1.2 d := by
  apply smul_right_injective _ (sizeV_ne p)
  exact (M2.starL.map_smul _ _).symm.trans (VacAt.herm h d)

def topAt (d : Pt) : MatForm →L[ℝ] ℂ :=
  M2.aL.comp (ContinuousLinearMap.apply ℝ M2 d)

section
attribute [local irreducible] rawA rawN

lemma top_torsion (h : Vacuum f p)
    (ha : rawA f p dw = 0)
    (hn : ∀ᶠ q in 𝓝 p, rawN f q dw = sizeV q • radialN q.x)
    (d) :
    topAt d (fderiv ℝ (rawN f) p dw) = 0 := by
  have hd := (topAt dw).hasFDerivAt.comp p (VacAt.solder h).hasFDerivAt
  have he : (topAt dw) ∘ rawN f =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hn] with q hq
    change (rawN f q dw).a = 0
    rw [hq]
    apring
  have hz : topAt dw (fderiv ℝ (rawN f) p d) = 0 :=
    DFunLike.congr_fun ((hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const _ _)) d
  have ht := VacAt.torsion h dw d
  rw [ha, hn.self_of_nhds] at ht
  apring [hz, ht]

end

namespace Shoot

attribute [local irreducible] transport

variable {U : Set Pt} {φ : Pt → Pt} {G : Pt → M2} (s : Shoot U f φ G) (hp : p ∈ U)

local notation "F'" => transport f φ G

include s hp

lemma top_base (base : p.x = 1) (d : Pt) : ((F' p).1.2 d).a = d.t := by
  let d' := d - d.x • dw
  have hx : d'.x = 0 := by apring
  have h := s.initial hp base d' hx
  dsimp only [d'] at h
  rw [map_sub, map_smul, s.radialN hp] at h
  apring [h]

lemma top (d : Pt) : ((F' p).1.2 d).a = d.t := by
  let g := topAt d ∘ rawN F' ∘ atX p
  have hn {q} (hq : q ∈ U) : rawN F' q dw = sizeV q • Seam.radialN q.x := by
    rw [rawN, smul_apply, s.radialN hq]
  have ht : g p.x = g 1 := by
    apply const_interval
    intro x hx
    have hq := s.atX_mem hp hx
    have hv := s.toChange.vac hq
    rw [← top_torsion hv (s.radialA hq)
      (eventually_of_mem (s.isOpen.mem_nhds hq) (fun _ => hn)) d]
    exact (topAt d).hasFDerivAt.comp_hasDerivAt _
      ((VacAt.solder hv).hasFDerivAt.comp_hasDerivAt _ (atX_deriv p x))
  refine Eq.trans ?_ (s.top_base (s.atX_mem hp Set.left_mem_uIcc) rfl d)
  exact smul_right_injective _ (sizeV_ne p) ht

lemma onShell : OnShell F' p where
  valid := s.valid hp
  cd := s.toChange.cd hp
  vac := s.toChange.vac hp
  turns := s.toChange.turns hp
  adapted := {
    trace := (s.toChange.vac hp).trace
    herm := (s.toChange.vac hp).herm
    top := s.top hp
    radA := s.radialA hp
    radN := s.radialN hp
    vertA := s.toChange.vertical_A hp
    vertN := s.toChange.vertical_N hp
  }

end Shoot

end Torsion

/-! ## Cylinder normalization and the exterior equations -/

section Normalization

/-- A raw AP solution in cylinder code. -/
@[expose] public def coded (s : Raw) : CodeField := fun p => code p.x p.q (cyl s p)

variable (s : Raw) (p : Pt)

public lemma cyl_eq : cyl s p = (s p.ap).zoom (sizeV p) := rfl

section

attribute [local irreducible] sizeV mass zForm aForm

lemma rawA_coded : rawA (coded s) p = Bundle.pull Pt.ap (conn s) p := by
  refine ContinuousLinearMap.ext fun d => ?_
  change (code p.x p.q (cyl s p)).1.1 d = conn s p.ap (fderiv ℝ Pt.ap p d)
  rw [cyl_eq, ap_deriv]
  apring

lemma rawN_coded (hx : p.x ≠ 0) :
    rawN (coded s) p = Bundle.pull Pt.ap (coframe 1 s) p := by
  refine ContinuousLinearMap.ext fun d => ?_
  change sizeV p • (code p.x p.q (cyl s p)).1.2 d = coframe 1 s p.ap (fderiv ℝ Pt.ap p d)
  rw [coframe_apply 1 s (ap_w_ne p hx), cyl_eq, ap_deriv]
  unfold zf xf
  rw [ap_w, mass_eq, mul_inv, inv_inv]
  apring [mul_inv_cancel₀ hx, mul_inv_cancel₀ (sizeV_ne p),
    Complex.ofReal_inv (sizeV p)]

lemma rawW_coded : rawW (coded s) p = spinorW s p.ap := by
  funext j
  change mass p ^ 2 • weigh p.x (cyl s p).psi j = _
  rw [cyl_eq, mass_eq, weigh]
  unfold spinorW
  rw [ap_w, mass_eq]
  let v : ℂ := sizeV p
  change (sizeV p)⁻¹ ^ 2 • ((p.x : ℂ) ^ (j.val + 1) *
    (v ^ (1 - (j.val : ℤ)) * (s p.ap).psi j)) = _
  rw [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_inv, mul_pow, Nat.add_comm 1]
  have hv : v ≠ 0 := Complex.ofReal_ne_zero.mpr (sizeV_ne p)
  have e : v⁻¹ ^ 2 * v ^ (1 - (j.val : ℤ)) = v⁻¹ ^ (j.val + 1) := by
    rw [inv_pow, ← zpow_ofNat, ← zpow_neg, ← zpow_add₀ hv, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega
  rw [mul_left_comm, ← mul_assoc _ _ ((s p.ap).psi j), e, mul_assoc]

end

lemma pull_unpull (A : Bundle.OneForm AP.Pt) {q : AP.Pt} (hq : 0 < q.v) :
    Bundle.pull fromAP (Bundle.pull Pt.ap A) q = A q := by
  have he : Pt.ap ∘ fromAP =ᶠ[𝓝 q] id := by
    filter_upwards [continuous_fst.fst.continuousAt.eventually (lt_mem_nhds hq)] with z hz
    exact ap_fromAP hz
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q ((contDiffAt_ap _).differentiableAt one_ne_zero)
      ((contDiffAt_fromAP hq).differentiableAt one_ne_zero), fderiv_id] at hd
  change ((A (fromAP q).ap).comp _).comp _ = _
  rw [ContinuousLinearMap.comp_assoc, hd, ap_fromAP hq]
  rfl

lemma vac_pull_iff (A T : Bundle.OneForm AP.Pt) (W : AP.Pt → Bundle.W) :
    VacAt (Bundle.pull Pt.ap A) (Bundle.pull Pt.ap T) (W ∘ Pt.ap) p ↔ VacAt A T W p.ap := by
  refine ⟨fun h => ?_, fun h => h.pullback (contDiffAt_ap p)⟩
  have hb := p.ap_v_pos
  have hv : ∀ᶠ q in 𝓝 p.ap, 0 < q.v :=
    continuous_fst.fst.continuousAt.eventually (lt_mem_nhds hb)
  rw [← fromAP_ap p] at h
  apply (h.pullback (contDiffAt_fromAP hb)).congr
  · exact hv.mono fun _ hq => (pull_unpull A hq).symm
  · exact hv.mono fun _ hq => (pull_unpull T hq).symm
  · simp only [Function.comp_apply, fromAP_ap]

variable {s p}

lemma coded_vacuum_iff (h : Valid p.x p.q)
    (hs : ContDiffAt ℝ ∞ s p.ap) (he : AP.EquivAt s p.ap) :
    Vacuum (coded s) p ↔ (∀ i j, AP.F 1 1 s p.ap i j = 0) := by
  rw [← vac_iff (p := p.ap) (l := 1) h.u (ap_w_ne p h.x) contDiffAt_const
    (hs.of_le (by simp)) (fun _ _ => rfl) he, ← vac_pull_iff]
  have hA : rawA (coded s) =ᶠ[𝓝 p] Bundle.pull Pt.ap (conn s) :=
    Eventually.of_forall (rawA_coded s)
  have hN : rawN (coded s) =ᶠ[𝓝 p] Bundle.pull Pt.ap (coframe 1 s) :=
    (continuous_fst.snd.continuousAt.eventually_ne h.x).mono fun q => rawN_coded s q
  exact ⟨fun hv => VacAt.congr hv hA.symm hN.symm (rawW_coded s p).symm,
    fun hv => hv.congr hA hN (rawW_coded s p)⟩

end Normalization

/-! ## Realizing code fields as AP solutions -/

@[expose] public section Realize

/-- Uncode in AP coordinates. -/
def realize (f : CodeField) : Raw := fun q =>
  let p := fromAP q
  (uncode p.x p.q (f p)).zoom (mass p)

breg cd_zoom [ℝ, State] : State.zoom if (fun r _ => r ≠ 0) := by
  intro _ _ _ n x r s hr hs h
  have hz := State.contDiffAt_zoom (p := (r x, s x)) (n := n) h
  exact hz.comp x (f := fun y => (r y, s y)) (hr.prodMk hs)

attribute [local ap_reg] contDiffAt_fromAP

variable {p : Pt} {s : Raw} {f : CodeField} {c : ℂ}

lemma cyl_unzoom (s p) : (cyl s p).zoom (mass p) = s p.ap := by
  rw [cyl_eq, ← State.zoom_mul, mul_comm, size_mass, State.zoom_one]

lemma cyl_realize (f p) : cyl (realize f) p = uncode p.x p.q (f p) := by
  simp only [cyl_eq, realize, fromAP_ap, ← State.zoom_mul, size_mass, State.zoom_one]

lemma swing_ap (c p) : (swing c p).ap = p.ap.turn c := rfl

lemma cyl_turn (hc : c ≠ 0) (he : EquivAt s p.ap) :
    cyl s (swing c p) = (cyl s p).turn c := by
  rw [cyl_eq, swing_ap, he c hc, State.turn_zoom]
  rfl

lemma det_cyl (s p) :
    det p.x (cyl s p).conn = (s p.ap).det p.ap.w := by
  change (cyl s p).det p.x = _
  rw [cyl_eq, State.zoom_det (sizeV_ne p), ap_w, mass_eq, mul_comm]

lemma onShell_coded (hv : Valid p.x p.q)
    (hs : ContDiffAt ℝ ∞ s p.ap) (he : EquivAt s p.ap)
    (hf : FullAt 1 1 s p.ap) :
    OnShell (coded s) p where
  valid := hv
  cd := by
    have hc := contDiffAt_cyl hs
    unfold coded
    ap_reg
    exact hv
  vac := (coded_vacuum_iff hv hs he).mpr hf.curv
  turns hc := by
    unfold coded
    rw [cyl_turn hc he]
    exact turns_code hc _ _ _
  adapted := adapted_encode _ hv.u _

lemma onShell_of_works {P : Pt → Prop} (h : Works P s)
    (hp : P p) (hv : Valid p.x p.q) :
    OnShell (coded s) p :=
  onShell_coded hv (h.cd p hp).self_of_nhds (h.equiv p hp) (h.full p hp)

lemma OnShell.coded_realize (h : OnShell f p) : coded (realize f) p = f p := by
  rw [coded, cyl_realize, code_uncode h.valid h.adapted]

lemma OnShell.cd_realize (h : OnShell f p) :
    ContDiffAt ℝ ∞ (realize f) p.ap := by
  have h' : OnShell f (fromAP p.ap) := by simpa using h
  have hc := h'.cd
  unfold realize
  ap_reg
  · exact p.ap_v_pos
  · exact h'.valid
  · exact mass_ne _

lemma equiv_of_turns (hv : Valid p.x p.q)
    (ht : ∀ c : ℂ, c ≠ 0 → Turns c (coded s p) (coded s (swing c p))) :
    EquivAt s p.ap := by
  intro c hc
  have he : cyl s (swing c p) = (cyl s p).turn c := turn_of_code hc hv (ht c hc)
  rw [← swing_ap, ← cyl_unzoom s (swing c p), he, State.turn_zoom]
  exact congrArg _ (cyl_unzoom s p)

structure Region (U : Set Pt) (f : CodeField) : Prop extends Strip U where
  shell {p : Pt} : p ∈ U → OnShell f p

namespace Region

variable {U : Set Pt} (r : Region U f) (hp : p ∈ U)
include r hp

lemma equiv : EquivAt (realize f) p.ap := by
  apply equiv_of_turns (r.valid hp)
  intro c hc
  rw [(r.shell hp).coded_realize, (r.shell (r.swing_mem hp hc)).coded_realize]
  exact (r.shell hp).turns hc

lemma flat : F 1 1 (realize f) p.ap = 0 := by
  have h := r.shell hp
  have hv : Vacuum (coded (realize f)) p := by
    apply h.vac.congr
    filter_upwards [r.isOpen.mem_nhds hp] with q hq
    exact (r.shell hq).coded_realize
  funext i j
  exact (coded_vacuum_iff h.valid h.cd_realize (r.equiv hp)).mp hv i j

lemma neighborhood : ∀ᶠ q in 𝓝 p.ap, q ∈ Pt.ap '' U := by
  have h : ∀ᶠ q in 𝓝 p.ap, fromAP q ∈ U :=
    (continuousAt_fromAP p.ap_v_pos).eventually (r.isOpen.mem_nhds (by simpa using hp))
  have h' : ∀ᶠ q in 𝓝 p.ap, 0 < q.v :=
    continuous_fst.fst.continuousAt.eventually (lt_mem_nhds p.ap_v_pos)
  exact (h'.and h).mono (fun _ => mem_ap.mpr)

lemma full (hd : 0 < det p.x (decode p.x p.q (f p).1)) :
    FullAt 1 1 (realize f) p.ap := by
  have h := r.shell hp
  apply Syz.fullAt_of_F_zero (ap_w_ne p h.valid.x) (r.equiv hp) (fun _ _ => rfl)
    (h.cd_realize.of_le two_le_infty) contDiffAt_const
  · refine ⟨one_pos, ?_⟩
    rw [← det_cyl, cyl_realize]
    exact hd
  · filter_upwards [r.neighborhood hp]
    rintro _ ⟨q, hq, rfl⟩
    exact r.flat hq

lemma det_swing (hc : c ≠ 0) :
    det p.x (decode p.x (c • p.q) (f (swing c p)).1) =
      det p.x (decode p.x p.q (f p).1) := by
  have he := cyl_turn hc (r.equiv hp)
  rw [cyl_realize, cyl_realize] at he
  change det p.x (uncode (swing c p).x (swing c p).q (f (swing c p))).conn = _
  rw [he, State.turn_conn, det_turn hc]
  rfl

omit hp

lemma works {P : Pt → Prop} (h : ∀ p, P p → p ∈ U)
    (hd : ∀ p, P p → 0 < det p.x (decode p.x p.q (f p).1)) :
    Works P (realize f) where
  cd p hp := by
    filter_upwards [r.neighborhood (h p hp)]
    rintro _ ⟨q, hq, rfl⟩
    exact (r.shell hq).cd_realize
  equiv p hp := r.equiv (h p hp)
  full p hp := r.full (h p hp) (hd p hp)

end Region

end Realize

/-! ## Exact metric matching after gauge change -/

section Metric
open SmoothBranching

/-- Lorentz form (on Hermitian matrices). -/
def lor (x y : M2) : ℝ := (x.det + y.det - (x + y).det).re

lemma lor_act {g : M2} (h : g.det = 1) (x y) :
    lor (actN g x) (actN g y) = lor x y := by
  have hdet (z) : (actN g z).det = conj z.det := by
    unfold actN
    rw [show ∀ x : M2, (-x).det = x.det from fun x => by apring,
      M2.det_mul, M2.det_mul, M2.star_det, M2.cj_det, h, map_one, one_mul, mul_one]
  have ha : actN g x + actN g y = actN g (x + y) := by
    simp only [actN, M2.cj_add, mul_add, add_mul, neg_add]
  rw [lor, lor, ha, hdet, hdet, hdet, ← map_add, ← map_sub, Complex.conj_re]

variable [PhysicalAPI] {s : Raw}

attribute [local irreducible] pair in
lemma metric_event {p : AP.Pt} (hu : p.u ≠ 0) (hw : p.w ≠ 0) (hlt : p.w < 2)
    (he : EquivAt s p) (d e) :
    bil (pg 1 s (event p)) (fderiv ℝ event p d) (fderiv ℝ event p e) =
      lor (coframe 1 s p d) (coframe 1 s p e) := by
  have hy (v) : yval 1 (fderiv ℝ event p v) = AP.Pt.v v := by
    unfold yval
    rw [one_mul]
    exact Complex.ofReal_injective (congrFun (Phy.vrow_fderiv_event hu hlt v) 0)
  have hy' (v) : yf 1 p v = AP.Pt.v v := by apring
  have h1 : (1 : AP.Pt → ℝ) p = 1 := rfl
  rw [pg, x_event hu hlt, cg_event hu hlt (fun _ _ => rfl) he, smul_bil, bil_gmat, h1,
    coframe_apply _ _ hw, coframe_apply _ _ hw]
  simp only [gval, hy, xval, zval, Phy.vrow_fderiv_event hu hlt, hy', zf, xf, form_apply]
  apring

variable {U : Set Pt} {f : CodeField} {φ : Pt → Pt} {G : Pt → M2} {p : Pt}

lemma fundamental_eq (hφ : DifferentiableAt ℝ φ p)
    (h : OnShell f (φ p)) (hw : (φ p).ap.w < 2)
    (he : ∀ c : ℂ, c ≠ 0 → coded s (swing c (φ p)) = f (swing c (φ p))) (d e) :
    fundamental s φ p d e =
      lor (rawN f (φ p) (fderiv ℝ φ p d)) (rawN f (φ p) (fderiv ℝ φ p e)) := by
  have he0 := he 1 one_ne_zero
  rw [swing, AP.Pt.turn_one] at he0
  have hs : EquivAt s (φ p).ap :=
    equiv_of_turns h.valid fun c hc => by rw [he0, he c hc]; exact h.turns hc
  have hu : (φ p).ap.u ≠ 0 := h.valid.u
  have hd := (cd_event hu).differentiableAt one_ne_zero
  have ha := (contDiffAt_ap (φ p)).differentiableAt one_ne_zero
  have hn : rawN f (φ p) = rawN (coded s) (φ p) := by rw [rawN, rawN, he0]
  change bil (pg 1 s (event (φ p).ap)) (fderiv ℝ ((event ∘ Pt.ap) ∘ φ) p d)
    (fderiv ℝ ((event ∘ Pt.ap) ∘ φ) p e) = _
  rw [fderiv_comp p (hd.comp _ ha) hφ, fderiv_comp _ hd ha, hn, rawN_coded _ _ h.valid.x]
  exact metric_event hu (ap_w_ne _ h.valid.x) hw hs _ _

public lemma Shoot.metric (h : Shoot U (coded s) φ G) (hp : p ∈ U)
    (hw : p.ap.w < 2) (hw' : (φ p).ap.w < 2)
    {s' : Raw}
    (he : ∀ c : ℂ, c ≠ 0 → s' (swing c p).ap =
      realize (transport (coded s) φ G) (swing c p).ap) :
    fundamental s' id p = fundamental s φ p := by
  have hf (c : ℂ) (hc : c ≠ 0) :
      coded s' (swing c p) = transport (coded s) φ G (swing c p) := by
    calc
      _ = coded (realize (transport (coded s) φ G)) (swing c p) := by
          rw [coded, coded, cyl, cyl, he c hc]
      _ = _ := (h.onShell (h.swing_mem hp hc)).coded_realize
  funext d e
  rw [fundamental_eq ((h.cdφ hp).differentiableAt (by simp)) (h.past hp) hw' (fun _ _ => rfl),
    fundamental_eq differentiableAt_id (h.onShell hp) hw hf, fderiv_id]
  simp only [id_eq, ContinuousLinearMap.id_apply]
  rw [rawN_transport, rawN_transport, lor_act (h.det hp)]

omit [PhysicalAPI] in
public lemma Shoot.region (h : Shoot U f φ G) : Region U (transport f φ G) :=
  ⟨h.toChange.toStrip, h.onShell⟩

end Metric

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam
