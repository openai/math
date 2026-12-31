module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Backend.LawSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.LawDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ForgetP
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrAxis
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Axis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Conormal coefficients for the far system

The algebraic formulas (`corr`; `spinSource`, `transSource`, `couple` in
the `Packet` namespace), and the construction of a `Law` (`Extensions.law`)
from smooth extended data. We verify the full analytic interface
(`Law.Good`) modulo boundary properties of the model. The Hadamard
lemma argument below is to get global smooth factorizations from
vanishing properties.

All of this is independent of the specific Kerr solution formulas. The
connection to actual solutions and the asymptotic calculation are done
separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Extensions.Matrix

set_option autoImplicit false
open scoped Matrix ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

noncomputable section
open SmoothBranching
open scoped SmoothBranching.PolyFamily

/-!
## Corrections in conormal form

In conormal derivatives, the Bianchi system differs from the model
`weylShape` system by smooth coefficients. The key to separating out
the singular radial coefficient is that we have a special identity
(`Aligned` below) for the radial covector dx in the frame, up to
a multiple of x times connection components.
-/

section
namespace BlackHoleFormation.Kerr.Far.Backend
open scoped SmoothBranching.VRing
open SmoothBranching.CEFE

variable (n : V 3) (r d : ℝ)

@[expose] public section

def τ : V 4 := e4 0

def ξ : V 4 := tx 0 (-n)

-- think n = ang(z), r = x(z), d = (2-r)⁻¹
-- om = (eᵢ × n) · dn

def om (i : Fin 3) : V 4 := tx 0 (d • cross (e3 i) n)

def adj : Conn := fun j => (0, 0, 0, rot (fun i => om n d i j))

def scale (a : Conn) : V 4 := fun j => (a j).lam

/-- Alignment of the scale tractor in the given frame, in terms of the
connection scale one-form. -/
def Aligned (F : Mat 4 4) (a : Conn) : Prop :=
  ξ n ᵥ* F = flat (b n) - (r ^ 2 / 2) • flat (l n) - r • (scale a ᵥ* F)

/-- Difference from shape coefficients when writing in twisted
conormal derivatives. Extended smoothly in all arguments. -/
def corr (F : Mat 4 4) (a : Conn) : Option Axis → EndSpin
  | some .time => C (τ ᵥ* F) - T n
  | some .radial => (r / 2) • (S n - P n) - C (scale a ᵥ* F)
  | some (.ang i) => C (om n d i ᵥ* F) - B i n
  | none => (contract F).comp (pot (a + adj n d)) - (2 * r) • P n

lemma τ_dot (v : V 4) : τ ⬝ᵥ v = v 0 := by simp [τ, e4]

lemma ξ_dot (v : V 4) : ξ n ⬝ᵥ v = -(n ⬝ᵥ sp v) := by
  rw [dot_eq, dotProduct, Fin.sum_univ_four]
  vring

lemma om_dot (i) (v : V 4) : om n d i ⬝ᵥ v = d * (n ⨯₃ sp v) i := by
  rw [cross_eq, dotProduct, Fin.sum_univ_four]
  unfold om e3
  fin_cases i <;> vring

end

private def components : Axis → V 4
  | .time => τ
  | .radial => r⁻¹ • ξ n
  | .ang i => om n d i

private lemma adj_eq (j y) :
    pot (adj n d) y j = ∑ i, components n r d i j • weylShape.spin.op i y := by
  rw [Axis.sum]
  simp only [pot_apply, Rep.op_time, Rep.op_radial, zero_apply,
    smul_zero, zero_add, Rep.op_ang, components]
  have h : (adj n d j).γ = ∑ i, om n d i j • rot (e3 i) := by
    rw [Fin.sum_univ_three]
    vring
  rw [h, map_sum, sum_apply, show (adj n d j).lam = 0 from rfl, mul_zero, zero_smul, sub_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_apply]; rfl

variable {n r}

private lemma corr_eq {F a} (hne : r ≠ 0) (h : Aligned n r F a) (i : Axis) :
    weylShape.main n r (some i) + corr n r d F a (some i) =
      C (components n r d i ᵥ* F) := by
  cases i with
  | time => exact add_sub_cancel ..
  | ang i => exact add_sub_cancel ..
  | radial =>
    rw [corr, components, Matrix.smul_vecMul, h, map_smul, map_sub, map_sub, map_smul,
      map_smul, C_flat_b, C_flat_l]
    change (r/2) • P n - r⁻¹ • A n + _ = _
    match_scalars <;> field_simp
    ring

variable {z : V 4}

local notation "d₀" => (2 - x z)⁻¹
local notation "coeff" => components (ang z) (x z) d₀

private lemma decomp (hz : x z < 2) (hne : x z ≠ 0) (j) :
    ∑ i, coeff i j • i.vec z = e4 j := by
  have e (v : V 4) : ∑ i, (coeff i ⬝ᵥ v) • i.vec z = v := by
    rw [Axis.sum]
    simp only [components, τ_dot, smul_dotProduct, ξ_dot, smul_eq_mul, om_dot, ← smul_smul,
      ← Finset.smul_sum]
    simpa only [div_eq_inv_mul, ← smul_smul] using vec_decompose hz hne v
  simpa [e4] using e (e4 j)

private lemma cov_eq (hz : x z < 2) (hne : x z ≠ 0) (a y) :
    cov a y z =
      pot (a + adj (ang z) d₀) (y z) +
        ∑ i, fun j => coeff i j • weylShape.spin.D i y z := by
  funext j
  have e : pd j y z = ∑ i, coeff i j • Z i y z := by
    change fderiv ℝ y z (e4 j) = _
    rw [← decomp hz hne, map_sum]
    simp only [map_smul, Z]
  simp only [cov, Pi.add_apply, e, map_add, add_apply, adj_eq (r := x z), Finset.sum_apply,
    Rep.D, smul_sub, Finset.sum_sub_distrib]
  abel

/-- The corrected system is exactly the Bianchi evolution operator. -/
public lemma L_eq (hz : x z < 2) (hne : x z ≠ 0) {F a}
    (h : Aligned (ang z) (x z) F a) (y) :
    weylShape.L z (corr (ang z) (x z) d₀ F a) y = contract F (cov a y z) := by
  rw [Shape.L, Fintype.sum_option, cov_eq hz hne, map_add, map_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · rw [corr]
    change ((2 * x z) • P (ang z) + _) (y z) = _
    rw [add_sub_cancel]
    rfl
  · rw [corr_eq d₀ hne h, contract_rank]
    rfl

public section
variable (n r)

lemma corr_symm (F a i) : weylShape.Sym (corr n r d F a (some i)) := by
  intro y w
  change g _ _ = g _ _
  cases i <;>
    simp only [corr, sub_apply, smul_apply, map_sub, map_smul, C_symm, T_symm, P_symm, S_symm,
      B_symm]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma corr_cd {n : E → V 3} {r d : E → ℝ} {F : E → Mat 4 4} {a : E → Conn}
    (hn : ContDiff ℝ ∞ n) (hr : ContDiff ℝ ∞ r) (hd : ContDiff ℝ ∞ d)
    (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a) (i : Option Axis) :
    ContDiff ℝ ∞ (fun u => corr (n u) (r u) (d u) (F u) (a u) i) := by
  have hS : ContDiff ℝ ∞ S := ContDiff.const_smul _ (contDiff_const.add H.contDiff)
  have hp := cdP.comp hn
  match i with
  | none =>
    have hc : ContDiff ℝ ∞ (fun u => adj (n u) (d u)) := by
      poly_fam <;> first | exact hn.contDiffAt | exact hd.contDiffAt
    exact ((contract.contDiff.comp hF).clm_comp (pot.contDiff.comp (ha.add hc))).sub
      ((contDiff_const.mul hr).smul hp)
  | some .time =>
    exact (C.contDiff.comp (by poly_fam; exact hF.contDiffAt)).sub (cdT.comp hn)
  | some .radial =>
    refine ((hr.div_const _).smul ((hS.comp hn).sub hp)).sub (C.contDiff.comp ?_)
    poly_fam <;> first | exact hF.contDiffAt | exact ha.contDiffAt
  | some (.ang i) =>
    refine (C.contDiff.comp ?_).sub ((cdB i).comp hn)
    poly_fam <;> first | exact hF.contDiffAt | exact hn.contDiffAt | exact hd.contDiffAt

lemma corr_congr (F) {a a' : Conn} (hs : scale a = scale a') (i) {y}
    (hp : pot a y = pot a' y) :
    corr n r d F a i y = corr n r d F a' i y := by
  match i with
  | none =>
    simp only [corr, sub_apply, ContinuousLinearMap.comp_apply, map_add, add_apply, hp]
  | some .radial => rw [corr, corr, hs]
  | some .time | some (.ang _) => rfl

end
end BlackHoleFormation.Kerr.Far.Backend
end

/-!
## Source terms

Pointwise formulas used in the far-field system. They will be applied with
a `Packet` containing background fields and derivatives.
-/

section
namespace BlackHoleFormation.Kerr.Far.Backend
open SmoothBranching.CEFE

@[expose] public section

local notation "PacketData" =>
  (Conn × Spin) × (Frm Spin × Frm Spin) × Frm Conn × (V 4 × Frm (V 4)) × ℝ

/-- Inputs from the model at a point. -/
def Packet := PacketData

cefe_inst Packet as PacketData

namespace Packet

variable (p : Packet)

/-- Connection. -/
def conn : Conn := p.1.1
/-- Weyl spinor. -/
def y : Spin := p.1.2
/-- Covariant coordinate derivatives of y. -/
def D : Frm Spin := p.2.1.1
/-- Parameter derivatives of y. -/
def rateY : Frm Spin := p.2.1.2
/-- Parameter derivatives of connection. -/
def rateA : Frm Conn := p.2.2.1
/-- Threading field. -/
def X : V 4 := p.2.2.2.1.1
/-- Coordinate derivatives of X. -/
def jac : Frm (V 4) := p.2.2.2.1.2
/-- Auxiliary radial factor (2−x)⁻¹. -/
def d : ℝ := p.2.2.2.2

end Packet

def eval {E : Type} [AddCommGroup E] [Module ℝ E] (v : V 4) (a : Frm E) : E :=
  ∑ i, v i • a i

poly_compile [eval]

def legsOf (a : Conn) := legsMat (legs a)

def tractor (n : V 3) (r : ℝ) : Tcr :=
  (r, b n - (r^2 / 2) • l n, -r / 2)

abbrev SourceIn := Conn × V 4

namespace Packet

variable (p : Packet)

/-- Source for the Bianchi equations; F frame, F₀ background frame.
Doesn't need all slots of input connection. -/
def spinSource (F F₀ : Mat 4 4) (v : SourceIn) : Spin :=
  contract (F * legsOf v.1 * F₀) p.D -
  contract F (pot v.1 p.y + (fun i => τ i • eval v.2 p.rateY))

/-- Source for the connection transport equation. -/
def transSource (I : Tcr) (v : SourceIn) : Conn := fun j =>
  -eval (p.jac j) v.1 -
    eval p.X (fun i => kw I (Spin.toTwo p.y) (p.conn i) (v.1 j) +
      (τ i • eval v.2 p.rateA j - τ j • eval v.2 p.rateA i))

/-- Weyl-to-connection coupling with perturbed coframe. -/
def couple (I : Tcr) (a : Conn) (y : Spin) : Conn :=
  let e := legs (p.conn + a)
  fun j => insertJ I (on₂ (Spin.toTwo y) (eval p.X e) (e j))

poly_compile [spinSource, transSource, couple]

def spinL (F F₀) := (plin% (p.spinSource F F₀)).mk' _ |>.toContinuousLinearMap
def transL (I) := (plin% (p.transSource I)).mk' _ |>.toContinuousLinearMap
def coupleL (I a) := (plin% (p.couple I a)).mk' _ |>.toContinuousLinearMap

end Packet

variable {n : V 3} (p : Packet)

/-! ## Degeneracy of the coupling -/

lemma insert_zero (hn : dot n n = 1) {m} (h : High n m) :
    insertJ (tractor n 0) m = 0 := by
  rw [insertJ, show (tractor n 0).Ω = 0 from rfl, zero_smul]
  have e : (tractor n 0).n = b n := by simp [tractor, Tcr.n]
  rw [e, h.act hn, neg_zero]
  rfl

lemma insert_down (m I)
    (h : (I : Tcr).Ω = 0 ∨ High n m) : down n (insertJ I m) = 0 := by
  change ((0, 0, 0, I.Ω • m - up n (I.Ω • m)) : TAlg) = _
  rw [up_smul]
  rcases h with h|h
  · rw [h, zero_smul, zero_smul, sub_zero]; rfl
  · rw [h.fixed, sub_self]; rfl

lemma couple_P_zero (hn : dot n n = 1) (a y) :
    p.couple (tractor n 0) a (P n y) = 0 :=
  funext fun _ => insert_zero hn (high_Weyl hn y _ _)

lemma deep_couple_zero (a y) :
    deep n (p.couple (tractor n 0) a y) = 0 :=
  funext fun _ => insert_down _ _ (.inl rfl)

lemma deep_couple_P (hn : dot n n = 1) (I a y) :
    deep n (p.couple I a (P n y)) = 0 :=
  funext fun _ => insert_down _ _ (.inr (high_Weyl hn y _ _))

end
end BlackHoleFormation.Kerr.Far.Backend
end

/-!
## Construction using smooth background data

We now have all the formulas for the conormal system. To give global smooth
coefficients we will choose smooth extensions of the background data, as well as a
smooth extension of the matrix inverse near the relevant coframes. This file builds
the system given such data.
-/

section
namespace BlackHoleFormation.Kerr.Far.Backend
open SmoothBranching.CEFE

@[expose] public section

abbrev Base := V 3 × ℝ × V 4
abbrev Point := Slot (V 4) Conn

structure Extensions where
  core : Base → Packet
  inv : Mat 4 4 → Mat 4 4
  cdCore : ContDiff ℝ ∞ core
  cdInv : ContDiff ℝ ∞ inv

namespace Extensions
variable (s : Extensions)

def packet (u : Point) := s.core (u.1, u.2.1)

def frame (a : Conn) := s.inv (legsOf a)

def coeff (i : Option Axis) (u : Point) : EndSpin :=
  let a := (s.packet u).conn + u.2.2
  corr u.1 u.2.1.1 (s.packet u).d (s.frame a) a i

end Extensions
end

namespace Extensions
variable (s : Extensions)

public section

lemma cdPacket : ContDiff ℝ ∞ s.packet :=
  s.cdCore.comp (contDiff_fst.prodMk contDiff_snd.fst)

lemma cdFrame : ContDiff ℝ ∞ s.frame :=
  s.cdInv.comp (by poly_fam)

lemma cdConn : ContDiff ℝ ∞ (fun u => (s.packet u).conn) := by
  poly_fam [packet]
  exact s.cdPacket.contDiffAt

lemma cdCoeff (i) : ContDiff ℝ ∞ (s.coeff i) :=
  have ha := s.cdConn.add contDiff_snd.snd
  have hd : ContDiff ℝ ∞ (fun u => (s.packet u).d) := by
    poly_fam [packet]
    exact s.cdPacket.contDiffAt
  corr_cd contDiff_fst contDiff_snd.fst.fst hd (s.cdFrame.comp ha) ha i

lemma cdR : ContDiff ℝ ∞ (fun u =>
    (s.packet u).coupleL (tractor u.1 u.2.1.1) u.2.2) := by
  refine contDiff_clm_apply_iff.mpr fun _ => ?_
  poly_fam [packet]
  exact s.cdPacket.contDiffAt

lemma cdf : ContDiff ℝ ∞ (fun u =>
    (s.packet u).spinL (s.frame ((s.packet u).conn + u.2.2)) (s.frame (s.packet u).conn)) := by
  refine contDiff_clm_apply_iff.mpr fun _ => ?_
  poly_fam [packet, frame] <;> first
    | exact s.cdPacket.contDiffAt
    | exact (s.cdFrame.comp s.cdConn).contDiffAt
    | exact (s.cdFrame.comp (s.cdConn.add contDiff_snd.snd)).contDiffAt

lemma cdh : ContDiff ℝ ∞ (fun b : Base =>
    (s.core b).transL (tractor b.1 b.2.1)) := by
  refine contDiff_clm_apply_iff.mpr fun _ => ?_
  poly_fam [core]
  exact s.cdCore.contDiffAt

@[expose] def law : Law (V 4) Spin Conn where
  shape := weylShape
  drop := forgetP
  split := deep
  K := s.coeff
  R u := (s.packet u).coupleL (tractor u.1 u.2.1.1) u.2.2
  f u :=
    let p := s.packet u
    p.spinL (s.frame (p.conn + u.2.2)) (s.frame p.conn)
  h b := (s.core b).transL (tractor b.1 b.2.1)
  cdSplit := contDiff_deep
  cdK := s.cdCoeff
  cdR := s.cdR
  cdf := s.cdf
  cdh := s.cdh

end
end Extensions
end BlackHoleFormation.Kerr.Far.Backend
end

/-!
## Smooth factors for the far-field system

Here we verify the smooth factorizations given vanishing conditions
at appropriate points, using a Hadamard lemma.
-/

section
namespace BlackHoleFormation.Kerr.Far

open Set

variable {P A Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ A] [FiniteDimensional ℝ Y]

namespace Slot
open ContinuousLinearMap (inl inr fst snd)

variable {g : Slot P A → Y}

private theorem secant (hg : ContDiff ℝ ∞ g) :
    ∃ s : Slot P A × Slot P A → Slot P A →L[ℝ] Y, ContDiff ℝ ∞ s ∧
    (∀ u v, g u = s (u, v) (u - v) + g v) := by
  have := FiniteDimensional.complete ℝ Y
  obtain ⟨s, hs, he, -⟩ :=
    PDE.exists_secant_on (n := ⊤) isClosed_univ isOpen_univ (subset_refl _) hg.contDiffOn
  exact ⟨s, hs, fun u v => sub_eq_iff_eq_add.mp (he u trivial v trivial)⟩

/-- Ordinary (first-order) vanishing. -/
private theorem factor (hg : ContDiff ℝ ∞ g) (h : ∀ n, rad n = 1 → g (n, 0) = 0) :
    FactorsOn domain g Prod.snd := by
  obtain ⟨s, hs, he⟩ := secant hg
  refine ⟨fun u => (s (u, (u.1, 0))).comp (inr ℝ _ _), ?_, fun (n, v) hn => ?_⟩
  · exact (hs.comp (contDiff_id.prodMk (contDiff_fst.prodMk
      contDiff_const))).clm_comp contDiff_const
  · rw [he _ (n,0), h n hn]
    simp

/-- If vanishing on the boundary face, can factor out x. -/
private theorem factorX (hg : ContDiff ℝ ∞ g)
    (h : ∀ n, rad n = 1 → ∀ p a, g (n, (0,p), a) = 0) :
    FactorsOn domain g (fun u => u.2.1.1) := by
  obtain ⟨s, hs, he⟩ := secant hg
  let j : ℝ →L[ℝ] Slot P A :=
    (inr ℝ _ _).comp ((inl ℝ _ _).comp (inl ℝ _ _))
  let r (u : Slot P A) : Slot P A := (u.1, (0,u.2.1.2), u.2.2)
  have hr : ContDiff ℝ ∞ r :=
    contDiff_fst.prodMk ((contDiff_const.prodMk contDiff_snd.fst.snd).prodMk contDiff_snd.snd)
  refine ⟨fun u => (s (u, r u)).comp j,
    (hs.comp (contDiff_id.prodMk hr)).clm_comp contDiff_const,
    fun (n, (t,p), a) hn => ?_⟩
  rw [he _ (n,(0,p),a), h n hn]
  simp [r, j]

/-- Factor coefficients with improved vanishing, as needed in a borderline estimate.
At zero perturbation we assume boundary vanishing, improved to first-order contact at
the Schwarzschild point. -/
private theorem factorImproved (hg : ContDiff ℝ ∞ g)
    (h : ∀ n, rad n = 1 → ∀ p, g (n, (0,p), 0) = 0)
    (hd : ∀ n, rad n = 1 → HasDerivAt (fun x => g (n, (x,0), 0)) 0 0) :
    FactorsOn domain g (fun u => (u.2.1.1 • u.2.1, u.2.2)) := by
  let r (u : Slot P A) : Slot P A := (u.1, u.2.1, 0)
  have hr : ContDiff ℝ ∞ r := contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_const)
  obtain ⟨s, hs, he⟩ := secant hg
  -- Factor x out of the zero-perturbation value.
  obtain ⟨q', hq', he'⟩ := factorX (hg.comp hr) (fun n hn p _ => h n hn p)
  let q := fun u => q' u 1
  have hq : ContDiff ℝ ∞ q := hq'.clm_apply contDiff_const
  have eq (n : V 3) (hn : rad n = 1) (x : ℝ) (p : P) :
      g (n,(x,p),0) = x • q (n,(x,p),0) := by
    refine (he' (n,(x,p),0) hn).trans ?_
    rw [show q _ = q' _ 1 from rfl, ← map_smul, smul_eq_mul, mul_one]
  -- This quotient vanishes at the base-point by the derivative hypothesis.
  have hq0 (n) (hn : rad n = 1) : q (n,0) = 0 := by
    have heq := hd n hn
    simp only [eq n hn] at heq
    have hm : ContDiff ℝ ∞ (fun x => q (n,(x,0),0)) := hq.comp <|
      contDiff_const.prodMk ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    simpa only [zero_smul, one_smul, zero_add, id_eq] using!
      ((hasDerivAt_id (0:ℝ)).smul (hm.differentiable (by simp) 0).hasDerivAt).unique heq
  obtain ⟨w, hw, hew⟩ := factor hq hq0
  -- Combine with the first-order difference in the perturbation slot.
  let j : (ℝ × P) × A →L[ℝ] Slot P A :=
    (inr ℝ _ _).comp ((inr ℝ _ _).comp (snd ℝ _ _))
  let k : (ℝ × P) × A →L[ℝ] (ℝ × P) × A := (inl ℝ _ _).comp (fst ℝ _ _)
  refine ⟨fun u => (s (u, r u)).comp j + (w (r u)).comp k, ?_, fun (n,(t,p),a) hn => ?_⟩
  · exact ((hs.comp (contDiff_id.prodMk hr)).clm_comp contDiff_const).add
      ((hw.comp hr).clm_comp contDiff_const)
  · rw [he _ (n,(t,p),0), eq n hn, hew (n,(t,p),0) hn, ← map_smul]
    simp [r, j, k]

end Slot
end BlackHoleFormation.Kerr.Far
end

/-!
## Structural properties

Given boundary conditions for the background coefficients, all properties of
the conormal system now follow from smoothness and the pointwise degeneracies
proved earlier.
-/

namespace BlackHoleFormation.Kerr.Far.Backend
open SmoothBranching.CEFE

namespace Extensions

variable (s : Extensions)

/-- At zero perturbation, conditions at the boundary x = 0:
vanishing of coefficient errors at zero Kerr parameter;
on characteristic components, vanishing at all parameters and
vanishing to second order at zero parameter. -/
public structure AtBoundary : Prop where
  coeff (i) (n) (hn : dot n n = 1) : s.coeff i (n, 0) = 0
  PP (i) (n) (hn : dot n n = 1) (p) : s.law.PP i (n, (0,p), 0) = 0
  PP' (i) (n) (hn : dot n n = 1) :
    HasDerivAt (fun r => s.law.PP i (n, (r,0), 0)) 0 0

variable {n : V 3}

private lemma dot_of_rad (h : rad n = 1) : dot n n = 1 :=
  (dot_eq n n).symm.trans (rad_eq_one.mp h)

private lemma down_down (hn : dot n n = 1) (a) : down n (down n a) = down n a := by
  change ((a.lam, a.e, 0,
    a.γ - up n a.γ - up n (a.γ - up n a.γ)) : TAlg) = _
  rw [up_sub, (high_up hn a.γ).fixed, sub_self, sub_zero]
  rfl

private lemma splitCoeff (i) (hn : dot n n = 1) (rp a y) :
    s.coeff i (n,rp,deep n a) (P n y) = s.coeff i (n,rp,a) (P n y) := by
  let p := s.core (n,rp)
  let F := s.frame (p.conn + a)
  refine corr_congr n rp.1 p.d F (a := p.conn + deep n a) (a' := p.conn + a) rfl i ?_
  rw [map_add, map_add, add_apply, add_apply, pot_deep hn]

public theorem good (h : s.AtBoundary) : s.law.Good where
  shape := good_shape
  drop_drop _ := rfl
  split_drop _ _ := rfl
  split_split hn _ := funext fun _ => down_down (dot_of_rad hn) _
  symK _ _ := corr_symm _ _ _ _ _ _
  factorK i :=
    Slot.factor (g := s.coeff i) (s.cdCoeff i) (fun n hn => h.coeff i n (dot_of_rad hn))
  factorPP i := Slot.factorImproved
    ((cdP.comp contDiff_fst).clm_comp ((s.cdCoeff i).clm_comp (cdP.comp contDiff_fst)))
    (fun n hn => h.PP i n (dot_of_rad hn))
    (fun n hn => h.PP' i n (dot_of_rad hn))
  splitPP i {u} hu := ContinuousLinearMap.ext fun y => by
    have h := congrArg (P u.1) (s.splitCoeff i (dot_of_rad hu) u.2.1 u.2.2 y).symm
    exact h
  factorRP := Slot.factorX
    (s.cdR.clm_comp (cdP.comp contDiff_fst))
    (fun _ hn _ _ => ContinuousLinearMap.ext fun _ => couple_P_zero _ (dot_of_rad hn) _ _)
  factorSR := Slot.factorX
    ((contDiff_deep.comp contDiff_fst).clm_comp s.cdR)
    (fun _ _ _ _ => ContinuousLinearMap.ext fun _ => deep_couple_zero ..)
  SRP hu _ := deep_couple_P _ (dot_of_rad hu) _ _ _

end Extensions
end BlackHoleFormation.Kerr.Far.Backend

end

end OAI.MathematicalPhysics.VacuumCollapse
