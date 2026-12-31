module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGeometry

/-!
# Raw action tensors

ADS `xlocal` §1, with an explicit choice of graph `p = S b`
transverse to the kinetic plane.

The variables are connection perturbation `a`, moment `b`, potential `c`,
and `F` (see `Phase`). Connection curvature is `κ + a²` with `κ`
the flat covariant differential of `a`, `connDiff`.

The raw action density is
```
⟨b, κ + a²⟩ + quadratic p (1 + a.e) u u / 2
```
where the pairing `pair22` is exterior product using the invariant
**indefinite** pairing on the conformal Lie algebra, and the last
term is a generating family for the kinetic plane with slots `b,c,F`.
Here `p` as function argument means the ESU point (through the
background tractor only), not the kinetic plane coordinate also called p.

This is before overall multiplicative bias, gauge penalties or doubling.
Differentiation in the solder produces the required wave current on
actual fields, yielding the first variation/residual identity.

Taylor expanding at a pump with `c=0`, we have:
* an explicit Hessian, `second`;
* cubic tensor `triple` (first slot a connection perturbation),
  with factor 1/2;
* quartic tensor `quart` (first two slots connection),
  with factor 1/4;
* no remainder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open CEFE Filter Matrix
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

/-- Electric reconstruction normalization. -/
def electricScale : ℝ := 16 * Real.pi ^ 2

/-- Overall real scale of the raw density. -/
def bias : ℝ := 1 / (2 * electricScale ^ 2)

theorem electricScale_pos : 0 < electricScale := by
  unfold electricScale
  positivity

theorem bias_pos : 0 < bias := by
  unfold bias
  have := electricScale_pos
  positivity

theorem bias_ne : bias ≠ 0 := bias_pos.ne'

/-! ## Stabilizer -/

/-- Both `a,b` take values in the stabilizer of the background tractor. -/
structure Admissible (p : ESU) (u : Phase) : Prop where
  a : ∀ i, (u.a i).act (ESU.I₀ p) = 0
  b : ∀ i j, (u.b.get i j).act (ESU.I₀ p) = 0

/-- Bivector acting by x ↦ J (K·x) − K (J·x). -/
def skewTractor (J K : Tcr) : TAlg :=
  (J.Ω * K.s - K.Ω * J.s, K.Ω • J.n - J.Ω • K.n,
    K.s • J.n - J.s • K.n, skew J.n K.n)

/- Definitions depending on an arbitrary tractor are useful e.g. for smoothness. -/

namespace AtI

def projectAlg (I : Tcr) (a : TAlg) : TAlg := a - skewTractor (a.act I) I

def project (I : Tcr) (u : Phase) : Phase :=
  (projectAlg I ∘ u.a, map₂ (projectAlg I) u.b, u.c, u.F)

end AtI

/-- Projection onto the stabilizer; orthogonal with respect to `algPair`. -/
def projectAlg (p : ESU) := AtI.projectAlg (ESU.I₀ p)

def project (p : ESU) := AtI.project (ESU.I₀ p)

/-- Solder component of a connection variation. -/
def legPart (a : Frm TAlg) := legsMat (legs a)

def Phase.withoutA (u : Phase) : Phase := (0, u.b, u.c, u.F)

/-! ## Solder metric -/

def solderMetric (e : Mat 4 4) : Mat 4 4 := eᵀ * ESU.eta * e

def solderVar (e d : Mat 4 4) : Mat 4 4 :=
  dᵀ * ESU.eta * e + eᵀ * ESU.eta * d

def raised (e : Mat 4 4) (ζ : V 4) : V 4 :=
  (solderMetric e)⁻¹ *ᵥ ζ

/-! ## Generating family -/

def pair22 := w22 algPair

/-- b-coordinate companion to `couple`. -/
def bCouple (I : Tcr) (m : CEFE.Slot) : TAlg := couple I (starSlot m)

/-- High and middle parts of the two-form D. -/
def Phase.plane (u : Phase) (e : Mat 4 4) : Two CEFE.Slot :=
  pair₂ u.F (kinetic e.col u.c)

namespace Generator

def pCoord (I : Tcr) := map₂ (couple I)
def bCoord (I : Tcr) := map₂ (bCouple I)

def timeFlip (v : V 4) := vecT (-(v 0)) (space v)

/-- Cartan involution adapted to `ESU.I₀`. -/
def cartan (a : TAlg) : TAlg :=
  (-a.lam, (2 : ℝ) • timeFlip a.p, (2 : ℝ)⁻¹ • timeFlip a.e, -a.γ.1, a.γ.2)

/-- Symmetric for `pair22`; its graph p = S b gives a transverse polarization. -/
def transverse (b : Two TAlg) : Two TAlg :=
  (cartan ∘ b.2, fun i => -cartan (b.1 i))

def Entry := Two TAlg × Two CEFE.Slot
cefe_inst Entry as Two TAlg × Two CEFE.Slot

def entry (e : Mat 4 4) (u : Phase) : Entry := (u.b, u.plane e)

def dentry (d : Mat 4 4) (u : Phase) : Entry :=
  (0, pair₂ 0 (kinetic d.col u.c))

def form (I : Tcr) (x y : Entry) : ℝ :=
  pair22 (x.1 - bCoord I x.2) (pCoord I y.2 + transverse (y.1 - bCoord I y.2)) +
  pair22 y.1 (pCoord I x.2)

end Generator

namespace AtI
open Generator

def quadratic (I : Tcr) (e : Mat 4 4) (u v : Phase) : ℝ :=
  form I (entry e u) (entry e v)

def current (I : Tcr) (e d : Mat 4 4) (u v : Phase) : ℝ :=
  form I (dentry d u) (entry e v) + form I (entry e u) (dentry d v)

def contact (I : Tcr) (d d' : Mat 4 4) (u v : Phase) : ℝ :=
  form I (dentry d u) (dentry d' v) + form I (dentry d' u) (dentry d v)

end AtI

/-- Polarized algebraic tensor. -/
def quadratic (p : ESU) := AtI.quadratic (ESU.I₀ p)

/-- Derivative in the solder. -/
def current (p : ESU) := AtI.current (ESU.I₀ p)

/-- Second derivative in the solder. -/
def contact (p : ESU) := AtI.contact (ESU.I₀ p)

/-! ## Action -/

/-- The arguments `u, κ` are an independent phase and flat connection
exterior derivative at the point. No penalties or bias here. -/
def density (p : ESU) (u : Phase) (κ : Two TAlg) : ℝ :=
  pair22 u.b (κ + tSquare u.a) + quadratic p u.solder u u / 2

/-- First variation. -/
def first (p : ESU) (u : Phase) (κ : Two TAlg) (v : Phase) (η : Two TAlg) : ℝ :=
  pair22 v.b (κ + tSquare u.a) + pair22 u.b (η + w11 TAlg.br u.a v.a) +
    quadratic p u.solder u v + current p u.solder (legPart v.a) u u / 2

/-- Trilinear wedge term with two connections. -/
def pairBracket (b : Two TAlg) (A A' : Frm TAlg) : ℝ :=
  pair22 b (w11 TAlg.br A A')

/-- Hessian about a pump with c=0. -/
def second (p : ESU) (P u : Phase) (κ : Two TAlg) (v : Phase) (η : Two TAlg) : ℝ :=
  pair22 u.b η + pair22 v.b κ + quadratic p P.solder u v +
    pairBracket u.b P.a v.a + pairBracket v.b P.a u.a + pairBracket P.b u.a v.a

namespace AtI

def triple (I : Tcr) (e : Mat 4 4) (A : Frm TAlg) (u v : Phase) : ℝ :=
  current I e (legPart A) u v + (pairBracket u.b A v.a + pairBracket v.b A u.a) / 2

def quart (I : Tcr) (A A' : Frm TAlg) (u v : Phase) : ℝ :=
  contact I (legPart A) (legPart A') u v

end AtI

/-- Cubic tensor; enters with factor 1/2. -/
def triple (p : ESU) := AtI.triple (ESU.I₀ p)

/-- Quartic tensor; enters with factor 1/4. -/
def quart (p : ESU) := AtI.quart (ESU.I₀ p)

/-- First variation with pump variation subtracted, expanded in the
fields relative to that pump. -/
def increment (p : ESU) (P u : Phase) (κ : Two TAlg) (v : Phase) (η : Two TAlg) : ℝ :=
  second p P u κ v η +
    triple p P.solder u.a u v + triple p P.solder v.a u u / 2 +
    (quart p u.a u.a u v + quart p u.a v.a u u) / 2

/-! ## Moment and defect -/

def moment (v : Frm TAlg) (b : Two TAlg) : Tri ℝ :=
  w12 algPair v b

namespace AtI

def defectB (I : Tcr) (r : Res) : Tri TAlg :=
  fun i => bCouple I (r.G i, r.H i)

def defect (I : Tcr) (r : Res) (v : Phase) : ℝ :=
  pair22 v.b r.F + w13 algPair v.a (defectB I r)

end AtI

def defectB (p : ESU) := AtI.defectB (ESU.I₀ p)
def defect (p : ESU) := AtI.defect (ESU.I₀ p)

/-! ## Contracts -/

class StabilizerAPI : Prop where
  good_admissible {p u} : Phase.Good u p → Admissible p u
  zero (p) : Admissible p 0
  add {p u v} : Admissible p u → Admissible p v → Admissible p (u + v)
  sub {p u v} : Admissible p u → Admissible p v → Admissible p (u - v)
  smul {p u} (t : ℝ) : Admissible p u → Admissible p (t • u)
  project_lin (p) : IsLinearMap ℝ (project p)
  project_admissible (p u) : Admissible p (project p u)
  project_eq {p u} : Admissible p u → project p u = u
  projectAlg_lin (p) : IsLinearMap ℝ (projectAlg p)
  projectAlg_act (p a) : (projectAlg p a).act (ESU.I₀ p) = 0
  projectAlg_eq {p a} : TAlg.act a (ESU.I₀ p) = 0 → projectAlg p a = a
  projectAlg_pair (p a b) : algPair (projectAlg p a) b = algPair a (projectAlg p b)
  project_smooth : ContDiff ℝ ∞ (fun x : Tcr × Phase => AtI.project x.1 x.2)
  projectAlg_smooth : ContDiff ℝ ∞ (fun x : Tcr × TAlg => AtI.projectAlg x.1 x.2)

class PairingAPI : Prop where
  legPart_lin : IsLinearMap ℝ legPart
  solder_eq (u : Phase) : u.solder = 1 + legPart u.a
  solder_smooth : ContDiff ℝ ∞ Phase.solder
  algPair_bil : IsBilinearMap ℝ algPair
  algPair_comm (a b) : algPair a b = algPair b a
  pair22_bil : IsBilinearMap ℝ pair22
  pair22_comm (a b) : pair22 a b = pair22 b a
  pair13_bil : IsBilinearMap ℝ (w13 algPair)
  pairBracket_bil (b) : IsBilinearMap ℝ (pairBracket b)
  pairBracket_lin (A B) : IsLinearMap ℝ (fun b => pairBracket b A B)
  pairBracket_comm (b A B) : pairBracket b A B = pairBracket b B A
  pairBracket_smooth : ContDiff ℝ ∞
    (fun x : Two TAlg × Frm TAlg × Frm TAlg => pairBracket x.1 x.2.1 x.2.2)
  moment_bil : IsBilinearMap ℝ moment
  defectB_bil : IsBilinearMap ℝ AtI.defectB
  defectB_congr (p) {r r' : Res} : r.G = r'.G → r.H = r'.H → defectB p r = defectB p r'
  defect_bil (p) : IsBilinearMap ℝ (defect p)
  defect_smooth : ContDiff ℝ ∞ (fun x : Tcr × Res × Phase => AtI.defect x.1 x.2.1 x.2.2)

class TensorAPI : Prop where
  quadratic_comm (p e u v) : quadratic p e u v = quadratic p e v u
  quadratic_bil (p e) : IsBilinearMap ℝ (quadratic p e)
  quadratic_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Mat 4 4 × Phase × Phase =>
      AtI.quadratic x.1 x.2.1 x.2.2.1 x.2.2.2)
  current_comm (p e d u v) : current p e d u v = current p e d v u
  current_bil (p e d) : IsBilinearMap ℝ (current p e d)
  current_lin (p e u v) : IsLinearMap ℝ (fun d => current p e d u v)
  current_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Mat 4 4 × Mat 4 4 × Phase × Phase =>
      AtI.current x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  contact_comm (p d d' u v) : contact p d d' u v = contact p d d' v u
  contact_bil (p d d') : IsBilinearMap ℝ (contact p d d')
  contact_lin (p u v) : IsBilinearMap ℝ (fun d d' => contact p d d' u v)
  contact_symm (p d d' u v) : contact p d d' u v = contact p d' d u v
  contact_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Mat 4 4 × Mat 4 4 × Phase × Phase =>
      AtI.contact x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  triple_comm (p e A u v) : triple p e A u v = triple p e A v u
  triple_bil (p e A) : IsBilinearMap ℝ (triple p e A)
  triple_lin (p e u v) : IsLinearMap ℝ (fun A => triple p e A u v)
  triple_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Mat 4 4 × Frm TAlg × Phase × Phase =>
      AtI.triple x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  quart_comm (p A B u v) : quart p A B u v = quart p A B v u
  quart_bil (p A B) : IsBilinearMap ℝ (quart p A B)
  quart_lin (p u v) : IsBilinearMap ℝ (fun A B => quart p A B u v)
  quart_symm (p A B u v) : quart p A B u v = quart p B A u v
  quart_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Frm TAlg × Frm TAlg × Phase × Phase =>
      AtI.quart x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  quadratic_shift (p e d u v) :
    quadratic p (e + d) u v =
      quadratic p e u v + current p e d u v + contact p d d u v / 2
  current_shift (p e d d' u v) :
    current p (e + d) d' u v = current p e d' u v + contact p d d' u v
  triple_shift (p e A B u v) :
    triple p (e + legPart B) A u v = triple p e A u v + quart p A B u v
  quadratic_deriv (p e u v) :
    DifferentiableAt ℝ (fun g => quadratic p g u v) e ∧
    ∀ d, fderiv ℝ (fun g => quadratic p g u v) e d = current p e d u v
  triple_withoutA (p e A) (u v : Phase) :
    triple p e A u.withoutA v.withoutA = current p e (legPart A) u v

class VariationAPI : Prop where
  density_deriv (p u κ v η) :
    HasDerivAt (fun t : ℝ => density p (u + t • v) (κ + t • η))
      (first p u κ v η) 0
  density_increment {p P} (h : Phase.Good P p) (hc : P.c = 0) (κ u η) :
    density p (P + u) (κ + η) = density p P κ + first p P κ u η +
      second p P u η u η / 2 +
      triple p P.solder u.a u u / 2 + quart p u.a u.a u u / 4
  first_increment {p P} (h : Phase.Good P p) (hc : P.c = 0) (κ u η v γ) :
    first p (P + u) (κ + η) v γ = first p P κ v γ + increment p P u η v γ
  first_good {p : ESU} {f v : ESU → Phase}
      (hf : CmAt ESU 1 f p)
      (hv : CmAt ESU 1 (fun x => (v x).a) p)
      (h : ∀ᶠ x in 𝓝 p, (f x).Good x)
      (hvp : Admissible p (v p)) :
    first p (f p) (connDiff (fun x => (f x).a) p)
        (v p) (connDiff (fun x => (v x).a) p) =
      Ed₃ (fun x => moment (v x).a (f x).b) p + defect p (residual f p) (v p)
  increment_good {p : ESU} {P u v : ESU → Phase}
      (hP : CmAt ESU 1 P p)
      (hu : CmAt ESU 1 u p)
      (hv : CmAt ESU 1 (fun x => (v x).a) p)
      (h₀ : ∀ᶠ x in 𝓝 p, (P x).Good x)
      (h : ∀ᶠ x in 𝓝 p, (P x + u x).Good x)
      (hc : (P p).c = 0)
      (hvp : Admissible p (v p)) :
    increment p (P p) (u p) (connDiff (fun x => (u x).a) p)
        (v p) (connDiff (fun x => (v x).a) p) =
      Ed₃ (fun x => moment (v x).a (u x).b) p +
        defect p (residual (P + u) p - residual P p) (v p)

/-! ## Error pushforward

In the slot Euclidean pairing, `bias * defect`; before doubling
or projecting the test. -/

def algWeight (a : TAlg) : TAlg :=
  (-a.lam, Generator.timeFlip a.p, Generator.timeFlip a.e, -a.γ.1, a.γ.2)

namespace AtI
def pushA (I : Tcr) (G : Tri LorAlg) (H : Tri HP) : Frm TAlg :=
  fun i => bias • algWeight (bCouple I (G i, H i))
end AtI

def pushA (p : ESU) := AtI.pushA (ESU.I₀ p)

def pushB (F : Two TAlg) : Two TAlg :=
  bias • map₂ algWeight (F.2, F.1)

def AtI.pushError (I : Tcr) (r : Res) : Phase :=
  (AtI.pushA I r.G r.H, pushB r.F, 0, 0)

def pushError (p : ESU) := AtI.pushError (ESU.I₀ p)

class ErrorAPI : Prop where
  pushA_bil :
    IsBilinearMap ℝ (fun I (x : Tri LorAlg × Tri HP) => AtI.pushA I x.1 x.2)
  pushB_lin : IsLinearMap ℝ pushB
  pushError_lin (p) : IsLinearMap ℝ (pushError p)
  pushError_smooth : ContDiff ℝ ∞
    (fun x : Tcr × Res => AtI.pushError x.1 x.2)
  pushError_pair (p r v) :
    Pack.phase v ⬝ᵥ Pack.phase (pushError p r) = bias * defect p r v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
