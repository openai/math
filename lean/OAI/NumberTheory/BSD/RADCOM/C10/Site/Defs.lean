module

public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Root
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Match
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.EndpointIn

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open MeasureTheory

variable {s : Kit}

namespace Samples
variable (Ω : Samples) {C D : Type} [Fintype C] [Fintype D]

/-- Sum of scores at active slots. -/
def tally (ξ : Ω → ℝ) (a : D ↪ C) (ω : Ω.power C) : ℝ :=
  ∑ i, ξ (ω (a i))

/-- Second moment budget after weighting by a layer of mass `f`. -/
structure Budget (ξ : Ω → ℝ) (b : ℝ) (a : D ↪ C) (f : Ω.power C → ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ ω, 0 ≤ f ω
  zero : (∫ ω, f ω * Ω.tally ξ a ω ∂(Ω.power C).μ) = 0
  second : (∫ ω, f ω * Ω.tally ξ a ω ^ 2 ∂(Ω.power C).μ) ≤
    b * Fintype.card D * ∫ ω, f ω ∂(Ω.power C).μ

end Samples

namespace Root

variable (r : Root s)

/-- All slots active, external coefficient one. -/
abbrev all (C : Type) [Fintype C] := r.stage (.refl C) 1

/-- A score supplies the derivative under diagonal variation. -/
structure Score (ξ : r.Ω → ℝ) : Prop where
  measurable : Measurable ξ
  mem : MemLp ξ 2 r.Ω.μ
  deriv {D C : Type} [Fintype D] [Fintype C] (a : D ↪ C) {Y : s.N.Ob} (U : r.Tpl C Y) (i : D) :
    HasDerivAt (fun t : ℝ => (r.stage a Y).ρ (t • (QMat.unitCol i).cov) U)
      (∫ ω, U.rk ((r.stage a Y).cov 0 ω) * ξ (ω (a i)) ∂(r.Ω.power C).μ) 0

def slot (b : Bool) : Unit ↪ Bool := ⟨fun _ => b, fun _ _ _ => rfl⟩

/-- Supremum of two cylinders. -/
def cross (U V : r.Tpl Unit 1) : r.Tpl Bool 1 :=
  r.cyl (slot false) U ⊔ r.cyl (slot true) V

/-- Approximable from above at zero by finite meets of crosses. -/
def Rect (T : r.Tpl Bool 1) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (ι : Type) (_ : Fintype ι) (U V : ι → r.Tpl Unit 1),
      let A := Finset.univ.inf fun i => r.cross (U i) (V i)
      (r.all Bool).dist 0 (T ⊓ A) T = 0 ∧ (r.all Bool).dist 0 A T < ε

/-- Box top (meet of cylinders). -/
def high (T : r.Tpl Bool 1) (I : Type) [Fintype I] : r.Tpl (I × Bool) 1 :=
  Finset.univ.inf fun i => r.cyl (.sectR i Bool) T

/-- Box lower endpoint. -/
def low (K T : r.Tpl Bool 1) (I : Type) [Fintype I] : r.Tpl (I × Bool) 1 :=
  Finset.univ.sup fun i => r.high T I ⊓ r.cyl (.sectR i Bool) K

/-- Pair of templates and their variation driver. -/
structure Tip (C : Type) [Fintype C] where
  K : r.Tpl C 1
  T : r.Tpl C 1
  M : HMat C → HMat C

namespace Tip
variable {r} {C : Type} [Fintype C] (e : r.Tip C)

/-- Rank difference. -/
def mass : HMat C → ℝ :=
  (r.all C).mass e.K e.T

/-- Sample mass at zero. -/
def sample (ω : r.Ω.power C) : ℝ :=
  e.T.rk ((r.all C).cov 0 ω) - e.K.rk ((r.all C).cov 0 ω)

abbrev Profile : Prop := EndpointIn (r.all C) e.K e.T e.M

end Tip
end Root

/-- Root with pair and joint templates and score. -/
structure Site (s : Kit) where
  r : Root s
  pair : r.Tip Bool
  joint (I : Type) [Fintype I] [Nonempty I] : r.Tip (I × Bool)
  P : Variation.PairData ((s.a : ℝ)⁻¹)
  ξ : r.Ω → ℝ
  budget : ℝ

namespace Site

variable (d : Site s)

def m : ℝ := d.pair.mass 0

def centered (ω : d.r.Ω) : ℝ := d.ξ ω - d.P.q.tr / 2

def slack : ℝ := d.P.err / (4 * s.a)

/-- Site specifications. -/
structure Laws : Prop where
  score : d.r.Score d.ξ
  pair : d.pair.Profile
  joint (I : Type) [Fintype I] [Nonempty I] : (d.joint I).Profile
  m_pos : 0 < d.m
  boxT (I : Type) [Fintype I] [Nonempty I] :
    (d.joint I).T = d.r.high d.pair.T I
  boxK (I : Type) [Fintype I] [Nonempty I] :
    (d.r.all _).dist 0 (d.joint I).K (d.r.low d.pair.K d.pair.T I) = 0
  mass (I : Type) [Fintype I] [Nonempty I] :
    (d.joint I).mass 0 = d.m ^ Fintype.card I
  rectK : d.r.Rect d.pair.K
  rectT : d.r.Rect d.pair.T
  laws : d.P.Laws
  q_nonneg : 0 ≤ d.P.q
  q_le : d.P.q ≤ (s.a : ℝ) • 1
  off : (s.a : ℝ) / 55 ≤ ‖d.P.q false true‖
  pair_zero : d.pair.M 0 = d.m • d.P.q
  hess (I : Type) [Fintype I] [Nonempty I] :
    Hess.atZero (d.joint I).mass = (d.joint I).mass 0 • d.P.hess I
  budget_pos : 0 < d.budget
  pair_budget : d.r.Ω.Budget d.centered d.budget (.refl Bool) d.pair.sample
  joint_budget (I : Type) [Fintype I] [Nonempty I] :
    d.r.Ω.Budget d.centered d.budget (.refl _) (d.joint I).sample
  tight (x : QCol Bool) (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    let fee := d.slack * ‖x‖ ^ 2
    let F := (d.r.all Bool).F 0 x d.pair.K t
    F u - F (d.P.q.quad x + fee) ≤ d.m * fee

end Site

/-- Existence of sites to any accuracy. -/
def Kit.HasSites (s : Kit) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : Site s, d.Laws ∧ d.P.err = δ

end OAI.NumberTheory.BSD.RADCOM.C10
