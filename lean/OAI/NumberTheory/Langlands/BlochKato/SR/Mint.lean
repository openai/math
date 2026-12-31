module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Pool
public import OAI.NumberTheory.Langlands.BlochKato.HS.Trace
public import OAI.Analysis.Langlands.Bill
public import OAI.Analysis.Langlands.Age.Laws

/-!
# The mint

Stage Legendre calculus, Paper 9 SR §41, §46. All the tickets will
be minted here.

One *mint* works at a fixed baseline model (possibly mixed), with
the HS trace law for that model. Its other rules govern how much
credit can be earned with different relative lattice modifications.
We take as amount earned the residual intercept (or lower bounds
on it); in particular, we don't insist on usc regularization
or on attainment. Use of convexity or Euler intercepts belongs
to the *proofs* of these rules.

Locally a modification is specified just by a point in each pool
(local lattice geometry). We can work with all the phases at once
using `Bill`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type} [MeasurableSpace Ω]

/-- Profile admitted for ticketing. -/
structure Paper (M : Age.Score G) (f : Age G) : Prop where
  nonneg : 0 ≤ f
  compact : f.Compact
  continuous : Continuous (⇑f)
  test : M.Test f

/-- One mint. `lab` is a pitch-label map on phases. -/
structure Mint (M : Age.Score G) (μ : Measure Ω) (lab : Ω → TimeGroup G) where
  X : Type
  [metric : MetricSpace X]
  [cat : CAT0 X]
  [complete : CompleteSpace X]
  [zero : Zero X]
  d : DegreePair X
  w : X → M.Space
  χ : ℝ
  P : Ω → Pool X
  bill : Bill μ
  Earn : Age G → (∀ ω, P ω) → ℝ → Prop

attribute [instance] Mint.metric Mint.cat Mint.complete Mint.zero

variable {M : Age.Score G} {μ : Measure Ω} {lab : Ω → TimeGroup G}

namespace Mint

variable (B : Mint M μ lab)

/-- Modify at each phase. -/
abbrev Edit := ∀ ω, B.P ω

/-- Boundedness relative to profile. In particular m is the basepoint
wherever f is zero. -/
def Backed (f : Age G) (m : B.Edit) : Prop :=
  ∃ C : ℝ, ∀ ω, dist (m ω) 0 ≤ C * f (lab ω)

def solar (f : Age G) (x : B.X) : B.Edit := fun ω => (B.P ω).S (f (lab ω)) x

def mid (m n : B.Edit) : B.Edit := fun ω => interp (m ω) (n ω) (1/2)

def paste (f : Age G) (m n : B.Edit) : B.Edit :=
  fun ω => if f (lab ω) = 0 then n ω else m ω

def fare (f : Age G) (x : B.X) : ℝ :=
  Age.V f * B.d.h x + Age.H f * B.d.v x - ⟪M.vec f, B.w x⟫

def γ (f : Age G) (m : B.Edit) (x : B.X) (ω : Ω) : ℝ :=
  (B.P ω).Γ (f (lab ω)) (m ω) x

def η (f : Age G) (m : B.Edit) (x : B.X) (ω : Ω) : ℝ :=
  (B.P ω).η (f (lab ω)) (m ω) x

def pay (f : Age G) : (Ω → ℝ) →ₗ[ℝ] ℝ :=
  B.bill.toLinearMap.comp (LinearMap.mulLeft ℝ fun ω => f (lab ω))

/-- The savings in taking the midpoint of two modifications
(based on removing the quadratic cost). -/
def save (f : Age G) (m n : B.Edit) : ℝ :=
  B.pay f fun ω => M.r f (lab ω) * (B.P ω).defect (f (lab ω)) (m ω) (n ω)

/-- Discrepancy cost. -/
def charge (f : Age G) (m : B.Edit) (z : B.X) (g : Age G) : ℝ :=
  B.pay f fun ω => M.r g (lab ω) * B.γ f m z ω

/-- Testing cost with both axes. -/
def tests (f : Age G) (m : B.Edit) (a b : ℝ) (z p q : B.X) : ℝ :=
  B.pay f fun ω =>
    a * (B.γ f m p ω - B.γ f m z ω - halfDist p z) +
    b * Age.u (lab ω) * (B.γ f m q ω - B.γ f m z ω - halfDist q z)

/-- Displacement cost before squaring. -/
def swing (f : Age G) (m : B.Edit) (a b : ℝ) (z : B.X) : ℝ :=
  B.pay f fun ω => (a + b * Age.u (lab ω)) * B.η f m z ω

/-- Solar augmentation yields a concave degree. -/
def Jensen (s : Ω → ℝ) (h : Concave B.X) : Prop :=
  ∀ {f}, Paper M f → ∀ z,
    let j := fun x => B.bill (fun ω => s ω * (B.P ω).J (B.solar f z ω) x)
    ∀ x ∈ h.dom, ∀ y ∈ h.dom, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1-t) * (h x + j x) + t * (h y + j y) ≤
        h (interp x y t) + j (interp x y t)

structure Keeps : Prop where
  proj : MeasurePreserving lab μ (TimeGroup.kappa G)
  pool (ω) : (B.P ω).Law

/-- Stage Legendre calculus rules. -/
structure Law : Prop extends B.Keeps where
  trace : HS.Trace B.d B.w B.χ
  jensen_h : B.Jensen (fun _ => 1) B.d.h
  jensen_v : B.Jensen (fun ω => Age.u (lab ω)) B.d.v
  backed {f m r} : Paper M f → B.Earn f m r → B.Backed f m
  rate {f m r} : Paper M f → B.Earn f m r → ∀ c : ℝ, 0 < c → B.Earn (c • f) m r
  solar {f} : Paper M f → ∀ x ∈ B.d.dom, B.Earn f (B.solar f x) (B.χ + B.fare f x)
  mid {f m r n s} : Paper M f → B.Earn f m r → B.Earn f n s →
    B.Earn f (B.mid m n) ((r+s)/2 + B.save f m n)
  upper {f m r} : Paper M f → B.Earn f m r →
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ x,
      let z := HS.joint B.d a b x
      a*b * (r - B.fare f z) ≤
        B.d.surplus a b x + B.swing f m a b z ^ 2 / 2 -
        a*b * B.charge f m z f +
        B.tests f m a b z (B.d.h.prox a x) (B.d.v.prox b x)
  /-- Paste on disjoint supports, paying an interaction cost. -/
  combine {f m r g n s} : Paper M f → Paper M g → (∀ z, f z = 0 ∨ g z = 0) →
    B.Earn f m r → B.Earn g n s →
    ∀ a b : ℝ, 0 < a → 0 < b → ∀ x,
      let z := HS.joint B.d a b x
      B.Earn (f + g) (B.paste f m n)
        (r+s - B.d.surplus a b x / (a*b) -
          2 * (B.charge f m z g + B.charge g n z f))

end Mint
end OAI.NumberTheory.Langlands.BlochKato.SR
