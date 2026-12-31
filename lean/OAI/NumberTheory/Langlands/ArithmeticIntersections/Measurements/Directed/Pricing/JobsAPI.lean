module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Job
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Audit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Player.Price

/-!
# Job calculus seams

Theorems about players facing jobs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type}

/-- Unzipping words. -/
abbrev unzip (t : Timer I) {L K : Type} [Finite L] [Finite K] :
    (words t (L × K)).Arr (words t L ×ₗ words t K) :=
  fun _ s => (fun j => (s j).1, fun j => (s j).2)

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]

/-- Two-way simulation. -/
abbrev Player.Duplicate {w : World I C H} {L} (p q : Player w L) :=
  p.Sim q ∧ q.Sim p

variable (w : World I C H)

/-- Simulations through port rewires. -/
def Routes :=
  ∀ {P P' Q Q' : Ports C} {a b} (_ : Rewire P P' a) (_ : Rewire Q Q' b)
    {L : Type} [Finite L] {f : L → Mor P.obj Q.obj} {f' : L → Mor P'.obj Q'.obj},
    (∀ l, f l ≫ₐ b.hom = a.hom ≫ₐ f' l) →
    (job w P Q f).Sim (job w P' Q' f')

/-- Tensor factorization. -/
structure Contracts : Prop where
  unit (L : Type) [Finite L] :
    (job w .one .one (fun _ : L => aid _)).Duplicate 1
  tensor (P Q P' Q' : Ports C) {L K : Type} [Finite L] [Finite K]
      (f : L → Mor P.obj Q.obj) (g : K → Mor P'.obj Q'.obj) :
    (job w (P ⊗ₚ P') (Q ⊗ₚ Q') (fun i : L × K => f i.1 ⊗ₐ g i.2)).Duplicate
      (((job w P Q f).par (job w P' Q' g)).pull (unzip _))

/-- Wage argument applies. -/
def AuditJobs :=
  ∀ (W : H × ℝ → Prop) (P Q : Ports C),
    (∀ i, W (0,P.time i)) → (∀ i, W (0,Q.time i)) →
    ∀ {L : Type} [Finite L] (f : L → Mor P.obj Q.obj),
      (job w P Q f).Audited W

/-- Safety regarding connection feedback. -/
def ClosePorts :=
  ∀ (P Q Z : Ports C) (_ : Z.Good w.k.good)
    {L : Type} [Finite L] {f : L → Mor (P ⊗ₚ Z).obj (Q ⊗ₚ Z).obj} {g},
    (∀ l, Feedback Z.obj (f l) (g l)) →
    (job w P Q g).Ahead (job w (P ⊗ₚ Z) (Q ⊗ₚ Z) f)

/-- Structural bound. -/
def FreeCap :=
  ∀ (P Q : Ports C) (_ : P.Good w.k.good) (_ : Q.Good w.k.good)
    {s c} (_ : P.At s c) (_ : Q.At s c)
    {L : Type} [Finite L] {f : L → Mor P.obj Q.obj},
    (∀ l, w.k.Free (f l)) →
    (job w P Q f * agent w (0,s) ⊥).Cap 0

/-- Value boundedness. -/
def CappedJobs :=
  ∀ (P Q : Ports C) (_ : P.Good w.k.good) (_ : Q.Good w.k.good)
    {L : Type} [Finite L] {f : L → Mor P.obj Q.obj},
    (∀ l, Runs P Q (f l)) → ∀ D : Desk (H × ℝ) (words w.t L),
    ∃ x, (job w P Q f * D.play w).Cap x

def UniformCaps (t : Timer I) (k : Kit C) (g : Gap H) :=
  ∀ (P Q : Ports C) (_ : P.Good k.good) (_ : Q.Good k.good)
    {L : Type} [Finite L] {f : L → Mor P.obj Q.obj},
    (∀ l, Runs P Q (f l)) → ∀ D : Desk (H × ℝ) (words t L),
    ∃ x, ∀ b law wire,
      let w : World I C H := ⟨t,k,g,b,law,wire⟩
      (job w P Q f * D.play w).Cap x

lemma UniformCaps.capped {w : World I C H} (h : UniformCaps w.t w.k w.g) :
    CappedJobs w := by
  intro P Q hp hq _ _ _ hf D
  obtain ⟨x,v⟩ := h P Q hp hq hf D
  exact ⟨x,v w.b w.law w.wire⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
