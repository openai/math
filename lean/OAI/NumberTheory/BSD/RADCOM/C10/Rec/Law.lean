module

public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Run
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Pressure
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Reached
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Recovery interface
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}

namespace Stage

variable (S : Stage s Ω a)

/-- Approximation of a lower bound by sample reachability certificates. -/
def Bare (Z : HMat D) (U : S.Tpl) (x : QCol D) (g : ℝ) : Prop :=
  ∀ d < g, ∃ f : Ω → ℝ, Continuous f ∧
    (∀ ω, U.BReached (S.cov Z ω) (S.B * x) (f ω)) ∧ d < S.avg f

/-- Well-recovered degree form on a template. -/
structure Strong (Z : HMat D) (U : S.Tpl) (Q : HMat D) : Prop where
  nonpos : Q ≤ 0
  bare (x) : S.Bare Z U x (Q.quad x)
  lower {Y} : 0 ≤ Y → ∀ c < ⟪Q, Y⟫, ∀ᶠ W in 𝓝 Z, (W - Z).PosDef →
    DifferentiableAt ℝ (S.ρ · U) W → c < fderiv ℝ (S.ρ · U) W Y

end Stage


namespace Run
variable {L : Type*} (r : Run s Ω a L)

/-- Occurrence of a stage in a run (possibly after extension). -/
def Contains (S : Stage s Ω a) (f : S.Tpl → L) : Prop :=
  ∃ i, ∃ e : S.Ext (r.stage i), ∀ t, r.eval i (e.lift t) = f t

variable [ValLat L] [OrderBot L] [TopologicalSpace L]

/-- Input to recovery. -/
structure Law (R : Reading D L) (host : L) : Prop extends r.Base R host where
  pressure {ι : Type} [Fintype ι] (i : r.Idx) (x : QCol D)
    {p : Pens ι (r.stage i).Tpl} (hp : p.Nonneg) (t : ℝ) :
    (R.h x).P (p.map (r.eval i)) t = (r.stage i).W 0 x p t

/-- Output of recovery. -/
structure Recovery (R : Reading D L) (host : L) : Prop extends R.Law host where
  ok (i t) : R.OK (r.eval i t)
  deg (i t x) : (R.h x).deg (r.eval i t) = (r.stage i).h 0 x t
  of_axes {A} : R.Visible A → (∀ d, (R.h (QMat.unitCol d)).Reg A) → R.OK A
  recover {A} : R.OK A →
    ∃ (i : ℕ → r.Idx) (t : ∀ n, (r.stage (i n)).Tpl) (Q : ℕ → HMat D),
      (∀ n, (r.stage (i n)).Strong 0 (t n) (Q n)) ∧
      Tendsto (fun n => r.eval (i n) (t n)) atTop (𝓝 A) ∧
      Tendsto Q atTop (𝓝 (R.q A)) ∧
      Tendsto (fun n => R.q (r.eval (i n) (t n))) atTop (𝓝 (R.q A))

end Run


class Kit.Recovery (s : Kit) : Prop where
  out {Ω : Samples} {D C : Type} [Finite D] [Finite C] [Nonempty D] {a : D → C}
    {G : Sheet} [G.Length] [G.Complete]
    {r : Run s Ω a G.Cut} {R host} : r.Law R host → r.Recovery R host

end OAI.NumberTheory.BSD.RADCOM.C10
