module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.KernelIso

/-!
# Independent replicas, using per-site leg products

Free syntax for the replication step separates several proofs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ}

namespace Theme

variable (x y : Theme c B L)

abbrev pull (f : L' → L) : Theme c B L' :=
  ⟨x.plate.pull f, x.score, x.format⟩

abbrev rename (e : Equiv.Perm Var) : Theme c B L :=
  ⟨x.plate.rename e, x.score, x.format⟩

abbrev pair : Theme c B L :=
  ⟨x.plate.pair y.plate, fun b t => x.score b t.1 + y.score b t.2,
    fun b => (x.format b).prod (y.format b)⟩

end Theme

namespace Leg

variable (g h : Leg c B L)

abbrev pull (f : L' → L) : Leg c B L' :=
  ⟨g.I, g.score, g.val ∘ f⟩

abbrev rename (e : Equiv.Perm Var) : Leg c B L :=
  ⟨g.I, g.score, fun l t i => MvPolynomial.rename e (g.val l t i)⟩

abbrev pair : Leg c B L :=
  ⟨g.I × h.I, fun b t => g.score b t.1 + h.score b t.2,
    fun l t => g.val l t.1 * h.val l t.2⟩

end Leg

namespace Snapshot

variable [Finite L] [Finite L'] (x y : Snapshot c B τ L)

abbrev pull (f : L' → L) : Snapshot c B τ L' :=
  ⟨x.osc.pull f, fun b => ((x.kit b).pull f).stock, x.cash.pull f, x.cap,
    x.theme.pull f, fun j => (x.leg j).pull f⟩

abbrev rename (e : Equiv.Perm Var) : Snapshot c B τ L :=
  ⟨x.osc.rename e, fun b => ((x.kit b).rename e).stock, x.cash, x.cap.pull e.symm,
    x.theme.rename e, fun j => (x.leg j).rename e⟩

abbrev blend : Snapshot c B τ L :=
  ⟨x.osc.union y.osc, fun b => x.stock b ∪ y.stock b, x.cash * y.cash,
   Caps.merge x.osc.dom x.cap y.cap, x.theme.pair y.theme, fun j => (x.leg j).pair (y.leg j)⟩

inductive Replica (x₀ : Snapshot c B τ L) :
    ℕ → ∀ {M : Type} [Finite M], Snapshot c B τ M → Prop
  | single : Replica x₀ 1 x₀
  | pull {n M M'} [Finite M] [Finite M'] (f : M' → M) {x} :
    Replica x₀ n x → Replica x₀ n (x.pull f)
  | rename {n M} [Finite M] (e : Equiv.Perm Var) {x : Snapshot c B τ M} :
    Replica x₀ n x → Replica x₀ n (x.rename e)
  | blend {n m M} [Finite M] {x y : Snapshot c B τ M} :
    Replica x₀ n x → Replica x₀ m y → Disjoint x.osc.dom y.osc.dom →
    Replica x₀ (n+m) (x.blend y)

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
