module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.RawTest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

/-!
# Projection credential

We will show the comparison `α` can be taken to be a projection:
induced by vertex-local maps preserving each edge incidence.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Filter
open TP FIN Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {P : Point} (T : Zoom P)
    {V E : Type} {x y : E → V} (D : RawTest P.R x y) (h : ℕ → ℕ)
    {Δ W U : Type}
    [AddCommGroup W] [Module T.target.R W]
    [AddCommGroup U] [Module T.target.R U]

/-- Here
* W: space of solutions; U: larger input space (arbitrary vertex data);
* coin e u: the edge e incidence holds on the input side;
* φ: projections of inputs into entrance data at each vertex of the test.

We require matching on **each individual edge**, and
that α is induced by these projections on solution tuples. -/
def Witnesses (coin : E → U → Prop) (unit : W → U)
    (α : W →ₗ[T.target.R] Δ → Bool → T.Obj (fun n => ∀ i, ((D.t i).X (h n)).H 1))
    (φ : ∀ i, U →ₗ[T.target.R] Δ → Bool → T.Obj (fun n => ((D.v i).X (h n)).H 1)) : Prop :=
    (∀ e u, coin e u → ∀ j k, ∀ᶠ ω in T.env,
      ∃ a b c d, D.Match _ e
        (T.rep (φ (x e) u j k) ω) (T.rep (φ (y e) u j k) ω) a b c d) ∧
    (∀ i w j k, ∀ᶠ ω in T.env,
      ((D.out i).f _).H 1 (T.rep (φ i (unit w) j k) ω) = T.rep (α w j k) ω i)

variable {T D h}
variable {coin : E → U → Prop} {unit : W → U}
    {α : W →ₗ[T.target.R] Δ → Bool → T.Obj (fun n => ∀ i, ((D.t i).X (h n)).H 1)}

/-- If all edges hold on a solution, the projection lands in test outputs. -/
lemma Witnesses.mem [Finite E] [Finite V] {φ} (p : Witnesses T D h coin unit α φ)
    (w : W) (all : ∀ e, coin e (unit w)) (j k) :
    α w j k ∈ T.submodule (fun n => D.goal (h n)) := by
  obtain ⟨meet,out⟩ := p
  change ∀ᶠ ω in T.env, T.rep (α w j k) ω ∈ _
  filter_upwards [eventually_all.mpr (fun e => meet e _ (all e) j k),
    eventually_all.mpr (fun i => out i w j k)]
    with ω e o
  exact (D.mem_goal _).mpr ⟨fun i => T.rep (φ i (unit w) j k) ω,e,o⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
