module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Comparison
public import OAI.ArithmeticGeometry.Langlands.Viaduct.ExperimentTheorem

/-!
# Arithmetic comparison and projection: conclusions

Propositions for the final statements.

* `BridgeConclusion`: both orientations of `Joint.Bridge`.
* `TwiceConclusion`: `Twice` (additive projection in both orientations)
  from high and from low to the scalar system, and more generally to any
  stage (subsystem given by a closed normal subgroup).
* `StageConclusion`: how this covers levels and directed closures.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {c : Camera}

/-- Comparison, support, decision. -/
def BridgeConclusion (E : Exhibit T c) : Prop :=
  ∃ (_ : B.R.wires.Complete) (_ : E.N.L.Complete)
    (_ : B.D.sub.sys.Complete) (_ : T.D.sub.sys.Complete),
    E.J.Bridge E.incl T.D.sub.incl E.low T.D.fiber.action E.g E.law ∧
    E.J.op.Bridge E.incl.op T.D.sub.incl.op E.low.op (opAct T.D.fiber.action) E.g E.law

/-- Kernel-invariant system. -/
def IsStage (T : Tower B) (U : B.R.wires.Sub) : Prop :=
  ∃ N : Subgroup T.K, N.Normal ∧ IsClosed (N : Set T.K) ∧ U = T.D.fiber.fix N

/-- Tensorial projection to scalar system and to stages. -/
def TwiceConclusion (E : Exhibit T c) : Prop :=
  ∃ (_ : B.R.wires.Complete) (_ : E.N.L.Complete)
    (_ : B.D.sub.sys.Complete)
    (_ : B.R.wires.Independent) (_ : E.N.L.Independent),
    (Twice B.D.sub.incl ∧ Twice E.clow) ∧
    ∀ U : B.R.wires.Sub, IsStage T U →
      ∃ (_ : U.sys.Complete) (h : U ≤ T.D.sub),
        Twice U.incl ∧ Twice (E.low.comp (WireSys.Sub.inclusion h))

/-- Coverage of all levels, also for non-chosen straight representatives,
and closure under directed unions. -/
structure StageConclusion (T : Tower B) : Prop where
  level_eq (Q : T.Level) : Q.D.sub = T.D.fiber.fix Q.kernel
  straight_eq {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G} {f : T.K →ₜ* G} :
      m.IsLevel → T.Proj m (TimeGroup.map f) → m.D.sub = T.D.fiber.fix f.toMonoidHom.ker
  directed (s : Set B.R.wires.Sub) :
    s.Nonempty → DirectedOn (· ≤ ·) s → (∀ U ∈ s, IsStage T U) →
    ∃ U, IsStage T U ∧ ∀ {X} (x : B.R.wires.pred X),
      (U.mem x ↔ x ∈ closure {y | ∃ V ∈ s, V.mem y})

namespace StageConclusion

variable (p : StageConclusion T)

include p

theorem level (Q : T.Level) : IsStage T Q.D.sub :=
  ⟨_, inferInstance, Q.isClosed_kernel, p.level_eq Q⟩

theorem straight {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G} {f : T.K →ₜ* G}
    (h : m.IsLevel) (hf : T.Proj m (TimeGroup.map f)) :
    IsStage T m.D.sub :=
  ⟨f.toMonoidHom.ker, inferInstance, isClosed_eq f.continuous continuous_const,
    p.straight_eq h hf⟩

theorem mono : Monotone (fun Q : T.Level => Q.D.sub) := by
  intro Q Q' h
  dsimp only
  rw [p.level_eq, p.level_eq]
  intro _ _ hx
  rw [WireSys.SubRightAct.mem_fix] at hx ⊢
  exact ⟨hx.1, fun g hg => hx.2 g (Tower.Level.kernel_anti h hg)⟩

/-- Specifically: closure using finite subcollections of joint
Lie levels. -/
theorem subtotal {ι : Type*} (q : ι → LieQuotient T.K) :
    let Q (D : Finset ι) : T.Level := .lie (D.sup q)
    (∀ D, (Q D).kernel = ⨅ i ∈ D, (q i).kernel) ∧
    ∃ U, IsStage T U ∧ ∀ {X} (x : B.R.wires.pred X),
      (U.mem x ↔ x ∈ closure {y | ∃ D, (Q D).D.sub.mem y}) := by
  classical
  intro Q
  constructor
  · intro D
    change (D.sup q).kernel = _
    induction D using Finset.induction_on with
    | empty => simp [LieQuotient.kernel_bot]
    | @insert i D _ ih => rw [Finset.sup_insert, LieQuotient.kernel_sup, ih, Finset.iInf_insert]
  let V D := (Q D).D.sub
  have mon : Monotone V := fun _ _ h => p.mono (Tower.Level.lie_le_lie.mpr (Finset.sup_mono h))
  obtain ⟨U, hU, e⟩ := p.directed (Set.range V) (Set.range_nonempty _)
    mon.directed_le.directedOn_range (by rintro _ ⟨D, rfl⟩; exact p.level _)
  exact ⟨U, hU, fun x => by simpa [V] using e x⟩

end StageConclusion
end OAI.ArithmeticGeometry.Langlands.Viaduct
