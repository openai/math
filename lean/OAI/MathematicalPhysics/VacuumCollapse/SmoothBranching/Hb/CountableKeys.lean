module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program

/-!
# Countability of keys

In particular, a topology helper for convergence of programs. To use
instances, `open scoped Hb.CountableKeys`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CountableKeys

set_option autoImplicit false
public section

open Code

/- To quickly prove countability for these inductives (nonrecursive,
countably many choices at each parameter), reason with the cocountable
filter. Avoidance of one fixed value holds cocountably; thus, by the
eliminator of the inductive, avoidance of *every* value simultaneously
holds cocountably. -/

variable {α : Type}

private def Large (p : α → Prop) := Set.Countable {i | ¬ p i}

private lemma test (h : Large fun i : α => ∀ x, i ≠ x) : Countable α := by
  rw [← Set.countable_univ_iff]
  unfold Large at h
  refine h.mono ?_
  exact fun i _ hall => hall i rfl

private lemma of_all {p : α → Prop} (h : ∀ i, p i) : Large p := by simp [Large, h]

private lemma avoid (x : α) : Large (· ≠ x) := by simp [Large]

private lemma peel {p q : α → Prop} {r : Prop}
    (hp : Large p) (h : Large q → r) (hpq : Large fun i => p i → q i) : r := by
  apply h
  unfold Large at *
  refine (hp.union hpq).mono ?_
  exact fun i hi => or_iff_not_imp_left.mpr fun hpi himp => hi (himp (not_not.mp hpi))

private lemma each {β : Type} [Countable β] {p : α → β → Prop}
    (h : ∀ b, Large fun i => p i b) : Large (fun i => ∀ b, p i b) := by
  unfold Large at *
  refine (Set.countable_iUnion h).mono ?_
  exact fun i hi => Set.mem_iUnion.mpr (not_forall.mp hi)

local macro "count_keys " elim:ident : tactic => `(tactic|
  (apply test
   have h := of_all fun i => @$elim (fun x => i ≠ x)
   revert h
   repeat first
   | with_reducible exact id
   | refine peel ?_ ?_
     · repeat first
       | with_reducible exact avoid _
       | refine each fun _ => ?_))

scoped instance keyKind : Countable Kind := by count_keys Kind.rec
scoped instance keyGate : Countable Gate := by count_keys Gate.rec
scoped instance keyTerminal : Countable Terminal := by count_keys Terminal.rec
scoped instance keyWire : Countable Wire := by count_keys Wire.rec
scoped instance keyRoute : Countable Route := by count_keys Route.rec
scoped instance keyNode : Countable Node := by count_keys Node.rec
scoped instance keyLink : Countable Link := by count_keys Link.rec
scoped instance keyArm : Countable Arm := by count_keys Arm.rec
scoped instance keyCord : Countable Cord := by count_keys Cord.rec
scoped instance keySocket : Countable Socket := by count_keys Socket.rec
scoped instance keyRow : Countable Row := by count_keys Row.rec
scoped instance keyKnob : Countable Knob := by count_keys Knob.rec
scoped instance keyTiltKey : Countable TiltKey := by count_keys TiltKey.rec

scoped instance program : SecondCountableTopology Program :=
  have hc : Topology.IsInducing (fun p : Program => (p.knob,p.bridge,p.ray,p.source)) := ⟨rfl⟩
  hc.secondCountableTopology

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CountableKeys
