module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Refine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationDefs

/-!
# Reeds of hubs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Hub

variable {R : Arith} {K : GField}

/-- Slot/index families at K. -/
@[instance_reducible]
def reed (x : Hub R) (K : GField) : Reed K x.X.Cut :=
  ⟨x.slot K, x.L⟩

/-- Data cover fields contained in K by pullback. -/
def Covers (x : Hub R) (K : GField) : Prop :=
  ∀ {F} (h : F ≤ K) (f), x.slot K (refineSlot h f) = x.slot F f

open Classical in
/-- Assemble a hub covering all fields below K. -/
@[instance_reducible]
def ofReed (X : R.Bundle) (E : Reed K X.Cut) : Hub R where
  X := X
  L := E.index
  slot F f := if h : F ≤ K then E.slot (refineSlot h f) else ⊥

theorem slot_ofReed (X : R.Bundle) (E : Reed K X.Cut) {F} (h : F ≤ K) (f) :
    (ofReed X E).slot F f = E.slot (refineSlot h f) :=
  dite_eq_left h

theorem covers_ofReed (X : R.Bundle) (E : Reed K X.Cut) :
    (ofReed X E).Covers K := by
  intro F h f
  rw [slot_ofReed _ _ le_rfl, refineSlot_refl, slot_ofReed _ _ h]

theorem reed_ofReed (X : R.Bundle) (E : Reed K X.Cut) :
    (ofReed X E).reed K = E := by
  have h : (ofReed X E).slot K = E.slot := by
    funext f
    rw [slot_ofReed _ _ le_rfl, refineSlot_refl]
  exact congrArg (fun t => Reed.mk t E.index) h

theorem Covers.refine {x : Hub R} (hc : x.Covers K) {F E} (h : F ≤ E)
    (g : E ≤ K) (f) :
    x.slot E (refineSlot h f) = x.slot F f := by
  rw [← hc g, refineSlot_refineSlot, hc]

theorem Covers.child {x : Hub R} (hc : x.Covers K) (i) : (x.child i).Covers K :=
  fun h f => congrArg (x.projG i).push (hc h f)

theorem reed_child (x : Hub R) (K : GField) (i) :
    (x.child i).reed K = (x.reed K).project i (x.projG i).push := rfl

end Hub

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
