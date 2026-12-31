module

public import OAI.NumberTheory.Langlands.EN.Em.EmitterBasic
public import OAI.NumberTheory.Langlands.EN.Em.ClosedEm
public import OAI.NumberTheory.Langlands.EN.GoodWorld
public import OAI.NumberTheory.Langlands.GradeDefs

/-!
# Grading the state and references together

Interface for P7 wave-entropy joint grading EN7, and status of minimizers
on the full cone for bounded emitter references or completed-emitter
references (see also EN5).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open ALab

variable {K : LabelKit} {V : Type}

namespace World
variable (W : World K V)

/-- Emitter references. -/
abbrev EmRefs (S : RefSpec V) (A : ALab K) :=
  (i : S.ι) → Em (W.geo (S.site i)) A

/-- Completed-emitter references condition. -/
def ClosedRefs (S : RefSpec V) (A : ALab K) (z : W.Refs S A.lab) : Prop :=
  ∀ i, z i ∈ Em.closedEm _ A

variable (S : RefSpec V) {A L Q : ALab K}

/-- Grades on references. -/
def refQuot (p : Flag A L Q) (z : W.Refs S L.lab) : W.Refs S Q.lab :=
  fun i => p.quot (z i)

def refKer (p : Flag A L Q) (z : W.Refs S L.lab) : W.Refs S A.lab :=
  fun i => p.ker (z i)

end World

class EmJointTheorem : Prop where
  em_min {K : LabelKit} {V : Type} (W : World K V) [GoodWorld W]
    (S : RefSpec V) (h : S.Valid W.wt)
    {A : ALab K} (z : W.EmRefs S A) :
    ∃ x : Em W.gen A, x.state = W.minimizer S (fun i => (z i).state)
  em_min_closed {K : LabelKit} {V : Type} (W : World K V) [GoodWorld W]
    (S : RefSpec V) (h : S.Valid W.wt)
    {A : ALab K} {z : W.Refs S A.lab} (hz : W.ClosedRefs S A z) :
    W.minimizer S z ∈ Em.closedEm W.gen A
  quot_closed {K : LabelKit} {G : Geo K} [Control G] [Split G]
    {A L Q : ALab K} (p : Flag A L Q) {x} (hx : x ∈ Em.closedEm G L) :
    p.quot x ∈ Em.closedEm G Q
  ker_closed {K : LabelKit} {G : Geo K} [Control G] [Split G]
    {A L Q : ALab K} (p : Flag A L Q) {x} (hx : x ∈ Em.closedEm G L) :
    p.ker x ∈ Em.closedEm G A
  cost_grade_joint {K : LabelKit} {V : Type} (W : World K V) [GoodWorld W]
    (S : RefSpec V) (h : S.Valid W.wt)
    {A L Q : ALab K} (p : Flag A L Q)
    {z : W.Refs S L.lab} (hz : W.ClosedRefs S L z)
    (x : State W.gen L.lab) :
    W.cost S (W.refQuot S p z) (p.quot x) + W.cost S (W.refKer S p z) (p.ker x) ≤ W.cost S z x
  min_grade_joint {K : LabelKit} {V : Type} (W : World K V) [GoodWorld W]
    (S : RefSpec V) (h : S.Valid W.wt)
    {A L Q : ALab K} (p : Flag A L Q)
    {z : W.Refs S L.lab} (hz : W.ClosedRefs S L z) :
    let m := W.minimizer S z
    let q := W.minimizer S (W.refQuot S p z)
    let k := W.minimizer S (W.refKer S p z)
    dist (p.quot m) q ^ 2 + dist (p.ker m) k ^ 2 ≤
      dist q 0 ^ 2 + dist k 0 ^ 2 - dist m 0 ^ 2

namespace World

alias cost_grade_joint := EmJointTheorem.cost_grade_joint
alias min_grade_joint := EmJointTheorem.min_grade_joint

variable [EmJointTheorem]
variable {W : World K V} [GoodWorld W] {S : RefSpec V} {A L Q : ALab K}

theorem ClosedRefs.refQuot {z : W.Refs S L.lab} (hz : W.ClosedRefs S L z) (p : Flag A L Q) :
    W.ClosedRefs S Q (W.refQuot S p z) :=
  fun i => EmJointTheorem.quot_closed p (hz i)

theorem ClosedRefs.refKer {z : W.Refs S L.lab} (hz : W.ClosedRefs S L z) (p : Flag A L Q) :
    W.ClosedRefs S A (W.refKer S p z) :=
  fun i => EmJointTheorem.ker_closed p (hz i)

theorem ClosedRefs.min_mem {z : W.Refs S A.lab} (hz : W.ClosedRefs S A z) (h : S.Valid W.wt) :
    W.minimizer S z ∈ Em.closedEm W.gen A :=
  EmJointTheorem.em_min_closed W S h hz

variable (W S)

/-- Minimizer as an emitter. -/
def emMin (h : S.Valid W.wt) (z : W.EmRefs S A) : Em W.gen A where
  state := W.minimizer S (fun i => (z i).state)
  capped := by
    obtain ⟨x, hx⟩ := EmJointTheorem.em_min W S h z
    exact hx ▸ x.capped
  emits := by
    obtain ⟨x, hx⟩ := EmJointTheorem.em_min W S h z
    exact hx ▸ x.emits

theorem state_emMin (h : S.Valid W.wt) (z : W.EmRefs S A) :
    (W.emMin S h z).state = W.minimizer S (fun i => (z i).state) := rfl

end World
end OAI.NumberTheory.Langlands.EN
