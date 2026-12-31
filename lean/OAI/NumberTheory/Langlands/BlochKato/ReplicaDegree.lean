module

public import OAI.NumberTheory.Langlands.BlochKato.ReplicationReplica
public import OAI.NumberTheory.Langlands.BlochKato.Grades
public import OAI.NumberTheory.Langlands.Concave.Pick

/-!
# Replica interactions and degrees

Definitions for Paper 9 SW-R2. Interaction replicated on chosen realizers;
will be independent of those under the law. Degrees characterized by
proximal recovery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Filter
open scoped Topology

variable {K : LabelKit} {G H : Geo K}
variable (d : PosReal)

/-- Replicated interaction. -/
def Interaction.repl (J : Interaction G H) : Interaction (replica d G) (replica d H) where
  val x z := limUnder UFrame.omega.f fun n =>
    repScale d n ^ 2 * J (repRealizer x n) (repRealizer z n)

/-- Replicated list. -/
def Test.repl (T : Test G) : Test (replica d G) where
  ι := T.ι
  H i := replica d (T.H i)
  J i := (T.J i).repl d
  w := T.w

variable {A : Lab K}

variable {d}

/-- Simultaneous realization of local references. -/
def Test.RepRefs (T : Test G) (u : ∀ n : ℕ, T.Refs (rep n A)) (z : (T.repl d).Refs A) : Prop :=
  ∀ i : T.ι, RepTo (fun n => u n i) (z i)

def Test.refRealizer (T : Test G) (z : (T.repl d).Refs A) (n : ℕ) : T.Refs (rep n A) :=
  fun i => repRealizer (z i) n

/-- Recovery of proximal problems on the replica.
Degree values measured in replica units, i.e. both scores and cut
degrees in new units, hence `repScale ^ 2`; time parameter unchanged. -/
structure RepRecovers (f : ∀ n : ℕ, Concave (State G (rep n A)))
    (g : Concave (State (replica d G) A)) : Prop where
  tendsto_M {u : RepSeq G A} {x} (hu : RepTo (d := d) u x) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => repScale d n ^ 2 * (f n).M t (u n)) UFrame.omega.f (𝓝 (g.M t x))
  repTo_prox {u : RepSeq G A} {x} (hu : RepTo (d := d) u x) {t : ℝ} (ht : 0 < t) :
    RepTo (fun n => (f n).prox t (u n)) (g.prox t x)

variable (d)

/-- Replicate a family of degrees. For use with free (unaugmented)
degrees satisfying the law. -/
def Family.repl (f : Family G) : Family (replica d G) :=
  ⟨fun A => Concave.pickAt 0 (RepRecovers (fun n => f (rep n A)))⟩

theorem Family.zero_mem_repl (f : Family G) (A : Lab K) : 0 ∈ (f.repl d A).dom :=
  Concave.pickAt_mem ..

/-- Replicate the two degrees separately. -/
def Grades.repl (D : Grades G) : Grades (replica d G) :=
  ⟨fun A => ⟨D.h.repl d A, D.v.repl d A, 0, D.h.zero_mem_repl d A, D.v.zero_mem_repl d A⟩⟩

@[simp] theorem Grades.repl_h (D : Grades G) : (D.repl d).h = D.h.repl d := rfl

@[simp] theorem Grades.repl_v (D : Grades G) : (D.repl d).v = D.v.repl d := rfl

end OAI.NumberTheory.Langlands.BlochKato
