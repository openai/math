module

public import OAI.NumberTheory.Langlands.BlochKato.Repeat
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Replica geometry

Paper 9 SW-R1. The specification characterizes the replica as the
completion of an ascending union, compatibly with the entropy-state
structure. No assumptions on the input geometry.

Physical states at stage n are in old units; `repScale d n` is the factor
**multiplying** distances. Thermal parameter unaffected. A realizer is a
sequence converging along the standard free ultrafilter `UFrame.omega`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter
open scoped Topology

variable {K : LabelKit} {G : Geo K}
variable (d : PosReal)

structure ReplicaData (G : Geo K) where
  geo : Geo K
  embed {n : ℕ} {A : Lab K} : State G (rep n A) → State geo A

/-- Specification of replica as completion under doubling. -/
structure IsReplica (G H : Geo K)
    (r : ∀ {n : ℕ} {A : Lab K}, State G (rep n A) → State H A) : Prop where
  dist_embed {n A} (x y : State G (rep n A)) : dist (r x) (r y) = repScale d n * dist x y
  embed_next {n A} (x : State G (rep n A)) : r (repNext x) = r x
  dense (A : Lab K) : Dense (⋃ n, Set.range (@r n A))
  embed_zero (n A) : r (0 : State G (rep n A)) = 0
  embed_push {n A B} (e : Gate A B) (x : State G (rep n A)) :
    r (push ((rep n).gate e) x) = push e (r x)
  embed_tens {n A B} (x : State G (rep n A)) (y : State G (rep n B)) :
    r (repTens x y) = r x ⊗ₑ r y
  embed_warm {n A} (x : State G (rep n A)) (t : ℝ) :
    r (warm x t) = warm (r x) t
  rate (A) : rate H A = d.val ^ 2 * rate G A
  lon_embed {n A} (x : State G (rep n A)) : lon (r x) = repScale d n ^ 2 * lon x

def replicaData (G : Geo K) : ReplicaData G :=
  letI : Nonempty (ReplicaData G) := ⟨⟨G, fun _ => 0⟩⟩
  Classical.epsilon fun e => IsReplica d G e.geo e.embed

/-- The replica geometry. -/
def replica (G : Geo K) : Geo K := (replicaData d G).geo

variable {A : Lab K}

/-- Embed a stage into the replica. -/
def repEmbed {n} : State G (rep n A) → State (replica d G) A :=
  (replicaData d G).embed

/-- Sequences in original units. -/
abbrev RepSeq (G : Geo K) (A : Lab K) := ∀ n : ℕ, State G (rep n A)

variable {d}

/-- Realization by a sequence of stage points. -/
def RepTo (u : RepSeq G A) (x : State (replica d G) A) : Prop :=
  Tendsto (fun n => repEmbed d (u n)) UFrame.omega.f (𝓝 x)

def repRealizer (x : State (replica d G) A) : RepSeq G A :=
  Classical.epsilon fun u => RepTo u x

/-- Return to replica, when sequence converges. -/
def repLimit (d : PosReal) (u : RepSeq G A) : State (replica d G) A :=
  Classical.epsilon fun x => RepTo u x

/-- Existence theorem for the replica geometry (also cone property). -/
class ReplicaAPI : Prop where
  isReplica {K : LabelKit} (d : PosReal) (G : Geo K) : IsReplica d G (replica d G) (repEmbed d)
  cone {K : LabelKit} (d : PosReal) (G : Geo K) [IsCone G] : IsCone (replica d G)

attribute [instance] ReplicaAPI.cone

end OAI.NumberTheory.Langlands.BlochKato
