module

public import OAI.NumberTheory.Langlands.BlochKato.ReplicaDegree
public import OAI.NumberTheory.Langlands.BlochKato.Flip
public import OAI.NumberTheory.Langlands.BlochKato.Family.Works
public import OAI.NumberTheory.Langlands.BlochKato.Swap

/-!
# Replica degrees and interactions: theorem interface

Paper 9 SW-R2.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter
open scoped Topology

class ReplicaInteractionAPI : Prop where
  repl_tendsto {K} {d : PosReal} {G H : Geo K} [IsCone G] {J : Interaction G H} (hJ : J.Law)
      {A} {u : RepSeq G A} {x} {v : RepSeq H A} {z}
      (hx : RepTo u x) (hz : RepTo v z) :
    Tendsto (fun n => repScale d n ^ 2 * J (u n) (v n)) UFrame.omega.f (𝓝 ((J.repl d) x z))
  repl_law {K} {d : PosReal} {G H : Geo K} [IsCone G] {J : Interaction G H} (hJ : J.Law) :
    (J.repl d).Law
  repl_adds {K} {d : PosReal} {G H : Geo K} [IsCone G] {J : Interaction G H} (hJ : J.Law) :
    (J.repl d).Adds

/-- A replicated free degree, with recovery. -/
structure Family.Replicates {K} {d : PosReal} {G : Geo K} (f : Family G)
    (g : Family (replica d G)) : Prop where
  stageLaw : f.Law
  law : g.Law
  recovers (A) : RepRecovers (fun n => f (rep n A)) (g A)

class ReplicaFamilyAPI : Prop where
  repl {K} {d : PosReal} {G : Geo K} [IsCone G] {f : Family G} (hf : f.Law) :
    f.Replicates (f.repl d)
  flip {K} {d : PosReal} {G : Geo K} [IsCone G] {f : Family G} {g : Family (replica d G)}
      (hr : f.Replicates g) {A B} (k) {x} (hx : x ∈ (g (prod A B)).dom) :
    repFlipLeft k x ∈ (g (prod A B)).dom ∧ g (prod A B) (repFlipLeft k x) = g (prod A B) x
  admits {K} {d : PosReal} {G : Geo K} [IsCone G] {f : Family G} {g : Family (replica d G)}
      (hr : f.Replicates g) {T : Test G} (hT : T.Law) (ha : f.Admits T) :
    g.Admits (T.repl d)
  recovers_aug {K} {d : PosReal} {G : Geo K} [IsCone G] {f : Family G} {g : Family (replica d G)}
      (hr : f.Replicates g) {T : Test G} (hT : T.Law) (ha : f.Admits T)
      {A} {u : ∀ n, T.Refs (rep n A)} {z} (hz : T.RepRefs u z) :
    RepRecovers (fun n => f.aug T (u n)) (g.aug (T.repl d) z)
  projects {K} {d : PosReal} {G : Geo K} [IsCone G] (h : Swap G)
      {f : Family G} {g : Family (replica d G)}
      (hr : f.Replicates g) {T : Test G} (hT : T.Law) (ha : g.Admits (T.repl d)) :
    g.Projects (T.repl d)

class ReplicaGradesAPI : Prop where
  repl_law {K} {d : PosReal} {G : Geo K} [IsCone G] {D : Grades G}
      (hD : D.Law) :
    (D.repl d).Law
  mix {K} {d : PosReal} {G : Geo K} [IsCone G] {D : Grades G}
      (hD : D.Law) (a b : ℝ) :
    (D.mix a b).Replicates ((D.repl d).mix a b)
  repl_adds {K} {d : PosReal} {G : Geo K} [IsCone G] (h : Swap G) {D : Grades G} (hD : D.Law) :
    (D.repl d).h.Adds ∧ (D.repl d).v.Adds

end OAI.NumberTheory.Langlands.BlochKato
