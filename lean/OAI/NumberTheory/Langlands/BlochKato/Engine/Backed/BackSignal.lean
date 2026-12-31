module

public import OAI.NumberTheory.Langlands.BlochKato.BackFloat
import OAI.NumberTheory.Langlands.BlochKato.Engine.Backed.BackValue
import OAI.NumberTheory.Langlands.BlochKato.Pickup.ReadLaw
import OAI.NumberTheory.Langlands.BlochKato.Log
import OAI.Analysis.Langlands.Age.Score.Kernel

/-! # Thermal energy readings through replication -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine.Backed

open Analysis.Langlands

open EN Lab Filter _root_.MeasureTheory TimeGroup Topology

variable {A : Lab finiteKit}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {p : Nat.Primes} {M : Mesh}
  {s : Script B.D A}

variable {d : PosReal}
variable [ReplicaAPI] (h : E.Backed d)
  {x : State (replica d E.X) A} {y : RepSeq E.X A} (hy : RepTo y x)
include h hy


lemma limit_spectral (hs : s.Valid) {f} (hf : B.score.Test f) :
    Tendsto (fun n => repScale d n ^ 2 * E.spectral (s.copies n) f (y n))
      UFrame.omega.f (𝓝 ((E.repl d).spectral s f x)) := by
  simp only [spectral, mul_right_comm (Age.rt _) _ (B.score.K f _)]
  refine h.limit_rel hy hs fun g => ?_
  simpa only [Age.sig_apply, mul_right_comm (Age.rt _) _ (B.score.K f _)] using hf.integrable_K g

variable [SecondCountableTopology G]
  {P : Plan (E.repl d).remote A} {F : Fan} {t : Tilts G F P.both A}

lemma limit_signal (hp : P.Valid) (ht : (E.repl d).Allows P t)
    {v : Pickup G F P.both} (hv : v.Valid B t)
    (r : ∀ n, E.remote.Refs (rep n A)) :
    Tendsto (fun n => repScale d n ^ 2 *
        E.signal (P.below n (r n)) (t.below d n) v (y n))
      UFrame.omega.f (𝓝 ((E.repl d).signal P t v x)) := by
  rw [signal_leak hv x]
  have e n := signal_leak (E := E) (P := P.below n (r n)) (hv.below d n) (y n)
  simp only [e, mul_add]
  refine (h.limit_spectral hy hp.rel hv.test).add (Pickup.read_tendsto hv ?_)
  intro k p j w hw
  simp only [hp.cell_below]
  exact (h.leak_float hy (hp.cell k) (ht.good _ p.property) (ht.valid k p) j).test w
    (hw.integrable le_top)

end OAI.NumberTheory.Langlands.BlochKato.Engine.Backed
