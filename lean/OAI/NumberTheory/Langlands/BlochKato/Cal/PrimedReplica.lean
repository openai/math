module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Primed
public import OAI.NumberTheory.Langlands.BlochKato.FlipAPI
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaDegreeAPI
import OAI.NumberTheory.Langlands.BlochKato.Both
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
import OAI.NumberTheory.Langlands.EntropySplit

/-!
# For priming replica engines

For `E` assembled from a stage, with replica degrees and replica eyes, `Primed E`
is reduced to

* cone, split and rate properties
* stock and rotor laws here
* optical laws for replica eyes (including flip invariance).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab _root_.Filter

variable {G : Geo finiteKit} [IsCone G]
variable [FlipAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI]

def flipRotor (d : PosReal) (G : Geo finiteKit) : Rotor (replica d G) :=
  fun _ _ => ⟨repFlipLeft, FlipAPI.dist_repFlipLeft, FlipAPI.repFlipLeft_invol⟩

variable (d : PosReal) {D : Grades G}

theorem stock_repl (h : Swap G) (hD : D.Law) :
    StockLaw ((D.repl d).mix 1 1) := by
  have m := ReplicaGradesAPI.mix (d := d) hD 1 1
  obtain ⟨l,r⟩ := ReplicaGradesAPI.repl_adds (d := d) h hD
  refine ⟨m.law, l.mix r zero_lt_one zero_lt_one, ?_⟩
  intro A B x hx
  refine FlipAPI.improved h _ ?_ x hx
  intro y hy a ha
  refine .of_forall fun k => ?_
  obtain ⟨q,e⟩ := ReplicaFamilyAPI.flip m k hy
  exact ⟨q, e.symm ▸ ha.le⟩

variable [ReplicaAPI]

theorem flipRotor_law (h : Swap G) (hD : D.Law) :
    RotorLaw ((D.repl d).mix 1 1) (flipRotor d G) where
  projects x := by
    refine ⟨FlipAPI.tends_of_split (isSplit_splitProj _), ?_⟩
    intro y hy
    obtain ⟨a,b,rfl⟩ := FlipAPI.split_of_tends h hy
    simpa only [dist_comm x] using splitProj_min x a b
  rotate {A B} k _ _ x hx := by
    obtain ⟨q,e⟩ := ReplicaFamilyAPI.flip (ReplicaGradesAPI.mix (d := d) hD 1 1) k hx.mem
    change Light _ _ _ (repFlipLeft k x)
    refine ⟨?_, q, ?_⟩
    · have z : repFlipLeft k (0 : State (replica d G) (prod A B)) = 0 := by
        rw [← repEmbed_zero d G _ (k+1), FlipAPI.repFlipLeft_embed (Nat.lt_succ_self k)]
        rw [push_zero]
      rw [← z, FlipAPI.dist_repFlipLeft]
      exact hx.size
    · rw [e]
      exact hx.height
  comm e f k x := (FlipAPI.repFlipLeft_push k e f x).symm


end OAI.NumberTheory.Langlands.BlochKato.Cal
