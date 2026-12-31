module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Choir
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.ReachLift
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.ResidueSpeed
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.CornerClosure

/-!
# Chime production closure
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local
open Studio

variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {B : Spools E.R D} {n : ℕ → Pin →+o D} {G : ℕ → Globe}

private theorem close {C : Carillon B n G} {good : ℕ → D → Prop}
    (H : Belfry C good) (st : ∀ p [Fact p.Prime], Stalks p) :
    ∃ L : Chimes C, L.OnAir st := by
  refine H.finish st ?_
  intro p _ i M hm t ht d hd
  let v : Peal B p := ⟨n,G,C,good,H,i,st p,t,ht,d,hd⟩
  exact v.tuned (fun _ => v.residue_speed) hm

public theorem choir : Choir := by
  constructor
  intro K _ _ _ _ _ _ V G C primed reveals works sync
  have input := Choir.fixed V C reveals sync
  obtain ⟨L,air⟩ := close (Choir.stage primed C works input) (fun p _ => (exists_stalks p).some)
  exact ⟨L,Choir.reachable primed input L air⟩
