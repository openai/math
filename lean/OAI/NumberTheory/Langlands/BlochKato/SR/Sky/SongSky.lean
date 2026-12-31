module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky.Thread
public import OAI.NumberTheory.Langlands.BlochKato.SR.Broadcast
import OAI.NumberTheory.Langlands.BlochKato.SR.Tour
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap
import OAI.NumberTheory.Langlands.BlochKato.SR.Crown.Seeds

/-!
# Baseline rendering recovers the sky degrees
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Sky
variable {Y : Sky T}


lemma thread_render (h : Y.Stable) (hu : Y.U.f ≤ atTop)
    (ha : ∀ p, (Y.A p).Broadcast) (o : Bool) (a : T.R) :
    ∃ N, ∃ h : Y.Rolled o a N, ∃ ch cv,
      (realize h).RecoversPair ((Y.G o).d a) (Y.spoolPair o a N) ch cv := by
  let q : Edit T a := 0
  let N (p) := (Y.A p).s.copies p
  let r p := (Y.A p).tour o q p
  let Z p := (r p).World
  let s p := (Y.A p).play (r p) ((Y.A p).rough a)
  have h₁ : Tracks (Y := fun p => (Y.A p).g.X a) Y.U (Y.Z.rep a) := Y.Z.tends a
  have h₂ : ∀ p, Tracks (Y := Z p) T.U (s p) := fun p => (ha p).rolls _
  have h₃ : ∀ p, ∃ ch cv, SketchPair T.U (s p) (((Y.A p).G o).d a)
      (r p).score ch cv (r p).tax := by
    intro p
    rw [← (ha p).quiet]
    obtain ⟨_,songs⟩ := (ha p).songs a
    obtain ⟨ch,cv,g⟩ := songs.play o Edit.valid_zero (N p)
    exact ⟨ch,cv,g.toSketchPair⟩
  choose ch cv hs using h₃
  have hc : h₁.ur.RecoversPair ((Y.G o).d a) (fun p => ((Y.A p).G o).d a) 0 0 :=
    (h.crown.orient o).recover a
  exact ⟨N,h₁.prod (Z := Z) (s := s) h₂, fun p => ch p.1 p.2, fun p => cv p.1 p.2,
    h₁.composePair (Z := Z) (s := s) (k := fun p => (r p).score) h₂ hc hs 
      (Arena.tax_tour _ hu Y.A o q)⟩

public theorem thread (h : Y.Stable) (hu : Y.U.f ≤ atTop)
    (ha : ∀ p, (Y.A p).Broadcast) : Y.Thread where
  pricing o p a := (ha p).zero o a
  recover := thread_render h hu ha

end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
