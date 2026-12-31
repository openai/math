module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.JogKit
import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.RectsJog
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Spin
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Visit.OK.Bank

/-!
# Turning steps into slides
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Orchard.Tree

open Tender

variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} (t : Tree g K B W)

variable [Author.JogKit]
    {t} (ht : t.Located) (d : Index g K) (he : (t.o d).choir.Echo)
    {l r : Fold g.d.Leg}
include ht he

theorem step_rotate (h : l.Rotate r) : t.Step d l l r := by
  classical
  obtain ⟨m,i,hf,hr,hi,hj⟩ := h
  intro hv hu
  let δ (j : g.d.Leg) := if j = i then -Real.log (t.o d).p else 0
  refine ⟨δ,?_⟩
  intro X s hv' hu'
  constructor
  · exact ⟨rfl,fun _ _ => g.fold_rotate _ hi hj δ
      (by simp [δ]) (by simp +contextual [δ]) _⟩
  · intro n w hw
    exact (Terrain.rects_jog _ he
      (hv.fits _ (ht.prime d) hv') (hu.fits _ (ht.prime d) hu')
      (g.runs_cw _ X s hf hr hi hj) hw n).2

theorem step_wall (h : l.Wall r) (b : Bool) :
    t.Step d l r (cond b r l) := by
  intro hv hu
  refine ⟨0,?_⟩
  intro X s hv' hu'
  have k : ∀ a ∈ s, g.clock.Chamber (t.o d).p (cond b r l) (X a) := by
    rw [ht.prime d]
    intro a ha
    exact (hu' a ha).elim id id
  constructor
  · refine ⟨rfl,fun _ _ => ?_⟩
    rw [ClockData.shift_zero]
    exact congrFun (g.fold_wall _ h b).symm _
  · intro n w hw
    exact (Terrain.rects_jog _ he
      (hu.fits _ (ht.prime d) hu') (hv.fits _ (ht.prime d) hv')
      (g.runs_cross _ X s h b k) hw n).1

end Orchard.Tree
end OAI.NumberTheory.Langlands.ArithmeticShtukas
