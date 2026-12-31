module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Author
import OAI.NumberTheory.Langlands.LatticeModifications.TiePull

/-!
# Ripeness of intersections on the orchard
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

variable {t} {c : County g K I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

lemma Author.ripe (h : t.Author) (hc : c.Mild U x) : Ripe (t.purse c x) U x.shape := by
  let hm := h.toLocated.matches_port hc.stable x
  constructor
  · intro A z r
    obtain ⟨m,hw⟩ := h.fertile hc A z r
    exact ⟨m, hm.pass_iff_wins.mpr hw⟩
  · refine Supple.of_forall
      (p := fun w : c.Port => t.port x w (hc.stable.good w)) (fun w => ?_) ?_
    · let k := hc.stable.good w
      exact (h.supple hc w k).pull_emb (X := fun _ => W) (fun _ => t.turn ⟨w.d, k⟩)
    · intro A z _ m
      rw [hm.pass_iff_wins]
      exact ⟨fun h w => h w _, fun h w _ => h w⟩

end Orchard.Tree
end OAI.NumberTheory.Langlands.ArithmeticShtukas
