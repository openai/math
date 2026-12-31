module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Sea
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Smooth
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft

/-!
# Calm from readiness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable {F : Face}

abbrev steady (a : Room K r) (F : Face) : Prop :=
  Foundation (station a F) (a.raw.lamp a.recd)

lemma steady_of_age {L : Layout S} {s : ℕ → ℕ} {d : Deck a.U}
    (h : (a.years L).Age a.U a.btn s d F a.recd) :
    steady a F where
  toAdjusted := Theme.Records.adjusted h.decks
  furnished i := (h.lamp i).toFurnished
  bound := ⟨1, .of_forall fun i => (h.lamp i).unit.le⟩
  positive := h.bright

lemma Buoyant.mini (g : steady a F)
    {b : LotBatch a} {ℓ : Qty} (h : Buoyant F ℓ b) : Mini b := by
  obtain ⟨_,_,_,w⟩ := h
  exact ((moment g.pad w).swarm w.white).rankBound g

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
