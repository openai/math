module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ParadeRhythm.Rhythm

/-!
# Right rhythm, constant beat
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

abbrev ticker (U : UFrame I) (t : Tempo V) : ParadeRhythm U (fun _ => V) (U.bindConst V) :=
  ⟨.id _, t.right U, fun _ => t⟩

abbrev podium (U : UFrame I) (V : UFrame J) : U.Branch (U.bindConst V) :=
  .left U (fun _ => V)

lemma ticker_steady (U : UFrame I) {t : Tempo V} (h : t.Valid) : (ticker U t).Steady where
  valid := h.play (U.rightPlayback V)
  good := .of_forall fun _ => h
  sync := .of_forall (h.sample U)

lemma ticker_roll {s : Tempo U} {t : Tempo V} (hs : s.Valid) (ht : t.Valid) :
    s.roll (podium U V) ≤ (ticker U t).t :=
  Tempo.left_le_right hs ht

namespace Gov

abbrev tick (H : Gov g W L) (U : UFrame I) (i : H.Pad V) : H.Pad (U.bindConst V) :=
  i.piece Sigma.snd (i.tempo.right U)

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
