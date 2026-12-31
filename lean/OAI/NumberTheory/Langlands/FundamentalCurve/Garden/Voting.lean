module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ballot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionPersistence
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PassLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI

/-! # Ballot in an unrestricted ultrapower -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}

variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {I : Type} {U : UFrame I} {S : Arith}
variable {u : ALim U (fun _ => R) (Map.id S)} {φ : Map R S}

lemma vote_places [LimitSpecAPI] {ps : Set Nat.Primes}
    (diag : Diagonal u.pass φ) (places : P.ValidOn ps) :
    ∃ Q : PrimePlaces S, Q.ValidOn ps ∧
      ∃ eq : ∀ p, φ.place (P.place p) = Q.place p,
        ∀ p ∈ ps, (diag.place (eq p)).Spec (fun _ => P.spec p) (Q.spec p) := by
  let v p := φ.place (P.place p)
  have ex p : ∃ t' : Specialization (v p), p ∈ ps → t'.Good ∧
      (diag.place rfl).Spec (fun _ => P.spec p) t' := by
    by_cases hp : p ∈ ps
    · let := places.spec hp
      obtain ⟨t',g⟩ := LimitSpecAPI.spec (diag.place rfl) (fun _ => P.spec p)
      exact ⟨t',fun _ => g⟩
    · exact ⟨(v p).canSpec,fun hx => (hp hx).elim⟩
  choose sp g using ex
  let Q : PrimePlaces S := ⟨v,sp⟩
  have valid : Q.ValidOn ps := {
    weight := places.weight
    coprime := fun hp hq ne => (φ.coprime_iff rfl rfl).mpr (places.coprime hp hq ne)
    spec := fun hp => (g _ hp).1 }
  exact ⟨Q,valid,fun _ => rfl,fun _ hp => (g _ hp).2⟩

variable [FormCompleteAPI] [FormTorsionCompleteAPI]
variable [TapeMap.PhaseAPI]
variable [U.CI]

omit [TapeMap.PhaseAPI] in
lemma ambient (h : Fair l m) (u : ALim U (fun _ => R) (Map.id S)) : S.Ambient :=
  letI := h.ambient
  letI := FormCompleteAPI.limit u
  letI := FormTorsionCompleteAPI.complete S
  u.ambient

lemma vote (h : Fair l m) (hs : s.Valid) (diag : Diagonal u.pass φ)
    {Q : PrimePlaces S} (valid : Q.ValidOn t.uses)
    (eq : ∀ p, φ.place (P.place p) = Q.place p) :
    ∃ (t' : Tape Q L) (l' : t'.Label G), ∃ m' s',
      ScalarBallot u.pass φ l m s l' m' s' := by
  have places := h.tape.places
  have hm : φ.Matches P Q t.uses :=
    ⟨diag.strong, places, valid, fun p => eq _⟩
  let := h.ambient
  let := ambient h u
  have k : PhaseMorph φ l m (l.map φ Q) (m.extend φ Q) :=
    ⟨h.toUnitPhase, ⟨TapeMap.PhaseAPI.phase_map hm h.toPhase,
      TapeMap.TapeAPI.full_map hm h.full, h.mult⟩, diag.strong, eq,
      rfl, rfl, fun _ _ => rfl⟩
  exact ⟨_,_,_,_,⟨k,⟨diag⟩,h.ambient,ambient h u⟩,hs,hs.post φ.toTMap,fun _ => rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
