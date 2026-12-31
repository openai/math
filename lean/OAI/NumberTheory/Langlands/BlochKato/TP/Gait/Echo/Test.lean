module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.EchoAPI.RampaAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Search
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Readout
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Written

/-!
# The test given comb guarantees
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale MUL

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} [Fintype J] {r : Radar K J} {I : ℕ → Type} {T : Track K I}
  {A : Aura K} (h : A.Shines r.R) (q : QBatch I)
  (ok : T.OK r A) (hear : Heard r T.toDial)
  {l : LieQuotient K}
  {M : Fleet (A.dust I).X}
  (rated : Rated r l) (lease : YLease h.toStageLights q l r.S M)
  {d : HZ} (hd : Den d)
  {a : Slip A T.ar} {b : J → Slip A T.br}
  {s : (A.dust I).X.W T.a} {t : J → (A.dust I).X.W T.b}
  (ha : (h.rubbing q ok.aTab).Rep d a s)
  (hb : ∀ j, (h.rubbing q ok.bTab).Rep d (b j) (t j))
  (i : J)

include hear rated lease ha hb

private lemma roundtrip (c : J → Slip A T.vr) (hits : ∀ j, Hits r T i j (b j) (c j)) :
    Resonant (h.dust_ok q) (ok.juiced.den.mul hd) ok.gPay ok.wPay
      (discrepancy (fun j => M.move (fun z => r.X z i j) T.x T.y T.E (T.fee r.S))
        ok.aPay ok.bPay s t) ↔
    ∃ u w ε, A.T.Smudge (A.etching T.vr) (Factor T.p * d).intReal ε ∧
      Evidence r T i a b ε c u w := by
  let := rated.valid
  obtain ⟨a, rfl⟩ := (h.readEtch q ok.aTab).surjective a
  obtain ⟨b, rfl⟩ := Function.Surjective.comp_left (h.readEtch q ok.bTab).surjective b
  obtain ⟨c, rfl⟩ := Function.Surjective.comp_left (h.readEtch q ok.vTab).surjective c
  unfold Resonant
  rw [← fade_error h q ok hear rated lease hd ((h.rubbing_rep q _).mp ha)
    (fun j => (h.rubbing_rep q _).mp (hb j)) hits]
  exact raw_test h q ok hear a _ c hits (ok.juiced.den.mul hd).one_le

lemma track_test :
    Resonant (h.dust_ok q) (ok.juiced.den.mul hd) ok.gPay ok.wPay
      (discrepancy (fun j => M.move (fun z => r.X z i j) T.x T.y T.E (T.fee r.S))
        ok.aPay ok.bPay s t) ↔
    ∃ ε, A.T.Smudge (A.etching T.vr) (Factor T.p * d).intReal ε ∧ Reception r T i a b ε := by
  constructor
  · intro res
    let := rated.valid
    choose c hits using fun j => hits h ok hear (b j) i j
    obtain ⟨_, _, ε, sm, e⟩ := (roundtrip h q ok hear rated lease hd ha hb i c hits).mp res
    exact ⟨ε, sm, e.reception⟩
  · rintro ⟨ε, sm, recd⟩
    obtain ⟨c, u, w, e⟩ := recd.evidence
    exact (roundtrip h q ok hear rated lease hd ha hb i c e.hits).mpr ⟨u, w, ε, sm, e⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
