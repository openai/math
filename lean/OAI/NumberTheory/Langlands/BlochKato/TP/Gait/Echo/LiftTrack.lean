module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.EchoAPI.RampaAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Entry
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Reach

/-!
# Lifting at a track
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} {r : Radar K J} {I : ℕ → Type} {T : Track K I}
  {A : Aura K} (h : A.Shines r.R) (q : QBatch I)
  (ok : T.OK r A) (hear : Heard r T.toDial)

local notation "F" => A.ink.F I
local notation "L" => A.dust I

variable (ρ : HR)

include h q

omit [Burst] in
private lemma fog_van {d} (hd : (A.panel.bed I).Wide d) :
    (((L).fog ρ).w d).cx.Van 1 := by
  apply ((h.boarded q).fog_use ρ).loom.upper ∅ _ 1 (by simp)
  simpa using hd

omit [Burst] in
private lemma ball_van {d} (hd : (A.panel.bed I).Wide d) :
    (((F).piece ((L).b ρ)).w d).cx.Van 1 := by
  have b := h.boarded q
  apply (Dust.piece_w_van ..).mpr
  apply (b.bites b.bot (b.cloud ρ) bot_le).loom.upper ∅ _ 1 (by simp)
  simpa using hd

include ok

private lemma vWide : (A.panel.bed I).Wide (T.v - T.cut) := by
  apply ok.gHot.of_le
  · simp [ok.vTab.rect, ok.gTab.rect]
  · exact fun i _ => (h.ink_use q).loom.ok.w_mono (sub_le_sub ok.gPay le_rfl) i

include hear

lemma fade_track (z : (F).W T.v) :
    Deflected ok.gPay ok.wPay ((((h.dust_ok q).fade ρ {T.cut}).diag T.v).f
      ((F).castZ {T.cut} T.v z).val) ↔
    ∃ (u : (F).W T.g) (w : (F).W T.w) (ε : (F).W T.v),
      ε.val ∈ ((L).b ρ).space ∧ z.val - u.val - w.val - ε.val ∈ (F).W (T.v - T.cut) :=
  deflected_fade_iff ok.gPay ok.wPay (h.dust_ok q) ρ (hear.valid ok.toOK).wall_nonneg
    (fog_van h q ρ ok.gHot) (fog_van h q ρ ok.wHot)
    (ball_van h q ρ (ok.gTab.high.wide (h.clear q).bar))
    (ball_van h q ρ (ok.wTab.high.wide (h.clear q).bar))
    (ball_van h q ρ (vWide h q ok)) z

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
