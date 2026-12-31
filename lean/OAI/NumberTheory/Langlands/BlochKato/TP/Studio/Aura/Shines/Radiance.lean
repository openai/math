module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Daylight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Neon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tableau
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Boarded
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Lit.Light

import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Use
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Clear
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed.OK.FromSigned
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Geometry
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Bites
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK.Glaze

/-!
# Raw and dusty fabric guarantees
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura.Shines

variable {A : Aura K} {R : Rates K} (h : A.Shines R)
include h

variable {I : ℕ → Type}

variable (q : QBatch I)
include q

lemma air (U) : (A.raw U).Air I :=
  h.bright.air A.T U q

variable {U : ℕ → Coef} (u : Ounce U)

omit q in
lemma raw_teethed (U) : (A.raw U).Teethed :=
  fun n => (h.fixture.decorated.signed (U n)).saw

omit q in
lemma raw_system {U} (u : Ounce U) : (A.raw U).system.OK := by
  let := h.rig.rect
  exact (h.raw_ok u).system_ok_of_space (h.raw_teethed U)
    (A.P.space_ok A.b (HaveRect.jaw K) A.D.pos)

include u in
lemma raw_clear : (A.raw U).Clear I := by
  cases h.rig; let := h.silver
  exact (h.raw_ok u).clear (h.raw_system u) q

lemma clear : A.ink.Clear I :=
  h.raw_clear q ounce_dark

include u in
lemma raw_use : A.panel.Use ((A.raw U).F I) := by
  cases h.rig
  exact (h.raw_ok u).use h.voyage q (h.air q U) (fun n => h.bright.ready.deck (U n))

lemma ink_use : A.panel.Use (A.ink.F I) :=
  h.raw_use q ounce_dark

include u in
lemma raw_bites {p r} (hp : ((A.raw U).crew I).elig p) (hr : ((A.raw U).crew I).elig r) (le : p ≤ r) :
    A.panel.Use (((A.raw U).F I).bite p r) := by
  cases h.rig; let := h.silver
  have w := h.raw_use q u
  exact (h.raw_clear q u).bite_use (h.air q U) hp hr le
    (w.toHBasicWeft.paddle h.voyage A.P A.b) w

lemma dust_ok : (A.dust I).OK := by
  cases h.rig
  exact (h.clear q).dust_ok (h.air q dark) h.velvet

lemma boarded : (A.dust I).Boarded A.panel.Use where
  toOK := h.dust_ok q
  raw := h.ink_use q
  bites := h.raw_bites q ounce_dark

lemma boarded_plus : (A.dust I).Boarded (fun F => A.panel.Use F ∧ F.Loupe) := by
  cases h.rig
  have b := h.boarded q
  exact ⟨b.toOK, ⟨b.raw,h.ink_ok.loupe I⟩,
    fun hp hr le => ⟨b.bites hp hr le,(h.clear q).bite_loupe (h.air q dark) hp hr le⟩⟩

lemma lit_broad {d : HD I K} (hd : (A.panel.bed I).Wide d) : (A.dust I).Lit d := by
  refine ⟨h.dust_ok q,(Dust.piece_w_van ..).mpr ?_⟩
  have b := h.boarded q
  apply (b.bites b.bot (b.cloud 1) bot_le).loom.upper ∅ _ 1 (by simp)
  simpa using hd

lemma lit {d : HD I K} (hd : (A.hbar I).High d) : (A.dust I).Lit d :=
  h.lit_broad q (hd.wide (h.clear q).bar)

end Aura.Shines

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
