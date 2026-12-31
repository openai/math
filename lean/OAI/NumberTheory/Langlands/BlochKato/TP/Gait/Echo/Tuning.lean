module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Radar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Letter

/-!
# Near-minimal comb witness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

open Pixel Light

lemma blur_anti : Antitone blur := by
  intro i j h
  unfold blur
  gcongr

namespace Radar

variable [Burst]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} {r : Radar K J} {p : ℕ} {e : Seam K} {c : Comb K}

lemma Reads.sharp (h : r.Reads p e c) :
    r.Sharp p e (r.comb p e) := by
  suffices H : ∃ c, r.Sharp p e c by
    rw [comb, dite_eq_left H]
    exact H.choose_spec
  let S := Comb.r '' {c | r.Reads p e c}
  have ne : S.Nonempty := ⟨_, c, h, rfl⟩
  have bd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, rd, rfl⟩
    exact rd.ok.nonneg
  obtain ⟨_, ⟨d, rd, rfl⟩, l⟩ := exists_lt_of_csInf_lt ne (lt_add_one (sInf S))
  refine ⟨d, rd, fun b rb => l.le.trans ?_⟩
  exact add_le_add_left (csInf_le bd ⟨b, rb, rfl⟩) _

lemma Reads.span (h : r.Reads p e c) :
    r.span p e ≤ c.r + 1 := by
  rw [Radar.span, abs_of_nonneg h.sharp.1.ok.nonneg]
  exact h.sharp.2 _ h

end Radar

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
