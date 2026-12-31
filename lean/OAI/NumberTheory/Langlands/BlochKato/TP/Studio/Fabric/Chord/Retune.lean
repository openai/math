module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tuner
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Friends
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ChordMerit

/-! Timers run together along chorded seams. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Local

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]

variable {F : Fabric R (Paint K)} {L : Set (Paint K)} {x y : ℕ} {s : Seam K}

/-- Along a direct member in the given orientation. -/
lemma Chord.coTimer (h : F.Chord) (u : Tuner)
    (hs : 0 ≤ s) (cs : HasCompactSupport s) (mem : seam y x s ∈ L) :
    F.CoTimer (u.trig K x) (u.trig K y) L := by
  by_cases e : y=x
  · subst y; exact CoTimer.refl _ _ _
  exact (h.coTimerT' u e hs cs).restrict
    (F.covers_subset (Set.singleton_subset_iff.mpr mem))

lemma Chord.coTimer' (h : F.Chord) (u : Tuner)
    (hs : 0 ≤ s) (cs : HasCompactSupport s) (mem : seam x y s ∈ L) :
    F.CoTimer (u.trig K x) (u.trig K y) L :=
  h.coTimer u (s := turn s) (Seam.flip_nonneg.mpr hs) (Seam.compact_flip cs)
    (by rw [seam_turn]; exact mem)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
