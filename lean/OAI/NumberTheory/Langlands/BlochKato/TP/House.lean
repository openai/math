module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ChordMerit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.PowRepair
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools

/-!
# Frame-theoretic assumptions for coefficient construction

Repair and chord across seams. In particular we will have persistence
and regularity for completion along either endpoint of a seam.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Local

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Ring R]

namespace Studio.Fabric.Silent

theorem radReg {F : Fabric R (Paint K)} {L} (h : F.Silent L)
    (p : ℕ) [Fact p.Prime] (x : ℕ) : F.RadReg (timer p (tack K x)) L :=
  (radReg_iff ..).mpr fun _ ha => (h _ rfl).monic (map_nonneg _ ha)

end Studio.Fabric.Silent

namespace ENV

structure House (X : Warp R (Paint K)) (p : ℕ) [Fact p.Prime]
    (t : Bed (Pole K) (Seam K) ℝ) : Prop extends X.Repair p t where
  chord (m) : (X.F m).Chord

namespace House

variable {X : Warp R (Paint K)} {p : ℕ} [Fact p.Prime]
    {t : Bed (Pole K) (Seam K) ℝ} (k : House X p t)

include k

theorem silent {L T} (h : LoomTree (shortRoad K) T L) (m) : (X.F m).Silent L :=
  h.silent (k.loom m)

theorem edge {x y} (ne : x ≠ y) {E : Seam K} (nn : 0 ≤ E) (cp : HasCompactSupport E) (m) :
    (X.F m).Silent {seam x y E} :=
  k.silent (.edge ne nn cp (Seam.compact_flip cp)) m

theorem pow (I : Type) [Finite I] : House (X.pow I) p t :=
  ⟨k.toRepair.pow I,fun m => (X.traces_pow I m).chord (k.chord m)⟩

end House
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
