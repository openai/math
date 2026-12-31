module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Weave
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower.Rungs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Scalar

/-!
# The pro-lattices on all boxes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Pro-lattice upgrade to a pigment.
All widths; elliptic boxes carry the given pigment, scalar boxes
their own gauges (with a little extra assumed of the reference box).
The pro-lattice constants and entropy prefactors are uniform.
-/
structure Braid (D : Cadre K) (P : D.Pigment) where
  C : ℕ
  sm (d) : (D.piano d).Banks
  oil : D.Oiled (sm 0)
  bass (d) : ProLattice D.E (D.tower d).Full
  alto (d) : ProLattice D.E (D.piano d).Full
  bass_ok (d) : (D.tower d).Rungs (bass d) (P.banks d)
  alto_ok (d) : (D.piano d).Rungs (alto d) (sm d)
  bass_C (d) : (bass d).C = C
  bass_v (d) : (bass d).v = C * boxVol D.b d
  alto_C (d) : (alto d).C = C
  alto_v (d) : (alto d).v = C * boxVol D.b d

theorem Braid.two_le {D : Cadre K} {P} (B : Braid D P) : 2 ≤ B.C := by
  rw [← B.bass_C 0]
  exact (B.bass 0).two_le

end OAI.NumberTheory.Langlands.BlochKato.TP
