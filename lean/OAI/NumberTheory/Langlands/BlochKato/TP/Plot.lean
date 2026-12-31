module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Braid
public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLatticeCloud
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.ScalarGood.Invoice

/-! # Tangents in all rectangles -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- One system of lattice structures, e.g. elliptic or scalar. -/
structure Octave (D : Cadre K) (u : Cadre.Chords) where
  C : ℕ
  c : ℝ
  lattice (d) : ProLattice D.E (D.chordTower u d).Full
  low (d) : (D.chordTower u d).Banks
  ok (d) : (D.chordTower u d).Rungs (lattice d) (low d)
  C_eq (d) : (lattice d).C = C
  v_eq (d) : (lattice d).v = C * boxVol D.b d

namespace Studio.Cadre

variable (D : Cadre K)

def boost (u : Chords) (d v) : (D.chordTower u d).Full →ₗ[D.E.R] (D.chordTower u v).Full :=
  (D.chordTower u d).map (D.chordTower u v) fun _ _ => D.boxRise _ d v

def shear (u : Chords) (v d w : ℕ →₀ Pole K) : (D.chordTower u v).Full →ₗ[D.E.R] (D.chordTower u d).Full :=
  (D.chordTower u v).map (D.chordTower u d) fun _ _ => D.boxCut _ v d w

end Studio.Cadre

variable {D : Cadre K}

namespace Octave

variable {u : Cadre.Chords} (A : Octave D u) (T : TanShift D.E)

def loudness : ℕ := A.C^6 + ⌈A.c⌉₊ + 2

lemma two_le : 2 ≤ A.loudness := Nat.le_add_left ..

abbrev Plot (d : ℕ →₀ Pole K) : Type := (A.lattice d).Fiber T

abbrev cloud (d) : ACloud T.target (A.Plot T d) :=
  (A.lattice d).cloud T


def rise (d v) : A.Plot T d →ₗ[T.target.R] A.Plot T v :=
  (A.lattice d).map (A.lattice v) T (D.boost u d v)

def cut (v d w : ℕ →₀ Pole K) : A.Plot T v →ₗ[T.target.R] A.Plot T d :=
  (A.lattice v).map (A.lattice d) T (D.shear u v d w)

end Octave

namespace Braid

variable {dye : D.Pigment} (B : Braid D dye)

open Classical in
abbrev strings : Octave D .elliptic where
  C := B.C
  c := if h : dye.OK then h.choose else 0
  lattice := B.bass
  low := dye.banks
  ok := B.bass_ok
  C_eq := B.bass_C
  v_eq := B.bass_v

open Classical in
abbrev keys : Octave D .simple where
  C := B.C
  c := if h : D.ScalarGood B.sm then h.cut.choose else 0
  lattice := B.alto
  low := B.sm
  ok := B.alto_ok
  C_eq := B.alto_C
  v_eq := B.alto_v

abbrev Plot := B.strings.Plot
abbrev cloud := B.strings.cloud
abbrev rise := B.strings.rise
abbrev cut := B.strings.cut
abbrev loudness := B.strings.loudness

end Braid
end OAI.NumberTheory.Langlands.BlochKato.TP
