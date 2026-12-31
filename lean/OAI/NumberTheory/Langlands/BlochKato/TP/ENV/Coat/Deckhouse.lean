module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crew
public import OAI.NumberTheory.Langlands.BlochKato.TP.House
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.Refit
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Polish

/-!
# Repair, chord and polishing for all crew patches

The unary patch may require increasing the rug, at that axis only, to
maintain repair (detected already on the first layer).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV.Coat

open Studio Local Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  {t : Bed (Pole K) (Seam K) ℝ}

section
variable {R : Type} [Ring R]
  {X : Warp R (Paint K)} {T : Staff X I}

def rug (O : Coat S T) (t : Bed (Pole K) (Seam K) ℝ) (x : ℕ) (A C : ℝ) : ℝ :=
  max 0 (t.shift (O.due x A C 1) x)

theorem rug_nonneg (O : Coat S T) (t : Bed (Pole K) (Seam K) ℝ) (x : ℕ) (A C : ℝ) :
    0 ≤ O.rug t x A C := le_max_left ..

variable {O : Coat S T} {x : ℕ} {A C : ℝ}

theorem traces (h : (O.probe x A C).OK) (k : House X p t) : X.Traces (T.patch x A C) :=
  (X.traces_pow I).trans (h.traces (k.pow I).toRepair)

theorem house (h : (O.probe x A C).OK) (k : House X p t) :
    House (T.patch x A C) p (t.bump x (O.rug t x A C)) :=
  ⟨h.repair (k.pow I).toRepair (O.rug_nonneg ..) (le_max_right ..),
    fun m => (traces h k m).chord (k.chord m)⟩

theorem Crew.traces (c : O.Crew ρ D) (k : House X p t) (x A C) :
    X.Traces (T.patch x A C) := Coat.traces (c.ok x A C) k

theorem Crew.house (c : O.Crew ρ D) (k : House X p t) (x A C) :
    House (T.patch x A C) p (t.bump x (O.rug t x A C)) :=
  Coat.house (c.ok x A C) k

end

theorem Crew.polished {E : Point} {X : Warp E.R (Paint K)} {T : Staff X I} {O : Coat S T}
    {m} (c : O.Crew ρ D) (k : House X p t) (fr : FrostTheorem) (h : (X.F m).Polished) (x A C) :
    ((T.patch x A C).F m).Polished :=
  let l := (k.pow I).loom m
  ((c.ok x A C).good m).polished fr l.pos (h.pow fr I l.toAligned.alit)
    ((c.house k x A C).loom m).toAligned.alit

end ENV.Coat
end OAI.NumberTheory.Langlands.BlochKato.TP
