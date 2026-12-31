module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.Silver
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Bites
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PairCuts
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short

/-!
# Eligible bites inherit panel use
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter
open scoped ENNReal

namespace Raw.Clear

open Fabric Envelope

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

variable [Grid.Theory] [RawPortal] (h : U.Clear I) (ha : U.Air I)
variable {p q : (U.F I).A.Sub} (hp : (U.crew I).elig p) (hq : (U.crew I).elig q) (pq : p ≤ q)

local notation "t" => P.hbar I b
local notation "F" => Fabric.bite (U.F I) p q

include h ha hp hq pq
variable [Silver]

theorem bite_apart {i j} (ne : i ≠ j) {x y : HS I K}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (sx : x.Short) (sy : y.Short) (hs : x.Apart y) :
    (F).Monic {seam i j y} (seam i j x) := by
  obtain ⟨_,nu,_,nv,xu,yv,huv⟩ := Silver.extend P sx sy hs
  apply (h.bites ha hp hq pq).2 (seam_nonneg hx) (seam_nonneg hy)
  apply h.facet_arcs ne hx hy xu yv nu nv
  filter_upwards [huv] with n hn k z
  by_contra! hpos
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hpos
  apply not_le_of_gt (zero_lt_one (α := ℝ))
  simpa using hn k hu.ne' hv.ne'

variable [Bar.Portal] [RegularityTheorem]
variable (pad : (U.F I).Paddle (P.hbed I b) (hRoad I K))
include pad

theorem bite_monic {a c : HD I K} (safe : SafeCuts a c) : (F).Monic {c} a := by
  have l := h.bite_loom ha hp hq pq pad
  cases safe with
  | marks ne hx hy => exact l.monic_marks ne hx hy
  | seam_mark ne hx hy sx => exact l.monic_seam ne hx hy sx sx.turn
  | mark_seam ne hx hy sy =>
      exact (l.monic_seam ne hy hx sy sy.turn).back (mark_nonneg.mpr hx)
  | fork ij ik jk hx hy sx sy => exact l.monic_fork ij ik jk hx hy sx.turn sy
  | apart ne hx hy sx sy hs => exact h.bite_apart ha hp hq pq ne hx hy sx sy hs

omit hp in
theorem bite_guard {a c e : HD I K} (safe : SafeCuts a c) (hg : (U.F I).Guard {a,c} e) :
    (F).Guard {a,c} e :=
  let ok := h.crew_ok ha
  (U.F I).bite_guard pq (ok.le hq) ok.cover
    ((h.bite_monic ha hq ok.root (ok.le hq) pad safe).regular safe.right) hg

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

variable [Grid.Theory] [RawPortal] (h : U.Clear I) (ha : U.Air I)
variable {p q : (U.F I).A.Sub} (hp : (U.crew I).elig p) (hq : (U.crew I).elig q) (pq : p ≤ q)

local notation "t" => P.hbar I b
local notation "F" => Fabric.bite (U.F I) p q

variable [Silver] [Bar.Portal] [RegularityTheorem] [ForestTheorem]
include h ha hp hq pq

theorem bite_use (pad : (U.F I).Paddle (P.hbed I b) (hRoad I K))
    (u : Panel.Use ⟨P,b⟩ (U.F I)) :
    Panel.Use ⟨P,b⟩ F where
  monic := h.bite_monic ha hp hq pq pad
  guard safe he := h.bite_guard ha hq pq pad safe (u.guard safe he)
  triangle ij ik jk hx hy hz sx sy sz g :=
    h.bite_guard ha hq pq pad (.fork ij ik jk hx hy sx sy)
      (u.triangle ij ik jk hx hy hz sx sy sz g)
  grip ne hx sx hy hz g :=
    h.bite_guard ha hq pq pad (.marks ne hy hz) (u.grip ne hx sx hy hz g)
  loom := h.bite_loom ha hp hq pq pad
  boost := h.bite_boost ha hp hq pq pad

end Raw.Clear

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
