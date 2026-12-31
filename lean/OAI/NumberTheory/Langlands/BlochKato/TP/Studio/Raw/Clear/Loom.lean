module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Dust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Paddle.Paddle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.RegularityTheorem.Regularity
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Portal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Bites
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PairCuts

/-!
# Paddle inheritance and bite looms
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

namespace Raw.Clear

open Bar Fabric

variable [Grid.Theory] [RawPortal] (h : U.Clear I) (ha : U.Air I)
variable {p q : (U.F I).A.Sub} (hp : (U.crew I).elig p) (hq : (U.crew I).elig q) (pq : p ≤ q)

local notation "t" => P.hbar I b
local notation "F" => Fabric.bite (U.F I) p q

include h ha hp hq pq

theorem bite_cross {i j} (ne : i ≠ j) {a : HP I K} {x : HS I K} (h1 : 0 ≤ a) (hx : 0 ≤ x) :
    (F).Monic {seam i j x} (mark i a) :=
  (h.bites ha hp hq pq).2 (mark_nonneg.mpr h1) (seam_nonneg hx) (h.facet_cross ne h1 hx)

theorem bite_aligned [Portal] : (F).Aligned (P.hbed I b) := by
  obtain ⟨_,_,_,_,src,-,_,cast⟩ := h.bite_cast ha hp hq pq
  exact cast.aligned src

variable {a : Roads (HS I K)}
variable (pad : (U.F I).Paddle (P.hbed I b) a)
include pad

omit hp in
theorem bite_paddle : (F).Paddle (P.hbed I b) a := by
  intro i j x ne hx e b' hb
  obtain ⟨u,v,_,_,hu,hv,wu,wv,off,s1,s2⟩ := pad ne hx e b' hb
  have ok := h.crew_ok ha
  have step {w c} (hw : 0 ≤ w) (s : (U.F I).Guard {mark i w, seam i j x} c) :=
    (U.F I).bite_guard pq (ok.le hq) ok.cover
      ((h.bite_cross ha hq ok.root (ok.le hq) ne hw hx).regular (seam_nonneg hx)) s
  exact ⟨u,v,_,_,hu,hv,wu,wv,off,step hu s1,step hv s2⟩

variable [Portal] [RegularityTheorem]

theorem bite_loom : (F).Loom (P.hbed I b) a := by
  have al := h.bite_aligned ha hp hq pq
  exact RegularityTheorem.loom (h.bite_loupe ha hp hq pq) al
    ((h.bite_paddle ha hq pq pad).passes h.bar.bed al.covered
      (fun _ _ _ ne hx _ _ hu ↦ h.bite_cross ha hp hq pq ne hu hx))

theorem bite_boost [ForestTheorem] : (F).Boost (P.hbed I b) a := by
  obtain ⟨_,_,_,_,src,-,_,cast⟩ := h.bite_cast ha hp hq pq
  have l := h.bite_loom ha hp hq pq pad
  exact cast.boost src l l.bounds

end Raw.Clear

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
