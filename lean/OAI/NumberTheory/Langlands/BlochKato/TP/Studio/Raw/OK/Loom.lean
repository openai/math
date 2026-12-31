module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Weft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Quasi
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.RegularityTheorem.Regularity
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Portal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK.Glaze

/-!
# Bootstrapping a raw loom

Only alit Base frames and their basic weft rules are needed to get both loom
and boost on the raw frame: the loom initialization uses migration at the level
of alit frames. This allows bootstrapping Base loom and boost later.

For full panel use, triangle/grip guards migrate as well.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Type} [Ring R]
variable {I : ℕ → Type}

namespace Studio.Raw.OK

open Scale
open scoped ENNReal

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
variable {U : Raw P b T}
variable [RawPortal] [Bar.Portal] [Fabric.RegularityTheorem] [Fabric.ForestTheorem]

lemma loom_boost (h : U.OK) (v : Pixel.VoyageAPI K)
    (hI : QBatch I) (air : U.Air I)
    (a : ∀ n, (U.base n).Alit (P.bed b))
    (w : ∀ n, (U.base n).BasicWeft) :
    (U.F I).Loom (P.hbed I b) (hRoad I K) ∧
      (U.F I).Boost (P.hbed I b) (hRoad I K) := by
  have c := h.cast I
  have f := h.fueled air hI
  have l : (U.F I).Aligned (P.hbed I b) := c.aligned f
  have r := (h.emulates l.alit a).hBasicWeft
    (T.fleet_hBasicWeft (U.strand I) (.of_forall fun n _ => w n))
  have loom := Fabric.RegularityTheorem.loom (h.loupe I) l (r.passes v l.ok l.covered)
  exact ⟨loom, c.boost f loom loom.bounds⟩

lemma use (h : U.OK) (v : Pixel.VoyageAPI K)
    (hI : QBatch I) (air : U.Air I)
    (D : ∀ n, P.Deck b (U.base n)) :
    Panel.Use ⟨P,b⟩ (U.F I) := by
  have a := fun n => (D n).loom.toAligned.alit
  obtain ⟨l,z⟩ := h.loom_boost v hI air a (fun n => (D n).toBasicWeft)
  exact ⟨(h.emulates l.toAligned.alit a).hWeft
    (T.fleet_hWeft (U.strand I) (.of_forall fun n _ => (D n).toWeft)), l, z⟩

end Studio.Raw.OK

end OAI.NumberTheory.Langlands.BlochKato.TP
