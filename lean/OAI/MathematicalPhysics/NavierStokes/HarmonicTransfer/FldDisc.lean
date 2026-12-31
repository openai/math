module

import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConvergentFamilies
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family

/-!
# Disc criteria for fields

* Plots into fields and packets can be checked coordinatewise.
* To belong to the field space on a product tile, an NI function with
  finite norm need only belong separately in each variable; we transfer
  the separate criterion for bounded discs through the jet interface.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastPack

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {a : Tile X} {b : Tile Y}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E] {s : Set E}

namespace TrigonometricField

theorem disc_iff {f : 𝓡 → TrigonometricField a} :
    Disc f ↔ ∀ x ∈ a.dom, Disc (fun z => f z x) := by
  rw [disc_iff_family (fun x : a.dom => (evL x.val).restrictScalars 𝓡)]
  · exact Subtype.forall
  · intro y B
    rw [norm_le_iff, Subtype.forall]
    rfl

theorem rigOn_iff {f : E → TrigonometricField a} :
    RigOn f s ↔ ∀ x ∈ a.dom, RigOn (fun z => f z x) s :=
  ⟨fun h x hx _ hp hm => disc_iff.mp (h hp hm) x hx,
   fun h _ hp hm => disc_iff.mpr (fun x hx => h x hx hp hm)⟩

end TrigonometricField

namespace Pack

variable {ι F : Type} [Nonempty ι] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  [IsUltrametricDist F] [CompleteSpace F]

theorem disc_iff {f : 𝓡 → Pack ι F} :
    Disc f ↔ ∀ i, Disc (fun z => f z i) :=
  disc_iff_family (f := f) (proj 𝓡) (fun _ _ => norm_le_iff)

theorem rigOn_iff {f : E → Pack ι F} :
    RigOn f s ↔ ∀ i, RigOn (fun z => f z i) s :=
  ⟨fun h i _ hp hm => disc_iff.mp (h hp hm) i,
   fun h _ hp hm => disc_iff.mpr (fun i => h i hp hm)⟩

end Pack

variable {f : X → 𝓒} {A : ℝ}

theorem Tile.region (a : Tile X) : DiscRegion 𝓡 a.dom a.cap :=
  ⟨a.cap_mem, fun _ _ hx hv _ ht => a.step hx hv ht.le⟩

theorem Tile.Fits.discMap (hf : a.Fits f) (hb : ∀ x ∈ a.dom, ‖f x‖ ≤ A) :
    DiscMap 𝓡 a.dom a.cap f A := by
  let := a.model
  obtain ⟨hr, B, hB⟩ := hf
  exact (DiscMap.of_cjet a.region hr hB).rebind a.region hb

theorem Tile.Fits.of_discMap (hn : NearlyInternalOn f a.dom) (hd : DiscMap 𝓡 a.dom a.cap f A) :
    a.Fits f := by
  let := a.model
  let := a.finite
  exact ⟨hd.regOn a.region hn, A, fun _ hx => hd.cjet a.region hn hx⟩

theorem Tile.Fits.of_separate {g : X × Y → 𝓒}
    (hn : NearlyInternalOn g (a.prod b).dom)
    (hx : ∀ y ∈ b.dom, a.Fits (fun x => g (x, y)))
    (hy : ∀ x ∈ a.dom, b.Fits (fun y => g (x, y)))
    {A : ℝ} (hb : ∀ p ∈ (a.prod b).dom, ‖g p‖ ≤ A) :
    (a.prod b).Fits g := by
  refine of_discMap hn (A := A) ?_
  exact DiscMap.of_separate a.region b.region
    (fun _ h => (hx _ h).discMap (fun _ h' => hb _ ⟨h', h⟩))
    (fun _ h => (hy _ h).discMap (fun _ h' => hb _ ⟨h, h'⟩))

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
