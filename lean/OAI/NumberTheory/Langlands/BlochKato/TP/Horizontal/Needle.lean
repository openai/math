module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Tail
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HD
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway

/-!
# Unary jet data

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Scale

variable {I : ℕ → Type}
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

abbrev badge (S : Finset (Place ℚ)) (x : ℕ) (h : HB I) : HD I K :=
  mark x (HP.stamp S h)

abbrev pun (x : ℕ) (v : Place ℚ) (h : HB I) : HD I K :=
  mark x (HP.tag (fun _ _ => v) h)

abbrev perch (x : ℕ) (aux : Place ℚ → Place ℚ) (v : Place ℚ) (h : HB I) : HD I K :=
  pun x (aux v) (h - 1)

variable {R : Type} [Ring R] (F : Fabric R (HD I K))
    (S : Finset (Place ℚ)) (aux : Place ℚ → Place ℚ) (x : ℕ)

structure Needle where
  jet (h : HB I) : (F.slot {badge S x h} 0).cycles 0
  pivot (v : Place ℚ) (h : HB I) : F.W (perch x aux v h)

namespace Needle
variable {F S aux x} (n : Needle F S aux x)

abbrev tail (h) : (F.slot ∅ (-badge S x h)).H 1 := barb F _ (n.jet h)

structure Fits : Prop where
  compat {h h'} : 1 ≤ h → h ≤ h' →
    ∀ e : F.To {badge S x h'} 0 {badge S x h} 0,
      e.map.cycles 0 (n.jet h') = n.jet h
  match_pivot {h} : 1 ≤ h → ∀ {v}, v ∈ S →
    ∀ e : F.To {badge S x h} 0 {pun x v h} (perch x aux v h),
      e.map.cycles 0 (n.jet h) = F.castZ _ _ (n.pivot v h)

end Needle

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
