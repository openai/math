module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Pair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Trip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Span
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Deflected
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Shift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway

/-! Deflection criterion statement. Mirror Echo formulas. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Studio Filter Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {I : Batch}

open CX Echo

variable {J : Type} [Fintype J] {R : Type} [Ring R]

section

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {a b v fare : D} {cuts : Set D}

def delta (moves : J → F.Op F cuts fare)
    (ha : a ≤ v) (hb : b + fare ≤ v)
    (s : F.W a) (t : J → F.W b) : F.slot cuts v :=
  (F.up cuts ha).f (F.castZ cuts a s).val -
    ∑ j, ((moves j).map hb).f (F.castZ cuts b (t j)).val

end

namespace Trip

variable (t : Trip K I) {F : Fabric R (HD I K)} {L : Dust F}

def Criterion (h : L.OK) (M : Roll L.X J) : Prop :=
  ∀ {u : t.d.Mark L.X J t.x t.k} {n : t.d.Mark L.X J t.y t.ky}
    {s : J → L.X.W t.a} {z : J → L.X.W t.b} {m : HZ} (hm : Den m)
    (ha : t.a ≤ t.v) (hb : t.b + t.fare ≤ t.v)
    (hg : t.g ≤ t.v) (hw : t.w ≤ t.v),
    (∀ i, Pairs L.X t.bx t.ix t.a (u i) (s i)) →
    (∀ i, Pairs L.X t.by' t.iy t.b (n i) (z i)) →
    (t.d.Match M t.x t.y t.l t.k u n ↔
      ∀ i, Deflected hg hw
        (((h.shift_goes hm).map {t.cut} t.v).f
          (delta (M.move t.x t.y t.E t.fare i) ha hb (s i) z)))

end Trip
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
