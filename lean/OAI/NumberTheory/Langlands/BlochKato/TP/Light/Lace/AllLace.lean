module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Lace

/-!
# Light: lace helpers

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Lace
variable (l : Lace K)

def sum : Anchor K := ∑ i, l.cell i

lemma pole_nonneg (i) : 0 ≤ l.pole i := (Pole.anchor_nonneg _).mpr (l.nonneg i)

lemma pole_apart : Pairwise fun i j => l.pole i ⊓ l.pole j = 0 := by
  intro i j ne
  rw [pole,pole, ← Pole.anchor_inf,l.apart ne,map_zero]

lemma total_sum : l.total = Pole.anchor l.sum := by
  simp [total,sum,pole]

lemma total_nonneg : 0 ≤ l.total := Finset.sum_nonneg fun i _ => l.pole_nonneg i

lemma pole_le (i) : l.pole i ≤ l.total :=
  Finset.single_le_sum (fun j _ => l.pole_nonneg j) (Finset.mem_univ i)

lemma cell_le (i) : l.cell i ≤ l.sum :=
  Finset.single_le_sum (fun j _ => l.nonneg j) (Finset.mem_univ i)

lemma pos (i) : 0 < l.sum (l.tag i) := (l.spot i).trans_le (l.cell_le i _)

lemma pin_apart {t : Pin} (ht : 0 ≤ t) : l.total ⊓ Pole.pin K t = 0 := by
  rw [total_sum]
  exact Prod.ext (inf_eq_left.mpr ht)
    (inf_eq_right.mpr (Finset.sum_nonneg fun i _ => l.nonneg i))

lemma Fine.mono {l : Lace K} {U V} (h : l.Fine U) (s : U ⊆ V) :
    l.Fine V := fun i z hz => s (h i z hz)

end Lace

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
