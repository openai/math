module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderPalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RowGrowth

/-!
# Fees for palette motions

Budget N³ for bounded-height ends, a rapidly vanishing budget for a
pencil's first end, and a very small polynomial budget for noise at the
second end. Also formulations allowing arbitrary larger stamp fees.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open scoped Studio.RowGrowth
open HB (natScale cubeFee invScale)

variable {I : ℕ → Type}

section

variable {K : Type} [Group K] [TopologicalSpace K]

lemma HS.Dab.share_left {c : HT I} {r : ℝ} {h : HB I} {E : HS I K}
    (he : E.Dab c r h) (hc : c.back ≪ₙ 1) (hy : c.front * h ≪ₙ 1) : h ≪ₙ 1 := by
  have hh := hc.mul hy (mul_nonneg c.front_nonneg he.thick)
  rwa [← mul_assoc, c.back_front, one_mul, one_mul] at hh

lemma HS.Dab.share_right {c : HT I} {r : ℝ} {h : HB I} {E : HS I K}
    (_he : E.Dab c r h) (hy : c.front * h ≪ₙ 1) : 2 * c.front * h ≪ₙ 1 := by
  rw [mul_assoc, two_mul]
  exact hy.add_left hy

end

lemma Envoy.single {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {S : Finset (Place ℚ)} {x y : ℕ} {E : HS I K} {f : HD I K}
    (h : Envoy S x y (E+E) f) (he : 0 ≤ E) : Envoy S x y E f :=
  h.mono he (le_add_of_nonneg_right he)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {S : Finset (Place ℚ)} {x y : ℕ} {P : Packets K}

section

variable [∀ n, Nonempty (I n)] {E : HS I K} {d : HB I}

lemma HS.Dab.envoy_regular_double {c : HT I} {r : ℝ} {h : HB I}
    (he : E.Dab c r h) (hh : h ≪ₙ 1) (hxy : x ≠ y) (hd : natScale ^ 3 ≤ d) :
    Envoy S x y (E+E) (mark x (HP.stamp S d)) := by
  apply (he.add he).envoy hxy
  apply le_trans _ hd
  obtain ⟨_, hb⟩ := hh.nat_bound
  row_growth [he.thick, hb]

lemma HS.Familiar.envoy_double (h : HS.Familiar E P) (hxy : x ≠ y)
    (hd : natScale ^ 3 ≤ d) :
    Envoy S x y (E+E) (mark x (HP.stamp S d)) := by
  obtain ⟨_,_,_,ht,hc,hy⟩ := h
  exact ht.dab.envoy_regular_double (ht.dab.share_left hc hy) hxy hd

lemma HS.Familiar.envoy (h : HS.Familiar E P) (hxy : x ≠ y)
    (hd : natScale ^ 3 ≤ d) :
    Envoy S x y E (mark x (HP.stamp S d)) :=
  (h.envoy_double hxy hd).single h.nonneg

lemma HS.Familiar.envoy_right_double (h : HS.Familiar E P) (hxy : x ≠ y)
    (hd : natScale ^ 3 ≤ d) :
    Envoy S x y (E+E) (mark y (HP.stamp S d)) := by
  obtain ⟨_,_,_,ht,_,hy⟩ := h
  simpa using (ht.dab.turn.envoy_regular_double (S := S)
    (ht.dab.share_right hy) hxy.symm hd).turn

lemma HS.Familiar.envoy_right (h : HS.Familiar E P) (hxy : x ≠ y)
    (hd : natScale ^ 3 ≤ d) :
    Envoy S x y E (mark y (HP.stamp S d)) :=
  (h.envoy_right_double hxy hd).single h.nonneg

end

section BatchFees

variable {J : Batch} {π : J.Blocks} {E : HS J K} {c : HT J} {d : HB J}

lemma Broad.envoy_double (h : Broad P E c) (hxy : x ≠ y)
    (hd : natScale ^ 3 ≤ d) :
    Envoy S x y (E+E) (mark x (HP.stamp S d)) := by
  obtain ⟨_, ht, hh, _⟩ := h
  exact ht.dab.envoy_regular_double hh hxy hd

lemma Broad.envoy (h : Broad P E c) (hxy : x ≠ y)
    (hd : natScale ^ 3 ≤ d) :
    Envoy S x y E (mark x (HP.stamp S d)) :=
  (h.envoy_double hxy hd).single h.nonneg

lemma Pencil.envoy_double (h : Pencil π P E) (hxy : x ≠ y)
    (hd : cubeFee ^ 2 * natScale ^ 3 ≤ d) :
    Envoy S x y (E+E) (mark x (HP.stamp S d)) := by
  obtain ⟨_,_,hs,hh,_⟩ := h
  apply (hs.dab.add hs.dab).envoy hxy
  apply le_trans _ hd
  row_growth [hs.dab.thick, hh]

lemma Pencil.envoy (h : Pencil π P E) (hxy : x ≠ y)
    (hd : cubeFee ^ 2 * natScale ^ 3 ≤ d) :
    Envoy S x y E (mark x (HP.stamp S d)) :=
  (h.envoy_double hxy hd).single h.nonneg

lemma Noise.envoy_double (h : Noise E) (hxy : x ≠ y)
    (hd : invScale ^ 150 ≤ d) :
    Envoy S x y (E+E) (mark y (HP.stamp S d)) := by
  obtain ⟨c, h, _, hc, _⟩ := h
  suffices Envoy S y x (turn E + turn E) (mark y (HP.stamp S d)) by
    simpa using this.turn
  apply (h.turn.add h.turn).envoy hxy.symm
  apply le_trans _ hd
  row_growth [hc]

lemma Noise.envoy (h : Noise E) (hxy : x ≠ y)
    (hd : invScale ^ 150 ≤ d) :
    Envoy S x y E (mark y (HP.stamp S d)) :=
  (h.envoy_double hxy hd).single h.nonneg

end BatchFees

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
