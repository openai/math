module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Lace.AllLace
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HP

/-!
# Pixel: buoys: anchor certificates

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



open Light Studio Filter Scale Topology

/-- Neighborhood requests, one per batch. Directed towards finer meshes. -/
structure Mesh (K : Type) [Group K] [TopologicalSpace K] where
  nearby : ℕ → Set (TimeGroup K)
  mem (n) : nearby n ∈ 𝓝 (1 : TimeGroup K)

namespace Mesh
variable {K : Type} [Group K] [TopologicalSpace K]

instance : Inhabited (Mesh K) := ⟨⟨_,fun _ => univ_mem⟩⟩

instance : Preorder (Mesh K) := Preorder.lift (OrderDual.toDual ∘ nearby)

lemma sub {u v : Mesh K} (h : u ≤ v) (n : ℕ) : v.nearby n ⊆ u.nearby n := h n

instance : IsDirectedOrder (Mesh K) := by
  constructor
  intro u v
  exact ⟨⟨_,fun n => inter_mem (u.mem n) (v.mem n)⟩,
    fun _ => Set.inter_subset_left, fun _ => Set.inter_subset_right⟩

end Mesh

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (I K) in
structure Buoy where
  a : ∀ n, I n → Anchor K
  nonneg (n i) : 0 ≤ a n i
  qp : RowQP (fun n i => Anchor.width (a n i))

namespace Buoy


variable (x : Buoy I K)

def Flat : Prop := ∀ n i j, x.a n i = x.a n j

def Floats : Prop := ∃ c, QP' c ∧
  ∀ᶠ n in uf.f, ∀ i z, 0 < x.a n i z → x.a n i z ≤ c n ∧ Real.exp |z.1.toAdd| ≤ c n

def pole : HP I K := .mk (fun n i => Pole.anchor (x.a n i))
  (.of_nonneg (.of_forall fun _ _ => (Pole.anchor_nonneg _).mpr (x.nonneg _ _)) (by simpa using x.qp))

lemma draw_pole : Draw x.pole (fun n i => Pole.anchor (x.a n i)) := rfl


private theorem braidExists (U) {a : Anchor K} (ha : 0 ≤ a) :
    ∃ l : Lace K, l.total = Pole.anchor a ∧
      ((∃ l : Lace K, l.total = Pole.anchor a ∧ l.Fine U) → l.Fine U) := by
  by_cases h : ∃ l : Lace K, l.total = Pole.anchor a ∧ l.Fine U
  · obtain ⟨l,e,f⟩ := h
    exact ⟨l,e,fun _ => f⟩
  simp only [h,false_implies,and_true]
  by_cases g : ∃ z, 0 < a z
  · obtain ⟨z,p⟩ := g
    refine ⟨{ I := Unit, cell := fun _ => a, tag := fun _ => z, nonneg := fun _ => ha,
              apart := fun _ _ e => (e rfl).elim, spot := fun _ => p }, ?_⟩
    change (∑ _ : Unit, Pole.anchor a) = _
    simp
  · push Not at g
    have eq : a = 0 := le_antisymm g ha
    refine ⟨{ I := Empty, cell := Empty.elim, tag := Empty.elim,
              nonneg := nofun, apart := by intro i; contradiction, spot := nofun }, ?_⟩
    rw [eq, map_zero]
    exact Finset.sum_of_isEmpty (M := Pole K) (ι := Empty) _

@[no_expose] def braid (U : Set (TimeGroup K)) {a : Anchor K} (ha : 0 ≤ a) : Lace K :=
  (braidExists U ha).choose

def lace (u : Mesh K) (n : ℕ) (i : I n) : Lace K := braid (u.nearby n) (x.nonneg n i)

lemma total_lace (u : Mesh K) (n i) : (x.lace u n i).total = Pole.anchor (x.a n i) :=
  (braidExists _ (x.nonneg n i)).choose_spec.1


lemma fine_lace (u : Mesh K) (n i) :
    (∃ l : Lace K, l.total = Pole.anchor (x.a n i) ∧ l.Fine (u.nearby n)) →
    (x.lace u n i).Fine (u.nearby n) :=
  (braidExists _ (x.nonneg n i)).choose_spec.2

lemma tag_pos (u : Mesh K) (n i j) : 0 < x.a n i ((x.lace u n i).tag j) := by
  have e := congrArg Prod.snd ((x.lace u n i).total_sum.symm.trans (x.total_lace u n i))
  have p := (x.lace u n i).pos j
  rwa [show (x.lace u n i).sum = x.a n i from e] at p

lemma Flat.lace {x : Buoy I K} (h : x.Flat) (u : Mesh K) (n i j) : x.lace u n i = x.lace u n j := by
  unfold Buoy.lace
  congr 1
  exact h ..

end Buoy
end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

