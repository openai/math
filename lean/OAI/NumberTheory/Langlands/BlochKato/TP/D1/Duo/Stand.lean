module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Fresh

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Twinned
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Copse
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Rungs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree.RectFloat

/-!
# Regularity and intersection of section spaces as widths vary
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}

namespace Duo

variable {q : Floor K} {y : ℕ} {bad : Set ℝ}
  {b : Boom K} {x : ℕ} {c : ℝ} {J : Set (Paint K)} {d e : Paint K}

lemma Port.tree (p : Port q y bad b x c J) :
    LoomTree (shortRoad K) (b.axes x) J := by
  rw [p.cuts]
  exact p.legal.tree

/-- Regularity assumptions; the numerical rug does not matter here. -/
def Stand (q : Floor K) (D : Day K E) : Prop :=
  ∀ x c, 0 < c → ∀ i, ∃ r, (D.lit x c i).Loom (q.bed r) (shortRoad K)

open Function Rungs

variable {D : Day K E}

lemma Stand.inj (s : Stand q D) (T : Zoom E) (p : Port q y bad b x c J)
    (flat : d.2 = e.2) (le : d ≤ e) :
    Injective (grow T (D.lit x c) J le 0) := by
  have l := s x c p.pos
  refine grow_mono T ?_ (fun i => (l i).choose_spec.pos) le (add_sub_cancel ..)
  intro i
  exact (p.tree.floating_unary (l i).choose_spec (by simp [flat])).monic
    (sub_nonneg.mpr le)

lemma post_eq (i n v) : post K i n v = mark i (freshPole K v n) := by
  rw [post,freshPole,Nat.cast_smul_eq_nsmul,map_nsmul,map_nsmul]

lemma freshPole_inf (n : ℕ) {v w} (ne : v ≠ w) :
    freshPole K v n ⊓ freshPole K w n = 0 := by
  apply le_antisymm _ (le_inf (fresh_nn _ (by positivity)) (fresh_nn _ (by positivity)))
  refine ⟨fun z => ?_, inf_le_left⟩
  by_cases h : z.rational = v
  · exact le_trans inf_le_right (show n * Pin.base w z ≤ 0 by simp [h,ne])
  · exact le_trans inf_le_left (show n * Pin.base v z ≤ 0 by simp [h])

lemma Stand.copse (s : Stand q D) (T : Zoom E) (p : Port q y bad b x c J)
    {i n v w} (ne : v ≠ w)
    (l : d ≤ d + post K i n v)
    (m : d + post K i n v ≤ d + post K i n v + post K i n w)
    (r : d + post K i n w ≤ d + post K i n v + post K i n w) :
    Copse T (D.lit x c) J l m r := by
  have st := s x c p.pos
  refine D1.copse T ?_ (fun j => (st j).choose_spec.pos) ?_ l m r
    rfl (add_right_comm ..) le_rfl
  · intro j
    rw [post_eq]
    exact p.tree.monic_mark (st j).choose_spec _ (fresh_nn _ (by positivity))
  · intro j
    rw [post_eq,post_eq]
    exact ((st j).choose_spec.covered i (freshPole_inf n ne.symm)).waive.cut
      (Set.singleton_subset_iff.mpr (Set.mem_insert ..))

end Duo

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
