module

public import OAI.NumberTheory.Langlands.Concave

/-!
# Equality on the effective domain
-/

public section

open Set

namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [PseudoMetricSpace X]
variable {f g h : Concave X}

@[refl] lemma Same.refl (f : Concave X) : f.Same f := ⟨rfl, fun _ _ ↦ rfl⟩

@[symm] lemma Same.symm (e : f.Same g) : g.Same f :=
  ⟨e.1.symm, e.1 ▸ e.2.symm⟩

lemma Same.trans (e : f.Same g) (e' : g.Same h) : f.Same h :=
  ⟨e.1.trans e'.1, fun _ hx ↦ (e.2 hx).trans (e'.2 (e.1 ▸ hx))⟩

lemma Same.mem_iff (e : f.Same g) {x : X} : x ∈ f.dom ↔ x ∈ g.dom := by rw [e.1]

lemma Same.M (e : f.Same g) (t : ℝ) (x : X) : f.M t x = g.M t x := by
  unfold Concave.M
  congr 1
  rw [← e.1]
  apply EqOn.image_eq
  intro y hy
  dsimp
  rw [e.2 hy]

lemma Same.prox (e : f.Same g) (t : ℝ) (x : X) : f.prox t x = g.prox t x := by
  unfold Concave.prox
  congr 1
  funext y
  rw [← e.1, e.M]
  exact propext (and_congr_right fun hy ↦ by rw [e.2 hy])

lemma Same.slopeLe (e : f.Same g) {x : X} {r : ℝ} (h : f.SlopeLe x r) : g.SlopeLe x r := by
  refine ⟨e.mem_iff.mp h.mem, h.nonneg, fun y hy ↦ ?_⟩
  rw [e.symm.2 hy, ← e.2 h.mem]
  exact h.le (e.mem_iff.mpr hy)

lemma Same.regular (e : f.Same g) {x : X} (h : f.Regular x) : g.Regular x :=
  h.imp fun _ ↦ e.slopeLe

lemma same_iff_levels :
    f.Same g ↔ ∀ x a, (x ∈ f.dom ∧ a ≤ f x) ↔ (x ∈ g.dom ∧ a ≤ g x) := by
  constructor
  · intro e x a
    rw [← e.1]
    exact and_congr_right (fun hx ↦ by rw [e.2 hx])
  · intro h
    have d : f.dom = g.dom := Set.ext fun x ↦
      ⟨fun hx ↦ ((h x _).mp ⟨hx, le_rfl⟩).1, fun hx ↦ ((h x _).mpr ⟨hx, le_rfl⟩).1⟩
    exact ⟨d, fun x hx ↦ le_antisymm ((h x _).mp ⟨hx, le_rfl⟩).2
      ((h x _).mpr ⟨d ▸ hx, le_rfl⟩).2⟩

end OAI.NumberTheory.Langlands.Concave
