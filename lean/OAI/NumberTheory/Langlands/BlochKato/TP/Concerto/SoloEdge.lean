module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Defs
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Real

/-!
# Single-edge tests

The horizontal equation respects real scaling on tame.
Use readiness for testing just that edge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Concerto

open scoped NNReal
variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
  {x y : ℕ}

def soloEdge (e : C.Edge x y) : C.Test :=
  fun i j ↦ {f | ∃ (hx : i = x) (hy : j = y), f = (hx.symm ▸ ((hy.symm ▸ e) : C.Edge x j))}

variable {C} {e : C.Edge x y}

lemma Ready.act_horizontal (h : C.Ready {x, y} (C.soloEdge e)) (ne : x ≠ y)
    {u : (C.tune x).tame} {v : (C.tune y).tame} (hor : C.Horizontal e u v) (a : ℝ) :
    C.Horizontal e ((C.tune x).act a u) ((C.tune y).act a v) := by
  let A := C.hall {x, y} (C.soloEdge e)
  let p : C.Score := Pi.single x u.val + Pi.single y v.val
  have px : p x = u := by simp [p, ne]
  have py : p y = v := by simp [p, ne.symm]
  have off (i) (hi : i ∉ ({x, y} : Finset ℕ)) : p i = 0 := by
    simp at hi
    simp [p, hi]
  have mem : p ∈ A.tame := by
    refine h.tame.mpr ⟨ACloud.pi_tame_finite _ {x, y} p ?_ off, off, ?_⟩
    · intro i hi
      simp at hi
      rcases hi with rfl|rfl
      · rw [px]; exact u.property
      · rw [py]; exact v.property
    · rintro i _ j _ f ⟨rfl, rfl, rfl⟩
      rwa [px, py]
  let p' := A.act a ⟨p, mem⟩
  have hor' := (h.tame.mp p'.property).2.2 x (by simp) y (by simp) e ⟨rfl, rfl, rfl⟩
  let t (i) : A.tame →ₗ[E.R] (C.tune i).tame :=
    (LinearMap.proj i).restrict (fun _ hq ↦ C.stage_eval (h.tame.mp hq).1 i)
  rw [← show t x ⟨p, mem⟩ = u from Subtype.ext px,
    ← show t y ⟨p, mem⟩ = v from Subtype.ext py,
    ← A.map_act, ← A.map_act]
  exact hor'

end OAI.NumberTheory.Langlands.BlochKato.TP.Concerto
