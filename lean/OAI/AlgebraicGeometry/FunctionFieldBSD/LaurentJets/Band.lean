module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Bounds
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Coordinates and dimension of a band
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

namespace Jet

variable {k S : Type} [Field k] {d : ℕ} {w : Option ℕ}
variable {z z' : Jet k S d w} {i j : ℤ}


variable {b : ℕ}

/-- Band box index in e,t coordinates. -/
abbrev Index (d b : ℕ) := Fin d × Fin b

lemma box_index (p : Index d b) : Box d (some b) p.1 (p.2-p.1 : ℤ) := by
  rw [box_some]
  omega

lemma index_of_box (h : Box d (some b) i j) :
    ∃ p : Index d b, i = p.1 ∧ j = (p.2-p.1 : ℤ) := by
  rw [box_some] at h
  refine ⟨(⟨i.toNat, by omega⟩, ⟨(i+j).toNat, by omega⟩), ?_⟩
  dsimp
  omega

lemma cf_sum_single (p : Index d b) (f : Index d b → S → k) :
    cf p.1 (p.2-p.1 : ℤ) (∑ q, single q.1 (q.2-q.1 : ℤ) (f q) : Band k S d b) = f p := by
  rw [map_sum, Finset.sum_eq_single p]
  · rw [cf_single, ite_eq_left ⟨box_index p, rfl, rfl⟩]
  · intro q _ h
    rw [cf_single, ite_eq_right]
    intro he
    exact h (Prod.ext (by omega) (by omega))
  · simp

lemma sum_single_cf (u : Band k S d b) :
    ∑ p : Index d b, single p.1 (p.2-p.1 : ℤ) (cf p.1 (p.2-p.1 : ℤ) u) = u := by
  refine ext_box fun i j h ↦ ?_
  obtain ⟨p,rfl,rfl⟩ := index_of_box h
  exact cf_sum_single p (fun q ↦ cf q.1 (q.2-q.1 : ℤ) u)

/-- Coordinates in the band. -/
def table : Band k S d b ≃ₗ[k] (Index d b → S → k) :=
  LinearEquiv.ofBijective (LinearMap.pi (fun p ↦ cf p.1 (p.2-p.1 : ℤ))) (by
    constructor
    · intro u v he
      refine ext_box fun i j hp ↦ ?_
      obtain ⟨p,rfl,rfl⟩ := index_of_box hp
      exact congrFun he p
    · intro f
      refine ⟨∑ p, single p.1 (p.2-p.1 : ℤ) (f p), ?_⟩
      funext p
      simp only [LinearMap.pi_apply, cf_sum_single])

@[simp] lemma table_apply (u : Band k S d b) (p : Index d b) :
    table u p = cf p.1 (p.2-p.1 : ℤ) u := rfl

instance [Finite S] : Module.Finite k (Band k S d b) :=
  Module.Finite.equiv table.symm

lemma finrank_band [Fintype S] :
    Module.finrank k (Band k S d b) = d*b*Fintype.card S := by
  rw [table.finrank_eq, Module.finrank_pi_fintype]
  simp [Index]

lemma mono_rect (u v : ℕ) :
    (mono u (v-u : ℤ) : Jet k S d w) = e^u * t 1 ^ v := by
  rw [e_pow, t_pow_one, t, mono_mul, add_zero, add_comm, ← sub_eq_add_neg]
  all_goals unfold Pos; omega

lemma sum_band (z : Band k S d b) :
    ∑ p : Index d b, cn (table z p) * (e^p.1.val * t 1 ^ p.2.val) = z := by
  simp only [← mono_rect, cn_mul_mono]
  exact sum_single_cf z

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
