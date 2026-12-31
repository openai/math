module

public import OAI.NumberTheory.Langlands.BlochKato.Relay
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Reading a tilt from finitely many input slots

A finite slot list exhibits beam temperatures via positive scale factors; other
beams omitted at temperature zero. Omitted beams have no contribution to the
curve cost computation on nontrivial lanes.

Used to obtain Gesture from CanTilt.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

namespace Tilt

open Lab
open scoped Classical RealInnerProductSpace

variable {M : Mesh} {A : Lab finiteKit} {J : Type*} {m : Factors M} {p : Plan A M}

/-- Slot dictionary, after fixing a tilt plan. -/
structure Slot (p : Plan A M) (m : Factors M) (J : Type*) where
  b : J → Beam
  inj : Function.Injective b
  c : J → ℝ
  pos : ∀ j, 0 < c j
  off : ∀ a, a ∉ Set.range b → p.base a = 0
  w : J → Curve M
  coeff : ∀ j (k : M.Index), (w j).eval k.val = c j * m (b j) k

def Plan.goal (p : Plan A M) (m : Factors M) (i : p.I) : Curve M :=
  Curve.valueEquiv.symm (fun k => p.post m k i)

@[simp] lemma Plan.eval_goal (p : Plan A M) (m : Factors M) (i : p.I) (k : M.Index) :
    (p.goal m i).eval k.val = p.post m k i :=
  Curve.eval_valueEquiv_symm _ _

namespace Slot

variable (s : Slot p m J)

def start (j : J) (i : p.I) : ℝ :=
  (s.c j)⁻¹ * (p.origin i).coeff (s.b j)

lemma ofParts_start (j : J) (t : Tone A) (ht : p.base (s.b j) = s.c j • t) :
    Tone.ofParts p.p (s.start j) = t := by
  trans (s.c j)⁻¹ • p.base (s.b j)
  · exact (Tone.smul_ofParts _ _ (inv_pos.mpr (s.pos j)).le).symm
  rw [ht, inv_smul_smul₀ (s.pos j).ne']

lemma start_zero (j : J) {t : Relay p} (v : t.Valid m) (h : ⟪s.w j, t.h⟫ ≠ 0) :
    s.start j t.i₁ = s.start j t.i₂ := by
  have n : ¬ ((p.origin t.i₁).beam = some (s.b j) ∨
      (p.origin t.i₂).beam = some (s.b j)) := by
    intro e
    apply h (v.orth _ ?_)
    exact (v.linear _ e).scale (s.c j) (s.coeff j)
  obtain ⟨a, b⟩ := not_or.mp n
  simp [start, Origin.coeff, a, b]

include s in
lemma off_temp (i : p.I) [Nontrivial (p.L i)]
    (a : Beam) (ha : (p.origin i).beam = some a) (hout : a ∉ Set.range s.b) :
    (p.origin i).temp = 0 := by
  obtain ⟨u, v, -, h⟩ := Tone.exists_read_lane p.p i
  have e : p.base a u v = (p.origin i).coeff a := h _
  rw [s.off a hout] at e
  simpa [Origin.coeff, ha] using e.symm

lemma net [Fintype J] (i : p.I) [Nontrivial (p.L i)] :
    p.goal m i - ∑ j, s.start j i • s.w j = p.diag i := by
  cases he : (p.origin i).beam with
  | none =>
    apply Curve.eval_ext
    intro k
    simp [start, Origin.coeff, he, Plan.post, Origin.depth]
  | some a =>
    by_cases ha : a ∈ Set.range s.b
    · obtain ⟨j, rfl⟩ := ha
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · apply Curve.eval_ext
        intro k
        simp [start, Origin.coeff, he, Plan.post, Origin.depth, s.coeff]
        have hc := s.pos j
        field
      intro k _ hkj
      have : s.b j ≠ s.b k := fun h => hkj (s.inj h.symm)
      simp [start, Origin.coeff, he, this]
    · apply Curve.eval_ext
      intro k
      simp [start, Origin.coeff, he, s.off_temp i a he ha, Plan.post, Origin.depth]

end Slot
end Tilt

end OAI.NumberTheory.Langlands.BlochKato
