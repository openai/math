module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Tactic
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Rigidity

/-!

# Countable mesh extension

From a rational grid to all points, one real direction at a time.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

abbrev Mesh (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  List (Fin (Module.finrank ℝ E) × ℚ)

def onMesh (w : Mesh E) : E :=
  (w.map (fun i => (i.2 : ℝ) • Module.finBasis ℝ E i.1)).sum

/-- Line-by-line extension principle. -/
theorem mesh (P : E → Prop)
    (h : ∀ w, P (onMesh w))
    (hl : ∀ x y, P y → (∀ q : ℚ, P (x + (q:ℝ) • y)) → ∀ t : ℝ, P (x + t • y))
    (x : E) : P x := by
  let b := Module.finBasis ℝ E
  have hm (w : Mesh E) (i) (q : ℚ) :
      onMesh ((i,q) :: w) = (q:ℝ) • b i + onMesh w := by simp [onMesh,b]
  have claim (s) (w : Mesh E) : P ((∑ i ∈ s, b.repr x i • b i) + onMesh w) := by
    induction s using Finset.induction_on generalizing w with
    | empty => simpa using h w
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_assoc, add_comm]
      apply hl
      · simpa [onMesh,b] using h [(i,1)]
      · intro q
        rw [add_assoc, add_comm (onMesh w), ← hm]
        exact ih _
  simpa [onMesh] using claim Finset.univ []

namespace Line

variable (u : Line) {f : ℕ → E → ℝ}

/-- Extend infinitesimal. -/
theorem mesh_zero (hq : ∀ n, IsQuad (f n))
    (hm : ∀ w, u.g (fun n => f n (onMesh w)) ≺ 1) (x) :
    u.g (fun n => f n x) ≺ 1 := by
  apply mesh (fun t => u.g (fun n => f n t) ≺ 1) hm _ x
  intro z y hy h t
  have h0 := h 0
  have h1 := h 1
  simp only [Rat.cast_zero, Rat.cast_one, zero_smul, one_smul, add_zero] at h0 h1
  gtrop u [fun n => hq n z y t, hy, h0, h1]

/-- Extend upper bound with pointwise lower bounds. -/
theorem mesh_ale (hq : ∀ n, IsQuad (f n))
    (hl : ∀ z, ∃ b, b ≼ 1 ∧ b ≤ u.g (fun n => f n z))
    (hm : ∀ w, u.g (fun n => f n (onMesh w)) ≤ᵢ 0) (x) :
    u.g (fun n => f n x) ≤ᵢ 0 := by
  have lim z (hz : u.g (fun n => f n z) ≤ᵢ 0) :
      ∃ a, Tendsto (fun n => f n z) u.l (𝓝 a) := by
    obtain ⟨b,hb,hl⟩ := hl z
    exact ⟨_, u.limit_iff.mp (u.st_spec (by gtrop u [hz,hb,hl]))⟩
  apply mesh (fun t => u.g (fun n => f n t) ≤ᵢ 0) hm _ x
  intro z y hy h t
  obtain ⟨a,ha⟩ := lim z (by simpa using h 0)
  obtain ⟨b,hb⟩ := lim y hy
  obtain ⟨d,hd⟩ := lim (z+y) (by simpa using h 1)
  let L := fun r : ℝ => a + r^2 * b + r * (d-a-b)
  have hL (r) : u.g (fun n => f n (z + r • y)) ≈ᵢ u.c (L r) := by
    apply u.limit_iff.mpr
    simp_rw [fun n => hq n z y r]
    exact (ha.add (hb.const_mul _)).add (((hd.sub ha).sub hb).const_mul _)
  have hs : L t ≤ 0 :=
    Rat.denseRange_cast.induction_on t
      (isClosed_le (by unfold L; fun_prop) continuous_const)
      (fun q => u.c_ale.mp (by gtrop u [h q, hL q]))
  gtrop u [hL t, hs]

end Line
end OAI.NumberTheory.BSD.RADCOM.Frames
