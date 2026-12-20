module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SignWidth

/-!
# Finding an invariant flag by iterated midpoint
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

open scoped BigOperators unitInterval
variable [C.Length] [C.Complete] (x : s.total.Flag)

section
variable {G : Type*} [AddGroup G] [Fintype G] (a : G → ι → ZMod 2)

theorem exists_signFixed (ha : ∀ g h, a (g + h) = a g + a h) :
    ∃ y, dist x y ^ 2 ≤ 𝔼 g, s.dispSign x (a g) ^ 2 ∧
      ∀ g, s.signFlag (a g) y = y := by
  let L (y : s.total.Flag) := 𝔼 g, dist (s.signFlag (a g) x) y ^ 2
  have inv (g : G) (y) : L y = L (s.signFlag (a g) y) := by
    refine Fintype.expect_equiv (Equiv.addLeft g) _ _ fun h => ?_
    change _ = dist (s.signFlag (a (g + h)) x) _ ^ 2
    rw [ha, signFlag_add, (s.via_signFlag _).dist_map]
  have step (g : G) (y) : L (halfChord y (s.signFlag (a g) y)) ≤ L y := by
    conv_rhs => rw [show L y = (L y + L (s.signFlag (a g) y)) / 2 by rw [← inv]; ring]
    unfold L
    rw [← Finset.expect_add_distrib, Finset.expect_div]
    exact Finset.expect_le_expect fun _ _ =>
      (half_cn ..).trans (sub_le_self _ (by positivity))
  have exist (t : Finset G) : ∃ y, L y ≤ L x ∧ ∀ g ∈ t, s.signFlag (a g) y = y := by
    induction t using Finset.induction with
    | empty => exact ⟨x, le_rfl, by simp⟩
    | insert g t _ ih =>
      obtain ⟨y, hy, f⟩ := ih
      refine ⟨_, (step g y).trans hy, fun h hh => ?_⟩
      rw [halfChord_eq, (s.via_signFlag _).map_chord]

      rcases Finset.mem_insert.mp hh with rfl | h'
      · rw [signFlag_self]; exact halfChord_comm ..
      · rw [signFlag_comm, f h h']
  obtain ⟨y, hy, f⟩ := exist Finset.univ
  replace f := fun g => f g (Finset.mem_univ _)
  refine ⟨y, ?_, f⟩
  have d (g) : dist (s.signFlag (a g) x) y = dist x y := by
    conv_lhs => rhs; rw [← f g]
    rw [(s.via_signFlag _).dist_map]
  unfold L at hy
  simp_rw [d, dist_comm _ x] at hy
  rw [Finset.expect_const Finset.univ_nonempty] at hy
  exact hy

end

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem exists_signFixed_bits (b : ι → κ → ZMod 2) :
    ∃ y, dist x y ^ 2 ≤ 𝔼 u : κ → ZMod 2, s.dispSign x (fun i => ∑ j, u j * b i j) ^ 2 ∧
      ∀ i j, b i ≠ b j → ∃ a, a i ≠ a j ∧ s.signFlag a y = y := by
  obtain ⟨y, d, f⟩ := s.exists_signFixed x (fun u i => ∑ j, (u : κ → ZMod 2) j * b i j)
    (fun _ _ => funext fun i => by simp [add_mul, Finset.sum_add_distrib])
  refine ⟨y, d, fun i j h => ?_⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  refine ⟨_, ?_, f (Pi.single k 1)⟩
  simpa [Pi.single_apply]

theorem exists_splitInd_bits (g : C.NoTwo) (b : ι → κ → ZMod 2) :
    ∃ y, dist x y ^ 2 ≤ 𝔼 u : κ → ZMod 2, s.dispSign x (fun i => ∑ j, u j * b i j) ^ 2 ∧
      ∀ A : Set (κ → ZMod 2), ∀ t, s.SplitInd (y.atCut t) (b ⁻¹' A) := by
  obtain ⟨y, d, f⟩ := s.exists_signFixed_bits x b
  exact ⟨y, d, fun _ => s.splitInd_of_separates g y
    fun i hi j hj => f i j fun e => hj (Set.mem_preimage.mpr (e ▸ Set.mem_preimage.mp hi))⟩


end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
