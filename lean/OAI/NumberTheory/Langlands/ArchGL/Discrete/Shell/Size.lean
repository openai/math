module

public import OAI.NumberTheory.Langlands.ArchGL.BlockAPI
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Size contraction in the unit determinant shell of real GL₂

To estimate measure at infinity in an elementary way we use a finite contracting family.
One of two rows dominates; since determinant is small compared to row size squared, we
can near-eliminate the other row by a choice from a fixed mesh. Then shrink.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Discrete

open Topology

abbrev Shell : Type := detShell 2 ℝ

namespace Shell

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev M (g : Shell) : Mat := g.val.val

lemma mem (g : MGL 2 ℝ) : g ∈ detShell 2 ℝ ↔ |g.val.det| = 1 := by
  change MGL.detNorm g = 1 ↔ _
  simp [MGL.detNorm_eq_modulus, coe_modulus]

lemma det (g : Shell) : |(M g).det| = 1 := (mem _).mp g.property

def row (g : Shell) (i : Fin 2) := M g i 0 ^ 2 + M g i 1 ^ 2

def dot (g : Shell) := M g 0 0 * M g 1 0 + M g 0 1 * M g 1 1

def size (g : Shell) := Real.sqrt (max (row g 0) (row g 1))

lemma continuous_size : Continuous size := by
  unfold size row M; fun_prop

lemma row_nonneg (g : Shell) (i) : 0 ≤ row g i := by unfold row; positivity

lemma row_mul (g : Shell) : row g 0 * row g 1 = 1 + dot g ^ 2 := by
  have h := sq_abs (M g).det
  rw [det, one_pow, Matrix.det_fin_two] at h
  rw [h]
  unfold row dot
  ring

lemma size_sq (g : Shell) : size g ^ 2 = max (row g 0) (row g 1) :=
  Real.sq_sqrt (le_max_of_le_left (row_nonneg g 0))

lemma one_le_size (g : Shell) : 1 ≤ size g := by
  apply Real.one_le_sqrt.mpr
  by_contra! h
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  nlinarith [row_mul g, row_nonneg g 1]

lemma size_pos (g : Shell) : 0 < size g := lt_of_lt_of_le one_pos (one_le_size g)

open scoped Matrix.Norms.Operator in
lemma closed_M : IsClosedEmbedding M := by
  have h : IsEmbedding (fun g : MGL 2 ℝ => g.val) := Units.isOpenEmbedding_val.isEmbedding
  refine ⟨h.comp IsEmbedding.subtypeVal, ?_⟩
  rw [show Set.range M = {m : Mat | |m.det| = 1} from ?_]
  · exact isClosed_eq (by fun_prop) continuous_const
  ext m
  exact ⟨by rintro ⟨g, rfl⟩; exact det g, fun he => by
    change |m.det| = 1 at he
    have hz : m.det ≠ 0 := abs_ne_zero.mp (he.symm ▸ one_ne_zero)
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero m hz
    exact ⟨⟨g, (mem g).mpr he⟩, rfl⟩⟩

lemma compact_le (C : ℝ) : IsCompact {g : Shell | size g ≤ C} := by
  let S : Set Mat := {m | ∀ i j, m i j ∈ Metric.closedBall 0 C}
  have hs : IsCompact S :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall ..
  apply (closed_M.isCompact_preimage hs).of_isClosed_subset
    (isClosed_le continuous_size continuous_const)
  intro g hg i j
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  apply le_trans _ (show size g ≤ C from hg)
  apply le_of_sq_le_sq _ (size_pos g).le
  rw [sq_abs, size_sq]
  calc
    _ ≤ row g i := by
      unfold row
      fin_cases j <;> simp <;> positivity
    _ ≤ _ := by fin_cases i <;> simp

@[no_expose] private def ofMat (m : Mat) (hm : |m.det| = 1) : Shell :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero m (abs_ne_zero.mp (hm.symm ▸ one_ne_zero)),
    (mem _).mpr hm⟩

private def swap : Shell := ofMat !![0,1;1,0] (by norm_num)

private def shrink (t : ℝ) : Shell :=
  ofMat !![1/100,0;-100*t,100] (by norm_num)

private lemma row_swap (g : Shell) :
    row (swap*g) 0 = row g 1 ∧ row (swap*g) 1 = row g 0 := by
  have h : M (swap*g) = !![0,1;1,0] * M g := rfl
  simp [row, h, Matrix.mul_apply, Fin.sum_univ_two]

private lemma row_shrink (g : Shell) (t : ℝ) :
    row (shrink t*g) 0 = row g 0 / 10000 ∧
    row (shrink t*g) 1 * row g 0 = 10000 * ((dot g - t * row g 0)^2 + 1) := by
  have h : M (shrink t*g) = !![1/100,0;-100*t,100] * M g := rfl
  constructor
  · simp [row, h, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · rw [show row (shrink t*g) 1 = 10000 * (t^2 * row g 0 - 2*t* dot g + row g 1) from by
      simp [row, h, dot, Matrix.mul_apply, Fin.sum_univ_two]
      ring]
    linear_combination 10000 * row_mul g

private def mesh (i : Fin 20001) : ℝ := i.val / 10000 - 1

private lemma near_mesh (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) :
    ∃ i, |x - mesh i| ≤ 1/10000 := by
  let y := 10000 * (x+1)
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hb := Nat.floor_le hy
  have ht := Nat.lt_floor_add_one y
  have he : (⌊y⌋₊ : ℝ) < 20001 := by
    apply lt_of_le_of_lt hb
    dsimp [y]; linarith
  refine ⟨⟨⌊y⌋₊, by exact_mod_cast he⟩, ?_⟩
  change |x - (⌊y⌋₊/10000 - 1)| ≤ _
  have : y = 10000 * (x+1) := rfl
  rw [abs_le]
  constructor <;> linarith

private lemma contract_aux (g : Shell) (hg : 100 ≤ size g) (hx : row g 1 ≤ row g 0) :
    ∃ i, size (shrink (mesh i)*g) ≤ size g / 50 := by
  have he : size g ^ 2 = row g 0 := by rw [size_sq, max_eq_left hx]
  have hl : 10000 ≤ row g 0 := by nlinarith only [hg,he]
  have hp : 0 < row g 0 := by linarith
  have hd : |dot g| ≤ row g 0 := by
    apply le_of_sq_le_sq _ hp.le
    rw [sq_abs]
    nlinarith [row_mul g]
  have : |dot g / row g 0| ≤ 1 := by rwa [abs_div, abs_of_pos hp, div_le_one hp]
  obtain ⟨i,hi⟩ := near_mesh _ (abs_le.mp this).1 (abs_le.mp this).2
  rw [div_sub' hp.ne', mul_comm _ (mesh i), abs_div, abs_of_pos hp, div_le_iff₀ hp] at hi
  have hb := sq_le_sq.mpr (hi.trans (le_abs_self _))
  obtain ⟨h0,h1⟩ := row_shrink g (mesh i)
  refine ⟨i, le_of_sq_le_sq ?_ (div_nonneg (size_pos g).le (by norm_num))⟩
  rw [size_sq, h0, div_pow, he]
  refine max_le (by linarith) ?_
  apply le_of_mul_le_mul_right _ hp
  rw [h1]
  nlinarith only [hb,hl]

/-- Contracting family, with cardinality less than the cube of the contraction factor. -/
lemma contract : ∃ (ι : Type) (_ : Fintype ι) (_ : Fintype.card ι = 40002)
    (f : ι → Shell), ∀ g : Shell, 100 ≤ size g → ∃ i, size (f i * g) ≤ size g / 50 := by
  refine ⟨Fin 20001 × Bool, inferInstance,
    by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool],
    fun i => shrink (mesh i.1) * (if i.2 then swap else 1), ?_⟩
  intro g hg
  rcases le_total (row g 1) (row g 0) with h | h
  · obtain ⟨i,hi⟩ := contract_aux g hg h
    exact ⟨(i,false), by simpa⟩
  · obtain ⟨h0,h1⟩ := row_swap g
    have he : size (swap*g) = size g := by rw [size, h0, h1, max_comm]; rfl
    obtain ⟨i,hi⟩ := contract_aux (swap*g) (by rwa [he]) (by rwa [h0,h1])
    exact ⟨(i,true), by simpa [mul_assoc, he] using hi⟩

end Shell
end OAI.NumberTheory.Langlands.ArchGL.Discrete
