module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Actor

/-!
# Separated matrix
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

def slash (s : Bool) : I → P := ![1, if s then -1 else 1, 0]
def both4 : D := ![4,4,0]

theorem slash_add (s : Bool) :
    (2 : ℚ) • Width.sq (slash s) + (2 : ℚ) • Width.sq (slash !s) = Width.diag both4 := by
  suffices (2 : ℚ) • Width.sq (slash false) + (2 : ℚ) • Width.sq (slash true) =
      Width.diag both4 by
    cases s
    exact this
    rw [add_comm]; exact this
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  rw [Width.diag_val]
  fin_cases i <;> fin_cases j <;> norm_num [slash, both4]

variable [Division] [TorsionData]

def matrix (s i j : Bool) : Fn := fun p => mm s i j (p 0) (p 1)

theorem matrix_eq (s i j) :
    matrix s i j =
      (fun p => row j (slash s ⬝ᵥ p)) * (fun p => col i (slash (!s) ⬝ᵥ p)) := by
  funext p
  cases s <;> simp [matrix, mm, slash, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]

variable [TorsionLaws]

theorem matrix_mem (s i j) : matrix s i j ∈ gamma (Width.diag both4) := by
  rw [matrix_eq, ←slash_add s]
  exact gamma_mul (gamma_of_unary (row_mem _) _) (gamma_of_unary (col_mem _) _)

variable [Division.Laws]

private theorem factor {f} (hf : f ∈ gamma (Width.diag both4)) :
    ∃ (J : Type) (_ : Fintype J) (x y : J → P → K0),
      (∀ j, x j ∈ unary 4) ∧ (∀ j, y j ∈ unary 4) ∧
        ∀ p q, ∑ j, x j p * y j q = f ![p,q,0] := by
  refine diag_ind hf ?_ ?_
  · intro x hx y hy z _
    refine ⟨Unit, inferInstance, fun _ => x, fun _ => z 0 • y,
      fun _ => hx, fun _ => Submodule.smul_mem _ _ hy, ?_⟩
    simp [sep, mul_comm]
  · rintro _ _ ⟨J,_,x,y,hx,hy,h⟩ ⟨J',_,x',y',hx',hy',h'⟩
    refine ⟨J ⊕ J', inferInstance, Sum.elim x x', Sum.elim y y', ?_, ?_, ?_⟩
    · rintro (j|j)
      exact hx _
      exact hx' _
    · rintro (j|j)
      exact hy _
      exact hy' _
    · simp [Fintype.sum_sum_type,h,h']

theorem test (s : Bool) : Nonempty (MTest s) := by
  choose J _ x y hx hy h using fun j i => factor (matrix_mem s i j)
  refine ⟨{
    J := Σ j i, J j i
    left := fun j k => if k.fst = j then x _ _ k.2.2 else 0
    right := fun i k => if k.2.1 = i then y _ _ k.2.2 else 0
    left_mem := fun j k => ?_
    right_mem := fun i k => ?_
    sum_eq := fun i j p q => ?_
  }⟩
  · split
    exact hx ..
    exact Submodule.zero_mem _
  · split
    exact hy ..
    exact Submodule.zero_mem _
  · simp only [Fintype.sum_sigma]
    rw [Fintype.sum_eq_single j, Fintype.sum_eq_single i]
    · simpa [matrix] using h j i p q
    · intro k hk
      simp [hk]
    · intro k hk
      simp [hk]

theorem actor_matrix {R : Type} [CommRing R] [Algebra K0 R] (w : Wall R) (hz : w.z.Regular)
    (s i j) :
    w.actor both4 (matrix s i j) = mmActor w.x w.y s i j := by
  obtain ⟨t⟩ := test s
  have : matrix s i j = ∑ k, sep (t.left j k) (t.right i k) 1 := by
    funext p; simp [matrix, sep, t.sum_eq]
  rw [this, ← t.sum_actor]
  simp [actor_sep, both4, hz.one]
