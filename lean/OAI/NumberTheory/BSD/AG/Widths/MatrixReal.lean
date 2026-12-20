module

public import OAI.NumberTheory.BSD.AG.Widths.Signed

/-!
# Square induction for real matrices
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

set_option maxSynthPendingDepth 4

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}
variable {i j k : Axis}

lemma RealMatrix.of_outer (h : ∀ i, (x i).im = 0) : RealMatrix (outer x) := by
  intro i j
  simp [outer_apply, h]

lemma RealMatrix.of_single {z : ℂ} (h : z.im = 0) : RealMatrix (single i j z) := by
  intro k l
  rw [single_apply]
  split
  · exact h
  · rfl

private lemma row_part (hx : GoodRowIn J c x) (f : ℂ → ℝ) (h0 : f 0 = 0)
    (hf : ∀ z ∈ QI, ∃ q : ℚ, f z = q) :
    ∃ y, GoodRowIn J c y ∧ ∀ i, y i = f (x i) := by
  let g : ℂ → ℂ := fun z => f z
  have hg : g 0 = 0 := by simp [g, h0]
  refine ⟨Finsupp.mapRange g hg x, ⟨?_, Finsupp.support_mapRange.trans hx.2⟩, fun _ => rfl⟩
  exact {
    cross := fun _ h => (congrArg g (hx.1.cross h)).trans hg
    real := fun _ _ => rfl
    divided := fun _ h => (congrArg g (hx.1.divided h)).trans hg
    rat := fun i => mem_QI.mpr ⟨hf _ (hx.1.rat i), 0, (Rat.cast_zero (α := ℝ)).symm⟩
  }

variable {P : Width → Prop}

lemma GoodWidthIn.psd_induction_two_real (h : GoodWidthIn J W) (h0 : 0 ≤ W)
    (hr : RealMatrix W)
    (zero : P 0)
    (add : ∀ ⦃A B⦄, GoodWidthIn J A → 0 ≤ A → RealMatrix A → P A →
      GoodWidthIn J B → 0 ≤ B → RealMatrix B → P B → P (A+B))
    (ordinary : ∀ i ∈ J, i.div = false → P (single i i 2))
    (outer : ∀ ⦃c x⦄, GoodRowIn J c x → (∀ i, (x i).im = 0) → P (2 • outer x)) :
    P W := by
  let G (A : Width) := GoodWidthIn J A ∧ 0 ≤ A ∧ RealMatrix A ∧ P A
  have sum {A B} : G A → G B → G (A+B) := by
    rintro ⟨a, n, r, p⟩ ⟨b, m, s, q⟩
    exact ⟨a.add b, add_nonneg n m, r.add s, add a n r p b m s q⟩
  have sq {c x} (hx : GoodRowIn J c x) (r : ∀ i, (x i).im = 0) :
      G (2 • FMat.outer x) :=
    ⟨hx.outer.nsmul _, nsmul_nonneg (outer_nonneg _) _, .nsmul (.of_outer r) _, outer hx r⟩
  let Q (A : Width) := ∃ B, G B ∧ ∀ i j, (B i j).re = (A i j).re
  suffices Q W by
    obtain ⟨B, ⟨_, _, r, p⟩, e⟩ := this
    have : B = W := by
      ext1 i j
      exact Complex.ext (e i j) ((r i j).trans (hr i j).symm)
    exact this ▸ p
  refine h.psd_induction_two h0 ?_ ?_ ?_ ?_
  · exact ⟨0, ⟨.zero, le_rfl, .zero, zero⟩, fun _ _ => rfl⟩
  · rintro _ _ _ _ ⟨A, a, e⟩ _ _ ⟨B, b, f⟩
    exact ⟨A+B, sum a b, fun i j => by simp only [FMat.add_apply, Complex.add_re, e, f]⟩
  · intro i hi d
    exact ⟨_, ⟨.single_two hi, (PSD.single (by norm_num)).nonneg,
      .of_single (by norm_num), ordinary i hi d⟩, fun _ _ => rfl⟩
  · intro c x hx
    obtain ⟨y, hy, e⟩ := row_part hx Complex.re rfl fun _ h => (mem_QI.mp h).1
    obtain ⟨z, hz, f⟩ := row_part hx Complex.im rfl fun _ h => (mem_QI.mp h).2
    refine ⟨_, sum (sq hy (by simp [e])) (sq hz (by simp [f])), fun i j => ?_⟩
    simp [two_smul, outer_apply, e, f]
    ring

lemma GoodWidthIn.induction_two_real (h : GoodWidthIn J W) (hr : RealMatrix W)
    (zero : P 0)
    (add : ∀ ⦃A B⦄, GoodWidthIn J A → RealMatrix A → P A →
      GoodWidthIn J B → RealMatrix B → P B → P (A+B))
    (neg : ∀ ⦃A⦄, GoodWidthIn J A → RealMatrix A → P A → P (-A))
    (ordinary : ∀ i ∈ J, i.div = false → P (single i i 2))
    (outer : ∀ ⦃c x⦄, GoodRowIn J c x → (∀ i, (x i).im = 0) → P (2 • outer x)) :
    P W := by
  have step {A} (h : GoodWidthIn J A) (p : 0 ≤ A) (r : RealMatrix A) : P A :=
    h.psd_induction_two_real p r zero
      (fun _ _ a _ s t b _ => add a s t b) ordinary outer
  obtain ⟨n, hn⟩ := Width.exists_add_nsmul_proj_nonneg h.2 h.1.herm
  let B := n • (2 • projW J)
  have b : GoodWidthIn J B := .nsmul .two_smul_proj _
  have bp : 0 ≤ B := nsmul_nonneg (nsmul_nonneg (proj_nonneg _) _) _
  have br : RealMatrix B := .nsmul (.nsmul .proj _) _
  rw [← add_sub_cancel_right W B, sub_eq_add_neg]
  exact add (h.add b) (hr.add br) (step (h.add b) hn (hr.add br)) b.neg br.neg
    (neg b br (step b bp br))

end OAI.NumberTheory.BSD
