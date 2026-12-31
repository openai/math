module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seat
public import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# A common Künneth decomposition
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED Torsion Code

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable {K J : Type}

/-- Separate the two variables in products of shifted forms, simultaneously
for two finite families. -/
structure Fan (W : Width d) (f : K → Param d → K0) (g : J → Param d → K0) where
  w : W.Nonneg
  mem_f : ∀ k, f k ∈ gamma W
  mem_g : ∀ j, g j ∈ gamma W
  B : Type
  [fin : Fintype B]
  l : K → J → B → Param d → K0
  r : B → Param d → K0
  mem_l : ∀ k j b, l k j b ∈ gamma (W+W)
  mem_r : ∀ b, r b ∈ gamma (W+W)
  sum : ∀ k j x c, ∑ b, r b c * l k j b x = f k (x+c) * g j (x-c)

attribute [instance] Fan.fin

open Matrix

variable [TorsionLaws] {W : Width d}

private theorem diamond {f g} (hf : f ∈ gamma W) (hg : g ∈ gamma W) :
    (fun x => f (x ∘ Sum.inl + x ∘ Sum.inr) * g (x ∘ Sum.inl - x ∘ Sum.inr)) ∈
      gamma ((W+W).sum (W+W)) := by
  classical
  let A : Matrix d (d ⊕ d) P := fromCols 1 1
  let B : Matrix d (d ⊕ d) P := fromCols 1 (-1)
  have h := gamma_mul (gamma_pull hf A) (gamma_pull hg B)
  have e : W.pull A + W.pull B = (W+W).sum (W+W) := by
    have ct (X Y : Matrix d d P) :
        (fromCols X Y)ᴴ = fromRows Xᴴ Yᴴ := by ext i : 1; cases i <;> rfl
    apply Width.ext
    simp [Width.pull_val, Width.sum_val, A, B, ct, fromRows_mul]
  rw [e] at h
  simpa [A, B, fromCols_mulVec, neg_mulVec, sub_eq_add_neg, Pi.mul_def] using h

variable [Division.Laws]

private theorem split {h} (hh : h ∈ gamma (W.sum W)) :
    ∃ (I : Type) (_ : Fintype I) (L R : I → gamma W),
      ∀ x c, ∑ i, (R i).val c * (L i).val x = h (Sum.elim x c) := by
  refine gamma_box_induction hh (motive := fun h =>
    ∃ (I : Type) (_ : Fintype I) (L R : I → gamma W),
      ∀ x c, ∑ i, (R i).val c * (L i).val x = h (Sum.elim x c)) ?_ ?_
  · intro u hu v hv
    refine ⟨Unit, inferInstance, fun _ => ⟨u,hu⟩, fun _ => ⟨v,hv⟩, fun x c => ?_⟩
    simp only [Fintype.sum_unique]
    exact mul_comm ..
  · intro a b i j
    obtain ⟨I, _, L, R, e⟩ := i
    obtain ⟨I', _, L', R', e'⟩ := j
    exact ⟨_, inferInstance, Sum.elim L L', Sum.elim R R', by
      intro x c
      rw [Fintype.sum_sum_type]
      exact congrArg₂ _ (e x c) (e' x c)⟩

theorem exists_fan [Finite K] [Finite J] (w : W.Nonneg)
    {f : K → Param d → K0} {g : J → Param d → K0}
    (hf : ∀ k, f k ∈ gamma W) (hg : ∀ j, g j ∈ gamma W) :
    Nonempty (Fan W f g) := by
  classical
  let := Fintype.ofFinite (K × J)
  choose I fin L R e using fun s : K × J => split (diamond (hf s.1) (hg s.2))
  refine ⟨{
    w := w
    mem_f := hf
    mem_g := hg
    B := Sigma I
    l := fun k j b => if b.1 = (k, j) then (L b.1 b.2).val else 0
    r := fun b => (R b.1 b.2).val
    mem_l := fun _ _ _ => by split; exact Subtype.property _; exact zero_mem _
    mem_r := fun _ => Subtype.property _
    sum := ?_
  }⟩
  intro k j x c
  rw [Fintype.sum_sigma, Fintype.sum_eq_single (k, j)]
  · simp only [ite_true]
    exact e (k, j) x c
  · intro s ne
    simp [ne]

end OAI.ArithmeticGeometry.Langlands.Script.Generic
