module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant.Lines
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant.Scale
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant.Resolvent

/-!
# Shearing a single basis at chosen places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant

open Matrix Pulse

variable {E : Type} [Field E] [NumberField E]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Rear (A : Matrix (ι ⊕ κ) (ι ⊕ κ) E) : Prop :=
  ∀ i j, i ≠ Sum.inl j → A i (.inl j) = 0

/-- Basis and individual row credentials, plus a sparse discrepancy basis. -/
structure Layer (ι κ E : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Field E] [NumberField E] where
  D : GL (ι ⊕ κ) E
  lines : ι ⊕ κ → Lines (ι ⊕ κ) E
  G : GL (ι ⊕ κ) E

structure Layer.Valid (b : Layer ι κ E) (C : GL ι E) : Prop where
  row i j : b.D i j = (b.lines i).coeff i j
  factor : b.D.val = b.G.val * fromBlocks C.val 0 0 1
  direct : Rear b.G.val
  back : Rear (b.G⁻¹).val

structure Layer.Good (b : Layer ι κ E) (v : FinPlace E) : Prop where
  D : Sound v b.D
  lines i : Sound v (b.lines i).coeff
  G : Sound v b.G

variable {V : Finset (FinPlace E)} {a : E} {C : GL ι E} {B : Matrix ι κ E}

private def padded (a : E) (C : GL ι E) (B : Matrix ι κ E) :=
  fromBlocks (a • C.val) B 0 (1 : Matrix κ κ E)

private lemma pad (ne : V.Nonempty) (unit : ∀ v ∈ V, v.toPlace.abv a = 1)
    (s : ∀ v ∈ V, Sound v C)
    (int : ∀ v ∈ V, ∀ i j, v.toPlace.abv (B i j) ≤ 1) :
    ∃ D : GL (ι ⊕ κ) E, D.val = padded a C B ∧ ∀ v ∈ V, Sound v D := by
  apply furnish ne
  · rintro v hv (i|i) (j|j)
    · change v.toPlace.abv (a * C i j) ≤ 1
      rw [map_mul, unit v hv, one_mul]
      exact (s v hv).direct i j
    · exact int v hv i j
    · simp [padded]
    · exact int_one v i j
  · intro v hv
    rw [padded, det_fromBlocks_zero₂₁, det_smul, det_one, mul_one, map_mul, map_pow,
      unit v hv, one_pow, (s v hv).det, one_mul]

omit [NumberField E] [Fintype κ] in
private lemma pad_rear : Rear (padded a 1 B) := by
  rintro (i|i) j h
  · have ne : i ≠ j := fun e => h (congrArg _ e)
    simp [padded,ne]
  · rfl

lemma Rear.inv {G : GL (ι ⊕ κ) E} (r : Rear G.val) : Rear (G⁻¹).val := by
  intro i j ne
  let j' : ι ⊕ κ := Sum.inl j
  have eq k : G⁻¹ k j' * G j' j' = (1 : Matrix _ _ E) k j' := by
    rw [← G.inv_val, mul_apply, Finset.sum_eq_single j']
    · rfl
    · intro l _ h
      rw [r l j h, mul_zero]
    · simp

  have nz : G j' j' ≠ 0 := by
    intro h
    simpa [h] using eq j'
  exact (mul_eq_zero.mp ((eq i).trans (Matrix.one_apply_ne ne))).resolve_right nz

lemma Sound.one (v : FinPlace E) : Sound v (1 : GL ι E) := by
  refine ⟨int_one v, ?_⟩
  rw [inv_one]
  exact int_one v

variable [IsGalois ℚ E] [Fintype Gal(E/ℚ)] [DecidableEq Gal(E/ℚ)]

lemma shear (ne : V.Nonempty) (unram : ∀ v ∈ V, v.absRamIdx = 1)
    (s : ∀ v ∈ V, Sound v C) :
    ∃ b : Layer ι Gal(E/ℚ) E, b.Valid C ∧ ∀ v ∈ V, b.Good v := by
  obtain ⟨a,unit,uint⟩ := clearing V (fun ij : ι × ι => C ij.1 ij.2)
    (fun v hv ij => (s v hv).direct ..)
  obtain ⟨c,hc⟩ := table (E := E)
  let B : Matrix ι Gal(E/ℚ) E := of fun _ j => c j
  have int : ∀ v ∈ V, ∀ i j, v.toPlace.abv (B i j) ≤ 1 := fun v _ i j => (hc v).1 1 j
  obtain ⟨D,De,Ds⟩ := pad ne unit s int
  obtain ⟨G,Ge,Gs⟩ := pad ne unit (fun v _ => Sound.one v) int
  have rear : Rear G.val := Ge.symm ▸ pad_rear
  have sp : ∀ i, Supports V (D.val i) i := by
    rw [De]
    rintro (i|i)
    · exact Supports.orbit ne (fun j => a * C i j) c
        (fun v hv σ j => uint v hv σ (i,j)) (fun v _ => (hc v).1)
        (fun v hv => (hc v).2 (unram v hv)) _ (fun _ => rfl) (fun _ => rfl)
    · refine Supports.one ne _ ?_
      rintro (j|j) <;> simp [padded,Matrix.one_apply]
  choose l sl row using sp
  have fac : D.val = G.val * fromBlocks C.val 0 0 1 := by
    rw [De,Ge]
    simp [padded, fromBlocks_multiply]
  refine ⟨⟨D,l,G⟩,⟨row,fac,rear,rear.inv⟩, ?_⟩
  exact fun v hv => ⟨Ds v hv, fun i => sl i v hv, Gs v hv⟩

lemma factory (ι : Type) [Fintype ι] [DecidableEq ι]
    (ne : V.Nonempty) (unram : ∀ v ∈ V, v.absRamIdx = 1) :
    ∃ f : GL ι E → Layer ι Gal(E/ℚ) E,
      ∀ C, (∀ v ∈ V, Sound v C) → (f C).Valid C ∧ ∀ v ∈ V, (f C).Good v := by
  obtain ⟨b,-⟩ := shear ne unram (C := (1 : GL ι E)) (fun v _ => Sound.one v)
  have : Nonempty (Layer ι Gal(E/ℚ) E) := ⟨b⟩
  exact ⟨fun C => Classical.epsilon (fun b => b.Valid C ∧ ∀ v ∈ V, b.Good v),
    fun C s => Classical.epsilon_spec (shear ne unram s)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant
