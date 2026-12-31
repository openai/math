module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Defs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant.Sound

/-!
# Making row credentials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant

open Matrix Pulse

variable {E : Type} [Field E] [NumberField E]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Supports (V : Finset (FinPlace E)) (x : ι → E) (i : ι) : Prop :=
  ∃ l : Lines ι E, (∀ v ∈ V, Sound v l.coeff) ∧ ∀ j, x j = l.coeff i j

variable {V : Finset (FinPlace E)}

lemma furnish (ne : V.Nonempty) (A : Matrix ι ι E)
    (int : ∀ v ∈ V, ∀ i j, (v : FinPlace E).toPlace.abv (A i j) ≤ 1)
    (det : ∀ v ∈ V, (v : FinPlace E).toPlace.abv A.det = 1) :
    ∃ g : GL ι E, g.val = A ∧ ∀ v ∈ V, Sound v g := by
  have h : A.det ≠ 0 := by
    obtain ⟨v,hv⟩ := ne
    intro e
    simpa [e] using det v hv
  obtain ⟨g,hg⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)
  subst A
  exact ⟨g,rfl,fun v hv => Sound.of_det (int v hv) (det v hv)⟩

lemma Supports.by_row (ne : V.Nonempty) (A : Matrix ι ι E)
    (P : Gal(E/ℚ) →* Equiv.Perm ι)
    (law : ∀ σ i j, A (P σ i) j = σ (A i j))
    (int : ∀ v ∈ V, ∀ i j, (v : FinPlace E).toPlace.abv (A i j) ≤ 1)
    (det : ∀ v ∈ V, (v : FinPlace E).toPlace.abv A.det = 1)
    (i r : ι) {x : ι → E} (row : ∀ j, x j = A r j) : Supports V x i := by
  let e : Equiv.Perm ι := Equiv.swap i r
  have ei : e i = r := Equiv.swap_apply_left ..
  have d : ∀ v ∈ V, (v : FinPlace E).toPlace.abv (A.submatrix e id).det = 1 := by
    intro v hv
    rw [det_permute, map_mul, det _ hv, mul_one]
    rcases Int.units_eq_one_or e.sign with h|h <;> simp [h]
  obtain ⟨g,hg,int'⟩ := furnish ne _ (fun v hv i j => int v hv _ _) d
  have q : ∀ i j, g i j = A (e i) j :=
    fun i j => congrArg (· i j) hg
  let Q := (MulAut.conj e⁻¹).toMonoidHom.comp P
  have rel σ i j : g (Q σ i) j = σ (g i j) := by
    have eq : Q σ = e⁻¹ * P σ * e := by change _ * _ * e⁻¹⁻¹ = _; rw [inv_inv]
    rw [q,q,eq]
    simpa using law σ (e i) j
  exact ⟨⟨g,Q,rel⟩,int',fun j => show x j = g i j by rw [row, q, ei]⟩

omit [Fintype ι] in
lemma int_one (v : FinPlace E) (i j : ι) :
    v.toPlace.abv ((1 : Matrix ι ι E) i j) ≤ 1 := by
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

lemma Supports.one (ne : V.Nonempty) {x : ι → E} (i : ι)
    (h : ∀ j, x j = (1 : Matrix ι ι E) i j) : Supports V x i := by
  refine Supports.by_row ne 1 1 ?_ (fun v _ => int_one v) (by simp) i i h
  intro σ i j
  by_cases e : i = j <;> simp [Matrix.one_apply,e]

lemma Supports.orbit [Fintype Gal(E/ℚ)] [DecidableEq Gal(E/ℚ)]
    (ne : V.Nonempty) (u : ι → E) (c : Gal(E/ℚ) → E)
    (uint : ∀ v ∈ V, ∀ σ : Gal(E/ℚ), ∀ j, (v : FinPlace E).toPlace.abv (σ (u j)) ≤ 1)
    (cint : ∀ v ∈ V, ∀ σ j : Gal(E/ℚ), (v : FinPlace E).toPlace.abv (σ (c j)) ≤ 1)
    (det : ∀ v ∈ V, (v : FinPlace E).toPlace.abv
      (of fun σ j : Gal(E/ℚ) => σ (c j)).det = 1)
    (i : ι ⊕ Gal(E/ℚ)) {x : ι ⊕ Gal(E/ℚ) → E}
    (l : ∀ j, x (.inl j) = u j) (r : ∀ j, x (.inr j) = c j) :
    Supports V x i := by
  let G := Gal(E/ℚ)
  let P := (Equiv.Perm.sumCongrHom ι G).comp
    (MonoidHom.prod 1 (MulAction.toPermHom G G))
  have lft σ j : P σ (.inl j) = .inl j := rfl
  have rgt σ j : P σ (.inr j) = .inr (σ * j) := rfl
  let A := fromBlocks (1 : Matrix ι ι E) 0 (of fun (σ : Gal(E/ℚ)) j => σ (u j))
    (of fun σ j : Gal(E/ℚ) => σ (c j))
  refine Supports.by_row ne A P ?_ ?_ ?_ i (.inr 1) ?_
  · rintro σ (k|τ) (j|j)
    · by_cases h : k = j <;> simp [A,lft,h]
    · simp [A,lft]
    · rw [rgt]; rfl
    · rw [rgt]; rfl
  · rintro v hv (k|σ) (j|j)
    · exact int_one v k j
    · simp [A]
    · exact uint v hv σ j
    · exact cint v hv σ j
  · intro v hv
    unfold A
    rw [det_fromBlocks_zero₁₂, det_one, one_mul]
    exact det v hv
  · rintro (j|j)
    · exact l j
    · exact r j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Warrant
