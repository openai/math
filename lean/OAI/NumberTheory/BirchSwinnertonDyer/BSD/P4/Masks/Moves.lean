module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
open P2 Filter

abbrev Axes (P : Pencil) (a : ℚ) (Q : Pencil) (b : ℚ) (k : ℕ) :=
  Col P a k × Col Q b k

variable {P Q : Pencil} {a b : ℚ}

def NearPair (σ τ : AlgebraicClosure ℚ →+* ℂ) (k : ℕ) (p : P.Point) (q : Q.Point)
    (s t D ε : ℝ) (x : Axes P a Q b k → ℂ) : Prop :=
  ∃ y z : Axes P a Q b k → ℂ, ‖x - y - z‖ ≤ Real.exp (k * (-D + ε)) ∧
    (∀ j, JetZero P a σ k p s fun i => y (i,j)) ∧
    (∀ i, JetZero Q b τ k q t fun j => z (i,j))

namespace Table

variable {I I' J : Type} (A : Table P a I) (B : Table P a I')

def Blocked (σ τ : AlgebraicClosure ℚ →+* ℂ) (EA : I → Table Q b J)
    (sA : I → Set J) (D f g : ℝ) (k : ℕ) (ε : ℝ)
    (x : Axes P a Q b k → ℂ) : Prop :=
  ∀ i, ∀ j ∈ sA i, NearPair σ τ k (A.pt i) ((EA i).pt j)
    (A.dep i * f) ((EA i).dep j * g) D ε x

def Block (σ τ : AlgebraicClosure ℚ →+* ℂ)
    (EA : I → Table Q b J) (EB : I' → Table Q b J)
    (sA : I → Set J) (sB : I' → Set J) (D f g : ℝ) (k : ℕ) (ε r : ℝ) : Prop :=
  ∃ U : Submodule ℂ (Axes P a Q b k → ℂ), DimGE U (1-r-ε) ∧
    ∀ x ∈ U, ‖x‖ ≤ 1 →
      A.Blocked σ τ EA sA D f g k ε x ∧ B.Blocked σ τ EB sB D f g k ε x

def Moves (l : Filter ℕ) (σ τ : AlgebraicClosure ℚ →+* ℂ)
    (EA : I → Table Q b J) (EB : I' → Table Q b J)
    (sA : I → Set J) (sB : I' → Set J) (d η : ℝ) : Prop :=
  ∃ D > 0, ∃ f > 0, ∃ g > 0, 1 / f + 1 / g + d / D < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l,
      ∃ r r' : ℝ, r + r' ≤ 1 + η ∧
        A.Block B σ τ EA EB sA sB D f g n.factorial ε r ∧
        A.Block B σ τ EA EB sAᶜ sBᶜ D f g n.factorial ε r'

variable {A B} {l : Filter ℕ} {σ τ : AlgebraicClosure ℚ →+* ℂ}
    {EA : I → Table Q b J} {EB : I' → Table Q b J}
    {sA : I → Set J} {sB : I' → Set J} {d η : ℝ}

lemma Moves.mono (h : A.Moves B l σ τ EA EB sA sB d η)
    {d' η' : ℝ} (hd : d' ≤ d) (hη : η ≤ η') :
    A.Moves B l σ τ EA EB sA sB d' η' := by
  obtain ⟨D,hD,f,hf,g,hg,h,k⟩ := h
  refine ⟨D,hD,f,hf,g,hg,lt_of_le_of_lt (add_le_add le_rfl (by gcongr)) h, ?_⟩
  intro ε hε
  refine (k ε hε).mono ?_
  rintro _ ⟨r,r',le,m⟩
  exact ⟨r,r',le.trans (by gcongr),m⟩

lemma Moves.congr (h : A.Moves B l σ τ EA EB sA sB d η)
    {σ' : AlgebraicClosure ℚ →+* ℂ}
    (ha : ∀ i k, JetZero P a σ k (A.pt i) = JetZero P a σ' k (A.pt i))
    (hb : ∀ i k, JetZero P a σ k (B.pt i) = JetZero P a σ' k (B.pt i)) :
    A.Moves B l σ' τ EA EB sA sB d η := by
  unfold Moves Block Blocked NearPair
  simp only [← ha, ← hb]
  exact h

end Table
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
