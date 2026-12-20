module

public import OAI.NumberTheory.BSD.MRP.ApproxDefs
public import OAI.NumberTheory.BSD.MRP.Toll
public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.Cat.DiagOps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness

namespace Bank

variable {C : Stage} [C.Tensor] {ι : Type}
variable {Ω : Type} [Finite Ω] (B : Bank C ι)
variable {p : Ω → B.End}

/-- Local signs on a splitting. -/
def signed (hp : Diag p) (α β : Ω → ι → ℤˣ) : B.End := fun i j =>
  (hp.map (B.eval i j)).sign (fun k => α k i * β k j)

theorem signed_invol (hp : Diag p) (α β : Ω → ι → ℤˣ) :
    B.signed hp α β * B.signed hp α β = 1 := by
  funext i j
  exact (hp.map (B.eval i j)).sign_invol (fun k => α k i * β k j)

end Bank

namespace Small

class Lemma : Prop where
  produce (Ω : Type) [Finite Ω] [LinearOrder Ω] (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∃ b : ℝ, 0 < b ∧
    ∀ {C : Stage} [C.Tensor] [C.Full] [C.TensorFlat] [C.TensorVol]
      [C.Rational] [Catalyst C] {ι : Type} [Finite ι]
      (T : Toll C ι) (B : Bank C ι) (W : Ω → B.Cut),
    T.bit ≤ b →
    Monotone W → (⨆ k, W k) = ⊤ →
    (∀ k, Approximates B.left B.right (W k) m δ) →
    ∃ (B' : Bank C ι) (e : Enlarge B B') (p : Ω → B'.End) (hp : Diag p),
      (∀ r, (⨆ k ≤ r, (p k).range) = e.cut (W r)) ∧
      (∀ α β, T.cost (B'.signed hp α β) ≤ ε)

end Small
end OAI.NumberTheory.BSD.MRP
