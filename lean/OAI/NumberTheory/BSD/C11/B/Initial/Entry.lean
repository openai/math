module

public import OAI.NumberTheory.BSD.C11.B.Initial.Seed
public import OAI.NumberTheory.BSD.C10.Local.Readout
public import OAI.NumberTheory.BSD.C05.Sep.Rich
public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs
public import OAI.NumberTheory.BSD.Cat.TensPi

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

namespace Table

variable (T : Table) {C : Stage}

def letter (b : T.Row → C.Obj) : C10.Letter C T.A T.Row :=
  ⟨T.sched, b⟩

variable [C.Full] [C.Tensor]

/-- Letter and scale suitable for beginning the coupling argument. -/
structure Enter (s : C10.Sites C) (coeff : T.Row → C.Obj)
    (n : ℕ) (K ε : ℝ) : Prop where
  good : (T.letter coeff).Good
  loss : T.loss ≤ ε
  seed {M : Stage} [M.Full] [M.Tensor] [M.TensorFlat] [M.TensorVol]
    {b : T.Row → M.Obj} {g : M.Obj} {q : QHerm Bool}
    {D : QDegree T.Ax (M.pi b ⊗ₒ g).Cut}
    {R : C10.Readout s (T.letter coeff) b}
    (hg : g.vol = 1) (htop : D.d ⊤ = 0) (hR : R.Estimates g D)
    (ha : 1/40 ≤ amplitude q) :
      ∃ F, T.Seed q D (piTens b g) F n K ε ∧
        ∀ (t : ℝ) (f : g ⟶ₒ g), ((M.pi b).id ⊗ₕ f).map (cut F t) ≤ cut F t

end Table

class Entry : Prop where
  get {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
      [C.Rational] [MRP.Catalyst C] (rich : Sep.Rich C) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (s : C10.Sites C), s.Good → ∀ ε > 0, ∀ n₀ : ℕ,
        ∃ n ≥ n₀, ∃ (T : Table) (coeff : T.Row → C.Obj),
          T.Enter s coeff n K ε

end OAI.NumberTheory.BSD.C11
