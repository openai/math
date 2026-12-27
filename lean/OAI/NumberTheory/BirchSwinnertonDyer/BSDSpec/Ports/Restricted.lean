module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Dock.Emission
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grid

/-!
# Restricted central value: a torsion prescription

Given an ambient paired complex with a projector, take:

* the **fixed subspace** of each lane, for speed 1 (compare in speed 2);
* **ambient differential blocks at 0**, restricted to these lanes;
* the **fold** using actual bounded products over lanes of each parity;
* the **relative torsion** of this two-periodic complex.

Here we specify this recipe, for the value at the center in the marked
calculation. In particular it asks for **acyclicity** and computes
the relative torsion value itself, not just an acyclicity criterion
or a potential constructed by a limiting operation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

set_option autoImplicit false

open CategoryTheory Limits BSDSpec.Laurent

variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {D : Dock B}

namespace Restricted

/-- The fixed lane: inclusion of the kernel of the operator testing
fixity of `f`, namely `1-f` at 0 from speed 1 to speed 2.
For specificity use the literal kernel subobject.
The Banach kernel has the induced gauge. -/
def Fixed {X : D.Obj} (f : X ⟶ X) {K : B.C} (ι : K ⟶ D.lane X) : Prop :=
  ∃ A, D.Emits (𝟙 X - f) 1 2 0 A ∧
    let S := kernelSubobject (B.draw.map A)
    (∃ e : B.draw.obj K = S, B.draw.map ι = eqToHom e ≫ S.arrow) ∧
      ∀ r U (x : Sec L (B.draw.obj K) U),
        B.ball K r x ↔ B.ball _ r (readout L (B.draw.map ι) x)

/-- Basket for parity `i`. -/
abbrev parity (K : ℤ → B.C) (i : ZMod 2) :=
  B.basket (fun n : {n : ℤ // ↑n = i} => K n)

variable (Q : Pair D)

/-- A block of the fold comes from an ambient `f` if it projects under
lane inclusions to `f` at 0 (realized at speed 1 here). -/
def Read {K : ℤ → B.C} (ι : ∀ n, K n ⟶ D.lane (Q.R n)) {m n : ℤ} {i j : ZMod 2}
    (a : ↑m = i) (b : ↑n = j) (f : Q.R m ⟶ Q.R n)
    (g : parity K i ⟶ parity K j) : Prop :=
  ∃ A, D.Emits f 1 1 0 A ∧
    g ≫ B.proj _ ⟨n,b⟩ ≫ ι n = B.proj _ ⟨m,a⟩ ≫ ι m ≫ A

/-- Folded complex realizing all block restrictions at 0. -/
def Fold {K : ℤ → B.C} (ι : ∀ n, K n ⟶ D.lane (Q.R n))
    (g : Grid B (parity K)) : Prop :=
  ∀ (n : ℤ),
    Read Q ι rfl rfl (Q.p n) (g.p n) ∧
    Read Q ι rfl (by push_cast; rfl) (Q.a n) (g.a n) ∧
    Read Q ι rfl (by push_cast; rfl) (Q.b n) (g.b n) ∧
    Read Q ι rfl (by push_cast; rfl) (Q.c n) (g.c n)

end Restricted

/-- Restricted-lane central torsion value. -/
def Restricted (Q : Pair D) (f : ∀ n, Q.R n ⟶ Q.R n) (τ : ℝ) : Prop :=
  ∃ (K : ℤ → B.C) (ι : ∀ n, K n ⟶ D.lane (Q.R n)),
    (∀ n, Restricted.Fixed (K := K n) (f n) (ι n)) ∧
      ∃ g, Restricted.Fold Q ι g ∧ HasTorsion g τ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
