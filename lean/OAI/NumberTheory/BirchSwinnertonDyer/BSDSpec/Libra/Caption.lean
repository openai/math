module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Second
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Calibration

/-!
# Finite page equation

Here X is the page pair for the Tate-square line W,
Y the pair for V; d gives the de Rham columns of V at a Lie basis indexed by ι.
The test (on rows of étale coefficients) is supplied separately.
Arrow composition is in reading order.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSDSpec.Libra

open Laurent Samples Ports

variable {a : Atlas} {p : Nat.Primes} (M : Fontaine p (a.zeta p))
  {P : Plaza} {K : Alphabet P} {R : Board K ℝ} {X Y : Span R}
  {ι : Type} [Fintype ι]

variable (V W : Profile) (k : W.ι)

/-- On a de Rham column, coefficient of an étale row v with values in a
square Tate line indexed at k. Thus W.ι is to be a singleton. -/
def Drop (v : Matrix W.ι V.ι ℤ) (d : V.ι → M.D) (g : G) : M.D :=
  M.t ^ 2 * ∑ i, M.scalar ((W.act p g⁻¹ * atPrime p v * V.act p g) k i) * d i

abbrev FinTest (p : Nat.Primes) (V W : Profile) (Y X : Span R) :=
  Matrix W.ι V.ι ℤ → ∀ (n : ℕ) (hy : Y.N ≤ n) (hx : X.N ≤ n),
    Tower p (Y.hi hy) (X.hi hx) → Prop

variable {M} in
/-- For each row v, β realizes the finite test on the pages;
the equation reads the resulting Lie coordinates.
The auxiliary section u of shortening serves just to write
the action on the right (in our setting the scalar acts through shortening). -/
def Caption {l : Lamp X} (y : Lyra l Y ι) (r : JetAction M l.s l.α)
    (d : ι → V.ι → M.D) (test : FinTest p V W Y X) : Prop :=
  (∀ v i, Smooth M (Drop M V W k v (d i))) ∧
  ∃ u : QTw p l.L l.B,
    QTw.comp u (l.s.fin p) = QTw.id p l.L ∧
    ∀ v n hy hx, ∃ β, test v n hy hx β ∧
      QTw.comp (Tower.q β) ((l.q hx).fin p) =
        ∑ i, QTw.comp ((y.π hy i).fin p) (QTw.comp u (r.act (Drop M V W k v (d i))))

end BSDSpec.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
