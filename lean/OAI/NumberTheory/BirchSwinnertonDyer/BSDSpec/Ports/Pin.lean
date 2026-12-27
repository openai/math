module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Geography
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Overflow

/-!
# Pinning back a cutoff rise

For the inventory, an inverse condition at every **finite** place v
(`Scene.range v p`). Fix coefficient X and test a. Take log-cutoffs
r ≤ t and integer depths k ≤ l.

* The L-rise matrix is triangular by depth, sending deeper to deeper.
* On the finite band [k,l) it has an inverse with denominator p^e,
  e bounded by
  c * ((l−k)/(exp r) + (t−r) + 1)
  with c depending only on X (for this inventory).
* Uniform archimedean cost estimate on entries of that inverse
  (actual real-map inverse; i.e. expense charged *after* dividing
  the integral map by p^e). As weight zero of `Board.Weigh`,
  size |r|+|t|+lg k+lg l.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Laurent

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}

/-- On finite sets of slots A, B (for us all slots on a band), an
inverse scaled by N = p^e, with cost estimate.

Inverse equations with integral coefficients tested on the real
components, hence also valid on lattices and reductions (as in
`Overflow`; `Overflow.delta` is an identity matrix entry). Entries of
the witness G outside rows in A and columns in B are irrelevant. -/
def ScaledInverse {U W : Reel C D} (f : Roll U W)
    (A : Finset U.ι) (B : Finset W.ι) (N : ℕ) (size : ℝ) (n : ℕ) : Prop :=
  ∃ G : ∀ i j, (W.slot j).Map (U.slot i),
    (∀ i ∈ A, ∀ i' ∈ A,
      (∑ j ∈ B, (f.entry j i).arch ≫ (G i' j).arch) = N • Overflow.delta U.slot i' i) ∧
    (∀ j ∈ B, ∀ j' ∈ B,
      (∑ i ∈ A, (G i j).arch ≫ (f.entry j' i).arch) = N • Overflow.delta W.slot j' j) ∧
    (∀ i ∈ A, ∀ j ∈ B, ∀ h : ℝ, 1 ≤ h →
      C.R.cost ((N : ℝ)⁻¹ • (G i j).arch) ((2 + (size + h))^n) ≤
        ENNReal.ofReal (Real.exp (-h)))

/-- For a rise r → t, pinning condition with fee constant c and
cost exponent n. Band slots are finite by `Dock.small`. -/
def Pinning {U W : Reel C D} (f : Roll U W) (p : Nat.Primes)
    (r t c : ℝ) (n : ℕ) : Prop :=
  (∀ i j, W.d j < U.d i → (f.entry j i).arch = 0) ∧
  ∀ k l : ℤ, k ≤ l →
    ∀ (A : Finset U.ι) (B : Finset W.ι),
    (∀ i, i ∈ A ↔ U.d i ∈ Set.Ico k l) →
    (∀ j, j ∈ B ↔ W.d j ∈ Set.Ico k l) →
    ∃ e : ℕ, (e : ℝ) ≤ c * (((l : ℝ) - k) / Real.exp r + (t - r) + 1) ∧
      ScaledInverse f A B (p.val ^ e) (|r| + |t| + lg k + lg l) n

/-- Bandwise condition on the Laurent inventory at finite places. -/
def Inventory.Bandwise {M : Menu} {S : Finset Nat.Primes}
    (s : Scene M S) (I : Inventory M S C D s.W.V) : Prop :=
  ∀ X, ∃ c : ℝ, 1 ≤ c ∧ ∀ a v p, s.range v p →
    ∃ n : ℕ, ∀ (r t : ℝ) (h : r ≤ t), Pinning (I.lrise X a h v) p r t c n

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
