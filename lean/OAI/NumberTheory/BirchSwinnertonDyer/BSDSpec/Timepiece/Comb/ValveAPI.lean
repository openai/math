module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Bank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Filtered


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical

universe v

variable {p : Nat.Primes} {A : Type v} [Ring A]

/-- System of complete filtered rings of families of operators. -/
structure Valve (E : Enamel p) (G : Grid A) where
  Fam : Finset G.Axis → Type v
  [ring (P) : Ring (Fam P)]
  [filtered (P) : Filtered (Fam P)]
  [complete (P) : Filtered.Complete (Fam P)]
  [char (P) : CharP (Fam P) p]

  /-- Enlargement of the auxiliary set (thus restriction of the family). -/
  res {P Q : Finset G.Axis} : P ⊆ Q → Fam P →+* Fam Q
  /-- Cellwise constants. -/
  C (P) : (G.bank P) →+* Fam P
  /-- Weil operation, by changing charts. -/
  φ (P) (g : E.W) : Fam P →+* Fam P
  /-- For a level H: horizontal elements. -/
  hor (P) (H : E.Level) : Subring (Fam P)
  [complete_hor (P H) : Filtered.Complete (hor P H)]

  res_id {P} (x : Fam P) : res (by rfl) x = x
  res_res {P Q S : Finset G.Axis} (k : Q ⊆ S) (h : P ⊆ Q) (x : Fam P) :
    res k (res h x) = res (h.trans k) x
  res_fil {P Q : Finset G.Axis} (h : P ⊆ Q) : ∀ ⦃b x⦄, Fil b x → Fil b (res h x)
  res_C {P Q : Finset G.Axis} (h : P ⊆ Q) (c) : res h (C P c) = C Q ⟨c, G.bank_mono h c.property⟩
  res_φ {P Q : Finset G.Axis} (h : P ⊆ Q) (g x) : res h (φ P g x) = φ Q g (res h x)
  res_mem {P Q : Finset G.Axis} (h : P ⊆ Q) {H x} : x ∈ hor P H → res h x ∈ hor Q H

  C_fil (P c) : Fil 0 (C P c)
  C_detect {P b c} : Fil b (C P c) → 0 < b → c = 0
  C_mem (P H c) : C P c ∈ hor P H
  C_central (c x) : Commute (C ∅ c) x

  φ_one (P x) : φ P 1 x = x
  φ_mul (P g g' x) : φ P (g * g') x = φ P g (φ P g' x)
  φ_fil (P g) : ∀ ⦃b x⦄, Fil b x → Fil ((p : ℝ) ^ (-E.k g) * b) (φ P g x)
  φ_C (P g c) : φ P g (C P c) = C P c
  φ_mem {P H K g x} : E.k g ≤ 0 →
    (∀ τ : E.J, τ ∈ K → ∃ σ : E.J, σ ∈ H ∧ g⁻¹ * (τ : E.W) * g = σ) →
    x ∈ hor P H → φ P g x ∈ hor P K

  hor_anti (P) : Antitone (hor P)
  inverse_mem {P H} {x y : Fam P} : x ∈ hor P H → x * y = 1 → y * x = 1 → y ∈ hor P H
  invariant {P H x} : x ∈ hor P H → ∀ σ : E.J, σ ∈ H → φ P σ x = x
  of_invariant {P H K x} : K ≤ H → x ∈ hor P K →
    (∀ σ : E.J, σ ∈ H → φ P σ x = x) → x ∈ hor P H

  gap {P H x b} : x ∈ hor P H → Fil b x → -E.h H < b → Fil 0 x
  residue {P H x} : x ∈ hor P H → Fil 0 x → ∃ c, Fil (E.h H) (x - C P c)

  parameter {P : Finset G.Axis} (hp : P.Nonempty) (H) : ∃ x ∈ hor P H, Strong (E.h H) x
  solve {P : Finset G.Axis} (hp : P.Nonempty) {H K ψ B} (w : E.Wild H K ψ B) :
    ∃ x ∈ hor P K, Strong (-((B : ℝ) * (E.h H / (p : ℝ)))) x ∧
      ∀ σ : E.J, σ ∈ H → φ P σ x = x - (ψ σ).val

  reflect {b} {x : Fam ∅} :
    (∀ i, Strong b (res (Finset.empty_subset {i}) x)) → Strong b x
  descend {H b} (x : ∀ i, Fam {i}) :
    (∀ i, x i ∈ hor {i} H) → (∀ i, Strong b (x i)) →
    (∀ i j, res (Q := {i,j}) (by simp) (x i) = res (by simp) (x j)) →
    ∃ y ∈ hor ∅ H, Strong b y ∧ ∀ i, res (Finset.empty_subset {i}) y = x i

namespace Valve

attribute [instance] ring filtered complete char complete_hor

variable {E : Enamel p} {G : Grid A} (V : Valve E G)

/-- Compatible reading of the tilt in the operator ring. -/
structure Anchor (f : E.T →+* V.Fam ∅) : Prop where
  fil (x) (b : ℝ) : ↑b ≤ E.v x → Fil b (f x)
  mem (H x) : x ∈ E.layer H → f x ∈ V.hor ∅ H
  equivariant (g x) : V.φ ∅ g (f x) = f (E.twist g x)

/-- Target theorem: unique reading, sending constants to constants. -/
structure Anchors : Prop where
  unique : ∃! f, V.Anchor f
  constants (f : _) (hf : V.Anchor f) (a : E.T) (k : ℕ) (pos : 0 < k)
      (ha : a ^ ((p : ℕ) ^ k) = a) : ∃ c, f a = V.C ∅ c

end Valve

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
