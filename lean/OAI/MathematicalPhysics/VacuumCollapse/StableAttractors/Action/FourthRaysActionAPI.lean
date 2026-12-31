module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysAction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysActionProof

-- internal

/-!
# Triangular norm bound

ERays.5 infinitesimal version, and regularity of the norms. Density
derivatives are absorbed in the norms, hence leave no endpoint factors
to telescope; the rates include a fixed power of frequency.

There is no estimate here requiring a small derivative of the metric.
First derivatives may cost a large power, but that only enters the
coefficient by which one block can feed another block.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action

set_option autoImplicit false

open Fourth ER ER.Raw
open scoped Matrix Matrix.Norms.Elementwise

variable {g : Ten ℝ} {n : Norms} {ξ : X 4} (k : Shape) (b : Block)

lemma cone_iff :
    Cone g ξ ↔ Temporal (unpack g) ∧ (Mat.inv (unpack g)).bil ξ ξ = 0 ∧ ξ ≠ 0 := /-impl-/
  cone_iff'

lemma Cone.time_ne (h : Cone g ξ) : mv (invTen g) ξ 0 ≠ 0 := /-impl-/
  h.time

lemma v_eq_hamil {g : TenF} {x : X 4} (hg : CAt 1 g x)
    (ht : Temporal (tensor g x)) (ξ : X 4) :
    let H := Ray.hamil (fun p => (tensor g p.1).inv.bil p.2 p.2) (x, ξ)
    v g x ξ = (H.1 0)⁻¹ • H := /-impl-/
  v_eq_hamil' hg ht ξ

/-- Forms smooth at regular cone data. -/
theorem form_smooth (h : Cone g ξ) (n : Norms) :
    CAt ⊤ (fun p => form k b p.1 p.2.1 p.2.2) (g, n, ξ) := /-impl-/
  state_form k b (p := (g, n, ξ)) h

/-- Degree zero, also under frequency sign reversal. -/
theorem form_smul (g : Ten ℝ) (n : Norms) (ξ : X 4) {a : ℝ} (ha : a ≠ 0) :
    form k b g n (a • ξ) = form k b g n ξ := /-impl-/
  form_smul' k b g n ξ ha

theorem transpose_form (g : Ten ℝ) (n : Norms) (ξ : X 4) :
    (form k b g n ξ).transpose = form k b g n ξ := /-impl-/
  transpose_form' k b g n ξ

theorem q_eq (g : Ten ℝ) (n : Norms) (ξ : X 4) (w : k.Idx → ℝ) :
    q k b g n ξ w = weight g ξ * blockPair k b g n ξ w w := /-impl-/
  q_eq' k b g n ξ w

theorem q_nonneg (h : Cone g ξ) (hp : Positive n) (w : k.Idx → ℝ) :
    0 ≤ q k b g n ξ w := /-impl-/
  h.q_nn hp k b w

/-- The sum of the squared norms is uniformly equivalent to Euclidean. -/
theorem form_bounds (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g n ξ}, Cone g ξ → Positive n → conditioning g n ≤ A →
      (∀ b, ‖form k b g n ξ‖ ≤ C) ∧ ∀ w, w ⬝ᵥ w ≤ C * ∑ b, q k b g n ξ w := /-impl-/
  form_bounds' k A

theorem decay_strict {s : Frozen} {g : TenF} {n : NormsF} {x : X 4}
    (h : s.Damped g n x) : Decay s g n x (-100) := /-impl-/
  decay_strict' h

/-- Triangular drift, either sign. In Young's inequality we can lose
an arbitrarily small exponential rate on each diagonal, in exchange for
an inverse power in the coefficient of the higher blocks. -/
theorem drift (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Frozen) (G : TenF) (n : NormsF) (x ξ : X 4) (σ ε : ℝ),
      Cone (G x) ξ → Decay s G n x σ → conditioning (G x) (n x) ≤ A →
      CAt 2 G x → CAt 0 s.a x → CAt 1 n x → ε ∈ Set.Ioc 0 1 → ∀ b u,
      (let Q := fun p : X 4 × X 4 => form k b (G p.1) (n p.1) p.2
       let R := fun j => q k j (G x) (n x) ξ u
       u ⬝ᵥ (fderiv ℝ Q (x, ξ) (v G x ξ) *ᵥ u) +
         2 * (u ⬝ᵥ (Q (x, ξ) *ᵥ (Wave.gen (k.wave s G) x ξ *ᵥ u))) ≤
         2 * (rate k b s G x ξ σ + ε) * R b +
         C * cost s G n x σ / ε * (∑ j, if b < j then R j else 0)) := /-impl-/
  drift' k A

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action
