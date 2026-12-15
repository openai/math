module

public import OAI.NumberTheory.Beal.Segre.Laws
public import OAI.NumberTheory.Beal.ProbeCalculus.Tuples

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Cone ProbeCalculus Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable (g : Angle) (n : ℕ) {R : ι → Type}
variable [∀ i, CommRing (R i)] [∀ i, Finite (R i)]

abbrev envs (g : Angle) (n : ℕ) (R : ι → Type) :=
  fun i => env g n (R i)

abbrev Sides (L : Series u) (g : Angle) (R : ι → Type)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :=
  ∀ b, Probe L (g.side b) R

/-- Read the appropriate side probe on each input. -/
def inputs (A : Sides L g R) : Read L (envs g n R) :=
  Finset.univ.sup fun i : Bool × Fin n => (A i.1).read fun _ x => x i

variable {g n}

abbrev Vector (W : World L) (n : ℕ) (R : ι → Type) :=
  W.Val fun i => Bool × Fin n → R i

abbrev get (W : World L) (x : Vector W n R) (i : Bool × Fin n) : W.Val R :=
  fun z w => x z w i

abbrev prodCoeff (W : World L) (x : Vector W n R) (k : ℕ) : W.Val R :=
  fun z w => coeff (x z w) k

omit [∀ i, CommRing (R i)] [∀ i, Finite (R i)] in
lemma typed_input (i : Bool × Fin n) :
    ∀ᶠ z in u, (env g n (R z)).Typed (g.side i.1) (fun x => x i) :=
  Eventually.of_forall fun _ _ _ h => h i le_rfl

omit [∀ i, Finite (R i)] in
lemma typed_output (k : ℕ) :
    ∀ᶠ z in u, (env g n (R z)).Typed g.all (fun x => coeff x k) :=
  Eventually.of_forall fun _ => typed _

variable {x y : Vector W n R} {P Q : Probe L g.all R}

lemma sees_outputs :
    W.Sees (outputs g n P) x ↔ W.Assigns (envs g n R) x ∧
      ∀ k : Fin (2*n-1), W.Has P (prodCoeff W x k) := by
  rw [outputs, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [World.sees_read (typed_output _), hx, true_and, Finset.mem_univ, forall_true_left]

lemma sees_inputs {A : Sides L g R} :
    W.Sees (inputs g n A) x ↔ W.Assigns (envs g n R) x ∧
      ∀ i, W.Has (A i.1) (get W x i) := by
  rw [inputs, World.sees_finset_sup]
  apply and_congr_right
  intro hx
  simp only [World.sees_read (typed_input _), hx, true_and, Finset.mem_univ, forall_true_left]

lemma assigns_iff :
    W.Assigns (envs g n R) x ↔
      ∀ i, W.Has (Probe.tap 0 : Probe L (g.side i.1) R) (get W x i) := by
  simp only [World.assigns_pi, World.assigns_atom, World.has_tap]

lemma outputs_sup :
    outputs g n (P ⊔ Q) = outputs g n P ⊔ outputs g n Q := by
  refine Read.ext fun W x hx => ?_
  simp only [World.sees_sup, sees_outputs, hx, true_and, World.has_sup, forall_and]

lemma outputs_le (h : P ≤ Q) : outputs g n P ≤ outputs g n Q := by
  rw [← sup_eq_right, ← outputs_sup, sup_eq_right.mpr h]

lemma outputs_cost_le (P Q : Probe L g.all R) :
    (outputs g n P).cost ≤ (outputs g n Q).cost + (2*n-1) • P.defect Q := by
  have h : (outputs g n P).UB (outputs g n Q)
      (∑ _ : Fin (2*n-1), P.defect Q) :=
    Read.ub_finset_sup (fun k _ => Probe.read_ub (typed_output k) _ _)
  simpa using h.cost

lemma inputs_tap_zero (g : Angle) (n : ℕ) :
    inputs g n (fun _ => Probe.tap 0 : Sides L g R) = ⊥ := by
  refine Read.ext fun W x _ => ?_
  rw [World.sees_bot, sees_inputs, ← assigns_iff, and_self]

lemma inputs_cost (A : Sides L g R) :
    (inputs g n A).cost = ∑ i : Bool × Fin n, (A i.1).defect (Probe.tap 0) := by
  let F (i : Bool × Fin n) : Read L (fun z => Env.atom (g.side i.1) (R z)) :=
    (A i.1).read (fun _ => id)
  have he : inputs g n A = Read.pi F := by
    unfold inputs Read.pi
    refine Finset.sup_congr rfl fun i _ => ?_
    symm
    exact Read.comap_read (B := envs g n R) (f := fun _ x => x i)
      (.of_forall fun _ _ _ _ h => h i) (.of_forall fun _ => Env.typed_atom)
      (g := fun _ => id) (A i.1)
  rw [he, Read.pi_cost]
  exact Finset.sum_congr rfl fun i _ => Probe.cost_read_id (A i.1)

/-- Supply changes of the coefficients given supply of changes of all
left-right products. -/
lemma has_coeff_diff
    (h : ∀ i j, W.Has P
      (get W x (false,i) * get W x (true,j) - get W y (false,i) * get W y (true,j))) (k : ℕ) :
    W.Has P (prodCoeff W x k - prodCoeff W y k) := by
  let p (x : Vector W n R) (i j) := get W x (false,i) * get W x (true,j)
  let q (x : Vector W n R) (i j : Fin n) := if i.val+j.val=k then p x i j else 0
  have he (x : Vector W n R) : prodCoeff W x k = ∑ i, ∑ j, q x i j := by
    funext z w
    simp only [prodCoeff, coeff, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      unfold q; split <;> rfl
  rw [he, he, ← Finset.sum_sub_distrib]
  refine World.has_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine World.has_sum fun j _ => ?_
  unfold q
  split
  · exact h i j
  · rw [sub_zero]
    exact World.has_zero

lemma has_coeff
    (h : ∀ i j, W.Has P (get W x (false,i) * get W x (true,j))) (k : ℕ) :
    W.Has P (prodCoeff W x k) := by
  have hz : prodCoeff W (0 : Vector W n R) k = 0 := by
    funext z w
    simp [prodCoeff, coeff]
  rw [← sub_zero (prodCoeff W x k), ← hz]
  apply has_coeff_diff
  intro i j
  change W.Has P (_ - 0 * 0)
  rw [mul_zero, sub_zero]
  exact h i j

lemma outputs_le_inputs (A : Sides L g R)
    (h : ∀ (W : World L) (x y : W.Val R),
      W.Has (A false) x → W.Has (A true) y → W.Has P (x*y)) :
    outputs g n P ≤ inputs g n A :=
  Read.le_iff.mpr fun W _ hx =>
    let ha := sees_inputs.mp hx
    sees_outputs.mpr ⟨ha.1, fun k => has_coeff
      (fun i j => h W _ _ (ha.2 (false,i)) (ha.2 (true,j))) k⟩

lemma inputs_ub (A : Sides L g R) :
    (inputs g n A).UB ⊥ (inputs g n A).cost := by
  rw [inputs_cost, ← inputs_tap_zero g n]
  exact Read.ub_finset_sup fun i _ => Probe.read_ub (typed_input i) _ _

end OAI.NumberTheory.Beal.Segre
