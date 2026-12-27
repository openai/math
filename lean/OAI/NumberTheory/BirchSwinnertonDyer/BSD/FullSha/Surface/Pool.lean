module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.House
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Height

/-!
# An algebraic correspondence for ordinary seeds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter

namespace Surface

open Seed (House)

/-- A finite multivalued function of a single parameter; outputs homogeneous coordinates. -/
structure Pool (X : Surface) where
  count : ℕ
  count_pos : 0 < count
  cap : ℕ
  N : ℕ
  ne : N ≠ 0
  C : ℝ
  one_le : 1 ≤ C
  ans : Qbar → Finset (X.I → Qbar)
  val : (X.I → Qbar) → X.Pt
  coords {v y} : y ∈ ans v → X.Coords (val y) y
  nonempty (v) : (ans v).Nonempty
  card_le (v) : (ans v).card ≤ cap
  stable {v y} : y ∈ ans v → ∀ σ : Gal X.K, (fun i => σ.val (y i)) ∈ ans (σ.val v)
  house {v y} : y ∈ ans v → ∀ {H}, 0 ≤ H → House H v → ∀ i, House (C*(1+H)) (y i)
  height {v y} : y ∈ ans v → ∀ {H}, 0 ≤ H → House H v → X.ht (val y) ≤ C*(1+H)

namespace Pool

variable {X : Surface} (P : Pool X) {q : Nat.Primes}

/-- Unramified output. -/
def Clear (u : Above q) (v : Qbar) : Prop :=
  ∀ (σ : Gal X.K), σ.val ∈ u.inertia → σ.val v = v →
    ∀ y ∈ P.ans v, ∀ i, σ.val (y i) = y i

/-- Data to reach a prescribed value locally. -/
structure Target (u : Above q) (x : X.Pt) (v : Fin P.count → Qbar) : Prop where
  integral (i) : u.abs (v i) ≤ 1
  power (σ : Gal X.K) : σ.val ∈ u.decomp → X.act σ x = x →
    ∀ i, (σ.val ^ P.N) (v i) = v i
  inertia (σ : Gal X.K) : σ.val ∈ u.inertia → X.act σ x = x →
    ∀ i, σ.val (v i) = v i
  unram (i) {w} : u.abs (w - v i) < 1 → P.Clear u w
  sol {r : ℝ} : r < 1 → ∀ w : Fin P.count → Qbar,
    (∀ i, u.abs (w i - v i) ≤ r) →
    ∃ y : Fin P.count → X.I → Qbar, (∀ i, y i ∈ P.ans (w i)) ∧ X.Close u r x (∑ i, P.val (y i))

/-- Local properties. -/
structure Valid (q : Nat.Primes) : Prop where
  square {u : Above q} {v} : u.abs v ≤ 1 →
    ∀ σ : Gal X.K, σ.val ∈ u.inertia → σ.val v = v →
    ∀ y ∈ P.ans v, ∀ i, (σ.val ^ 2) (y i) = y i
  unram {u : Above q} {v} : u.abs v < 1 → P.Clear u v
  zero {u : Above q} {v} : u.abs v < 1 → ∀ y ∈ P.ans v, X.Close u (u.abs v) (P.val y) 0
  target (u : Above q) (x : X.Pt) : ∃ v, P.Target u x v

lemma act_val {v y} (h : y ∈ P.ans v) (σ : Gal X.K) :
    X.act σ (P.val y) = P.val (fun i => σ.val (y i)) :=
  ((P.coords h).act σ).inj (P.coords (P.stable h σ))

variable {P} {u : Above q}

lemma Clear.act {w} (h : P.Clear u w) (σ : Gal X.K) :
    P.Clear (σ.val • u) (σ.val w) := by
  intro τ hi he y hy i
  have ha := P.stable hy σ⁻¹
  rw [show (σ⁻¹).val (σ.val w) = w from σ.val.symm_apply_apply _] at ha
  have := h (σ⁻¹ * τ * σ) (u.mem_inertia_smul.mp hi) (by simp [he]) _ ha i
  simpa using congrArg σ.val this

lemma act_val_conj {σ τ : Gal X.K} {w : Qbar}
    (h : (σ⁻¹ * τ * σ).val w = w) :
    τ.val (σ.val w) = σ.val w := by
  simpa using congrArg σ.val h

private lemma pow_conj {G : Type} [Group G] (a b : G) (n : ℕ) :
    a⁻¹ * b^n * a = (a⁻¹ * b * a)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,← ih]; group

lemma Target.act {x v} (h : P.Target u x v) (σ : Gal X.K) :
    P.Target (σ.val • u) (X.act σ x) (fun i => σ.val (v i)) where
  integral i := by rw [u.abs_smul_apply]; exact h.integral i
  power τ hd he i := by
    suffices e : (τ ^ P.N).val (σ.val (v i)) = σ.val (v i) by exact e
    apply act_val_conj (σ:=σ) (τ:=τ^P.N)
    rw [pow_conj]
    exact h.power (σ⁻¹ * τ * σ) (u.mem_decomp_smul.mp hd) (by rw [act_mul,act_mul,he,act_inv_act]) i
  inertia τ hi he i :=
    act_val_conj (σ:=σ) (τ:=τ) (h.inertia (σ⁻¹ * τ * σ) (u.mem_inertia_smul.mp hi) (by rw [act_mul,act_mul,he,act_inv_act]) i)
  unram i {w} hw := by
    obtain ⟨w,rfl⟩ := σ.val.surjective w
    rw [← map_sub,u.abs_smul_apply] at hw
    exact (h.unram i hw).act σ
  sol hr w hw := by
    obtain ⟨w,rfl⟩ : ∃ w', σ.val ∘ w' = w := ⟨σ.val.symm ∘ w, funext fun _ => σ.val.apply_symm_apply _⟩
    simp only [Function.comp_apply, ← map_sub,u.abs_smul_apply] at hw
    obtain ⟨y,hy,c⟩ := h.sol hr w hw
    refine ⟨fun i j => σ.val (y i j), fun i => P.stable (hy i) σ, ?_⟩
    have e := c.act σ
    rw [map_sum, Finset.sum_congr rfl (fun i _ => P.act_val (hy i) σ)] at e
    exact e

end Pool
end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
