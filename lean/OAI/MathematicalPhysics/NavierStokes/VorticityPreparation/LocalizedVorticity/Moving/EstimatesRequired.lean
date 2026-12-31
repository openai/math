module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.HeatAndShearStrokes
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Block
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PocketCash
import OAI.Analysis.Fourier.RectangularTorus.Lattice

/-!
# Estimates required of a switching program

For moving a packet a long way or donating into a region with an existing
passive estimate. In a switching word, a piece is described in the moving
labels of a shear stroke. Adjacent pieces may have very different labels.

There are two letters:
* diffuse: passive evolution in labels;
* yaw: instant relabelling.

We track three things:
* reachability of endpoint fields in labels,
* a **wire**, i.e. a plateau packet trajectory, along which a small packet
  travels without much change;
* a backwards-traversal certificate (`Clear`) for propagation of a sup bound.
  Unlike a wire this needn't lie in the plateau of the yaw.

See Paper I “Moving a packet”, “Transferring packets between regions with
unequal error bounds”.
-/

open OAI.Analysis.AsymptoticField Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Moving

open scoped FastNormed FastVector

inductive Word
  | wait (A : Set R3)
  | yaw (Y : R3 → R3)
  | seq (u v : Word)

def Word.len : Word → ℕ
  | wait _ | yaw _ => 1
  | seq u v => u.len + v.len

def Translates (Y : R3 → R3) (x : R3) : Prop :=
  Y =ᶠ[𝓝 x] fun y => Y x + (y - x)

abbrev buffer (p : Cell) := p.h * p.N ^ (0.68 : ℝ)
abbrev fuzz (p : Cell) := p.h * p.shearRad
abbrev loss (p : Cell) := p.E ^ (-0.00001 : ℝ)

/-- A wire. -/
def Word.Guide (p : Cell) : Word → R3 → R3 → Prop
  | wait A, c, d => c = d ∧ closedBall c (buffer p) ⊆ A
  | yaw Y, c, d => ∀ x ∈ closedBall c (buffer p), Y x = d + (x - c)
  | seq u v, c, d => ∃ z, u.Guide p c z ∧ v.Guide p z d

/-- Region accessible (from the input region `P`) by a backward
propagation-of-bounds argument. Use `clean` when there is no deformation
loss. -/
def Word.Clear (p : Cell) (clean : Bool) : Word → (R3 → Prop) → R3 → Prop
  | wait A, P, y => ∀ x ∈ closedBall y (fuzz p), x ∈ A ∧ P x
  | yaw Y, P, y => ∃ x, Y x = y ∧ (clean → Translates Y x) ∧ P x
  | seq u v, P, y => v.Clear p clean (u.Clear p clean P) y

structure Yaws (p : Cell) (Y : R3 → R3) (f g : VF) : Prop where
  surj : Function.Surjective Y
  per x i : Y (x + perShift p.L i) = Y x + perShift p.L i
  bound x : ‖g (Y x)‖ ≤ p.V ^ 20 * ‖f x‖
  on_plateau x : Translates Y x → g (Y x) = f x

def Word.Reach (p : Cell) : Word → VF → VF → Prop
  | wait A, f, g => ShearBounds p A f g
  | yaw Y, f, g => Yaws p Y f g
  | seq u v, f, g => ∃ m, u.Reach p f m ∧ v.Reach p m g

/-! ## Some automatic inequalities at the packet scales -/

open scoped StrokePay PocketPay
open Analysis.AsymptoticField

namespace Coin

variable (p : Cell)

attribute [scoped trop_rule] Cell.shearRad.eq_def

@[scoped trop_rule] theorem tail [PocketCash p] :
    Trop.Trigger p.tailFee (p.tailFee ≤ p.expTail 0.0091) :=
  Real.exp_le_exp.mpr (neg_le_neg (by pay))

@[scoped trop_rule] theorem shearFee [PocketCash p] :
    Trop.Trigger p.shearFee (0 < p.shearFee ∧ p.shearFee ≤ p.tailFee ^ 2) := by
  constructor
  · exact Real.exp_pos _
  · unfold Cell.shearFee Cell.tailFee
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
    push_cast
    pay

end Coin

/-!
## Propagation across switching words

A global sup envelope is easy; yaws are paid here with full frame costs.
Within that envelope we propagate:
* sup bounds on regions via the backward certificates;
* small tails about a moving packet;
* accuracy of transport of a packet when the input is close to a smooth model.
-/

open scoped StrokePay Coin

def vault (p : Cell) (k : ℕ) := p.V * (p.V ^ 30) ^ k
def Rich (p : Cell) (k : ℕ) (f : VF) := SupLe f (vault p k)

theorem vault_succ (p : Cell) (k : ℕ) :
    vault p (k + 1) = vault p k * p.V ^ 30 := by rw [vault, pow_succ, ← mul_assoc]; rfl

variable {p : Cell} [PocketCash p]

theorem vault_bounds {k} (h : k ≤ 32) :
    1 ≤ vault p k ∧ vault p k ≤ p.V ^ 1000 := by
  have hlo : 1 ≤ p.V ^ 30 := by pay
  unfold vault
  constructor
  · exact one_le_mul_of_one_le_of_one_le (by pay) (one_le_pow₀ hlo)
  · pay [pow_le_pow_right₀ hlo h, one_le_pow₀ (n := k) hlo]

@[local trop_rule] theorem vault_pos (p : Cell) [PocketCash p] (k : ℕ) :
    Trop.Trigger (vault p k) (0 < vault p k) := by
  have hh : 0 < p.V := by pay
  change 0 < vault p k; unfold vault; positivity

theorem Word.Reach.bound {w : Word} {f g} (h : w.Reach p f g) {M} (hf : SupLe f M) :
    SupLe g ((p.V ^ 30) ^ w.len * M) := by
  induction w generalizing f g M with
  | wait A =>
    simp only [Word.Reach] at h
    rw [Word.len, pow_one]
    exact (h.bound hf).mono (by pay [hf.nonneg])
  | yaw Y =>
    simp only [Word.Reach] at h
    rw [Word.len, pow_one]
    intro y
    obtain ⟨x, rfl⟩ := h.surj y
    pay [h.bound x, hf x]
  | seq u v hu hv =>
    obtain ⟨_, h₁, h₂⟩ := h
    rw [Word.len, add_comm, pow_add, mul_assoc]
    exact hv h₂ (hu h₁ hf)

theorem Word.Reach.rich {w : Word} {f g k}
    (h : w.Reach p f g) (hf : Rich p k f) : Rich p (k + w.len) g := by
  unfold Rich vault
  rw [pow_add, ← mul_assoc, mul_comm]
  exact h.bound hf

/-! ## Local sup bounds -/

def rate (p : Cell) (clean : Bool) :=
  if clean then 1 + 2 * loss p else p.V ^ 30

theorem rate_le {k : ℕ} (hk : k ≤ 32) :
    (rate p true ^ k ≤ 1 + p.E ^ (-1e-6 : ℝ)) ∧
    rate p false ^ k ≤ p.V ^ 960 := by
  unfold rate
  constructor
  · have := pow_le_pow_right₀ (by pay : 1 ≤ 1 + 2 * loss p) hk
    refine this.trans (le_add_of_sub_left_le ?_)
    have h := abs_pow_sub_pow_le (1 + 2 * loss p) 1 32
    rw [one_pow, add_sub_cancel_left] at h
    push_cast at h
    exact (le_abs_self _).trans (h.trans (by pay))
  · exact (pow_le_pow_right₀ (by pay : 1 ≤ p.V ^ 30) hk).trans_eq (pow_mul _ 30 32).symm

theorem rate_one (clean : Bool) : 1 ≤ rate p clean := by
  unfold rate; split <;> pay

theorem Word.Reach.signal {w : Word} {f g M σ clean P}
    (h : w.Reach p f g)
    (hf : SupLe f M) (hσ : p.tailFee * ((p.V ^ 30) ^ w.len * M) ≤ σ) (hP : ∀ x, P x → ‖f x‖ ≤ σ) :
    ∀ y, w.Clear p clean P y → ‖g y‖ ≤ rate p clean ^ w.len * σ := by
  induction w generalizing f g M σ P with
  | wait A =>
    simp only [Reach] at h
    intro y hy
    rw [Clear] at hy
    rw [len, pow_one]
    refine (h.localize hf fun x hx => ⟨(hy x hx).1, hP x (hy x hx).2⟩).trans ?_
    rw [len, pow_one] at hσ
    have err : p.shearFee * M ≤ loss p * σ := by pay [hf.nonneg, hσ]
    calc
      _ ≤ (1 + loss p) * σ + loss p * σ := by gcongr
      _ = (1 + 2 * loss p) * σ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold rate; split <;> pay) (by pay [hσ, hf.nonneg])
  | yaw Y =>
    simp only [Reach] at h
    rintro y ⟨x, rfl, hx, hp⟩
    rw [len, pow_one]
    unfold rate
    split
    · rw [h.on_plateau _ (hx ‹_›)]
      pay [hP _ hp]
    · pay [h.bound x, hP _ hp]
  | seq u v hu hv =>
    rw [len, add_comm, pow_add, mul_assoc] at hσ ⊢
    obtain ⟨_, hm, hg⟩ := h
    have big k := one_le_pow₀ (n := k) (by pay : 1 ≤ p.V ^ 30)
    have pos : 0 ≤ σ := by pay [hf.nonneg, hσ, big u.len, big v.len]
    exact hv hg (hm.bound hf)
      (hσ.trans (le_mul_of_one_le_left pos (one_le_pow₀ (rate_one _))))
      (hu hm hf (by pay [hf.nonneg, hσ, big u.len, big v.len]) hP)

/-! ## Wires -/

def Thin (p : Cell) (k : ℕ) (f : VF) (c : R3) : Prop :=
  ∀ x, p.h * (p.N ^ (0.18 : ℝ) + k) ≤ perDist p.L c x → ‖f x‖ ≤ p.shearFee * vault p k

variable {c d : R3} {k : ℕ} {f g : VF} {w : Word}

theorem Word.Reach.thin
    (h : w.Reach p f g) (hk : k + w.len ≤ 32) (hf : Rich p k f)
    (hw : w.Guide p c d)
    (hc : Thin p k f c) :
    Thin p (k + w.len) g d := by
  induction w generalizing c d f g k with
  | wait A =>
    simp only [Reach] at h
    obtain ⟨rfl, hA⟩ := hw
    have kr : (k : ℝ) ≤ 32 := by exact_mod_cast (by omega : k ≤ 32)
    have fee : p.h * (p.N ^ (0.18 : ℝ) + k) + p.h * p.shearRad ≤ buffer p := by pay [kr]
    intro x hx
    rw [len] at hx ⊢
    push_cast at hx
    rw [vault_succ]
    refine (h.outside (by pay) (fee.trans (by pay))
      ((closedBall_subset_closedBall fee).trans hA) hf (by pay) hc x
      (le_trans ?_ hx)).trans (by pay)
    rw [← mul_add, ← add_assoc]
    exact mul_le_mul_of_nonneg_left (by gcongr; pay) (by pay)
  | yaw Y =>
    simp only [Reach] at h
    rw [Guide] at hw
    have kr : (k : ℝ) ≤ 32 := by exact_mod_cast (by omega : k ≤ 32)
    intro y hy
    obtain ⟨x, rfl⟩ := h.surj y
    have far : p.h * (p.N ^ (0.18 : ℝ) + k) ≤ perDist p.L c x := by
      by_contra! near
      obtain ⟨i, hi⟩ := exists_perDist_eq (by pay : 0 < p.L) x c
      rw [perDist_comm, hi] at near
      rw [perDist_comm] at hy
      have le := hy.trans (perDist_le_shift _ _ _ i)
      rw [← h.per, hw _ (near.le.trans (by pay [kr])), dist_self_add_left,
        ← dist_eq_norm_sub] at le
      exact near.not_ge (le_trans (by gcongr; pay; omega) le)
    rw [len, vault_succ]
    pay [h.bound x, hc x far]
  | seq u v hu hv =>
    rw [len] at hk
    rw [len, ← add_assoc]
    obtain ⟨_, hm, hg⟩ := h
    obtain ⟨_, hw₁, hw₂⟩ := hw
    exact hv hg (by omega) (hm.rich hf) hw₂ (hu hm (by omega) hf hw₁ hc)

def Accurate (p : Cell) (Z : VF) (δ : ℝ) (k : ℕ) (f : VF) (c : R3) : Prop :=
  ∀ x, ‖x‖ + k ≤ p.N ^ (0.66 : ℝ) →
    ‖f (c + p.h • x) - Z x‖ ≤ 4 ^ k * δ

omit [PocketCash p] in
theorem translates_of {Y : R3 → R3} {x}
    (hw : ∀ z ∈ closedBall c (buffer p), Y z = d + (z - c))
    (hx : dist x c < buffer p) :
    Translates Y x := by
  rw [Translates, hw _ hx.le]
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  rw [hw _ (ball_subset_closedBall hz)]
  abel

theorem Word.Reach.accurate {Z δ}
    (h : w.Reach p f g) (hk : k + w.len ≤ 32) (hf : Rich p k f)
    (hw : w.Guide p c d)
    (hs : ContDiff ℝ ∞ Z)
    (hj : ∀ x, JetBoundAt 2 1 1 Z x (p.E ^ (0.01 : ℝ)))
    (hδ : p.E ^ (-2.975 : ℝ) ≤ δ)
    (ha : Accurate p Z δ k f c) :
    Accurate p Z δ (k + w.len) g d := by
  induction w generalizing c d f g k with
  | wait A =>
    simp only [Reach] at h
    obtain ⟨rfl, hA⟩ := hw
    intro x hx
    rw [len] at hx ⊢
    push_cast at hx
    refine (h.stationary ((closedBall_subset_closedBall' ?_).trans hA)
      hf hs (fun y hy => ⟨hj y, ha y ?_⟩)).trans ?_
    · rw [dist_self_add_left]
      pay [hx]
    · rw [mem_closedBall, dist_eq_norm_sub] at hy
      linarith only [hy, hx, norm_sub_norm_le y x, show p.shearRad ≤ 1 by pay]
    · rw [pow_succ]
      have e : p.E ^ (-2.995 : ℝ) * p.E ^ (0.01 : ℝ) + p.shearFee * vault p k
          ≤ 2 * (4 ^ k * δ) := by
        pay [hδ, one_le_pow₀ (n := k) (show (1 : ℝ) ≤ 4 by norm_num),
          vault_bounds (p := p) (show k ≤ 32 by omega)]
      linarith only [e]
  | yaw Y =>
    simp only [Reach] at h
    rw [Guide] at hw
    intro x hx
    rw [len] at hx ⊢
    push_cast at hx
    have hy : dist (c + p.h • x) c < buffer p := by
      rw [dist_self_add_left]
      pay [hx]
    have eq := h.on_plateau _ (translates_of hw hy)
    rw [hw _ hy.le, add_sub_cancel_left] at eq
    rw [eq, pow_succ]
    refine (ha x (by linarith only [hx])).trans ?_
    pay [hδ, show (0 : ℝ) ≤ 4 ^ k by positivity]
  | seq u v hu hv =>
    rw [len] at hk
    rw [len, ← add_assoc]
    obtain ⟨_, hm, hg⟩ := h
    obtain ⟨_, hw₁, hw₂⟩ := hw
    exact hv hg (by omega) (hm.rich hf) hw₂ (hu hm (by omega) hf hw₁ ha)

/-- Backwards traversal certificate along a plateau. -/
theorem Word.Guide.clear {x y} (g : w.Guide p x y)
    {r} (thin : r + w.len * fuzz p < buffer p) {P : R3 → Prop}
    (back : ∀ x', dist x' x ≤ r + w.len * fuzz p → P x') :
    ∀ y', dist y' y ≤ r → w.Clear p true P y' := by
  induction w generalizing x y r P with
  | wait _ =>
    obtain ⟨rfl, h⟩ := g
    simp only [Word.len, Nat.cast_one, one_mul] at thin back
    intro y hy z hz
    have d : dist z x ≤ r + fuzz p :=
      (dist_triangle ..).trans ((add_le_add hz hy).trans_eq (add_comm ..))
    exact ⟨h (d.trans thin.le), back _ d⟩
  | yaw Y =>
    simp only [Word.len, Nat.cast_one, one_mul] at thin back
    intro y' hy
    have d : dist (x + (y' - y)) x ≤ r + fuzz p := by
      rw [dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
      exact hy.trans (le_add_of_nonneg_right (by pay))
    exact ⟨_, by rw [g _ (d.trans thin.le)]; abel, fun _ =>
      translates_of g (d.trans_lt thin), back _ d⟩
  | seq u v ih jh =>
    obtain ⟨z, h, g⟩ := g
    rw [Word.len, Nat.add_comm, Nat.cast_add, add_mul, ← add_assoc] at back thin
    exact jh g ((le_add_of_nonneg_right (by pay)).trans_lt thin) (ih h thin back)

end VorticityPreparation.LocalizedVorticity.Moving

end

end OAI.MathematicalPhysics.NavierStokes
