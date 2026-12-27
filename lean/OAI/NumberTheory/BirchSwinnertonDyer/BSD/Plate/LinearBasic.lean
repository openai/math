module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Weyl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Tint.Mix
import Mathlib.Tactic.Module

/-!
# Pointwise Kähler linear algebra: basic definitions

* Diagonal operators for gradings, including Lefschetz weight.
* Sign change `rev` for reversal.
* `Herm J`: metric on real tangent space given by fundamental form.
* Define an inner product on blades, valued in top-degree forms (`Herm.pair`).
  For now this is just a formula. Properties (including positivity) are proved
  later via an sl₂ calculation.

Conventions: `ω(v,Jv)` is squared norm; `Herm.pair` linear in the first argument.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Module (finrank End)
open Complex (I)
open scoped ComplexConjugate

namespace Tint

variable {A : Type} [Ring A] [Algebra ℂ A] (t : Tint A) (s : ℤ → ℂ)

variable {t} {x : A} {i : ℤ}
lemma Deg.mix (hx : t.Deg i x) : t.mix s x = s i • x := t.mix_deg _ hx

lemma deg_iff_mix (hs : Function.Injective s) :
    t.Deg i x ↔ t.mix s x = s i • x := by
  refine ⟨fun h ↦ h.mix _, fun h ↦ t.part_ext ?_⟩
  intro j
  rw [part_part]
  split
  · subst j; rfl
  next hne =>
    replace h := congrArg (t.part j) h
    rw [part_mix, map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h
    exact (h.resolve_left (hs.ne hne)).symm

/-- A pure shift implies a commutator identity. -/
lemma comm_mix (z : ℂ) (f : End ℂ A) (d : ℤ)
    (hf : ∀ j x, t.Deg j x → t.Deg (j+d) (f x))
    (hs : ∀ j, s (j+d) = s j + z) :
    t.mix s * f - f * t.mix s = z • f := by
  apply LinearMap.ext
  intro x
  induction x using t.induction with
  | deg j x hx =>
    rw [LinearMap.sub_apply, End.mul_apply, End.mul_apply, hx.mix, map_smul,
      (hf _ _ hx).mix, hs, add_smul, add_sub_cancel_left, LinearMap.smul_apply]
  | add x y hi hj => rw [map_add, map_add, hi, hj]

/-- A shift by ±2 gives nilpotence under a degree bound. -/
lemma nil_shift (n : ℕ) (bound : t.Bound (Finset.Icc 0 (2 * (n:ℤ))))
    (f : End ℂ A) (d : ℤ) (hd : d = 2 ∨ d = -2)
    (hf : ∀ j x, t.Deg j x → t.Deg (j+d) (f x)) :
    f^(n+1) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using t.induction with
  | deg j x hx =>
    by_cases hj : j ∈ Finset.Icc 0 (2 * (n:ℤ))
    swap
    · rw [←hx.eq, bound _ hj, map_zero, map_zero]
    have deg (k : ℕ) : t.Deg (j + k * d) ((f^k) x) := by
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        rw [pow_succ', End.mul_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
        exact hf _ _ ih
    rw [LinearMap.zero_apply, ← (deg (n+1)).eq]
    apply bound
    rw [Finset.mem_Icc] at hj ⊢
    rcases hd with rfl|rfl <;> omega
  | add x y hi hj => rw [map_add, map_add, hi, hj]

end Tint

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

namespace VK

/-- Kähler sl₂ weight shift by half the real dimension. -/
abbrev half (E : Type) [AddCommGroup E] [Module ℝ E] := finrank ℝ E / 2

/-- Reversal sign in degree k. -/
@[expose] def revSign (k : ℤ) : ℂ := (-1:ℂ)^((k * (k-1)) / 2)

lemma revSign_zero : revSign 0 = 1 := by simp [revSign]

lemma revSign_succ (k) : revSign (k+1) = (-1:ℂ)^k * revSign k := by
  unfold revSign
  rw [← zpow_add₀ (by simp : (-1:ℂ) ≠ 0)]
  rw [show (k+1)*(k+1-1) = k*2+k*(k-1) by ring]
  congr 1
  omega

end VK

open VK

namespace Blade

variable {k : ℤ} {a : Blade E}

/-- Reversal. -/
@[expose] def rev : End ℂ (Blade E) := total.mix revSign

lemma rev_deg (h : Deg k a) : rev a = revSign k • a := h.mix _

@[simp] lemma rev_one : rev (E := E) 1 = 1 := by rw [rev_deg deg_one, revSign_zero, one_smul]

lemma rev_of_mul (l : Cov E) (b : Blade E) :
    rev (of l * b) = rev b * of l := by
  induction b using total.induction with
  | deg j b hb =>
    rw [rev_deg ((deg_of l).mul hb), rev_deg hb, add_comm, revSign_succ,
      smul_mul_assoc, mul_of b, odd_of_deg hb, mul_smul_comm, smul_smul, mul_comm]
  | add x y h g => rw [mul_add, map_add, map_add, h, g, add_mul]

lemma rev_sq (b : Blade E) : rev (rev b) = b := by
  induction b using total.induction with
  | deg j b hb =>
    rw [rev_deg hb, map_smul, rev_deg hb, smul_smul, revSign, ← mul_zpow]
    simp
  | add x y h g => rw [map_add, map_add, h, g]

lemma pull_rev (f : F →ₗ[ℝ] E) (b : Blade E) :
    pull f (rev b) = rev (pull f b) := by
  induction b using total.induction with
  | deg j b hb => rw [rev_deg hb, rev_deg (deg_pull _ hb), map_smul]
  | add x y h g => rw [map_add, map_add, map_add, map_add, h, g]

/-- Lefschetz weight operator H. -/
@[expose] def level : End ℂ (Blade E) := total.mix fun i ↦ (i:ℂ) - half E

lemma level_deg (h : Deg k a) : level a = ((k:ℂ) - half E) • a := h.mix _

lemma deg_iff_level : Deg k a ↔ level a = ((k:ℂ) - half E) • a :=
  total.deg_iff_mix _ (by intro i j h; simpa using h)

lemma comm_level (f : End ℂ (Blade E)) (d : ℤ)
    (hf : ∀ j a, Deg j a → Deg (j+d) (f a)) :
    level * f - f * level = (d:ℂ) • f :=
  total.comm_mix _ _ f d hf (by intro j; push_cast; ring)

lemma pull_level (f : F →ₗ[ℝ] E) (hf : finrank ℝ F = finrank ℝ E) (b : Blade E) :
    pull f (level b) = level (pull f b) := by
  induction b using total.induction with
  | deg j b hb =>
    rw [level_deg hb, level_deg (deg_pull _ hb), map_smul]
    simp [half, hf]
  | add x y h g => rw [map_add, map_add, map_add, map_add, h, g]

lemma bar_level (b : Blade E) : bar (level b) = level (bar b) := by
  induction b using total.induction with
  | deg j b hb => rw [level_deg hb, level_deg (deg_bar hb), bar_smul]; simp
  | add x y h g => rw [map_add, map_add, map_add, map_add, h, g]

private lemma odd_pull_aux (b : Blade E) : pull (-LinearMap.id) b = odd b := by
  rw [odd_eq_map, pull_eq_map]
  congr 2
  ext
  simp

end Blade

open Blade

namespace Turn

variable (J : Turn E)

/-- Antilinear operator: pull by J⁻¹ and conjugate. -/
def tau : Blade E →ₐ[ℝ] Blade E := ((pull (-J.i)).restrictScalars ℝ).comp bar

lemma tau_apply (a) : J.tau a = pull (-J.i) (bar a) := by rfl

@[simp] lemma tau_smul (z : ℂ) (a) : J.tau (z • a) = conj z • J.tau a := by
  rw [tau_apply, bar_smul, map_smul, tau_apply]

lemma deg_tau {k} {a : Blade E} (ha : Deg k a) : Deg k (J.tau a) := deg_pull _ (deg_bar ha)

lemma cut_tau (v : E) (a) : cut (J.i v) (J.tau a) = J.tau (cut v a) := by
  rw [tau_apply, cut_pull, cut_bar, LinearMap.neg_apply, sq, neg_neg, tau_apply]

lemma tau_tau (a) : J.tau (J.tau a) = odd a := by
  have : (-J.i).comp (-J.i) = -LinearMap.id := LinearMap.ext fun _ ↦ by simp
  rw [tau_apply, tau_apply, ← pull_bar, bar_bar, pull_pull, this, odd_pull_aux]

lemma tau_injective : Function.Injective J.tau := by
  intro x y h
  replace h := congrArg (fun v => odd (J.tau v)) h
  rwa [tau_tau, tau_tau, odd_odd, odd_odd] at h

lemma tau_surjective : Function.Surjective J.tau :=
  fun x ↦ ⟨J.tau (odd x), by rw [tau_tau, odd_odd]⟩

variable {J} {K : Turn F}

lemma Respects.pull_tau {f : E →ₗ[ℝ] F} (hf : J.Respects K f) (a) :
    pull f (K.tau a) = J.tau (pull f a) := by
  have : (-K.i).comp f = f.comp (-J.i) := LinearMap.ext fun _ ↦ by simp [hf _]
  rw [tau_apply, tau_apply, ← pull_bar, pull_pull, pull_pull, this]

end Turn

/-- A Hermitian metric. Type (1,1) encoded by degree 2 and J-invariance. -/
structure Herm (J : Turn E) where
  ω : Blade E
  deg : Deg 2 ω
  invariant : pull J.i ω = ω
  real : bar ω = ω
  pos (v : E) : v ≠ 0 → 0 < (eval [v, J.i v] ω).re

namespace Herm

variable {J : Turn E} (g : Herm J)

@[ext] lemma ext {g g' : Herm J} (h : g.ω = g'.ω) : g = g' := by
  cases g; cases g'; cases h; rfl

lemma odd_omega : odd g.ω = g.ω := by
  rw [odd_of_deg g.deg]; norm_num

lemma omega_comm (b : Blade E) : g.ω * b = b * g.ω := by
  induction b using Blade.induction with
  | scalar => simp
  | add _ _ h k => rw [mul_add, add_mul, h, k]
  | mul _ _ h => rw [← mul_assoc, mul_of, g.odd_omega, mul_assoc, h, mul_assoc]

lemma inv_neg : pull (-J.i) g.ω = g.ω := by
  conv_lhs => rw [← g.invariant, pull_pull]
  rw [show J.i.comp (-J.i) = LinearMap.id from LinearMap.ext fun _ ↦ by simp, pull_id]

lemma tau_omega : J.tau g.ω = g.ω := by rw [J.tau_apply, g.real, g.inv_neg]

variable {K : Turn F}

/-- Unitary isomorphism on tangent spaces. -/
structure Isometry (g : Herm J) (g' : Herm K) (f : E →ₗ[ℝ] F) : Prop where
  respects : J.Respects K f
  bij : Function.Bijective f
  omega : pull f g'.ω = g.ω

lemma Isometry.dim {g : Herm J} {g' : Herm K} {f : E →ₗ[ℝ] F}
    (h : g.Isometry g' f) : finrank ℝ E = finrank ℝ F :=
  (LinearEquiv.ofBijective f h.bij).finrank_eq

lemma isometry_neg : g.Isometry g (-J.i) :=
  ⟨J.respects_self.neg, ⟨fun _ _ h ↦ J.i_injective (neg_injective h),
     fun x ↦ ⟨J.i x, by simp⟩⟩, g.inv_neg⟩

lemma exists_pull (f : F →ₗ[ℝ] E) (hf : K.Respects J f) (hb : Function.Bijective f) :
    ∃ g' : Herm K, g'.Isometry g f := by
  refine ⟨⟨pull f g.ω, deg_pull _ g.deg, ?_, ?_, ?_⟩, hf, hb, rfl⟩
  · have : f.comp K.i = J.i.comp f := LinearMap.ext hf
    rw [pull_pull, this, ← pull_pull, g.invariant]
  · rw [← pull_bar, g.real]
  · intro v hv
    rw [eval_pull, List.map_cons, List.map_cons, hf, List.map_nil]
    exact g.pos (f v) ((map_ne_zero_iff _ hb.1).mpr hv)

/-! ### Pointwise operators. -/

/-- Lefschetz operator. -/
def L : End ℂ (Blade E) := LinearMap.mulLeft ℂ g.ω

lemma L_apply (a) : g.L a = g.ω * a := by rfl

lemma deg_L {k : ℤ} {a} (ha : Deg k a) : Deg (k+2) (g.L a) :=
  (g.deg.mul ha).congr (add_comm _ _)

/-- Lowering operator. Chosen for sl₂ relations. -/
def lam : End ℂ (Blade E) := Classical.epsilon (fun f ↦ Triple g.L f level)

lemma lam_spec (hex : ∃ f, Triple g.L f level) : Triple g.L g.lam level :=
  Classical.epsilon_spec hex

/-- Weyl operator. -/
@[expose] def W : End ℂ (Blade E) := weyl g.L g.lam

/-- Inverse Weyl operator. -/
@[expose] def Wi : End ℂ (Blade E) := weyl (-g.L) (-g.lam)

/-- Volume form. -/
@[expose] def vol : Blade E := g.W 1

/-- Pointwise inner product as a density. -/
@[expose] def pair (a b : Blade E) : Blade E :=
  part (finrank ℝ E) (rev a * g.W (J.tau b))

/-- Pointwise inner product as a scalar. -/
@[expose] def h (a b : Blade E) : ℂ :=
  scalar (g.Wi (rev a * g.W (J.tau b)))

end Herm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
