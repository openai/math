module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Medium

/-!
# Closure under axial circuits

Helper for proving qualitative properties of hyperfamilies of signals
by closure under the elementary operations. E.g., staying in a
frequency band, being negligible on a region, or more precise
information on localization and spectral support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false

noncomputable section

open Torus

@[expose] public section

variable (M : ℋ Medium) (P : (ℋ Signal) → Prop)

/-- Closure under multiplication by a coefficient. -/
def Times (a : ℋ (X 4 → ℝ)) : Prop :=
  ∀ f : ℋ Signal, P f → P (cx a * f)

/-- Additive, closed under multiplication by coefficients used
to form regular and frame derivatives. -/
structure FrameStable : Prop where
  zero : P 0
  add {f g : ℋ Signal} : P f → P g → P (f + g)
  neg {f : ℋ Signal} : P f → P (-f)
  invJ (i j : Fin 4) : Times P (M.reg i j)
  beta (a : Fin 2) : Times P (M.beta a)
  l (i : Fin 4) : Times P (M.l i)
  e (a b : Fin 2) : Times P (M.e a b)

/-- Closure under derivatives and all multipliers. -/
structure Stable : Prop extends FrameStable M P where
  dop (i : Fin 4) {f : ℋ Signal} : P f → P (Dop i f)
  coef (z : Coef) : Times P (M.coef z)

/-- Closure including longitudinal inverses. -/
structure Closed : Prop extends Stable M P where
  sol {n} (A : DMat n) {f : ℋ (Fin n → Signal)} :
    (∀ j, P (f j)) → ∀ i, P (M.ops.sol A f i)

/-- Additional coefficients for twin compatibility. -/
def Linked {ι : Type} (A : ℋ (Wave.LinearEq ι)) : Prop :=
  ∀ z : Wave.Coeff ι →ₗ[ℝ] ℝ, Times P (fun x => z (A x))

/-- Additional conditions allowing passage to limits in-band. -/
structure CompleteIn (S : Strip) : Prop where
  band {f : ℋ Signal} : P f → S.Band f
  smul {z : ℋ ℂ} {f : ℋ Signal} : S.K.Modt z → P f → P (z • f)
  limit {f : ℋ Signal} (hf : S.Band f)
    (h : ∀ a : ℝ, ∃ g : ℋ Signal, P g ∧ S.K.SupT a (f - g)) : P f

variable {M P}

namespace FrameStable
variable (h : FrameStable M P) {f g : ℋ Signal}
include h

theorem sub (hf : P f) (hg : P g) : P (f-g) := by
  simp only [sub_eq_add_neg]
  exact h.add hf (h.neg hg)

theorem sum {ι : Type} (s : Finset ι) {x : ℋ (ι → Signal)} (hx : ∀ i, P (x i)) :
    P (∑ i ∈ s, x i) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ P (fun _ _ => h.add) h.zero (fun i _ => hx i)

theorem reg_of_dop (i : Fin 4) (hd : ∀ j, P (Dop j f)) : P (M.ops.reg i f) := by
  simp only [Medium.regular]
  exact h.sum _ fun j => h.invJ _ _ _ (hd _)

theorem der_of_dop (i : Fin 4) (hd : ∀ j, P (Dop j f)) : P (M.ops.der i f) := by
  cases i using frameCases with
  | d =>
    change P (M.ops.D f)
    simp only [Medium.D]
    exact h.add (hd _) (h.sum _ fun j => h.beta _ _ (hd _))
  | l =>
    change P (M.ops.L f)
    simp only [Medium.L]
    exact h.sum _ fun j => h.l _ _ (hd _)
  | e a =>
    change P (M.ops.E a f)
    simp only [Medium.E]
    exact h.sum _ fun j => h.e _ _ _ (hd _)

end FrameStable

namespace Stable
variable (h : Stable M P) {f : ℋ Signal}
include h

theorem mul (z : Coef) (hf : P f) : P (M.ops.mul z f) := h.coef z _ hf

theorem reg (i : Fin 4) (hf : P f) : P (M.ops.reg i f) := h.reg_of_dop i fun j => h.dop j hf

theorem der (i : Fin 4) (hf : P f) : P (M.ops.der i f) := h.der_of_dop i fun j => h.dop j hf

end Stable

theorem Ops.couple_eq {k : Shape} (O : Ops Signal) (A : Wave.LinearEq k.Idx)
    (u : Physical k Signal) (i : k.Idx) :
    O.couple A u i =
      ((∑ a, ∑ b, cx (fun x => (A x).p.c a b) * O.reg a.succ (O.reg b.succ (u i))) +
        ∑ a, cx (fun x => 2 * (A x).p.d a) * O.reg a.succ (O.reg 0 (u i))) +
      ∑ d, ∑ j, cx (fun x => (A x).low d i j) * d.elim (u j) (fun a => O.reg a (u j)) := by
  funext x
  simp only [couple, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, cx, Complex.real_smul]

theorem Stable.couple (h : Stable M P) {k : Shape} {A : ℋ (Wave.LinearEq k.Idx)}
    (ha : Linked P A) {u : ℋ (Physical k Signal)} (hu : ∀ i, P (u i)) (i) :
    P (M.ops.couple A u i) := by
  simp only [Ops.couple_eq]
  have hh a b := h.reg a (h.reg b (hu i))
  refine h.add (h.add (h.sum _ fun a => h.sum _ fun b => ?_) (h.sum _ fun a => ?_))
    (h.sum _ fun d => h.sum _ fun j => ?_)
  · exact ha ⟨⟨(·.p.c a b), fun _ _ => rfl⟩, fun _ _ => rfl⟩ _ (hh _ _)
  · let z : Wave.Coeff k.Idx →ₗ[ℝ] ℝ := ⟨⟨(·.p.d a), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact ha ((2 : ℝ) • z) _ (hh _ _)
  · refine ha ⟨⟨(·.low d i j), fun _ _ => rfl⟩, fun _ _ => rfl⟩ _ ?_
    cases d with
    | none => exact hu j
    | some _ => exact h.reg _ (hu j)

namespace Closed

variable (h : Closed M P)
include h

theorem eval {ι : Type} {u : ℋ (ι → Signal)} (hu : ∀ i, P (u i)) (x : Circuit ι) :
    P (M.ops.eval u x) := by
  induction x using Circuit.induction with
  | var i => simp only [Ops.eval_var]; exact hu _
  | zero => simp only [Ops.eval_zero]; exact h.zero
  | add _ _ a b => simp only [Ops.eval_add]; exact h.add a b
  | neg _ a => simp only [Ops.eval_neg]; exact h.neg a
  | mul _ _ a => simp only [Ops.eval_mul]; exact h.mul _ a
  | reg _ _ a => simp only [Ops.eval_reg]; exact h.reg _ a
  | der _ _ a => simp only [Ops.eval_der]; exact h.der _ a
  | sol _ _ _ a => simp only [Ops.eval_sol]; exact h.sol _ a _

theorem int {f : ℋ Signal} (hf : P f) : P (M.ops.int f) := h.sol _ (fun _ => hf) _

section
variable {n : ℕ} (B : Block n) {u : ℋ (Fin n → Signal)}

theorem lower (hu : ∀ i, P (u i)) (i) :
    P (B.lower M.ops u i) := by
  simpa only [Ops.eval_lower, Ops.eval_var] using h.eval hu (B.lower (Circuit.ops _) Circuit.var i)

theorem rhs (hu : ∀ i, P (u i)) (i) :
    P (B.rhs M.ops u i) := by
  simpa only [Ops.eval_rhs, Ops.eval_var] using h.eval hu (B.rhs (Circuit.ops _) Circuit.var i)

theorem op (hu : ∀ i, P (u i)) (i) :
    P (B.op M.ops u i) := by
  simpa only [Ops.eval_op, Ops.eval_var] using h.eval hu (B.op (Circuit.ops _) Circuit.var i)

end

variable {k : Shape} (p : Plan k)

section
variable {u : ℋ (Physical k Signal)} {q : ℋ (Ax k Signal)}

theorem enc (hu : ∀ i, P (u i)) (b i) : P (p.enc M.ops u b i) := h.eval hu _

theorem phys (hu : ∀ i, P (u i)) (i) : P (p.phys M.ops u i) := h.eval hu _

theorem dec (hu : ∀ i, P (u i)) (hq : ∀ b i, P (q b i)) (i) :
    P (p.dec M.ops u q i) := by
  apply h.eval
  rintro (i | ⟨b, j⟩)
  · exact hu i
  · exact hq b j

theorem feed (hu : ∀ i, P (u i)) {b} (hq : ∀ a, a < b → ∀ i, P (q a i)) (i) :
    P (p.feed M.ops u q b i) := by
  apply h.eval
  rintro (i | ⟨a, j⟩)
  · exact hu i
  · change P (before b q a j)
    unfold before
    split
    · exact hq a (by assumption) _
    · exact h.zero

end

variable {u : ℋ (Physical2 k Signal)} {q : ℋ (Ax2 k Signal)}

theorem enc2 (hu : ∀ i, P (u i)) (b i) :
    P (p.enc2 M.ops u b i) :=
  h.enc _ (u := physicalCopy u b.1) (fun _ => hu _) _ _

variable {A : ℋ (Wave.LinearEq k.Idx)} (ha : Linked P A)
include ha

theorem src (hu : ∀ i, P (u i)) {b}
    (hq : ∀ a, a.1 < b → ∀ i, P (q a i)) (i) :
    P (p.src M.ops (M.ops.couple A) u q b i) := by
  cases b with
  | false => exact hu _
  | true =>
    simp only [Plan.src, Pi.add_apply]
    exact h.add (hu _) (h.couple ha
      (h.dec _ (fun _ => hu _) (fun a => hq (k.pair false a) (show false < true from by decide))) _)

theorem dec2 (hu : ∀ i, P (u i)) (hq : ∀ b i, P (q b i)) (i) :
    P (p.dec2 M.ops (M.ops.couple A) u q i) :=
  h.dec _ (h.src p ha hu (fun _ _ => hq _)) (fun a => hq (k.pair i.1 a)) _

theorem feed2 (hu : ∀ i, P (u i)) {b} (hq : ∀ a, a < b → ∀ i, P (q a i)) (i) :
    P (p.feed2 M.ops (M.ops.couple A) u q b i) :=
  h.feed _ (h.src p ha hu (fun _ hl => hq _ (Prod.Lex.left _ _ hl)))
    (fun _ hl => hq _ (Prod.Lex.right _ hl)) _

theorem phys2 (hu : ∀ i, P (u i)) (i) :
    P (p.phys2 M.ops (M.ops.couple A) u i) := by
  rcases i with ⟨_|_, i⟩
  · exact h.phys p (fun _ => hu _) _
  · exact h.sub (h.phys p (fun _ => hu _) _) (h.couple ha (fun _ => hu _) _)

theorem resid2 (hu : ∀ i, P (u i)) (hq : ∀ b i, P (q b i)) (b i) :
    P (p.resid2 M.ops (M.ops.couple A) u q b i) :=
  h.sub (h.op _ (hq b) _) (h.feed2 p ha hu (fun _ _ => hq _) _)

end Closed

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
