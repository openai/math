module

public import OAI.NumberTheory.BSD.C04.RF.Defs
public import OAI.NumberTheory.BSD.C03.Ops

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

variable {A : AC} {pr : Set Nat.Primes}

theorem Band.ell_le_logp (I : Band) (p : Nat.Primes) : I.ell ≤ logp p := by
  refine I.ell_le.trans (le_trans ?_ (Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≤ p.val by exact_mod_cast p.property.two_le)))
  rw [show (2 : ℝ) = 4/3 * (3/2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  refine le_trans ?_ (add_le_add (Real.one_sub_inv_le_log_of_pos (by norm_num))
    (Real.one_sub_inv_le_log_of_pos (by norm_num)))
  norm_num

namespace AC.Bundle.Hom

/-- Change in degree of a generic cut (use for isogenies and good cuts). -/
def gain {B D : A.Bundle} (f : B ⟶ᵦ D) (U : B.Cut) : ℝ :=
  D.price (f.fiber.map U) - B.price U

end AC.Bundle.Hom

namespace BDiag

variable (T : RadDiag A pr)

/-- Invariance of a generic cut system under one radix. -/
def Follows (p : pr) (U : ∀ w, (T.obj w).Cut) : Prop :=
  ∀ {a b : ℝ} (h : a ≤ b), (T.rad p h).fiber.map (U a) = U b

/-- Rate of an invariant cut system. -/
def rate (U : ∀ w, (T.obj w).Cut) : ℝ :=
  (T.obj 1).price (U 1) - (T.obj 0).price (U 0)

/-- Sharp radix system. -/
structure IsSharp [A.Tensor] (V : PlaceEnv A pr) : Prop extends T.RadLaw where
  sharp (p : pr) {a b : ℝ} (h : a ≤ b) : (T.rad p h).Sharp (V.place p)

variable (X : RDiag A pr)

theorem Pre.isSharp [A.Tensor] {V : PlaceEnv A pr} {X : RDiag A pr}
    (h : X.Pre V) (B : Box) : (X.slotRad B).IsSharp V where
  toRadLaw := h.slot_law B
  sharp := h.sharp B

open Classical in
/-- The sub-slot, as a dual cut. -/
def slotCut (B : Box) (w : ℝ) (C : Box) : (X.slot B w).Cutᵒᵈ :=
  if h : C ≤ B then OrderDual.toDual (X.res h w).fiber.ker else ⊥

theorem slotCut_eq {B C : Box} (h : C ≤ B) (w : ℝ) :
    X.slotCut B w C = OrderDual.toDual (X.res h w).fiber.ker :=
  dite_eq_left h

variable {ι : Type} [Finite ι]

/-- Joint evaluation. -/
def jointEval (B : ι → Box) (w : ℝ) :
    X.tape w ⟶ᵦ Bundle.pi (fun i => X.slot (B i) w) :=
  .pi (fun i => X.eval (B i) w)

/-- Joint restriction. -/
def jointRes {B : Box} {C : ι → Box} (h : ∀ i, C i ≤ B) (w : ℝ) :
    X.slot B w ⟶ᵦ Bundle.pi (fun i => X.slot (C i) w) :=
  .pi (fun i => X.res (h i) w)

@[simp] theorem jointEval_fiber (B : ι → Box) (w : ℝ) :
    (X.jointEval B w).fiber = X.jointFiber B w := rfl

@[simp] theorem eval_jointEval (B : ι → Box) (w : ℝ) (i : ι) :
    Bundle.eval _ i ∘ᵦ X.jointEval B w = X.eval (B i) w := Bundle.eval_pi _ i

@[simp] theorem eval_jointRes {B : Box} {C : ι → Box} (h : ∀ i, C i ≤ B) (w : ℝ) (i : ι) :
    Bundle.eval _ i ∘ᵦ X.jointRes h w = X.res (h i) w := Bundle.eval_pi _ i

theorem jointRes_fiber {B : Box} {C : ι → Box} (h : ∀ i, C i ≤ B) (w : ℝ) :
    (X.jointRes h w).fiber = .pi (fun i => (X.res (h i) w).fiber) := rfl

variable {X}

theorem RLaw.jointRes_eval (hx : X.RLaw) {B : Box} {C : ι → Box} (h : ∀ i, C i ≤ B) (w : ℝ) :
    X.jointRes h w ∘ᵦ X.eval B w = X.jointEval C w := by
  apply Bundle.pi_ext
  intro i
  rw [← Bundle.Hom.comp_assoc, eval_jointRes, hx.res_eval, eval_jointEval]

theorem RLaw.jointRes_rad (hx : X.RLaw) {B : Box} {C : ι → Box} (h : ∀ i, C i ≤ B)
    (p : pr) {a b : ℝ} (hab : a ≤ b) :
    X.jointRes h b ∘ᵦ X.srad B p hab =
      Bundle.Hom.piMap (fun i => X.srad (C i) p hab) ∘ᵦ X.jointRes h a := by
  apply Bundle.pi_ext
  intro i
  rw [← Bundle.Hom.comp_assoc, eval_jointRes, hx.res_rad, ← Bundle.Hom.comp_assoc,
    Bundle.Hom.piMap, Bundle.eval_pi, Bundle.Hom.comp_assoc, eval_jointRes]

end BDiag
end OAI.NumberTheory.BSD
