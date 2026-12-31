module

public import OAI.ArithmeticGeometry.Langlands.LAND.CertificateAPI
public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Layout
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Local gates and slot moves
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

open Equiv (Perm)

abbrev Lock (n : ℕ) (I : Type) [Finite I] := MatIso (Word n I) (Word n I)

variable {n : ℕ} {I J K : Type} [Finite I] [Finite J] [Finite K]

theorem whole (P : I → Prop) (h : ∀ i, P i) (f : Lock n I) : Local P f := by
  constructor
  · intro _ _ i hi; exact (hi (h i)).elim
  · intro _ _ _ _ h' _
    rw [funext fun i => (h' i (h i)).1, funext fun i => (h' i (h i)).2]

theorem lock_id (P : I → Prop) : Local P (MatIso.refl (Word n I)) := by
  classical
  constructor
  · intro a b i _ hi
    rw [MatIso.mat_refl, Matrix.one_apply, ite_eq_right (show a ≠ b from fun h => hi (by rw [h]))]
  · intro a b a' b' hp hn
    have : a = b ↔ a' = b' := by
      rw [funext_iff, funext_iff]
      refine forall_congr' fun i => ?_
      by_cases h : P i
      · rw [(hp i h).1, (hp i h).2]
      · rw [(hn i h).1, (hn i h).2]; simp
    simp [MatIso.mat_refl, Matrix.one_apply, this]

variable (d : I ⊕ J ≃ K)

private theorem entry (f : Lock n I) (g : Lock n J) (a b : Word n K) :
    (doubleGate (weave d) f g).mat a b =
    f.mat (fun i => a (d (.inl i))) (fun i => b (d (.inl i))) *
    g.mat (fun j => a (d (.inr j))) (fun j => b (d (.inr j))) := rfl


theorem local_double (P : K → Prop) {f : Lock n I} {g : Lock n J}
    (hf : Local (fun i => P (d (.inl i))) f)
    (hg : Local (fun j => P (d (.inr j))) g) :
    Local P (doubleGate (weave d) f g) := by
  constructor
  · intro a b k hk hne
    rw [entry]
    obtain ⟨i|j,rfl⟩ := d.surjective k
    · rw [hf.zero _ _ i hk hne, zero_mul]
    · rw [hg.zero _ _ j hk hne, mul_zero]
  · intro _ _ _ _ hp hn
    rw [entry,entry]
    exact congrArg₂ _ (hf.same _ _ _ _ (fun _ => hp _) (fun _ => hn _))
      (hg.same _ _ _ _ (fun _ => hp _) (fun _ => hn _))

abbrev primary (f : Lock n I) : Lock n K := doubleGate (weave d) f (.refl _)

theorem primary_move (p : Perm I) : primary d (move n p) = move n (route d d p) := by
  change doubleGate _ (.ofEquiv (permute p)) _ = MatIso.ofEquiv (permute _)
  rw [← MatIso.ofEquiv_refl, doubleGate, ← ofEquiv_prod, MatIso.pull_eq,
    Equiv.symm_symm, ← MatIso.ofEquiv_trans, ← MatIso.ofEquiv_trans]
  congr 1
  apply Equiv.ext
  intro w
  obtain ⟨⟨x,y⟩,rfl⟩ := (weave d).surjective w
  simp [route_weave]

omit [Finite I] [Finite J] [Finite K] in
theorem route_twice {p : Perm I} (h : Function.Involutive p) :
    Function.Involutive (route d d p) := by
  intro k
  obtain ⟨i|j,rfl⟩ := d.surjective k <;> simp [h _]

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] (S : LMS C) {A : Row C}

theorem slide_one (x : S (A.reps (Word n I))) :
    S.gate (move n 1) x = x := by
  change S.gate (.ofEquiv (.refl _)) x = x
  simp

theorem slide_twice (p q : Perm I) (x : S (A.reps (Word n I))) :
    S.gate (move n p) (S.gate (move n q) x) = S.gate (move n (p * q)) x := by
  rw [move,move,← S.gate_trans,← MatIso.ofEquiv_trans]; rfl

def imagePt (x : S (A.reps (Word n I))) (p : Perm I) := S.gate (move n p⁻¹) x

theorem image_mul (x : S (A.reps (Word n I))) (p q : Perm I) :
    imagePt S x (p * q) = S.gate (move n q⁻¹) (imagePt S x p) := by
  simp [imagePt,slide_twice]

theorem enter (σ : Perm K) (x : S (A.reps (Word n K)))
    (z : S ((A.reps (Word n J)).reps (Word n I))) :
    S.act (hatch A (weave d)) z = imagePt S x σ ↔
    S.act (hatch A (weave (d.trans σ))) z = x := by
  rw [← (S.isometry_gate (move n σ)).injective.eq_iff, imagePt, slide_twice, mul_inv_cancel,
    slide_one, hatch,hatch, S.act_trans, S.act_trans]
  rw [← LMS.gate, ← S.gate_trans, move, ← MatIso.ofEquiv_trans]
  rfl

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
