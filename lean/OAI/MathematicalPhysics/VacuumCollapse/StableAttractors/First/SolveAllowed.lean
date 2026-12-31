module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Algebra of constraints
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

public section
noncomputable section

open Red

variable {ι : Type*} {s : Finset ι}

namespace Met.Symm

variable {f g : Met}

lemma add (hf : f.Symm) (hg : g.Symm) : (f + g).Symm :=
  fun x i j => congrArg₂ (· + ·) (hf x i j) (hg x i j)

lemma sub (hf : f.Symm) (hg : g.Symm) : (f - g).Symm :=
  fun x i j => congrArg₂ (· - ·) (hf x i j) (hg x i j)

lemma smul (hf : f.Symm) (a : ℝ) : (a • f).Symm :=
  fun x i j => congrArg (a * ·) (hf x i j)

lemma closed : IsClosed {f : Met | f.Symm} := by
  change IsClosed {f : Met | ∀ x i j, f x i j = f x j i}
  simp_rw [Set.ofPred_forall]
  have h (x : X 4) (i j : Fin 4) : Continuous fun f : Met => f x i j :=
    (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply _))
  exact isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (h x i j) (h x j i)

lemma zero : Met.Symm 0 := fun _ _ _ => rfl

lemma scale (h : f.Symm) (a : ℝ) : (Gear.scale a f).Symm := fun _ => h _

lemma sum {u : ι → Met} (h : ∀ i ∈ s, (u i).Symm) : (∑ i ∈ s, u i).Symm :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Met.Symm

variable {v : Bool} {c c' a : ℝ}

namespace Cmd.Allowed

variable {f g : Cmd}

lemma zero : Allowed v c 0 :=
  ⟨Met.Symm.zero, fun _ h => (h rfl).elim, fun _ => rfl⟩

lemma lower (h : Allowed v c f) (l : c' ≤ c) : Allowed v c' f :=
  ⟨h.sym, fun x hx =>
    (mul_le_mul_of_nonneg_right l (len_nonneg x)).trans (h.supp hx), h.noGas⟩

lemma add (h : Allowed v c f) (k : Allowed v c g) : Allowed v c (f + g) :=
  ⟨h.sym.add k.sym,
    (Function.support_add _ _).trans (Set.union_subset h.supp k.supp), fun e => by
      change f.β + g.β = 0
      rw [h.noGas e, k.noGas e, add_zero]⟩

lemma smul (h : Allowed v c f) (a : ℝ) : Allowed v c (a • f) :=
  ⟨h.sym.smul _, fun x hx => h.supp (fun e => hx (show a • f.S x = 0 by rw [e, smul_zero])),
    fun e => show a • f.β = 0 by rw [h.noGas e, smul_zero]⟩

lemma scale (h : Allowed v c f) (l : 0 < a) : Allowed v c (Gear.scale a f) := by
  refine ⟨h.sym.scale a, fun x hx => ?_, fun e => ?_⟩
  · have b : c * len (a • x) ≤ a * x 0 := h.supp (show f.S (a • x) ≠ 0 from hx)
    rwa [len_smul, abs_of_pos l, mul_left_comm, mul_le_mul_iff_right₀ l] at b
  · change Gear.scale a f.β = 0
    rw [h.noGas e]; rfl

lemma neg (h : Allowed v c f) : Allowed v c (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma sub (h : Allowed v c f) (k : Allowed v c g) : Allowed v c (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma sum {u : ι → Cmd} (h : ∀ i ∈ s, Allowed v c (u i)) :
    Allowed v c (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Cmd.Allowed

namespace Cell.Allowed

variable {f g : Cell}

lemma zero : Allowed v c 0 := ⟨Met.Symm.zero, Cmd.Allowed.zero⟩

lemma lower (h : Allowed v c f) (l : c' ≤ c) : Allowed v c' f :=
  ⟨h.1, h.2.lower l⟩

lemma add (h : Allowed v c f) (k : Allowed v c g) : Allowed v c (f + g) :=
  ⟨h.1.add k.1, h.2.add k.2⟩

lemma smul (h : Allowed v c f) (a : ℝ) : Allowed v c (a • f) :=
  ⟨h.1.smul _, h.2.smul _⟩

lemma scale (h : Allowed v c f) (l : 0 < a) : Allowed v c (Gear.scale a f) :=
  ⟨h.1.scale _, h.2.scale l⟩

lemma neg (h : Allowed v c f) : Allowed v c (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma sub (h : Allowed v c f) (k : Allowed v c g) : Allowed v c (f - g) :=
  ⟨h.1.sub k.1, h.2.sub k.2⟩

lemma sum {u : ι → Cell} (h : ∀ i ∈ s, Allowed v c (u i)) :
    Allowed v c (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Cell.Allowed

namespace Frame.Allowed

variable {f g : Frame}

lemma zero : Allowed v c 0 := ⟨Cell.Allowed.zero, fun _ => rfl⟩

lemma lower (h : Allowed v c f) (l : c' ≤ c) : Allowed v c' f :=
  ⟨h.1.lower l, h.2⟩

lemma add (h : Allowed v c f) (k : Allowed v c g) : Allowed v c (f + g) :=
  ⟨h.1.add k.1, fun e => show f.b + g.b = 0 by rw [h.2 e, k.2 e, add_zero]⟩

lemma smul (h : Allowed v c f) (a : ℝ) : Allowed v c (a • f) :=
  ⟨h.1.smul _, fun e => show a • f.b = 0 by rw [h.2 e, smul_zero]⟩

lemma scale (h : Allowed v c f) (l : 0 < a) : Allowed v c (Gear.scale a f) :=
  ⟨h.1.scale l, fun e => show Gear.scale a f.b = 0 by rw [h.2 e]; rfl⟩

lemma neg (h : Allowed v c f) : Allowed v c (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma sub (h : Allowed v c f) (k : Allowed v c g) : Allowed v c (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma sum {u : ι → Frame} (h : ∀ i ∈ s, Allowed v c (u i)) :
    Allowed v c (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Frame.Allowed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
