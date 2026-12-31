module

public import OAI.ArithmeticGeometry.Langlands.Script.Request
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Packing
public import Mathlib.Data.Fintype.Sigma

/-!
# Stacking finite requests
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open Generic NumberTheory.Langlands.ED
open scoped NumberTheory.Langlands.Ac Scalar

namespace Req

open CategoryTheory.Langlands NumberTheory.Langlands

variable {L : Type} {ar : L → Type}

def Fits {J : Type} (R : Req ar J) (valid : L → Prop) : Prop :=
  ∀ l ∈ R.tests, valid l.1

variable {S : Type} {J : S → Type} [Fintype S]
variable (R : (s : S) → Req ar (J s))

open scoped Classical in
def stack : Req ar (Sigma J) where
  eqs := Finset.univ.biUnion fun s => (R s).eqs.image
    fun c i => (Pi.single s c : ∀ t, J t → K0) i.1 i.2
  tests := Finset.univ.biUnion fun s => (R s).tests.image fun l =>
    ⟨l.1, fun i => ⟨s,l.2 i⟩⟩

private theorem forall_biUnion {I : Type} [DecidableEq I]
    (f : S → Finset I) (P : I → Prop) :
    (∀ i ∈ Finset.univ.biUnion f, P i) ↔ ∀ s, ∀ i ∈ f s, P i := by
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
  exact ⟨fun h s i hi => h i ⟨s,hi⟩, fun h i ⟨s,hi⟩ => h s i hi⟩

theorem fits_stack (valid : L → Prop) (h : ∀ s, (R s).Fits valid) :
    (stack R).Fits valid := by
  simp only [Fits, stack, forall_biUnion, Finset.forall_mem_image]
  exact h

variable [∀ s, Fintype (J s)] [∀ l, Finite (ar l)]
variable {C : Ac.{0}} [Abel C] [Scalar C] {Y : C}
variable (g : Pal ar Y) (p : Sigma J → Sb Y)

theorem stack_sol (x : El (Vec (Sigma J) Y)) :
    x ∈ (stack R).sol g p ↔ ∀ s,
      sel Y (Sigma.mk s) x ∈ (R s).sol g (p ∘ Sigma.mk s) := by
  classical
  simp only [mem_sol, stack, forall_biUnion, Finset.forall_mem_image, forall_and,
    sel, bipro.lift_apply, proj, bipro.proj_tuple, Function.comp_apply]
  rw [Sigma.forall]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  refine forall_congr' fun s => forall_congr' fun c => forall_congr' fun _ => ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · simp
  · intro t _ h
    simp [Pi.single_eq_of_ne h]
  · simp

variable [Measured C]

theorem score_le_stack (s : S) (j : J s) :
    (R s).score g (p ∘ Sigma.mk s) j ≤ (stack R).score g p ⟨s,j⟩ := by
  classical
  apply Length.sb_mono
  rintro _ ⟨x,hx,rfl⟩
  let y : ∀ t, El (Vec (J t) Y) := Pi.single s x
  have e : y s = x := Pi.single_eq_same _ _
  refine ⟨bipro.tuple (fun i => proj Y i.2 (y i.1)), ?_, by simp [proj,e]⟩
  rw [stack_sol]
  intro t
  simp only [sel, proj, bipro.lift_apply, bipro.proj_tuple, bipro.tuple_eta]
  by_cases h : t = s
  · rw [h,e]; exact hx
  · rw [show y t = 0 by simp [y,Pi.single_eq_of_ne h]]
    exact Sb.zero_mem _

variable [Tensor C] [TensorMeasured C] {Z : C}

theorem leak_le_stack (s : S) {X : C} (A : Sb X) (M : Sigma J → Mor X (Z ⊗ₒ Y)) :
    leak (wrap (M ∘ Sigma.mk s)) A ((tLeft Z).sub ((R s).sol g (p ∘ Sigma.mk s))) ≤
    leak (wrap M) A ((tLeft Z).sub ((stack R).sol g p)) := by
  have h : (sel Y (Sigma.mk s)).push ((stack R).sol g p) ≤
      (R s).sol g (p ∘ Sigma.mk s) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (stack_sol R g p _).mp hx s
  have eq : wrap (M ∘ Sigma.mk s) = wrap M ≫ₐ Z ◁ₐ sel Y (Sigma.mk s) := by
    apply wrap_eq
    intro j
    simp [tMap_seq_tMap, proj, sel]
    exact wrap_proj M _
  rw [eq]
  apply leak_post
  have := (tLeft Z).sub_mono h
  rw [(tLeft_exact Z).sub_push] at this
  exact Mor.push_le_iff.mp this

omit [Tensor C] [TensorMeasured C] [Measured C] in
theorem mono {J : Type} [Fintype J] (R : Req ar J)
    {p q : J → Sb Y} (h : ∀ j, p j ≤ q j) :
    R.sol g p ≤ R.sol g q := by
  intro x hx
  rw [mem_sol] at *
  exact ⟨fun j => h j (hx.1 j), hx.2⟩

end Req

end OAI.ArithmeticGeometry.Langlands.Script
