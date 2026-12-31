module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Comm

/-!
# Changing derivative directions for caps

An estimate in one family of directions implies the same estimate in a
second family, provided the latter are linear combinations with controlled
coefficients (in the original directions). In particular one can pass from
coordinate estimates to any regular family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching

variable {z : Zone} {ι : Type*}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {κ : Type*}

lemma D_sum_smul (S : Finset ι) (c : ι → Jet z ℝ) (Z : ι → Jet z (V 4))
    (f : Jet z E) :
    D (∑ i ∈ S, c i • Z i) f = ∑ i ∈ S, c i • D (Z i) f := by
  refine Jet.ext fun x ↦ ?_
  change f.jac x ((∑ i ∈ S, c i • Z i) x) = _
  simp only [run_sum, run_smul, map_sum, map_smul]
  rfl

lemma sum_cart (Y : Jet z (V 4)) : ∑ i, Y.get i • cart z i = Y := by
  refine Jet.ext fun x ↦ ?_
  simp only [cart, run_sum, run_smul, run_get, run_const]
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro j _ h
    rw [Pi.smul_apply, Pi.single_eq_of_ne h.symm, smul_zero]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

variable {x : ∀ [UIdx], z.Loc} {Z : ι → Jet z (V 4)}
  {k m : ℕ} {b : Bool} {s : Hy ℝ} {f : Jet z E}

theorem Cap.smul_unit {r : Jet z ℝ} (hr : Cap Z x k false r 1) (hf : Cap Z x k b f s) :
    Cap Z x k b (r • f) s := by
  simpa only [Bool.false_or, one_mul] using hr.smul hf

theorem Cap.dir_sum (h : Cap Z x (k+1) b f s)
    {S : Finset ι} {c : ι → Jet z ℝ}
    (hc : ∀ i ∈ S, Cap Z x k false (c i) 1) :
    Cap Z x k b (Jet.D (∑ i ∈ S, c i • Z i) f) s := by
  rw [D_sum_smul]
  exact Cap.sum fun i hi ↦ (hc i hi).smul_unit (h.D i)

def Spanned (Z : ι → Jet z (V 4)) (x : ∀ [UIdx], z.Loc) (k : ℕ) (Y : Jet z (V 4)) : Prop :=
  ∃ S : Finset ι, ∃ c : ι → Jet z ℝ,
    Y = ∑ i ∈ S, c i • Z i ∧ ∀ i ∈ S, Cap Z x k false (c i) 1

lemma Spanned.mono {Y : Jet z (V 4)} (h : Spanned Z x k Y) (hm : m ≤ k) :
    Spanned Z x m Y := by
  obtain ⟨S,c,rfl,hc⟩ := h
  exact ⟨S,c,rfl,fun i hi ↦ (hc i hi).mono hm⟩

lemma spanned_cart {Y : Jet z (V 4)} (h : PCap x k false Y 1) :
    Spanned (cart z) x k Y :=
  ⟨Finset.univ,Y.get,(sum_cart Y).symm, fun i _ ↦ h.get i⟩

theorem Cap.dir (h : Cap Z x (k+1) b f s)
    {Y : Jet z (V 4)} (hY : Spanned Z x k Y) :
    Cap Z x k b (Jet.D Y f) s := by
  obtain ⟨S,c,rfl,hc⟩ := hY
  exact h.dir_sum hc

theorem PCap.vec (h : PCap x (k+1) b f s)
    {Y : Jet z (V 4)} (hY : PCap x k false Y 1) :
    PCap x k b (D Y f) s :=
  h.dir (spanned_cart hY)

variable {Y : κ → Jet z (V 4)}

theorem Cap.dirs (h : Cap Z x k b f s) (hY : ∀ i, Spanned Z x (k-1) (Y i))
    (l : List κ) (hl : l.length + m ≤ k) :
    Cap Z x m b (Jet.Ds Y l f) s := by
  induction l generalizing m with
  | nil => exact h.mono (by omega)
  | cons i l ih =>
    rw [List.length_cons] at hl
    exact (ih (m := m+1) (by omega)).dir ((hY i).mono (by omega))

theorem Cap.change (h : Cap Z x k b f s) (hY : ∀ i, Spanned Z x (k-1) (Y i)) :
    Cap Y x k b f s :=
  fun l hl ↦ (h.dirs hY l (m := 0) (by omega)).val

theorem PCap.vecs (h : PCap x k b f s) (hY : ∀ i, PCap x (k-1) false (Y i) 1)
    (l : List κ) (hl : l.length + m ≤ k) :
    PCap x m b (Ds Y l f) s :=
  h.dirs (fun i ↦ spanned_cart (hY i)) l hl

theorem PCap.toCap (h : PCap x k b f s) (hY : ∀ i, PCap x (k-1) false (Y i) 1) :
    Cap Y x k b f s :=
  h.change (fun i ↦ spanned_cart (hY i))

theorem PCap.P (h : PCap x (k+1) b f s) (i : Fin 4) :
    PCap x k b (Jet.P i f) s :=
  h.D i

theorem Cap.of_P (h : ∀ i, Cap Z x k b (Jet.P i f) s) :
    Cap Z x k b f.jac s := by
  let L (i : Fin 4) : E →L[ℝ] V 4 →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ (V 4) E (.proj i)
  have e : f.jac = ∑ i, Jet.map (L i) (Jet.P i f) := by
    refine Jet.ext fun y ↦ ?_
    ext v
    rw [run_sum, sum_apply]
    have e := congrArg (fun p : Jet z E => p y) (D_eq_sum_P (Jet.const z v) f)
    rw [run_sum] at e
    exact e
  rw [e]
  exact Cap.sum fun i _ ↦ (h i).map (L i)

theorem PCap.jac (h : PCap x (k+1) b f s) :
    PCap x k b f.jac s :=
  Cap.of_P h.P

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
