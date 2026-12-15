module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeValuation

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem defect_nonneg (P Q : Probe L I X) : 0 ≤ P.defect Q :=
  sub_nonneg.mpr (len_mono le_sup_right)

@[simp] theorem defect_eq_zero : P.defect Q = 0 ↔ P ≤ Q := by
  rw [defect, sub_eq_zero, ← sup_eq_right]
  exact ⟨fun h => (eq_of_len le_sup_right h.symm).symm, congrArg len⟩

@[simp] theorem defect_le_zero : P.defect Q ≤ 0 ↔ P ≤ Q := by
  rw [← defect_eq_zero]
  exact ⟨fun h => le_antisymm h (defect_nonneg ..), Eq.le⟩

@[simp] theorem defect_self (P : Probe L I X) : P.defect P = 0 := by simp

theorem defect_of_ge (h : Q ≤ P) : P.defect Q = P.len - Q.len := by
  rw [defect, sup_eq_left.mpr h]

theorem defect_eq_sub_inf (P Q : Probe L I X) :
    P.defect Q = P.len - (P ⊓ Q).len := by
  rw [defect, sub_eq_sub_iff_add_eq_add, len_sup_add_len_inf]

theorem len_sub_le_defect (P Q : Probe L I X) : P.len - Q.len ≤ P.defect Q :=
  sub_le_sub_right (len_mono le_sup_left) _

theorem defect_mono {P' Q' : Probe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' := by
  calc
    _ ≤ P'.defect Q := sub_le_sub_right (len_mono (sup_le_sup_right hp _)) _
    _ ≤ P'.defect Q' := by
      rw [defect_eq_sub_inf, defect_eq_sub_inf]
      exact sub_le_sub_left (len_mono (inf_le_inf_left _ hq)) _

theorem defect_sup_right (P Q R : Probe L I X) :
    (P ⊔ R).defect (Q ⊔ R) ≤ P.defect Q := by
  convert defect_mono (P := P) le_rfl (show Q ≤ Q ⊔ R from le_sup_left) using 1
  rw [defect, defect, sup_assoc, sup_eq_right.mpr le_sup_right]

theorem defect_inf_right (P Q R : Probe L I X) :
    (P ⊓ R).defect (Q ⊓ R) ≤ P.defect Q := by
  convert defect_mono (show P ⊓ R ≤ P from inf_le_left) (Q := Q) le_rfl using 1
  rw [defect_eq_sub_inf, defect_eq_sub_inf, inf_assoc,
    inf_eq_right.mpr inf_le_right, @inf_comm _ _ Q R, inf_assoc]

theorem cap_nonneg (h : tap a ≤ P) : 0 ≤ P.cap a :=
  sub_nonneg.mpr (len_mono h)

theorem defect_tap_right (h : tap a ≤ P) : P.defect (tap a) = P.cap a :=
  defect_of_ge h

theorem defect_triangle (P Q R : Probe L I X) :
    P.defect R ≤ P.defect Q + Q.defect R := by
  apply le_of_sub_nonpos
  rw [sub_add_eq_sub_sub_swap, sub_nonpos, defect, defect,
    sub_sub_sub_cancel_right]
  exact (len_sub_le_defect ..).trans (defect_sup_right ..)

end Probe

namespace World

/-- Supply of probes is closed under approximation in defect. -/
theorem has_of_approx (hx : W.Typed I x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q : Probe L I X, W.Has Q x ∧ P.defect Q ≤ Asymptotic.const u ε) :
    W.Has P x := by
  rw [has_iff]
  refine ⟨hx, hx.1, ?_⟩
  filter_upwards [W.eventually_root_le, hx.1, hx.2] with c hc r ht
  intro D _ _ Δ f he
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const fun ε hε => ?_) (Δ.inc_nonneg ..)
  obtain ⟨Q,hq,hd⟩ := h ε hε
  have hs := ((has_iff.mp hq).2.eval hc r).ext he
  refine (Ctx.inc_le_defect (ht.ext he) hs).trans ?_
  rwa [Probe.mk_rep, Probe.mk_rep, zero_add]

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
