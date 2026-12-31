module

public import OAI.NumberTheory.Langlands.EN.LiftGeo.LiftGeoBasic
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.EN.CapDefs
import OAI.NumberTheory.Langlands.ResidualBasic
import OAI.NumberTheory.Langlands.EN.GeoBasic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tight states

If a local entropy geometry embeds into the system up to a metric residual,
but isometrically on anchors, capped states have no residual either.
Indeed, modulo zero residual one can replace both bounding anchors by zero;
this forces the state to emit zero and conversely.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.LiftGeo

open Lab

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
  {G : Geo K} {F : SGFun K.groupoid (Row.core C)}
  (L : LiftGeo G S F)

variable [LMS.CenterAPI.{0}] {A B : Lab K}

theorem residual_push (e : Gate A B) (x y : State G A) :
    residual L.map (push e x) (push e y) = residual L.map x y := by
  rw [residual, residual, dist_push, L.map_push, L.map_push, S.cen.dist_act]

theorem residual_tens_sq (x : State G A) (y : State G B) (u : State G A) (v : State G B) :
    residual L.map (x ⊗ₑ y) (u ⊗ₑ v) ^ 2 =
      residual L.map x u ^ 2 + residual L.map y v ^ 2 := by
  rw [(L.hasResidual _).residual_sq, (L.hasResidual _).residual_sq,
    (L.hasResidual _).residual_sq, dist_tens_sq, L.map_tens, L.map_tens]
  rw [S.cen.dist_act]
  rw [S.cen.dist_mul_sq (L.centered x) (L.centered u) (L.centered y) (L.centered v)]
  ring

theorem residual_tens_eq_zero (x : State G A) (y : State G B)
    (u : State G A) (v : State G B) :
    residual L.map (x ⊗ₑ y) (u ⊗ₑ v) = 0 ↔
      residual L.map x u = 0 ∧ residual L.map y v = 0 := by
  rw [← sq_eq_zero_iff, L.residual_tens_sq,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

theorem tight_tens (x : State G A) (y : State G B) :
    L.Tight (x ⊗ₑ y) ↔ L.Tight x ∧ L.Tight y := by
  simp only [L.tight_iff]
  simpa using L.residual_tens_eq_zero x y 0 0

theorem tight_push (e : Gate A B) (x : State G A) :
    L.Tight (push e x) ↔ L.Tight x := by
  rw [L.tight_iff, L.tight_iff, ← push_zero G e, L.residual_push]

private theorem residual_push_of_fixed (f : Gate A A) (x y : State G A)
    (h : residual L.map x y = 0) (hf : push f x = x) :
    residual L.map (push f y) y = 0 := by
  refine (L.hasResidual _).residual_trans ?_ h
  exact calc
    residual L.map (push f y) x = residual L.map (push f y) (push f x) := by rw [hf]
    _ = 0 := by rw [L.residual_push, residual_comm, h]

private theorem residual_push_trans (f g : Gate A A) (x : State G A)
    (hf : residual L.map (push f x) x = 0) (hg : residual L.map (push g x) x = 0) :
    residual L.map (push (f.trans g) x) x = 0 := by
  rw [push_trans]
  refine (L.hasResidual _).residual_trans ?_ hg
  rwa [L.residual_push]

/-- Two-way sandwich with tight states. -/
theorem tight_of_emits (B : ALab K) {x y z : State G B.lab}
    (hy : L.Tight y) (hz : L.Tight z) (hl : Emits B x y) (hu : Emits B z x) :
    L.Tight x := by
  let f := shear B (.id B.lab)
  let s := Gate.swap B.lab B.lab
  let g := s.trans (f.symm.trans s)
  have hf : push f (x ⊗ₑ y) = x ⊗ₑ y := hl
  have hg : push g (x ⊗ₑ z) = x ⊗ₑ z := by
    have hu' : push f (z ⊗ₑ x) = z ⊗ₑ x := hu
    have : push f.symm (z ⊗ₑ x) = z ⊗ₑ x := by
      simpa only [hu'] using push_symm_push f (z ⊗ₑ x)
    simp only [g, s, push_trans, push_swap, this]
  have hf' := L.residual_push_of_fixed f _ (x ⊗ₑ (0 : State G B.lab))
    ((L.residual_tens_eq_zero ..).mpr ⟨residual_self .., (L.tight_iff y).mp hy⟩) hf
  have hg' := L.residual_push_of_fixed g _ (x ⊗ₑ (0 : State G B.lab))
    ((L.residual_tens_eq_zero ..).mpr ⟨residual_self .., (L.tight_iff z).mp hz⟩) hg
  have h := L.residual_push_trans _ _ _ hf' (L.residual_push_trans _ _ _ hg' hf')
  have e : f.trans (g.trans f) = s.trans ((negGate B).prod (.refl _)) := by
    refine Gate.ext (fun a => ?_)
    simp only [g, s, f, Gate.trans_apply, Gate.prod_apply, Gate.swap_apply, Gate.refl_apply,
      negGate_apply, shear_apply, shear_symm_apply, Map.id_apply]
    apply Prod.ext
    · change (a.1 : B) - ((a.2 : B) + (a.1 : B)) = -(a.2 : B)
      abel
    · change (a.2 : B) + (a.1 : B) + ((a.1 : B) - ((a.2 : B) + (a.1 : B))) = (a.1 : B)
      abel
  dsimp [s] at e
  rw [e, push_trans, push_swap, push_prod, push_refl, L.residual_tens_eq_zero] at h
  exact (L.tight_iff x).mpr h.2

theorem tight_of_capped (B : ALab K) {x : State G B.lab} (h : Capped B x) : L.Tight x := by
  obtain ⟨_, _, h⟩ := h
  exact L.tight_of_emits B (L.tight_anchor ..) (L.tight_anchor ..) h.low h.high

end OAI.NumberTheory.Langlands.EN.LiftGeo
