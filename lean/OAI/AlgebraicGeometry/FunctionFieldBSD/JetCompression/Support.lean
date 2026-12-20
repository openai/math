module
public import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.PanelCode
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Interpolate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic

/-!
 # Choosing the interpolation margin
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open Carrier Coding

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)

def cost (c : ℤ) := c.toNat * d + P.margin

private lemma slack (q : Setup d) {j} (hj : j < q.m) : q.c ≤ q.s - j := by
  have : q.c ≤ q.b := by
    refine le_trans ?_ q.b_ge
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ q.N_pos)
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    have := Nat.le_mul_of_pos_right (2*q.c) q.h_pos
    omega
  rw [q.s_eq]
  have := q.b_le
  omega

theorem supports (c : ℤ) (q : Setup d) (hc : P.cost c ≤ q.c) : P.Supports q c := by
  have hd : 0 < d := by have := q.two_le; omega
  have hc' : c*d + P.margin ≤ (q.c:ℤ) := calc
    _ ≤ (c.toNat:ℤ)*d + P.margin :=
      add_le_add_left (mul_le_mul_of_nonneg_right (by omega) (by omega)) _
    _ ≤ _ := by exact_mod_cast hc
  constructor
  · intro r M h j hj
    have le : c ≤ ((q.s - j : ℕ):ℤ) := by
      have := Nat.le_mul_of_pos_right c.toNat hd
      unfold cost at hc; have := slack q hj; omega
    rw [← zpow_natCast]
    refine ⟨h.regular _ le, (h.fp.twist _).finite_sections _, ?_⟩
    rw [ModSh.finrank_sections]
    rw [← Int.ofNat_le]
    refine (h.h_twist_le le).trans ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left
      (show c*d ≤ (q.c:ℤ) by omega) (show 0 ≤ (r:ℤ) by omega)]
  · intro r M h j hj l hl
    rw [← zpow_natCast]
    have le : q.c ≤ d * (q.s - j) :=
      (slack q hj).trans (Nat.le_mul_of_pos_left _ hd)
    have e : (∑ b, l (siteMark.symm b) : ℕ) ≤ _ :=
      (siteMark.symm.sum_comp l).trans_le hl
    rw [← Int.ofNat_le, Int.ofNat_sub le, Int.natCast_mul] at e
    intro v
    obtain ⟨s,hs⟩ := h.interpolate (q.s - j : ℕ)
      (fun b => l (siteMark.symm b)) (by linarith)
      (siteMark.piCongrLeft (fun b => M (P.pointD zero_lt_one b)) v)
    exact ⟨s, fun a => by
      simpa only [Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply] using! hs (siteMark a)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
