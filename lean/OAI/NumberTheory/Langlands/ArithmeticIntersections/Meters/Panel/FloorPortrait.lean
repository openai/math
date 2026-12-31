module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Panel.FloorPacking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor.FloorDisplay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Solo

/-!
# Raw digit display as product over columns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Drawer Digit Floor

variable {rawFog : UFrame ℕ} [RawFree rawFog]

variable {J : ℕ}
variable {p : Nat.Primes} {N : Type} {r : Epoch p N}
variable {A : Ac.{0}} [Tensor A] [Rows A]
variable {L : LabelCat A (Shelf (Drawer J))} [L.Law]
variable (R : LabelCat A Floor) [R.Law] {w : Stand L r}
variable (law : w.film.Lawful) (res : w.film.Results)
    (ok : (hall R w).film.Lawful) (results : (hall R w).film.Results)
    (k : (hall R w).film.price.Recovery) (scan : (hall R w).Scans k)

namespace Panel

variable (P : Panel J) {C : Drawer J → Spool} (h : P.Layout C)
variable {n : ℕ} (e : Fin n ≃ Drawer J)

include scan

/-- Unpack from a drawer present in the pulled system itself. -/
theorem unpack_drawer (X : Lab finiteKit) (x : Drawer J → r.Clip (fun _ => X))
    (ht : ∀ d, r.Tame (fun _ => 1) (x d)) :
    k.S.act (R.sensorMap (P.unpack X h e))
      (w.mark (pull R law res ok results k) (P.label X) (P.strip X x)) =
      spoolUp k.S _ (fun i => (C (e i)).emit X _ k (x (e i))) := by
  rw [Floor.mark]
  exact P.unpack_point X h e scan x ht

variable [VerticalSystem] [Nontrivial N] [PacketAPI] [PeriodAPI] [Digit.RowAPI]
variable (D : ALab finiteKit) [PPower p D]

theorem unpack_digit {m : ℝ} {U : DShell p D}
    (hU : Stony (Digit.delta (P.factor * m) U))
    (V : Drawer J → DShell p D) (hv : ∀ d, Stony (V d))
    (hv' : ∀ d, rescale 0 (V d) = rescale (P.t d) (Digit.delta (P.factor * m) U)) :
    k.S.act (R.sensorMap (P.unpack D.lab h e))
      (w.display P (pull R law res ok results k) m D U) =
      spoolUp k.S _ (fun i => ((C (e i)).solo _ k).read D (V (e i))) := by
  have hx d := r.rub_rubbed (P.t d) hU
  refine (unpack_drawer R law res ok results k scan P h e D.lab _ (fun d => (hx d).tame)).trans ?_
  refine congrArg (spoolUp k.S _) (funext fun i => ?_)
  exact ((C (e i)).solo_show scan D (hv _) ((hv' _).symm ▸ (hx _).etch)).symm

/-- Ordinary or physical scaling. For physical live column also
directly use `unpack_digit`, taking `V none` to be the unrescaled input
(`t none = 0` in this case). -/
theorem unpack_rescaled {m : ℝ} {U : DShell p D}
    (hU : Stony (Digit.delta (P.factor * m) U)) :
    k.S.act (R.sensorMap (P.unpack D.lab h e))
      (w.display P (pull R law res ok results k) m D U) =
      spoolUp k.S _ (fun i => ((C (e i)).solo _ k).read D
        (Digit.delta (reds m (e i)) (rescale (P.t (e i)) U))) := by
  simp_rw [← P.mul_exp, ← rescale_delta]
  refine unpack_digit R law res ok results k scan P h e D hU
    (fun d => rescale (P.t d) (Digit.delta (P.factor * m) U)) (fun d => ?_) (fun _ => ?_)
  · obtain ⟨B,hb,f⟩ := hU.bounded
    exact ⟨hU.shell.rescale _, _, mul_nonneg (Real.exp_pos (P.t d)).le hb,
      by simpa only [mul_zero] using f.rescale (P.t d)⟩
  · rw [fPeriodic_rescale.rescale]
    funext
    simp [octSlide]

end Panel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
