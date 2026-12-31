module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ticks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseDisplay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafDisplay

/-!
# Exact drawer rates for physical and ordinary divisions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Measurements Drawer _root_.Filter Selection BX

lemma Panel.rate_phys {J : ℕ} (P : Panel J) (s : Spool)
    (h : P.belt = phys J s) (hf : P.factor = 1) :
    (P.coil none).rate = P.gain := by
  rw [P.gain_eq (v := s.rate) (by rw [h]; exact calibrated_phys s),
    hf, one_pow, div_one, coil, h, mul_comm P.axis.size]
  rfl

lemma Panel.rate_ord {J : ℕ} (hJ : 0 < J)
    (P : Panel J) {w : ℝ} (hw : 0 ≤ w)
    (h : P.belt = ordinary J w) (hf : P.factor = J) (i : Fin J) :
    (P.coil (some i)).rate = P.gain * width (some i) ^ 2 / J := by
  rw [P.gain_eq (v := w) (by rw [h]; exact calibrated_ord hw hJ),hf,coil,h]
  change ((ordinary J w).spool _).rate * P.axis.size = _
  rw [ordinary_rate hw]
  ring

namespace Ordinary

lemma rate (o : OrdFrame) {t : PosReal} (ht : Tick t) :
    ∀ᶠ n in atTop, ∀ i,
      ((panel o t n).coil (some i)).rate =
        t.val / (fac n ^ 2 * o.R n) * width (some i) ^ 2 / fac n := by

  filter_upwards [DialWeight.tick ht] with n hn i
  have h := primary o n
  have he : (panel o t n).gain = t.val / (fac n ^ 2 * o.R n) := by
    rw [eq_div_iff ((mul_pos (pow_pos (fp n) _) (o.R_pos n)).ne')]
    have h' : (panel o t n).gain = t.val * (panel o 1 n).gain := by
      have g s : (panel o s n).gain = DialWeight.count s n *
          ((crown o).belt n).watts (fun i => Real.log (red i / fac n)) := rfl
      rw [g,g,hn,mul_assoc]
    rw [h',mul_assoc,← mul_assoc _ (_ ^ _),h,mul_one]
  rw [Panel.rate_ord (Nat.factorial_pos _) _
    ((drum o t).nonneg n) rfl rfl, he]

end Ordinary

namespace Physical

lemma tuned_exact (u : Basis) (w t : PosReal) (ht : Tick t) :
    ∀ᶠ n in u.U.f,
      (panel (tuned u w) t w n).gain = t.val * w.val := by
  filter_upwards [primary u w, u.free (DialWeight.tick ht)] with n he hn
  rw [gain] at he ⊢
  change (_ * DialWeight.count t n) * _ = _
  rw [hn,mul_left_comm _ t.val,mul_assoc]
  exact congrArg (t.val * ·) he

end Physical

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
