module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.Scans.FrescoPlus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Drawer

/-!
# Positive redraw at ambient baseline
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Drawer Digit

/-- Raw repeated label panel.
Physical convention `factor = 1`. Ordinary convention `factor = J`.
Temperature in object coordinates is ambient temperature times factor.
Repeated slots and gates via `axis`, then mounted on multidrawer `belt`. -/
structure Panel (J : ℕ) where
  belt : Belt (Drawer J)
  axis : Wheel
  factor : ℝ
  pos : 0 < factor

/-- Copies at each drawer are indexed by spool × lane. -/
def Panel.coil {J : ℕ} (P : Panel J) (d : Drawer J) : Spool :=
  (P.belt.spool d).prod P.axis.lane

variable {J : ℕ} (P : Panel J)

namespace Panel

def label (X : Lab finiteKit) := P.belt.register (P.axis.page X)

def t (i : Drawer J) := Real.log (red i / P.factor)

lemma exp (i) : Real.exp (P.t i) = red i / P.factor :=
  Real.exp_log (div_pos (red_pos _) P.pos)

lemma mul_exp (i) (a : ℝ) :
    Real.exp (P.t i) * (P.factor * a) = reds a i := by
  rw [P.exp, ← mul_assoc, div_mul_cancel₀ _ P.pos.ne', mul_comm]
  rfl

def gain := P.axis.size * P.belt.watts P.t

lemma gain_eq {v} (h : Calibrated P.belt v) :
    P.gain = P.axis.size * (v / P.factor ^ 2) := by
  rw [gain, Belt.watts]
  congr 1
  rw [div_eq_mul_inv, ← h.red_sum]
  exact finsum_congr fun i => by rw [P.exp, div_pow, div_eq_mul_inv]

lemma inertia_eq {v} (h : Calibrated P.belt v) (X : Lab finiteKit) :
    inertia (P.label X) = v * P.axis.size * Real.log (Nat.card X) := by
  rw [label, h.inertia, Nat.card_congr (P.axis.read X), Nat.card_fun, Nat.cast_pow,
    Real.log_pow, ← mul_assoc]
  rfl

end Panel

variable {p : Nat.Primes} {N : Type} {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C (Shelf (Drawer J))} [L.Law]
variable [VerticalSystem] [Nontrivial N]

namespace Stand

variable (w : Stand L r) (k : w.film.price.Recovery)

@[instance_reducible] def displayModel := w.fresco k P.belt P.axis P.t

def display (m : ℝ) (D : ALab finiteKit) (U : DShell p D) :
    k.S (L.sensorRow (P.label D.lab)) :=
  (displayModel P w k).read D (Digit.delta (P.factor * m) U)

namespace Scans
open Epoch

variable {w k} (s : w.Scans k)
include s
variable [PacketAPI] [PeriodAPI] [Digit.RowAPI]
variable (D E : ALab finiteKit) [PPower p D] [PPower p E]

lemma display_valid : (displayModel P w k).Valid P.gain :=
  s.fresco_valid P.belt P.axis P.t

lemma display_dist {m n} {U V : DShell p D}
    (hu : IsShell U) (hv : IsShell V)
    (hU : Stony (Digit.delta (P.factor * m) U))
    (hV : Stony (Digit.delta (P.factor * n) V)) :
    let g := physical p D
    dist (display P w k m D U) (display P w k n D V) ^ 2 =
    P.gain * (g.dSq U V + 2*(P.factor * (m-n))*(g.cost U - g.cost V) +
      (P.factor * (m-n))^2 * g.mass) := by
  dsimp only
  rw [mul_sub P.factor, ← (physical p D).dSq_delta_delta hu hv]
  exact (s.display_valid P).dist_sq D (stony_iff.mp hU) (stony_iff.mp hV)

lemma display_direct {m} {U : DShell p D} {V : DShell p E}
    (hU : Stony (Digit.delta (P.factor * m) U))
    (hV : Stony (Digit.delta (P.factor * m) V)) :
    display P w k m (D.prod E) (Digit.direct U V) =
      k.S.act (P.belt.serial P.axis L D.lab E.lab)
        (k.S.mul (display P w k m D U) (display P w k m E V)) := by
  unfold display
  erw [← Digit.direct_delta]
  exact s.fresco_direct P.belt P.axis P.t D E hU hV

lemma display_base {m : ℝ} (hm : 0 ≤ m) :
    display P w k m D (physical p D).std =
      w.mark k _ (r.base m (P.label D.lab)) := by
  have hu : Stony (Digit.delta (P.factor * m) (physical p D).std) := by
    refine stony_iff.mpr ⟨isShellOn_std.delta _, fun u _ => ?_⟩
    exact Digit.shift_le (mul_nonneg (mul_nonneg P.pos.le hm) (Real.exp_pos _).le)
  let x (i : Drawer J) : r.Clip (fun _ => D) := r.heat (reds m i)
  have h i : r.Etch (x i) (rescale (P.t i) (Digit.delta (P.factor * m) (physical p D).std)) := by
    -- lattice
    rw [rescale_delta, rescale_std, P.mul_exp]
    exact r.heat_etch (reds_nonneg hm i)
  refine (s.fresco_show P.belt P.axis P.t D hu h).trans ?_
  simp only [printWheel, spot, x, Wheel.spin_heat, belt_heat]
  rfl

lemma display_project {m} {U : DShell p D} (hU : Stony (Digit.delta (P.factor * m) U))
    (e : D ≃+ E) :
    display P w k m E (Digit.project e U) =
      k.S.act ((P.belt.wire L).iso (P.axis.gate (isoGate e))) (display P w k m D U) := by
  unfold display
  erw [← Digit.project_delta]
  exact s.fresco_project P.belt P.axis P.t D E hU e

lemma display_gauss {m n} {U V : DShell p D}
    (hU : Stony (Digit.delta (P.factor * m) U))
    (hV : Stony (Digit.delta (P.factor * n) V)) :
    let x := display P w k m D U
    let y := display P w k n D V
    displacement x y = ProbabilityTheory.gaussianReal 0 (dist x y ^ 2).toNNReal :=
  s.fresco_gauss P.belt P.axis P.t D hU hV

end Scans
end Stand
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
