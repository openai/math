module
public import OAI.NumberTheory.HeckeWeil.AR.GeometryDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.HeckeWeil.AR.Revaluation

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set
open scoped ENNReal

universe u
variable {X : Type u} [ShiftLat X]

public structure Cloud (X : Type u) [ShiftLat X] where
  space : Type u
  [bt : BT space]
  f : X → space
  zero : f 0 = 0
  inf (x y) : f (x ⊓ y) = f x ⊓ f y
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  length (x) : len (f x) = len x
  lift (x s) : f (shift x s) = shift (f x) s
  dense : DenseRange f
  sq (x y) : dist (f x) (f y) ^ 2 = 2 * ∫ t in Ioi 0, call x y t + call y x t

attribute [instance] Cloud.bt

namespace Cloud
open OAI.NumberTheory.HeckeWeil.AR.Revaluation ELat

attribute [local instance] extendedAPI

variable {Y : Type u} [ShiftLat Y] [MetricSpace Y] [IsD1 Y]

attribute [local instance] Revaluation.instELat Revaluation.instFull

variable (hi : ∀ x y : X, IntegrableOn (call x y) (Ioi 0))
variable {p : X → Y} (h : PoolHom p)

include h in
lemma call_eq (x y : X) (t : ℝ) :
    eCall (p x) (p y) t = ENNReal.ofReal (call x y t) := by
  change ENNReal.ofReal (call (p x) (p y) t) = _
  rw [call, gap, ← h.shift, ← h.inf, h.len, h.len]
  rfl

include hi h

lemma sq_eq (x y : X) :
    eD (p x) (p y) ^ 2 =
      ENNReal.ofReal (2 * ∫ t in Ioi 0, call x y t + call y x t) := by
  rw [sq_eD, eDsq, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal]
  · simp only [call_eq h, ENNReal.ofReal_add (call_nonneg ..) (call_nonneg ..)]
  · exact (hi x y).add (hi y x)
  · exact Filter.Eventually.of_forall fun _ => add_nonneg (call_nonneg ..) (call_nonneg ..)

lemma finite_d (x : X) : eD (p x) 0 < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro k
  have e := sq_eq hi h x 0
  rw [h.zero, k, ENNReal.top_pow (by decide)] at e
  exact ENNReal.ofReal_ne_top e.symm

/-- As in `of_d1`. -/
lemma from_complete [CompleteSpace Y] (hd : DenseRange p) : Nonempty (Cloud X) := by
  let g (x : X) : ELat.Part (0 : Y) := ⟨p x, finite_d hi h x⟩
  have k : PoolHom g :=
    { zero := ELat.Part.ext (h.zero.trans Part.val_zero.symm)
      inf := fun x y => ELat.Part.ext ((h.inf ..).trans (Part.val_inf (g x) (g y)).symm)
      sup := fun x y => ELat.Part.ext ((h.sup ..).trans (Part.val_sup (g x) (g y)).symm)
      len := fun _ => (len_of_val _).symm.trans (h.len _)
      shift := fun x s => ELat.Part.ext ((h.shift ..).trans (Part.val_shift (g x) s).symm) }
  refine ⟨⟨_, g, k.zero, k.inf, k.sup, k.len, k.shift, ?_, ?_⟩⟩
  · refine dense_of_d1 k fun y ε he => ?_
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (hd y.val) ε he
    exact ⟨x, by rwa [← dist_val, dist_comm]⟩
  · intro x y
    refine (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (mul_nonneg (by norm_num)
      (integral_nonneg fun _ => add_nonneg (call_nonneg ..) (call_nonneg ..)))).mp ?_
    rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist, ← Part.eD_val]
    exact sq_eq hi h x y

omit h in
public lemma exists_cloud : Nonempty (Cloud X) := by
  obtain ⟨_, _, _, _, _, _, h, hd⟩ := d1_exists X
  exact from_complete hi h hd

end Cloud
end OAI.NumberTheory.BSD.RADCOM.PP
