module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Bootstrap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Raise
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect

/-!
Cheap tilted boost on a ribbon, yielding target by feedback.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]
variable [Finite L] [Finite L']


open Assembly Model _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {X Y Z : Raw p Ls}
variable {z ℓ q : Plane} {c b d R : ℝ}
variable {r : Ribbon}

open Topology

private lemma small (bd : d < b) (z)
    (margin : ∀ q ∈ r.cell, c < ⟪ℓ,q⟫) :
    Tendsto (fun k : ℝ => changeBy r (eval (z,d)) (fun q =>
      max (eval (z,d) q) (eval (z-k • ℓ,b+k*c) q))) atTop (𝓝 0) := by
  have mem := ae_restrict_mem (μ := Λ Plane) r.cell.isOpen.measurableSet
  rw [show (0:ℝ) = ∫ (_ : Plane), (0:ℝ) ∂r.vol by simp]
  unfold changeBy
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => b-d)
    (.of_forall fun k => (((Rate.affine _).max (.affine _)).int r).sub
      ((Rate.affine _).int r) |>.aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun k h => mem.mono fun q hq => ?_)
    (r.int_const _) (mem.mono fun q hq => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (le_max_left ..)),
      sub_le_iff_le_add,max_le_iff]
    simp only [eval,inner_sub_left,real_inner_smul_left]
    constructor
    · linarith
    · linarith [mul_le_mul_of_nonneg_left (margin q hq).le h]
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop ((b-d)/(⟪ℓ,q⟫-c))).mono
      fun k h => ?_)
    rw [div_le_iff₀ (sub_pos.mpr (margin q hq))] at h
    dsimp only
    rw [max_eq_left,sub_self]
    simp only [eval,inner_sub_left,real_inner_smul_left]
    linarith

variable [Engine] [Nontrivial N] [Good M]
variable [Bose.SlabAPI]

lemma boost (hx : w.Compact X) {s} (ry : Rides w Y r s)
    (capped : Ceiling M a w X ℓ R) (band : Ceiling M a w (X-Y) ℓ c)
    (h : Coarse w (a.site z) X b) (bd : d < b)
    (low : Posted M a w Y (eval (z,d)))
    (c0 : 0 < c) (sep : c < R)
    (margin : ∀ q ∈ r.cell, c < ⟪ℓ,q⟫) :
    Posted M a w Y (eval (z,b)) := by
  have hy := ry.compact
  refine (posted_read_iff hy _).mpr
    (World.Read.reflect (hy.live 0).here.isOpen (fun ε he => ?_))
  obtain ⟨k,k0,t⟩ := ((eventually_gt_atTop 0).and
    ((small bd z margin).eventually (gt_mem_nhds he))).exists
  obtain ⟨v,hv,both⟩ := ry.buy (.affine _) ((Rate.affine _).max (.affine _))
    (fun _ => le_max_left ..) low ε t
  exact ⟨_,hv,(posted_read_iff (hy.extend hv.le) _).mp <|
    bootstrap (hx.extend hv.le) (hy.extend hv.le)
      (capped.extend hx hv.le) (band.extend (hx.sub hy) hv.le)
      (h.extend hv.le) ((coarse_posted hy low).extend hv.le)
      c0 sep k0 (both.mono fun _ => le_max_right ..)⟩

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
