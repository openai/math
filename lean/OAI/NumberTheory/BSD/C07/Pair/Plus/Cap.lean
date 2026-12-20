module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Cuts
import OAI.NumberTheory.BSD.C07.Payload.Settings
import OAI.NumberTheory.BSD.C04.Herm.Order

/-!
# Coupled threshold cap

Estimates, bounds on indices of generators. The condition of a
threshold (or family of thresholds) fitting under a cap (or family
of caps) defines a fitted tail if a witness exists, and in particular
if all corresponding vertical axes are in view.
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

namespace Coupled

variable {C} {a a' : κ → ℚ} {c c' : η → ℚ}

namespace Fit

variable (h : C.Fit a c)

include h

theorem vert_pos (i : κ) : 0 < (a i : ℝ) :=
  Rat.cast_pos.mpr (h.vert.pos i)

theorem horiz_pos (j : η) : 0 < (c j : ℝ) :=
  Rat.cast_pos.mpr (h.horiz j)

theorem physical_pos (i : κ) : 0 < C.B.band.lower * (a i : ℝ) :=
  mul_pos C.B.band.lower_pos (h.vert_pos i)

theorem cap_pos (i : κ) (j : η) : 0 < C.cap a c i j :=
  harm_pos (h.physical_pos i) (h.horiz_pos j)

theorem cap_lt_left (i : κ) (j : η) : C.cap a c i j < C.B.band.lower * (a i : ℝ) :=
  harm_lt_left (h.physical_pos i) (h.horiz_pos j)

theorem cap_lt_right (i : κ) (j : η) : C.cap a c i j < (c j : ℝ) :=
  harm_lt_right (h.physical_pos i) (h.horiz_pos j)

theorem cap_mono (ha : a ≤ a') (hc : c ≤ c') (i : κ) (j : η) :
    C.cap a c i j ≤ C.cap a' c' i j :=
  harm_mono (h.physical_pos i) (h.horiz_pos j)
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (ha i)) C.B.band.lower_pos.le)
    (Rat.cast_le.mpr (hc j))

theorem span_axis (i : κ) : (C.board a c).span (.axis i) = (a i : ℝ) := by
  classical
  refine congrArg (Rat.cast : ℚ → ℝ) ?_
  change (Herm.diag a).span _ = _
  rw [Col.vec_axis, Herm.span, Herm.inv_diag (fun j => (h.vert.pos j).ne'),
    Herm.quad_single, Herm.diag_apply, ite_eq_left rfl, inv_inv]

theorem crit (i : κ) (j : η) : (C.board a c).crit (.axis i) j = C.cap a c i j := by
  rw [Board.crit, h.span_axis]
  rfl

variable {i : κ} {j : η} {l e : ℝ}

theorem tri_lt (hl : 0 ≤ l) (he : e ≤ C.cap a c i j)
    (p : TriIdx C.B l e) :
    p.d < (a i : ℝ) ∧ p.k < (c j : ℝ) := by
  have hu : C.B.band.lower ≤ p.b.band.upper :=
    (Band.lower_anti p.sub.1).trans p.b.band.lower_lt_upper.le
  have hsum : C.B.band.lower * p.d + p.k ≤ C.cap a c i j :=
    (add_le_add_left (mul_le_mul_of_nonneg_right hu p.hd) _).trans
      ((le_add_of_nonneg_left (mul_nonneg hl p.b.pos.le)).trans (p.bound.trans he))
  exact ⟨(mul_lt_mul_iff_right₀ C.B.band.lower_pos).mp
      ((le_add_of_nonneg_right p.hk).trans_lt (hsum.trans_lt (h.cap_lt_left i j))),
    (le_add_of_nonneg_left (mul_nonneg C.B.band.lower_pos.le p.hd)).trans_lt
      (hsum.trans_lt (h.cap_lt_right i j))⟩

theorem cone_lt {ι : Type*} [Fintype ι] (hl : 0 ≤ l) (he : e ≤ C.cap a c i j)
    (p : ConeIdx ι Dyad C.B l e) (t : ι) :
    p.d t < (a i : ℝ) ∧ p.k t < (c j : ℝ) := by
  refine h.tri_lt hl he ⟨p.b,p.sub,p.d t,p.k t,p.hd t,p.hk t,?_⟩
  exact (add_le_add_right (Finset.single_le_sum (fun s _ =>
    add_nonneg (mul_nonneg p.b.band.upper_pos.le (p.hd s)) (p.hk s))
    (Finset.mem_univ t)) _).trans p.bound

theorem cap_isTail (he : e ≤ C.cap a c i j) :
    C.IsTail (fun b d => C.Fit b d ∧ e ≤ C.cap b d i j) where
  nonempty := ⟨_,_,h,he⟩
  fit hf := hf.1
  upper h₁ h₂ ha hc := ⟨h₂, h₁.2.trans (h₁.1.cap_mono ha hc i j)⟩

theorem caps_isTail {ι : Type*} {i : ι → κ} {j : ι → η} {e : ι → ℝ}
    (he : ∀ t, e t ≤ C.cap a c (i t) (j t)) :
    C.IsTail (fun b d => C.Fit b d ∧ ∀ t, e t ≤ C.cap b d (i t) (j t)) where
  nonempty := ⟨_,_,h,he⟩
  fit hf := hf.1
  upper h₁ h₂ ha hc := ⟨h₂, fun t => (h₁.2 t).trans (h₁.1.cap_mono ha hc _ _)⟩

end Fit

namespace Valid

variable (h : C.Valid)
include h

theorem exists_cap (e : ℝ) :
    ∃ a c, C.Fit a c ∧ ∀ i ∈ Set.range C.view.e, ∀ j, e < C.cap a c i j := by
  obtain ⟨t,ht,he⟩ := exists_rat_large_harm C.B.band.lower_pos e
  refine ⟨_,_, h.fit_diag (f := fun _ => t) (fun _ => ht), ?_⟩
  rintro _ ⟨y,rfl⟩ j
  rw [cap, vert_e]
  exact he

theorem cap_isTail {i : κ} (hi : i ∈ Set.range C.view.e) (j : η) (e : ℝ) :
    C.IsTail (fun a c => C.Fit a c ∧ e ≤ C.cap a c i j) := by
  obtain ⟨a,c,hf,he⟩ := h.exists_cap e
  exact hf.cap_isTail (he i hi j).le

theorem caps_isTail {ι : Type*} [Finite ι] {i : ι → κ} (hi : ∀ t, i t ∈ Set.range C.view.e)
    (j : ι → η) (e : ι → ℝ) :
    C.IsTail (fun a c => C.Fit a c ∧ ∀ t, e t ≤ C.cap a c (i t) (j t)) := by
  obtain ⟨x,hx⟩ := (Set.finite_range e).bddAbove
  obtain ⟨a,c,hf,he⟩ := h.exists_cap x
  exact hf.caps_isTail fun t => (hx (Set.mem_range_self t)).trans (he _ (hi t) _).le

end Valid
end Coupled
end OAI.NumberTheory.BSD.C07
