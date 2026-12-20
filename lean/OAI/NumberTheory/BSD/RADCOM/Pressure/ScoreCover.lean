module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-!
# Relabel a degree at a fixed strike
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR

variable {L M : Type*}

section
variable [Len L] [Len M]

/-- `f` maps regular domain onto regular domain, with scores changing by
a specified positive affine map. -/
structure ScoreCover (D : Deg L ℝ) (E : Deg M ℝ)
    (f : L → M) (t u a b : ℝ) : Prop where
  pos : 0 < a
  reg {x} : D.Reg x → E.Reg (f x)
  onto {y} : E.Reg y → ∃ x, D.Reg x ∧ f x = y
  score {x} : D.Reg x → E.score u (f x) = a * D.score t x + b

end

namespace ScoreCover
variable [ValLat L] [OrderBot L] [LenZero L]
variable {D : Deg L ℝ} {E : Deg M ℝ} {f : L → M}
variable {t u a b : ℝ}

section
variable [Len M] (h : D.ScoreCover E f t u a b) (hd : D.Feasible)
include h hd

lemma H : E.H u = a * D.H t + b := by
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := h.onto hy
      rw [h.score hx]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hd.score_le_H t hx) h.pos.le) _
    · intro y hy
      rw [← le_sub_iff_add_le, mul_comm, ← le_div_iff₀ h.pos]
      apply hd.H_le_iff.mpr
      intro x hx
      rw [le_div_iff₀ h.pos, le_sub_iff_add_le, mul_comm, ← h.score hx]
      exact hy ⟨_,h.reg hx,rfl⟩
  · obtain ⟨x,hx⟩ := hd.nonempty
    exact ⟨_,_,h.reg hx,rfl⟩

lemma opt_iff {x} (hx : D.Reg x) : D.Opt t x ↔ E.Opt u (f x) := by
  simp [Opt, hx, h.reg hx, h.score hx, h.H hd, h.pos.ne']

lemma opt {x} (hx : D.Opt t x) : E.Opt u (f x) := (h.opt_iff hd hx.1).mp hx

lemma onto_opt {y} (hy : E.Opt u y) : ∃ x, D.Opt t x ∧ f x = y := by
  obtain ⟨x,hx,rfl⟩ := h.onto hy.1
  exact ⟨_,(h.opt_iff hd hx).mpr hy,rfl⟩

end

end ScoreCover

variable [ValLat M] [Strict M] [Nonempty M]
variable {E : Deg M ℝ} {u : ℝ}

lemma hi_of_max {x} (hx : E.Opt u x) (hm : ∀ y, E.Opt u y → y ≤ x) :
    E.hi u = x := by
  have e : ∃ z, E.Opt u z ∧ ∀ y, E.Opt u y → len y ≤ len z :=
    ⟨_, hx, fun _ hy => len_mono (hm _ hy)⟩
  obtain ⟨h, h'⟩ := Classical.epsilon_spec e
  by_contra ne
  exact (Strict.strictMono_len (lt_of_le_of_ne (hm _ h) ne)).not_ge (h' _ hx)

lemma lo_of_min {x} (hx : E.Opt u x) (hm : ∀ y, E.Opt u y → x ≤ y) :
    E.lo u = x := by
  have e : ∃ z, E.Opt u z ∧ ∀ y, E.Opt u y → len z ≤ len y :=
    ⟨_, hx, fun _ hy => len_mono (hm _ hy)⟩
  obtain ⟨h, h'⟩ := Classical.epsilon_spec e
  by_contra ne
  exact (Strict.strictMono_len (lt_of_le_of_ne (hm _ h) (Ne.symm ne))).not_ge (h' _ hx)

namespace ScoreCover
variable [ValLat L] [OrderBot L] [LenZero L] [MetricSpace L] [DistRank L] [IicComplete L]
variable {D : Deg L ℝ} {f : L → M} {t a b : ℝ}
variable (h : D.ScoreCover E f t u a b) (hd : D.ClosedLaw)
include h hd

lemma hi (hf : MonotoneOn f {x | D.Reg x}) : E.hi u = f (D.hi t) := by
  apply hi_of_max (h.opt hd.toFeasible (hd.hi_opt t))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.onto_opt hd.toFeasible hy
  exact hf hx.1 (hd.hi_reg t) (hd.le_hi hx)

lemma lo (hf : MonotoneOn f {x | D.Reg x}) : E.lo u = f (D.lo t) := by
  apply lo_of_min (h.opt hd.toFeasible (hd.lo_opt t))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.onto_opt hd.toFeasible hy
  exact hf (hd.lo_reg t) hx.1 (hd.lo_le hx)

end ScoreCover

end OAI.NumberTheory.BSD.RADCOM.Deg
