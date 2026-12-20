module
public import OAI.NumberTheory.EllipticRank.Rebase.Layer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

/-- Integrate finite increments with quadratic loss. -/
theorem slope_interval {G : Scale} {a b : ℝˢ}
    (ha : G.Mod a) (hb : G.Mod b) (hab : a ≤ b)
    (f : ℝˢ → G.R) (d C : G.R)
    (step : ∀ x y, a ≤ x → x < y → y ≤ b →
      d * G.res (y-x) - C * G.res ((y-x)^2) ≤ f y - f x)
    (hf : Legal f := by legal) :
    d * G.res (b-a) ≤ f b - f a := by
  rcases hab.eq_or_lt with rfl|l
  · simp
  let t x := max a (min x b)
  have fix {x} (i : a ≤ x) (j : x ≤ b) : t x = x := by unfold t; trop
  have h := tight_interval ha hb l
    (fun x y => f y - f x - d * G.res' (t y - t x) (by unfold t; trop))
    C (fun x y i j k => by
      unfold Scale.res'
      rw [fix (i.trans j).le k,fix i.le (j.le.trans k),fix le_rfl hab,
        ← sub_add_sub_cancel y x a, Scale.res_add (by trop) (by trop),mul_add]
      exact le_of_eq (by ring))
    (fun x y i j k => by
      unfold Scale.res'
      rw [fix (i.trans j.le) k,fix i (j.le.trans k)]
      linarith [step x y i j k])
  unfold Scale.res' at h
  rwa [fix hab le_rfl,fix le_rfl hab,sub_nonneg] at h

namespace Span
variable {z : Plates true} [Rooted z] (b : Span z)
variable {s t p k} (h : z.Pairing s t p k)
include h

/-- Integrate thickness increments for relative lens length. -/
theorem low_slope :
    b.amount * z.G.res ((s.t * p.log) * (t.mu / t.b)) ≤ b.angle s t p := by
  have sl := h.low
  have tl := h.high
  have hp := h.has
  let a := min s.t (z.n : ℝˢ)⁻¹
  have ax : 0 < a ∧ a ≤ s.t ∧ z.G.res (s.t-a) = z.G.res s.t := by
    refine ⟨?_, ?_, Scale.res_eq ?_⟩ <;> unfold a <;> trop
  let g (x : ℝˢ) := Slot.mk s.I (max a x) (lt_max_of_lt_left ax.1) s.b_le
  have gi x : (g x).I = s.I := by simp [g]
  have gt {x} (i : a ≤ x) : (g x).t = x := by simp [g,i]
  have ge : g s.t = s := Slot.ext (gi _) (gt ax.2.1)
  have gl : Monotone g := by
    intro x y le
    rw [Slot.le_def, HB.subset,gi,gi]
    unfold g; rw [Slot.t_mk,Slot.t_mk]
    exact ⟨⟨le_rfl,le_rfl⟩, max_le_max le_rfl le⟩
  have pair {x} (i : x ≤ s.t) : z.Pairing (g x) t p k :=
    ⟨sl.mono ((gl i).trans ge.le), tl,hp,h.pos,
     by unfold Slot.a; rw [gi]; exact h.left,
     by unfold Slot.b; rw [gi]; exact h.right⟩
  let d := p.log * (t.mu / t.b)
  let c := t.ell * p.log / t.b
  have md : z.G.Mod d := by unfold d; trop
  have mc : z.G.Mod c := by unfold c; trop
  have w := slope_interval (by trop) (by trop) ax.2.1
    (fun x => b.angle (g x) t p) (b.amount * z.G.res d) (b.amount * z.G.res c)
    (fun x y i j l => by
      apply le_trans _ (b.layer_gap (pair l) (gl j.le)
        ((gi x).trans (gi y).symm) (pair (j.le.trans l)))
      apply le_of_eq
      rw [gt i,gt (i.trans j.le),mul_assoc,mul_assoc b.amount,mul_assoc b.amount,← mul_sub]
      congr 1
      rw [← Scale.res_mul md (by trop),← Scale.res_mul mc (by trop),
        ← Scale.res_sub (by trop) (by trop),
        ← Scale.res_mul (by trop) (by trop)]
      congr 1
      unfold d c Slot.mu; ring)
  rw [ax.2.2,ge,mul_assoc,← Scale.res_mul md (by trop)] at w
  rw [show s.t*p.log*(t.mu/t.b)=d*s.t by unfold d; ring]
  exact le_trans w (sub_le_self _ (sub_nonneg.mpr
    (Obj.Sub.leak_mono_left (z.knot_mono b.le ..) _)))

end Span

end OAI.NumberTheory.RankCircuits.Square
