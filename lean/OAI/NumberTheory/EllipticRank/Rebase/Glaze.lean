module
public import OAI.NumberTheory.EllipticRank.Rebase.Slope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Span
variable {z : Plates true} [Rooted z] (b : Span z)
variable {s t p k} (h : z.Pairing s t p k)
include h

/-- Sharp lower bound for between-cut lens length by radial refinement. -/
theorem angle_bound : b.amount * z.G.res (s.t * t.nu * p.log) ≤ b.angle s t p := by
  have sl := h.low
  have tl := h.high
  have hp := h.has
  let d := p.num ^ k
  have pos : 0 < d := by
    have i := p.num_pos
    unfold d; standardize with i; positivity
  let f (m : Slot) := s.trim (m.a / d) (m.b / d)
  have a : t.a / d = s.a := (div_eq_iff pos.ne').mpr (h.left.trans (mul_comm ..))
  have c : t.b / d = s.b := (div_eq_iff pos.ne').mpr (h.right.trans (mul_comm ..))
  have ft : f t = s := by unfold f; rw [a,c,(Slot.Carve.refl s).trim_eq_self]
  have wt (m) : (f m).t = s.t := s.trim_t ..
  have ends {m : Slot} (i : m.Carve t) : (f m).a = m.a / d ∧ (f m).b = m.b / d := by
    have l := div_lt_div_of_pos_right m.lt pos
    exact Slot.Cell.trim
      ⟨a ▸ div_le_div_of_nonneg_right i.1 pos.le,l.le,c ▸ div_le_div_of_nonneg_right i.2.1 pos.le⟩ l
  have pair {m} (i : Slot.Carve m t) : z.Pairing (f m) m p k := by
    refine ⟨sl.mono (s.trim_le ..),tl.mono i.le,hp,h.pos,?_,?_⟩
    · rw [(ends i).1]; exact (mul_div_cancel₀ _ pos.ne').symm
    · rw [(ends i).2]; exact (mul_div_cancel₀ _ pos.ne').symm
  rw [show s.t*t.nu*p.log=s.t*p.log*t.nu by ring,Scale.res_mul (by trop) (by trop),← mul_assoc]
  conv_rhs => rw [← ft]
  refine Slot.tighten (by trop) (fun m => b.angle (f m) m p) (mul_nonneg b.amount_nonneg (by rtrop))
    ?_ ?_
  · intro m l r i j
    have il := j.left.then_sub i
    have ir := j.right.then_sub i
    have g : (f m).SplitCell (f l) (f r) := by
      unfold Slot.SplitCell
      rw [wt,wt,wt,(ends i).1,(ends i).2,(ends il).1,(ends il).2,(ends ir).1,(ends ir).2,
        j.1,j.2.1,j.2.2.1]
      simp
    exact b.split_spread (pair i).low hp z.valid_canon g
      (z.res_lo_ker (pair i) g.left.le j.left.le (pair il))
      (z.res_lo_ker (pair i) g.right.le j.right.le (pair ir))
  intro m i
  have v := b.low_slope (pair i)
  rwa [wt,Scale.res_mul (by trop) (by trop),← mul_assoc] at v

end Span

namespace Plates
variable (z : Plates true)

/-- Lens binding. -/
def glaze (U s t p) := (z.lo s t p).image (z.knot U s p .canon)

@[legal] theorem legal_glaze : Legal z.glaze := by unfold glaze; legal

theorem glaze_mono {U V} (i : U ≤ V) (s t p) :
    z.glaze U s t p ≤ z.glaze V s t p :=
  Hom.image_mono _ (z.knot_mono i ..)

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s t p k} (h : z.Pairing s t p k)
include u h

theorem hi : (z.hi s t p).image (z.knot U t p .canon) = z.glaze U s t p := by
  have l := h.low
  have r := h.high
  have hp := h.has
  have w := z.wide_floor.width
  rw [Plates.glaze,← u.ey_eq l hp w (by trop),← u.ey_eq r hp w (by trop),
    ← Hom.image_comp,← Hom.image_comp,z.lo_ey h w]

/-- Lens binding length by saturation of `angle_bound` across intervals. -/
theorem dim_glaze :
    (z.glaze U s t p).dim = z.mass U * z.G.res (s.t * t.nu * p.log) := by
  rw [← Obj.Sub.leak_bot,Plates.glaze,Hom.leak_image,Hom.preimage_bot]
  refine u.exact_if_spread _ ?_ (fun b => b.angle_bound h)
  rw [Hom.ker,← Hom.leak_image,Obj.Sub.leak_bot,Hom.image_top,(z.lo_surj h).range,
    Obj.Sub.dim_top,z.dim_Lens_mass h]

end Sync

end OAI.NumberTheory.RankCircuits.Square
