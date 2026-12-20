module
public import OAI.NumberTheory.EllipticRank.Rebase.Joint

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Plates
variable (z : Plates true) [Rooted z]
variable {s t p k} (h : z.Pairing s t p k)
include h

theorem res_lo_ker {r w} (lr : r ≤ s) (lw : w ≤ t) (hr : z.Pairing r w p k) :
    (z.resY s r p .canon).image (z.lo s t p).ker ≤ (z.lo r w p).ker := by
  rw [Hom.image_le]
  intro _ x hx
  rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,
    ← (z.focus_comm h lr lw hr).1,Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s t p k} (h : z.Pairing s t p k)
include u h

theorem res_lo {w} (lw : w ≤ s) (hw : z.Pairing w t p k) :
    (z.resY s w p .canon).image (z.knot U s p .canon ⊓ (z.lo s t p).ker) =
      z.knot U w p .canon ⊓ (z.lo w t p).ker := by
  apply le_antisymm
  · exact le_inf
      ((Hom.image_mono _ inf_le_left).trans (u.res_canon h.low h.has lw).le)
      ((Hom.image_mono _ inf_le_right).trans (z.res_lo_ker h lw le_rfl hw))
  intro _ y hy
  obtain ⟨my,ky⟩ := Sub.mem_inf.mp hy
  let x := (w.t+t.t)*p.log
  have hx : z.Slim x := by unfold x; trop [hw.low,hw.high,hw.has]
  have width := z.slim_width hx
  have i : y.pair 0 ∈ₕ ((z.ey w p x).pair (z.ey t p x)).image (z.bind U p x) := by
    apply Hom.image_mono _ (u.arc h.has hx w.a_pos w.b)
    rw [u.joint hw rfl]
    simp [my,Hom.mem_ker.mp ky]
  obtain ⟨a,ma,e⟩ := Hom.mem_image.mp i
  have et : z.ey t p x a = 0 := by simpa using congrArg El.snd e
  refine Hom.mem_image.mpr ⟨_,Sub.mem_inf.mpr
    ⟨u.ey h.low h.has width (Hom.mem_image_of_mem _ ma),?_⟩,?_⟩
  · rw [Hom.mem_ker,← Hom.comp_apply,z.lo_ey h width, Hom.comp_apply,et,Hom.apply_zero]
  rw [← Hom.comp_apply,z.resY_ey h.low lw h.has width]
  simpa using congrArg El.fst e

theorem layer {w} (lw : w ≤ s) (hw : z.Pairing w t p k) :
    (z.knot U s p .canon).leak (z.lo s t p).ker -
      (z.knot U w p .canon).leak (z.lo w t p).ker =
    (z.knot U s p .canon ⊓ (z.resY s w p .canon).ker).leak (z.lo s t p).ker := by
  unfold Sub.leak
  rw [← u.res_lo h lw hw, ← u.res_canon h.low h.has lw,
    inf_assoc,inf_comm (z.resY s w p .canon).ker _,← inf_assoc]
  linarith [(z.resY s w p .canon).dim_inf_ker_add_image (z.knot U s p .canon),
    (z.resY s w p .canon).dim_inf_ker_add_image (z.knot U s p .canon ⊓ (z.lo s t p).ker)]

theorem free_layer {w} (lw : w ≤ s) (wi : w.I = s.I) :
    (z.knot U s p .canon ⊓ (z.resY s w p .canon).ker).Free z.B
      (z.mass U * z.G.res ((s.t - w.t) * t.ell)) := by
  have l := h.low
  have lw' := l.mono lw
  rw [← h.bands, show (s.t-w.t) * s.ell = s.mu-w.mu by
    unfold Slot.mu Slot.ell; rw [wi,sub_mul],
    Scale.res_sub (by trop) (by trop),mul_sub]
  apply (u.free_knot l h.has _).kernel
  rw [u.res_canon l h.has lw]
  exact u.free_knot lw' h.has _

end Sync

namespace Span

variable {z : Plates true} [Rooted z] (b : Span z)

/-- Between-cut lens length computed as leak difference modulo low-side kernel. -/
def angle (s t p) := b.spread (z.lo s t p).ker
omit [Rooted z] in
@[legal] theorem legal_angle : Legal b.angle := by unfold angle; legal

variable {s t p k} (h : z.Pairing s t p k)
include h

/-- Lens-length increment: on thin low-side layers the roll prefix
is detected. -/
theorem layer_gap {w} (lw : w ≤ s) (wi : w.I = s.I)
    (hw : z.Pairing w t p k) :
    b.amount * z.G.res ((t.t - (s.t - w.t)) * p.log / t.b) *
      z.G.res ((s.t - w.t) * t.ell) ≤ b.angle s t p - b.angle w t p := by
  have l := h.low
  have r := h.high
  have hp := h.has
  have lw' := hw.low
  have t0 := ((w.le_def s).mp lw).2
  rw [mul_comm b.amount,mul_assoc,amount, sub_mul (z.mass _)]
  unfold angle spread
  rw [sub_sub_sub_comm, b.syncU.layer h lw hw, b.syncL.layer h lw hw]
  exact spread_roll (inf_le_inf (z.knot_mono b.le ..) le_rfl) (z.free_Y_mass l hp z.valid_canon)
    (b.syncL.free_layer h lw wi) (b.syncU.free_layer h lw wi)
    (mul_le_mul_of_nonneg_right (z.mass_mono b.le) (by rtrop))
    (by unfold Params.B; rtrop)
    ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (z.lo_ker_layer h lw wi))

end Span

end OAI.NumberTheory.RankCircuits.Square
