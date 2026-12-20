module
public import OAI.NumberTheory.EllipticRank.Rebase.Spread
public import OAI.NumberTheory.RankCircuits.HX.BarSaturation
public import OAI.NumberTheory.RankCircuits.HX.BarProduct

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj VF

section
variable {G : Scale} {κ : Sig G} {C : HX G κ} [C.Rolls]
variable {X Y : C.Obj} {U D : X.Sub} {V : Y.Sub} {B k m : G.R}

theorem free_projected {p : X ⟶ₕ X} (h : p.Projector)
    (fu : U.Free B k) (i : p.image U ≤ U) (d : (p.image U).dim = B*m) :
    (p.image U).Free B m := by
  have e : U = p.image U ⊔ (Hom.id X - p).image U := by
    refine le_antisymm (h.le_sup_compl U) (sup_le i ?_)
    rw [Hom.image_le]; intro _ x hx
    rw [Hom.mem_preimage,Hom.sub_apply,Hom.id_apply]
    exact U.sub_mem hx (i (p.mem_image_of_mem hx))
  rw [e] at fu
  exact Sub.free_of_summand fu (h.inf_compl ..) d

theorem sub_saturation (f : X ⟶ₕ Y)
    (fd : D.Free B k) (fy : Y.Free B k)
    (fu : U.Free B m) (fv : V.Free B m) (ud : U ≤ D)
    {c} (cb : c < B) (j : Y.rollIm c ≤ f.image D)
    (i : f.image U ≤ V) :
    f.image U = V ⊓ f.image D := by
  have h : D.inc.image (D.inc.preimage U) = U := by
    rw [Hom.image_preimage,D.inc_range]; simp [inf_eq_right.mpr ud]
  have g : (f.comp D.inc).range = f.image D := by
    rw [Hom.range,Hom.image_comp,Hom.image_top,D.inc_range]
  rw [← h] at fu i ⊢
  rw [← Hom.image_comp] at i ⊢
  rw [← g] at j ⊢
  exact Hom.saturation (Sub.free_obj.mpr fd) fy
    ((Sub.free_image_iff D.inc_injective).mp fu) fv cb j i

end

namespace Params.Pairing
variable {z : Params} {s t p k} (h : z.Pairing s t p k)
include h

theorem ratioBands : t.b/t.a = s.b/s.a := by
  have p0 : 0 < p.num ^ k := by
    have i := p.num_pos
    standardize with i; positivity
  rw [h.left,h.right,mul_div_mul_left _ _ p0.ne']

theorem bands : s.ell = t.ell := by
  have w (s : Slot) : s.ell = hlog (s.b/s.a) := by standardize; rfl
  rw [w,w,h.ratioBands]

end Params.Pairing

namespace Plates
variable (z : Plates true) [Rooted z]
variable {s t p k} (h : z.Pairing s t p k)
include h

theorem half_joint :
    ((z.Y s p .canon) ×ₕ (z.Y t p .canon)).rollIm (z.B/2) ≤
      ((z.lo s t p).copair (-(z.hi s t p))).ker := by
  have l := h.low
  have r := h.high
  have hp := h.has
  have nil : (z.Lens s t p).rollIm (z.B/2) = ⊥ := by
    rw [rollIm, ← (z.lo_surj h).range, ← Hom.image_rollIm]
    apply bot_unique
    rw [Hom.image_le]
    refine le_trans ?_ (z.le_lo_ker h)
    exact Sub.roll_anti _ (by unfold Params.B; rtrop)
  rw [Hom.ker,← Hom.image_le,Hom.image_rollIm]
  exact le_trans (Sub.roll_le_rollIm ..) nil.le

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
include u

theorem arc_free {x p a b} (hp : z.Has p) (hx : z.Slim x) (r : SliceOK p a b) :
    ((z.arc p x a b).image (z.bind U p x)).Free z.B
      (z.mass U * z.G.res (x * share p a b)) := by
  have w := z.slim_width hx
  refine free_projected ((z.arc_on hp w r.1).proj b)
    (u.free_bind hp w) (u.arc hp hx r.1 b) ?_
  rw [← Plates.heat,u.heat_eq hp hx r,
    Scale.res_mul (by trop) (r.share_mod _)]
  ring

variable {s t p k} (h : z.Pairing s t p k)
include h

/-- Joint image on binding: all pairs in bindings matching over lens. -/
theorem joint {x} (e : (s.t + t.t) * p.log = x) :
    ((z.ey s p x).pair (z.ey t p x)).image
        ((z.arc p x s.a s.b).image (z.bind U p x)) =
      (z.knot U s p .canon).prod (z.knot U t p .canon) ⊓
        ((z.lo s t p).copair (-(z.hi s t p))).ker := by
  have l := h.low
  have r := h.high
  have hp := h.has
  have hx : z.Slim x := by trop
  have w := z.slim_width hx
  have arc := slot_slice p s
  have share_eq (m : z.G.R) : m * z.G.res (x * share p s.a s.b) =
      m * z.G.res s.mu + m * z.G.res t.mu := by
    have same : share p t.a t.b = share p s.a s.b := by unfold share; rw [h.ratioBands]
    rw [← mul_add, ← Scale.res_add (by trop) (by trop),← slot_share p s,← slot_share p t,
      same, ← e, add_mul, add_mul]
  rw [← z.ey_joint h w e]
  refine sub_saturation _ (z.arc_free_mass hp w s.a_pos s.lt.le arc.2.2) ?_
    (u.arc_free hp hx arc) ?_ (Hom.image_le_range ..)
    (half_lt_self z.B_pos) ?_ ?_
  · change Obj.Free _ _ (_ * z.G.res (x * share p s.a s.b))
    rw [share_eq]
    exact Free.prod (z.free_Y_mass l hp z.valid_canon) (z.free_Y_mass r hp z.valid_canon)
  · rw [share_eq]
    exact (u.free_knot l hp _).prod (u.free_knot r hp _)
  · rw [z.ey_joint h w e]; exact z.half_joint h
  apply le_trans (Hom.image_mono _ (u.arc hp hx s.a_pos s.b))
  rw [Hom.image_le]; intro _ y hy
  rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
  simp
  exact ⟨u.ey l hp w (Hom.mem_image_of_mem _ hy),u.ey r hp w (Hom.mem_image_of_mem _ hy)⟩

end Sync

end OAI.NumberTheory.RankCircuits.Square
