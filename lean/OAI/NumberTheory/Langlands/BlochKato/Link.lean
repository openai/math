module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Loft
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Thermal links
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet

namespace Section.Stable

variable {X : Type*} [MetricSpace X] [Zero X] [MulAction Sym X] [CAT0 X]
  {S : Set X} {T : X → X → X} (h : Stable S T)
include h

theorem diag {x y} (hx : x ∈ S) (hy : y ∈ S) (d : Apart x y)
    {a : ℝ} (ha : 0 ≤ a) (ka : a ≤ 1) :
    T (interp x 0 a) (interp 0 y a) = interp x y a := by
  obtain ⟨s,t,hs,ht,i,j,d⟩ := d
  have ii : Supports s (interp x 0 a) := fun g e => by rw [h.interp_sym, h.zero_sym, i g e]
  have jj : Supports t (interp 0 y a) := fun g e => by rw [h.interp_sym, h.zero_sym, j g e]
  have px := h.convex hx h.zero ha ka
  have py := h.convex h.zero hy ha ka
  have z r : Supports r (0 : X) := fun g _ => h.zero_sym g
  have b := h.dist_sq hs ht d hx h.zero h.zero hy i (z _) (z _) j
  rw [h.right hx, h.left hy] at b
  refine eq_interp ha ka ?_ ?_
  · have u := h.dist_sq hs ht d px hx py h.zero ii i jj (z _)
    rw [h.right hx, dist_interp_left _ _ ha ka, dist_interp_left _ _ ha ka] at u
    rw [← sq_le_sq₀ dist_nonneg (by positivity), u, mul_pow a (dist x y), b]
    exact le_of_eq (by ring)
  · have u := h.dist_sq hs ht d px h.zero py hy ii (z _) jj j
    rw [h.left hy, dist_interp_right _ _ ha ka, dist_interp_right _ _ ha ka] at u
    rw [← sq_le_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr ka) dist_nonneg), u,
      mul_pow _ (dist x y), b]
    exact le_of_eq (by ring)

end Section.Stable


open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]


namespace Cart.Loft

open Langlands

variable {C : Cart F} {R : Scope F.Generic F.Model} {P : R.Pool}
  (h : C.Loft R P)
include h

variable {x y : Score2 F.Generic}

/-- All solar points on a ray lie in the small pool. -/
def Fueled (P : R.Pool) (x : Score2 F.Generic) : Prop :=
  ∀ a : ℝ, 0 ≤ a → R.sun (dilate a x) ∈ P.set

theorem apart_sun (d : Apart x y) : Apart (R.sun x) (R.sun y) :=
  let ⟨_,_,hs,ht,i,j,d⟩ := d
  ⟨_,_,hs,ht,i.map _ (fun g => h.beam.ren.sun g x),
    j.map _ (fun g => h.beam.ren.sun g y), d⟩

omit h [Scene F] [Gates F] in
theorem Fueled.now (hx : Fueled P x) : R.sun x ∈ P.set := by
  simpa only [one_dilate] using hx 1 zero_le_one

omit h [Scene F] [Gates F] in
theorem Fueled.dilate_mem (hx : Fueled P x) {a} (ha : 0 ≤ a) : Fueled P (dilate a x) := by
  intro b hb
  rw [dilate_dilate _ hb ha]
  exact hx _ (mul_nonneg hb ha)

theorem fuel_gate (c : Circuit) (hx : Fueled P x) : Fueled P (c • x) := by
  intro a ha
  rw [← (Score2.isometry_smul c).dilate (Score2.smul_zero c), h.beam.gate.sun]
  exact h.pool.gate c (hx _ ha)

variable [Scope.SunAPI]

private theorem half (z : Score2 F.Generic) : interp 0 (R.sun (dilate 2 z)) (1/2) = R.sun z := by
  have r (w : Score2 F.Generic) : dist (R.sun 0) (R.sun w) = dist 0 w := by
    rw [h.valid.sf.sun_zero, dist_comm, h.valid.sf.sun_norm, dist_comm]
  rw [← h.valid.sf.sun_zero, ← map_interp_of_dist_eq h.valid.sf.sun_dist (r _),
    interp_zero_left _ (by norm_num) (by norm_num),
    dilate_dilate _ (by norm_num) (by norm_num)]
  norm_num

variable [Scope.RoomAPI]

omit h [Scope.SunAPI] [Scope.RoomAPI] [Gates F] in
private theorem scale_apart (d : Apart x y) (a : ℝ) : Apart (dilate a x) (dilate a y) :=
  Fam.apart_scale (Fam.apart_scale d.symm _).symm _

theorem sun_add (hx : Fueled P x) (hy : Fueled P y) (d : Apart x y) :
    R.sun (x+y) = P.tensor (R.sun x) (R.sun y) := by
  have d' := scale_apart d 2
  have e := h.unfold.dist_eq h.valid d'
  rw [← Score2.coneAdd_eq, coneAdd, dilate_interp,
    map_interp_of_dist_eq h.valid.sf.sun_dist e,
    ← h.stable.diag (hx 2 zero_le_two) (hy 2 zero_le_two) (h.apart_sun d') (by norm_num) (by norm_num),
    h.half, ← interp_one_sub 0, show (1:ℝ) - 1/2 = 1/2 by norm_num, h.half]

theorem fuel_add (hx : Fueled P x) (hy : Fueled P y) (d : Apart x y) : Fueled P (x+y) := by
  intro a ha
  rw [← Score2.coneAdd_eq, dilate_coneAdd _ _ ha, Score2.coneAdd_eq,
    h.sun_add (hx.dilate_mem ha) (hy.dilate_mem ha) (scale_apart d a)]
  exact h.mem (hx _ ha) (hy _ ha) (h.apart_sun (scale_apart d a))

end Cart.Loft

end OAI.NumberTheory.Langlands.BlochKato
