import OAI.Geometry.Skein.FramedCurve.Arcs

/-!
Measuring the meridian in half-turns gives oriented coordinates on the seam band and its cut-open
complement.
-/

/-!
## A meridian (through-circle)

Parametrize a blank hall by a product of Y and a circle.
-/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function
open scoped _root_.Topology _root_.Manifold ContDiff

open Manifold.Surface in
/-- Product with the circle, oriented circle first. -/
abbrev circleProduct (Y : Manifold.Collars.OrientedManifold 2) :
    Manifold.Collars.OrientedManifold 3 where
  toOpenManifold := Y.toOpenManifold.prod smoothCircle
  orientation := Manifold.Orientation.rightFirst Y.orientation Manifold.Orientation.circleOrientation
  hausdorff := inferInstanceAs (T2Space (Y.X × Circle))
  secondCountable := inferInstanceAs (SecondCountableTopology (Y.X × Circle))

/-- Parametrization by Y times through-circle. -/
structure CircleProduct (Y : Manifold.Collars.OrientedManifold 2)
    (Z : Manifold.Collars.OrientedManifold 3) where
  chart : Manifold.Collars.OrientedEmbedding (circleProduct Y) Z
  onto : Surjective chart.f

namespace CircleProduct
variable {Y : Manifold.Collars.OrientedManifold 2} {Z : Manifold.Collars.OrientedManifold 3}

/-- Literal product coordinates. -/
def refl (Y : Manifold.Collars.OrientedManifold 2) : CircleProduct Y (circleProduct Y) :=
  ⟨.refl _, surjective_id⟩

variable (m : CircleProduct Y Z)
open FramedCurve (spin spin_positive spin_eq spin_bij)

/-- A half-turn coordinate. -/
def periodTwoAngle (x : ℝ) : Circle := spin (x/2)

lemma periodTwoAngle_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation periodTwoAngle :=
  (Manifold.Orientation.positive_real (f := fun x => x/2)
    (by fun_prop) (fun _ => by rw [deriv_div_const,deriv_id'']; norm_num)).comp spin_positive

lemma periodTwoAngle_ct : Continuous periodTwoAngle := by
  unfold periodTwoAngle spin
  fun_prop

lemma periodTwoAngle_add_two (x) : periodTwoAngle (x + 2) = periodTwoAngle x :=
  spin_eq.mpr ⟨1, by norm_num; ring⟩

lemma eq_of_periodTwoAngle {x y : ℝ} (h : |x-y| < 2) (e : periodTwoAngle x = periodTwoAngle y) : x = y := by
  obtain ⟨n, hn⟩ := spin_eq.mp e
  obtain ⟨l, r⟩ := abs_lt.mp h
  have a : -1 < n := by exact_mod_cast show (-1:ℝ) < n by linarith
  have b : n < 1 := by exact_mod_cast show (n:ℝ) < 1 by linarith
  obtain rfl : n = 0 := by omega
  norm_num at hn
  linarith

lemma periodTwoAngle_onto (c : Circle) : ∃ x ∈ Ioc 0 2, periodTwoAngle x = c := by
  obtain ⟨x, ⟨l, r⟩, rfl⟩ := spin_bij.surjOn (mem_univ c)
  refine ⟨x*2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [periodTwoAngle, mul_div_cancel_right₀ _ (by norm_num)]

def unroll (p : Y.X × ℝ) : Z.X := m.chart.f (p.1, periodTwoAngle p.2)

lemma unroll_positive :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withReal Y.orientation)
      Z.orientation m.unroll := by
  rw [Manifold.Orientation.withReal_eq]
  exact ((Manifold.Orientation.PreservesOrientation.identity _).prod periodTwoAngle_positive).comp
    m.chart.preservesOrientation

lemma unroll_add_two (y x) : m.unroll (y, x+2) = m.unroll (y, x) :=
  congrArg (fun t => m.chart.f (y, t)) (periodTwoAngle_add_two x)

lemma eq_of_unroll {y y' x x'} (h : |x - x'| < 2)
    (e : m.unroll (y, x) = m.unroll (y', x')) : y = y' ∧ x = x' := by
  obtain ⟨a, b⟩ := Prod.mk.inj (m.chart.inj e)
  exact ⟨a, eq_of_periodTwoAngle h b⟩

lemma unroll_onto (z : Z.X) : ∃ y, ∃ x ∈ Ioc 0 2, m.unroll (y, x) = z := by
  obtain ⟨⟨y, c⟩, rfl⟩ := m.onto z
  obtain ⟨x, h, rfl⟩ := periodTwoAngle_onto c
  exact ⟨y, x, h, rfl⟩

lemma closed : IsClosedMap m.chart.f :=
  Topology.IsClosedEmbedding.isClosedMap ⟨m.chart.embedding.isEmbedding,
    m.onto.range_eq ▸ isClosed_univ⟩

lemma unroll_closed {s : Set ℝ} (hs : IsCompact s) :
    IsClosed (m.unroll '' (univ ×ˢ s)) := by
  have e : m.unroll '' (univ ×ˢ s) = m.chart.f '' (univ ×ˢ (periodTwoAngle '' s)) := by
    ext
    exact ⟨fun ⟨⟨y, x⟩, h, k⟩ => ⟨(y, periodTwoAngle x), ⟨trivial, x, h.2, rfl⟩, k⟩,
      by rintro ⟨⟨y,c⟩,⟨-,x,h,rfl⟩,rfl⟩; exact ⟨(y,x),⟨trivial,h⟩,rfl⟩⟩
  rw [e]
  exact m.closed _ (isClosed_univ.prod (hs.image periodTwoAngle_ct).isClosed)

/-- Through band, seam at 0. -/
def band : Manifold.Collars.OrientedEmbedding Y.cylinder.inside Z where
  f := fun p => m.unroll (p.1, p.2)
  preservesOrientation := by
    have h := m.unroll_positive
    rw [Manifold.Orientation.withReal_eq] at h
    change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand _) _ _
    rw [Manifold.Orientation.withBand_eq]
    exact ((Manifold.Orientation.PreservesOrientation.identity _).prod
        Manifold.Orientation.positive_band_val).comp h
  inj := by
    rintro ⟨y, x⟩ ⟨y', x'⟩ e
    have r : |x.val - x'.val| < 2 := abs_lt.mpr
      ⟨by linarith [x.2.1, x'.2.2], by linarith [x.2.2, x'.2.1]⟩
    obtain ⟨a, b⟩ := m.eq_of_unroll r e
    exact Prod.ext a (Subtype.ext b)

lemma proper (d : Half) :
    IsClosed (m.band.f '' {p | |p.2.val| ≤ d.val}) := by
  have e : m.band.f '' {p | |p.2.val| ≤ d.val} =
      m.unroll '' (univ ×ˢ Icc (-d.val) d.val) := by
    ext
    constructor
    · rintro ⟨⟨y, x⟩, h, rfl⟩
      exact ⟨(y, x), ⟨trivial, abs_le.mp h⟩, rfl⟩
    · rintro ⟨⟨y, x⟩, ⟨-, l, r⟩, rfl⟩
      have hx : |x| ≤ d.val := abs_le.mpr ⟨l,r⟩
      exact ⟨(y, ⟨x, abs_lt.mp (hx.trans_lt d.2.2)⟩), hx, rfl⟩
  rw [e]
  exact m.unroll_closed isCompact_Icc

/-- Close the open complement (+ side entered first). -/
def join : Manifold.Collars.OrientedEmbedding Y.cylinder.inside Z where
  f := fun p => m.unroll (p.1, 1+p.2.val)
  preservesOrientation := by
    have h := m.unroll_positive
    rw [Manifold.Orientation.withReal_eq] at h
    change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand _) _ _
    rw [Manifold.Orientation.withBand_eq]
    exact ((Manifold.Orientation.PreservesOrientation.identity _).prod
      (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real_add 1))).comp h
  inj := by
    rintro ⟨y, x⟩ ⟨y', x'⟩ e
    have r : |1+x.val - (1+x'.val)| < 2 := abs_lt.mpr
      ⟨by linarith [x.2.1, x'.2.2], by linarith [x.2.2, x'.2.1]⟩
    obtain ⟨a, b⟩ := m.eq_of_unroll r e
    exact Prod.ext a (Subtype.ext (add_left_cancel b))

lemma complement :
    range m.join.f = (range fun y => m.band.f (y, 0))ᶜ := by
  ext z
  constructor
  · rintro ⟨⟨y, x⟩, rfl⟩ ⟨y', h⟩
    have r : |1+x.val-0| < 2 := abs_lt.mpr
      ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
    have := (m.eq_of_unroll r h.symm).2
    linarith [x.2.1]
  · obtain ⟨y, x, ⟨l, r⟩, rfl⟩ := m.unroll_onto z
    intro h
    rcases r.eq_or_lt with rfl|r
    · exact (h ⟨y, (show m.unroll (y, 0) = _ by
        simpa only [zero_add] using (m.unroll_add_two y 0).symm)⟩).elim
    refine ⟨(y, ⟨x-1, by linarith, by linarith⟩), ?_⟩
    change m.unroll (_, 1+(x-1)) = _
    rw [add_sub_cancel]

lemma enter (y : Y.X) (t : OpenUnit) :
    m.join.f (y, ClosedBand.innerLeft t) = m.unroll (y, t.val) := by
  change m.unroll (y, 1+(t.val-1)) = _
  rw [add_sub_cancel]

lemma leave (y : Y.X) (t : OpenUnit) :
    m.join.f (y, ClosedBand.innerRight t) = m.unroll (y, -t.val) := by
  change m.unroll (y, 1+-(t.val-1)) = _
  rw [show 1+-(t.val-1) = -t.val + 2 by ring, m.unroll_add_two]

end CircleProduct

end

end OAI.Geometry.Skein.SeamNormalization
