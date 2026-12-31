module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
public import OAI.NumberTheory.Langlands.Negative
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CenterTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Pool.Fill
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Archive rescaling

To move through a global degree rescaling just apply `lMap` (local action)
on a shelf with rescaled indices. This gives exact transport of controlled
imprints on lattices, and paint on the request parameter domain, as well
as the `Resizes` relation on generators (every target generator lifted
from a source generator).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Arith Arith.Place Filter
open scoped Ac Topology

variable {R : Arith} {c d : PosReal}

section Shadow

variable (v : R.Place)

-- As in TwistShow.
private theorem unit_inv (A : R.Bundle) :
    A.map (A.shift v 0) (v.shiftUnit A.obj).inv = aid _ := by
  change A.map (A.shift v 0) ((tRUnit _).inv ≫ₐ aid _ ⊗ₐ v.lineUnit.inv) = _
  unfold Bundle.shift
  rw [Bundle.map_to_reframe, A.map_seq (A.tensor R.unit), Bundle.map_tensor,
    v.map_lineUnit_inv, Bundle.map_aid, A.map_tRUnit_inv]
  erw [tMap_aid, Mor.seq_aid, IsoA.inv_hom]

private theorem grow_tail (A : R.Bundle) (t : ℝ) (X : Sb (v.reduce (-t) 0 A.obj)) :
    (v.grow _ _ A X).form ≤ A.form ∧
    A.shadow (v.grow _ _ A X).form = (v.cutTail t A.obj).pull X := by
  have h := v.grow_upper _ _ A X
  rw [Lat.scalarLat_eq, BT.shift_zero] at h
  refine ⟨h, ?_⟩
  have k := A.push_shadow h (A.shift v 0) (.refl _) _ (unit_inv v A)
  erw [Form.reframe_refl, ← Lat.part, v.part_grow] at k
  erw [cutTail, Mor.seq_pull, ← k, (v.shiftUnit A.obj).inv_monic.pull_push]

private theorem shadow_scale (c : PosReal) (A : R.Bundle) {L : Form A.gen} (h : L ≤ A.form) :
    (A.scale c).shadow (L.scale c) = A.shadow L := by
  rw [← A.range_fromForm h]
  have k := ((A.scale c).shadow_reframe (L.rep.scale c) (.refl _) (A.fromForm h)
    (A.map_fromForm h)).2
  erw [Form.reframe_refl, Bundle.form_scale, Form.form_rep] at k
  exact k

end Shadow

variable {v : R.Place} {w : (R.scale c).Place} (s : v.Scales w d)

set_option backward.isDefEq.respectTransparency.types false in
private theorem tail_scale {t t' : ℝ} (e : d*t = t') (A : R.Bundle)
    (X : Sb (v.reduce (-t) 0 A.obj)) :
    s.lat (v.grow _ _ A X) =
      w.grow _ _ (A.scale c) ((s.tailId e A.obj).hom.push X) := by
  obtain ⟨h,k⟩ := grow_tail v A t X
  obtain ⟨h',k'⟩ := grow_tail w (A.scale c) t' ((s.tailId e A.obj).hom.push X)
  apply Lat.ext
  have g : ((v.grow _ _ A X).form.scale c) ≤ (A.scale c).form := (Form.scale_le_scale _ _ _).mpr h
  change (v.grow _ _ A X).form.scale c = _
  erw [le_antisymm_iff, ← (A.scale c).shadow_le_shadow g h',
    ← (A.scale c).shadow_le_shadow h' g, ← le_antisymm_iff, shadow_scale c A h, k, k']
  erw [← s.cut_tailId e, (v.cutTail t A.obj).seq_pull, (s.tailId e A.obj).hom_monic.pull_push]

theorem stamp_scale [v.Central] [w.Central] {t t' : ℝ} (e : d*t = t')
    {A B : R.Bundle} {F : v.Lhom A B} (h : v.HasBound F t) :
    s.lat (v.stamp A B F t) =
      w.stamp (A.scale c) (B.scale c) (s.lMap F) t' := by
  subst t'
  have k := s.hasBound_lMap h
  erw [stamp, dite_eq_left h, stamp, dite_eq_left k]
  change s.lat (BT.shift (v.grow _ _ B (h.costImage (2*t))) t) =
    BT.shift (w.grow _ _ (B.scale c) (k.costImage (2*(d*t)))) (d*t)
  have e' : d * (2*t) = 2*(d*t) := mul_left_comm ..
  rw [s.lat_shift, tail_scale s e', s.costImage_lMap h rfl k]

private theorem lat_rdist (A : R.Bundle) (x y : v.Lat A) :
    rdist (s.lat x) (s.lat y) = d * rdist x y := by
  have k (z : v.Lat A) : rk (s.lat z) = d * rk z := by
    rw [Lat.rank_eq, Lat.rank_eq]
    change ((z.form.scale c).deg - _) / _ = _
    rw [Form.scale_deg, Bundle.scale_deg, ← mul_sub, ← mul_div_assoc,
      div_eq_div_iff w.weight_pos.ne' v.weight_pos.ne', mul_right_comm, ← s.weight]
    ring
  rw [rdist, rdist, gap, gap, gap, gap, ← OrderIso.map_inf, ← OrderIso.map_inf, k, k, k, k]
  ring

private theorem scaleNeutral (c : PosReal) (A : R.Bundle) (h : A.Neutral) :
    (A.scale c).Neutral where
  deg := by rw [Bundle.scale_deg, h.deg, mul_zero]
  nonpos X := by
    refine iSup_le fun U => iSup_le fun k => ?_
    have g : (R.deg U.obj : EReal) ≤ 0 := by
      apply le_trans _ (h.nonpos X)
      unfold Bundle.d
      exact le_iSup₂_of_le U k le_rfl
    change ((c * R.deg U.obj : ℝ) : EReal) ≤ 0
    have g' : R.deg U.obj ≤ 0 := by exact_mod_cast g
    exact_mod_cast mul_nonpos_of_nonneg_of_nonpos c.prop.le g'

private theorem amount (d a : PosReal) (t : ℝ) :
    d * ((a/d : PosReal) * t) = a * t := by
  change (d : ℝ) * (((a : ℝ) / d) * t) = _
  rw [← mul_assoc, mul_div_cancel₀ _ d.prop.ne']

variable {p : ℕ} [Fact p.Prime]

namespace ReelCase

def scaleCase (s : v.Scales w d) (f : ReelCase p v) : ReelCase p w :=
  letI := f.central
  letI := s.central
  ⟨fun a => (f.shelf (a/d)).after s.onL⟩

variable {f : ReelCase p v} (h : f.Valid)
include h

lemma Valid.scaleCase : (f.scaleCase s).Valid := by
  let := f.central
  let := s.central
  refine ⟨⟨fun a => (h.law.law _).after s.onL, fun a => h.law.rank_eq _, ?_⟩,
    fun a X => scaleNeutral c _ (h.neutral _ X)⟩
  intro a X Y M t k b
  rw [← amount d a t]
  exact s.hasBound_lMap (h.law.cost_bound _ k b)

lemma Valid.imprint_scale (a : PosReal) {X Y} (F : Twist p X Y) (t : ℝ)
    (k : F.Good) (b : F.Bound t) :
    s.lat (f.imprint (a/d) F t) = (f.scaleCase s).imprint a F t :=
  letI := f.central
  letI := s.central
  stamp_scale s (amount d a t) (h.law.cost_bound _ k.small b.hom)

end ReelCase

def Request.shrink (d : PosReal) (r : Request p) : Request p :=
  { r with a := r.a/d }

lemma Request.Good.shrink {r : Request p} {S : StudyOf p} {U : Region p}
    (h : r.Good S U) (d : PosReal) : (r.shrink d).Good S U :=
  ⟨h.info, h.rank_pos⟩

variable [LMS.RevalueAPI.{0}] [PaintAPI]

namespace ReelCase.Valid

variable [R.Complete] {f : ReelCase p v} (h : f.Valid)
  {r : Request p} (k : r.f.Clean) (pos : 0 < r.block.rank)
  {x : r.f.Space} (hx : x ∈ r.f.valid)
include h k pos hx

theorem tendsto_dry :
    Tendsto (f.dry r) (r.f.fromBlue x) (𝓝 (f.paint r x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,u⟩ := PaintAPI.uniform (r := r) k pos _ (half_pos hε)
  filter_upwards [Pool.fromBlue_both hδ] with y hy
  rw [← (PaintAPI.facts h k pos).paint_eq hy.1]
  exact ((u h).paint (k.subset hy.1) hx hy.2).le.trans_lt (half_lt_self hε)

theorem paint_scale [(R.scale c).Complete] :
    s.lat (f.paint (r.shrink d) x) = (f.scaleCase s).paint r x := by
  have := k.neBot hx
  let t := f.paint (r.shrink d) x
  have m : Tendsto (fun y => rdist t (f.dry (r.shrink d) y)) (r.f.fromBlue x) (𝓝 (rdist t t)) :=
    BTMetric.continuous_rdist.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (h.tendsto_dry (r := r.shrink d) k pos hx))
  let z : w.Lat ((f.scaleCase s).base r) := s.lat t
  change z = _
  apply rdist_eq_zero.mp
  apply tendsto_nhds_unique (f := fun y => rdist z ((f.scaleCase s).dry r y))
    (l := r.f.fromBlue x)
  · exact BTMetric.continuous_rdist.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds ((h.scaleCase s).tendsto_dry k pos hx))
  · have m' := m.const_mul (d : ℝ)
    rw [rdist_self, mul_zero] at m'
    apply m'.congr'
    filter_upwards [Pool.fromBlue_mem] with y hy
    have e : s.lat (f.dry (r.shrink d) y) = (f.scaleCase s).dry r y :=
      h.imprint_scale s r.a _ _ (Request.good_frame k hy) (Request.bound_frame k hy)
    exact ((congrArg (rdist (s.lat t)) e.symm).trans (lat_rdist s ..)).symm

end ReelCase.Valid

namespace Archive

variable {B : Base}

/-- Scale all the literal payloads using `lMap` on arrows. -/
def scale (c : PosReal) (b : Archive B) : Archive (B.scale c) :=
  fun p => (b p).scaleCase ((B.prime p).scales_scale c)

omit [LMS.RevalueAPI.{0}] [PaintAPI] in
theorem Valid.scale {b : Archive B} (h : b.Valid) (c : PosReal) : (b.scale c).Valid :=
  fun p => (h p).scaleCase _

theorem Valid.resizes [B.R.Complete] {b : Archive B}
    (h : b.Valid) (c : PosReal) [(B.scale c).R.Complete] :
    Marking.Resizes B c b.marking (b.scale c).marking := by
  rintro p e e' len S U _ D _ ⟨_, k, rfl⟩
  cases k with
  | @of_request r hr pos =>
    let g := b p
    let u := r.shrink c
    have hu := hr.shrink c
    have pos₀ := (h p).rank_pos hu
    refine ⟨g.row u pos₀, g.trace u pos₀ e, Marking.le_hull b.marking p e S U _
      ⟨_, .of_request hu pos₀, rfl⟩, .refl _, fun z hz => ?_⟩
    apply (LMS.act_refl ..).trans
    let s := (B.prime p).scales_scale c
    refine (s.resizeEval_pt (A := g.row u pos₀) e e' len (g.stroke u z)).trans ?_
    have : (B.R.scale c).Complete := inferInstanceAs ((B.scale c).R.Complete)
    exact congrArg (fun y => (b.scale c p).pt r pos e' y)
      ((h p).paint_scale s hr.info.toClean hr.rank_pos (hr.info.valid hz))

end Archive
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
