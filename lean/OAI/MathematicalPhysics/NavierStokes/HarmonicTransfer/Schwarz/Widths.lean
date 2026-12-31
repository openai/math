module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Exchange
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Segment.Frequency
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.PassingToBoostedCoordinates
import OAI.Analysis.AsymptoticField.Ultrametric
public import OAI.Analysis.AsymptoticField.JetScale
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
import OAI.Analysis.AsymptoticField.SmoothSawtooth

/-!
# Station widths and neck geometry at feedback scales

Combined axial widths: cylinder-boosted in the core, end widths far.
We need these for estimates of the low (noncompact) changes. They
agree on the overlap and are stable within the widths, even under
periodic wrapping.

Also elementary bounds for crossing between the two frames, and a
height extension to sample the unit ring anywhere.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

variable [Scale]

open Segment Set Filter
open scoped Topology

section
variable {s : Segment} {t x y z : 𝓡}

theorem beats_one (ht : t ∈ s.tile.dom) : 1 ≤ beats s t :=
  (one_le_inv₀ (t_pos ht)).mpr (t_one ht)

theorem run_one (ht : t ∈ s.tile.dom) : 1 ≤ run s t z :=
  (one_le_inv₀ (z_pos ht)).mpr (z_one ht)

theorem run_le (ht : t ∈ s.tile.dom) : run s t z ≤ buffer :=
  (inv_anti₀ (by tfast) (z_lo ht)).trans (by tfast)

theorem wind_run (ht : t ∈ s.tile.dom) : ‖U‖ * beats s t ≤ run s t z := by
  simpa only [beats, run, div_eq_mul_inv, one_mul] using
    (div_le_div_iff₀ (t_pos ht) (z_pos ht)).mpr
      ((z_boost (z := z) ht).trans (one_mul _).ge)

theorem drift (ht : t ∈ s.tile.dom) : ‖U * t‖ ≤ buffer := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (Segment.norm_le ht) (norm_nonneg _)).trans (by tfast)

private theorem small : scalePowerNorm (-0.65) ≤ buffer := by tfast

theorem run_shape (ht : t ∈ s.tile.dom) :
    Neck.Shape (beats s t) (run s t z) yaw :=
  ⟨zero_le_one.trans (beats_one ht), zero_lt_one.trans_le (run_one ht),
    by tfast, (run_le ht).trans (by tfast), wind_run ht⟩

theorem yaw_shape : Neck.Shape yaw yaw yaw := by constructor <;> tfast

variable [EmissionCurve]

theorem stride_core (hx : Core x) : stride s t x = run s t (boost t x) := ite_eq_left hx

theorem stride_one (ht : t ∈ s.tile.dom) : 1 ≤ stride s t x := by
  unfold stride
  split
  · exact run_one ht
  · exact (one_le_inv₀ (far_pos ht)).mpr far_one

theorem stride_le (ht : t ∈ s.tile.dom) : stride s t x ≤ buffer := by
  unfold stride
  split
  · exact run_le ht
  · exact (far_max ht).trans (by tfast)

theorem arc_cap (ht : t ∈ s.tile.dom) : s.skin.cap ⊆ arc s t x :=
  fun _ h => ⟨⟨le_trans h.1.1 (le_trans (by tfast) (beats_one ht)),
    le_trans h.1.2 (le_trans (by tfast) (stride_one ht))⟩, h.2⟩

/-- Neck support radius for inflation/extension. -/
abbrev shelter := scalePowerNorm 0.115

abbrev Shy (x : 𝓡) := ‖bar x‖ ≤ shelter

theorem shy_core (hx : Core x) : Shy x := le_trans hx (by tfast)

private theorem zone_adj (r : 𝓡 → Prop) (hr : Broad (fun v => r (bar v)))
    (hy : ‖bar (y - x)‖ ≤ buffer) : r (bar x) ↔ r (bar y) := by
  have he : bar (bar (y - x) + x) = bar y := by rw [bar, cbar_cbar_add, sub_add_cancel]
  rw [← he]
  exact hr.iff (by simpa using hy)

theorem core_adj (hy : ‖bar (y - x)‖ ≤ buffer) : Core x ↔ Core y :=
  zone_adj (fun v => ‖v‖ ≤ scalePowerNorm 0.105) broad_core hy

theorem far_adj (hy : ‖bar (y - x)‖ ≤ buffer) : Far x ↔ Far y :=
  zone_adj (fun v => scalePowerNorm 0.097 ≤ ‖v‖) broad_far hy

variable [Params] [EmissionCurve.Props]

theorem boost_locate (ht : t ∈ s.tile.dom) (hz : ‖z‖ ≤ scalePowerNorm 0.105) :
    boost t (locate t z) = z := by
  rw [boost, locate, EmissionCurve.z_unz, sub_add_cancel]
  exact um_sub_lt (hz.trans_lt (by tfast)) ((drift ht).trans_lt (by tfast))

theorem locate_le (ht : t ∈ s.tile.dom) {R} (hr : buffer ≤ R) (hz : ‖z‖ ≤ R) :
    ‖bar (locate t z)‖ ≤ R :=
  (norm_cbar_le ..).trans
    (um_transfer (um_sub hz ((drift ht).trans hr)) (EmissionCurve.unz_small _).norm (small.trans hr))

theorem locate_core (ht : t ∈ s.tile.dom) (hz : ‖z‖ ≤ scalePowerNorm 0.105) : Core (locate t z) :=
  locate_le ht (by tfast) hz

theorem boost_sub (ht : t ∈ s.tile.dom) (hx : Shy x) :
    ‖boost t x - bar x‖ ≤ buffer := by
  rw [boost, add_sub_right_comm, ← EmissionCurve.z_bar x]
  exact um_add ((EmissionCurve.neck_z (hx.trans (by tfast))).norm.trans small) (drift ht)

theorem boost_le (ht : t ∈ s.tile.dom) (hx : Core x) {R} (hr : buffer ≤ R)
    (hle : ‖bar x‖ ≤ R) : ‖boost t x‖ ≤ R :=
  um_transfer hle (boost_sub ht (shy_core hx)) hr

theorem locate_boost (hx : Core x) : locate t (boost t x) = bar x := by
  rw [locate, boost, add_sub_cancel_right, hx.unz]

theorem stride_far (ht : t ∈ s.tile.dom) (hx : Far x) : stride s t x = (s.farFreq t x)⁻¹ := by
  unfold stride
  split
  next h => rw [far_eq ⟨h, hx⟩ (boost_sub ht (shy_core h))]
  · rfl

theorem arc_far (ht : t ∈ s.tile.dom) (hx : Far x) (a : 𝓡) :
    arc s t x = s.farDirs ((t, x), a) := by
  rw [arc, stride_far ht hx]
  exact Set.ext fun _ => and_assoc

/-! ## Widths under inverse boost -/

/-- At a cylinder face point: unboosted meridian coordinate. -/
def point (x : Face) := locate x.1.1 x.1.2

theorem regular_point : Regular point :=
  EmissionCurve.regular_unz.after
    (RegularOn.id.fst.snd.sub ((RegularOn.const _).mul RegularOn.id.fst.fst))

theorem point_jet {T X A} (d : Neck.Shape T X A) (x) :
    PositiveOrderJetBound (Neck.box T X A) point x (Neck.steps X) :=
  let i := d.id x
  let z := ((i.fst.snd.toOffset d.pos.le).sub ((i.fst.fst.toOffset d.t_nonneg).const_mul U))
    |>.mono (max_le le_rfl d.boost)
  (((Neck.unz_steps d.pos d.small _).toOffset d.pos.le).comp_ball z).toMap

/-! ## Width stability with wrapping -/

variable [FarApart]

theorem stride_far_adj (ht : t ∈ s.tile.dom) (hx : Far x) (hy : ‖bar (y - x)‖ ≤ buffer) :
    stride s t y = stride s t x := by
  rw [stride_far ht ((far_adj hy).mp hx), stride_far ht hx]
  have h : Valley x ∧ bar x < 0 ↔ Valley y ∧ bar y < 0 :=
    zone_adj (fun v => (‖v‖ ≤ scalePowerNorm 0.105 ∧ scalePowerNorm 0.097 ≤ ‖v‖) ∧
      v < 0) broad_shaded hy
  classical
  exact congrArg Inv.inv (if_congr Iff.rfl rfl (if_congr h.symm rfl rfl))

theorem stride_adj (ht : t ∈ s.tile.dom) (hy : ‖bar (y - x)‖ ≤ stride s t x) :
    stride s t y = stride s t x := by
  have hb := hy.trans (stride_le ht)
  rcases mid_or_ends x with hx | hx
  · rw [stride_core hx.core] at hy
    rw [stride_core ((core_adj hb).mp hx.core), stride_core hx.core]
    refine congrArg Inv.inv (z_shift ht (by simpa using (zero_le_one.trans (beats_one ht))) ?_)
    rw [boost, boost, add_sub_add_right_eq_sub]
    rw [← EmissionCurve.Track.chord_cbar] at hy
    exact (norm_snd_le (EmissionCurve.pos y - EmissionCurve.pos x)).trans hy
  · exact stride_far_adj ht hx.far hb

end

variable {s : Segment}
variable [EmissionCurve] [Params] [EmissionCurve.Props] [FarApart]

/-!
## Sampling through the eye

Pull sky fields to skin fields on the unit ring, in cylindrical
coordinates. Use a regular extension (`view`) of those sampling
locations as the core geometry holds only locally.

`Neck.Shape` records box widths preserved by the coordinate change,
with height width always the standard one.
-/

namespace Eye
open Neck

def view (x : Face) : Face × 𝓡 :=
  (((x.1.1, point x), x.2), -shift (point x))

omit [FarApart] in
theorem reg : Regular view :=
  ((RegularOn.id.fst.fst.prod regular_point).prod RegularOn.id.snd).prod
    (regular_shift.after regular_point).neg

variable {p : Face}

theorem mem (hp : p ∈ s.skin.dom) : view p ∈ s.skin.sky.dom :=
  ⟨s.skin_mem.mpr hp.1.1, ((shift_jet _).neg.norm).trans_lt (by tfast)⟩

/-- Preserves any widths obeying the neck constraints. -/
theorem window {T X A : ℝ} (d : Neck.Shape T X A) (p) :
    PositiveOrderJetBound (box T X A) view p (box T X A ×ˢ Column.heightTile.cap) :=
  let i := d.id p
  let u := point_jet d p
  let h := ((shift_jet _).comp (u.mono (fun _ h => le_trans h d.small))).neg
  ((i.fst.fst.prod u).prod i.snd).prod (h.map.mono
    fun _ h => lt_of_le_of_lt h (by tfast : scalePowerNorm (-0.65) < Column.reach))

theorem maps (s : Segment) : s.skin.Maps s.skin.sky view :=
  .of_cjetMap (fun _ => mem) (reg.mono (subset_univ _))
    fun p _ => window yaw_shape p

end Eye

section
variable {t z : 𝓡}

omit [FarApart] in
theorem eye_eq_view (hz : Core (locate t z)) (θ) :
    eye t z θ = Eye.view ((t, z), θ) := by
  simp only [Eye.view, point, eye, Neck.shift_eq hz, neg_sub, ringH]

omit [FarApart] in
theorem eye_germ (hz : Core (locate t z)) (θ) :
    (fun p => eye p.1 p.2 θ) =ᶠ[𝓝 (t, z)] fun p => Eye.view (p, θ) :=
  have c : ContinuousAt (fun p => locate p.1 p.2) (t, z) :=
    (regular_point.after (RegularOn.id.prod (.const (0 : 𝓡)))).continuousOn.continuousAt univ_mem
  (c.eventually (broad_core.isOpen.eventually_mem hz)).mono fun _ h => eye_eq_view h θ

theorem eye_mem (ht : t ∈ s.tile.dom) (hz : ‖z‖ ≤ scalePowerNorm 0.105) (θ) :
    eye t z θ ∈ s.skin.sky.dom := by
  rw [eye_eq_view (locate_core ht hz)]
  exact Eye.mem (s.skin_mem.mpr ht)

theorem eye_jet (ht : t ∈ s.tile.dom) (hz : ‖z‖ ≤ scalePowerNorm 0.105) (θ) :
    PositiveOrderJetBound (s.directions (t, z)) (fun p => eye p.1 p.2 θ) (t, z)
      (arc s t (locate t z) ×ˢ Column.heightTile.cap) := by
  rw [arc, stride_core (locate_core ht hz), boost_locate ht hz]
  refine PositiveOrderJetBound.congr ?_ (eye_germ (locate_core ht hz) θ)
  exact (Eye.window (run_shape ht) _).comp_const_fderiv (f := fun p => (p, θ)) (.inl ..)
    (RegularAt.id.prod (.const θ)) (fun _ => hasFDerivAt_prodMk_left ..)
    (fun _ h => ⟨h, norm_zero.trans_le (by tfast)⟩)

end

namespace Eye

def scan : TrigonometricField s.skin.sky →L[𝓒] TrigonometricField s.skin :=
  TrigonometricField.pull (maps s)

theorem scan_at (f : TrigonometricField s.skin.sky) {x} (hx : x ∈ s.skin.dom) :
    scan f x = f (view x) := TrigonometricField.pull_apply _ _ hx

theorem scan_star (f : TrigonometricField s.skin.sky) : scan (star f) = star (scan f) :=
  TrigonometricField.pull_star _ _

theorem scan_trig {f : TrigonometricField s.skin.sky} (hf : f.Trig (Face.ea, 0)) :
    (scan f).Trig Face.ea :=
  hf.pull _ (by intros; simp [view, point, Face.ea])

theorem scan_eye (f : TrigonometricField s.skin.sky) {x : 𝓡 × 𝓡}
    (hx : x ∈ s.slab.dom) (hc : ‖x.2‖ ≤ scalePowerNorm 0.105) (θ) :
    (fun p => scan f (p, θ)) =ᶠ[𝓝 x] fun p => f (eye p.1 p.2 θ) := by
  filter_upwards [s.slab.isOpen.mem_nhds hx, eye_germ (locate_core hx.1 hc) θ] with y hy e
  rw [scan_at _ ⟨hy, trivial⟩, e]

theorem scan_boost {f : TrigonometricField s.skin.sky} (hf : f.ZPeriodic EmissionCurve.per)
    {t x} (ht : t ∈ s.tile.dom) (hx : Core x) (θ) :
    scan f ((t, boost t x), θ) = f (((t, x), θ), ringH x) := by
  have hr : ringH x ∈ Column.heightTile.dom :=
    hx.offset.trans_lt (by tfast)
  have hm y : (((t, y), θ), ringH x) ∈ s.skin.sky.dom :=
    ⟨s.skin_mem.mpr ht, hr⟩
  have hg : Regular (fun y => f (((t, y), θ), ringH x)) :=
    f.reg.comp ((((RegularOn.const _).prod .id).prod (.const _)).prod (.const _))
      (fun _ _ => hm _)
  rw [scan_at _ (s.skin_mem.mpr ht), view]
  have e : point ((t, boost t x), θ) = bar x := locate_boost hx
  rw [e, periodic_bar Neck.regular_shift.ni Neck.periodic_shift, Neck.shift_eq hx, neg_sub]
  refine periodic_bar hg.ni ?_ _
  intro y
  have e' : (((t, y), θ), ringH x) + EmissionCurve.per • Frame.ez =
      (((t, y + EmissionCurve.per), θ), ringH x) := by
    change _ + _ • ((((0, 1), 0), 0) : Face × 𝓡) = _
    simp
  simpa only [e'] using hf (hm y) (by rw [e']; exact hm _)

end Eye
end HarmonicTransfer.Schwarz

end

end OAI.MathematicalPhysics.NavierStokes
