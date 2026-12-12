import OAI.Geometry.LittleDisks.Strips
import OAI.Geometry.Skein.SeamNormalization.SweepProfiles

/-!
Collar compression creates space for a cylinder while fixing points deep in either side.
-/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

open SeamGrammar Manifold.Gluing Set Function Filter _root_.Topology

/-- The slot compression does not affect points of physical depth ≥ z. -/
def FixedDeep (z : ℝ) (b : Bool) (s : Band → Band) : Prop :=
  ∀ x, z ≤ (deep b x).val → s x = x

namespace FixedDeep

variable {z : ℝ} {b : Bool} {s : Band → Band}

lemma reversal {p : CollarProfile} (h : FixedDeep z b p.bandMap) :
    FixedDeep z (!b) p.reversal.bandMap := by
  intro x hx
  obtain ⟨x, rfl⟩ := Band.reflect.surjective x
  rw [deep_reflect] at hx
  rw [p.bandMap_reversal, h x hx]

end FixedDeep

namespace Depth
variable (d : Depth)

private theorem make_sideProfile :
    ∃ p : CollarProfile, p 1 = 1 - 2*d.val ∧
      ∀ x, x ≤ 1 - (8/3)*d.val → p x = x := by
  let shift := Manifold.Collars.IncreasingDiffeo.translate (-(2*d.val))
  obtain ⟨r, l, h⟩ := Manifold.Collars.IncreasingDiffeo.refl.splice' shift
    (show 1 - (8/3)*d.val < 1 by linarith [d.pos])
    (show _ < shift 1 by
      change 1 - _ < 1 + -(2*_); linarith [d.pos])
  have l' : r (-1) = -1 := l _ (by linarith [d.lt_quarter])
  have h' : r 1 = 1 - 2*d.val := h 1 le_rfl
  exact ⟨⟨r, l'.ge, by rw [h']; linarith [d.pos]⟩, h', l⟩

def sideProfile : Bool → CollarProfile
  | false => d.make_sideProfile.choose
  | true => d.make_sideProfile.choose.reversal

lemma sideProfile_west : d.sideProfile false 1 = 1 - 2*d.val :=
  d.make_sideProfile.choose_spec.1

lemma sideProfile_reverse (b : Bool) :
    (d.sideProfile b).reversal = d.sideProfile (!b) := by
  cases b
  · rfl
  exact CollarProfile.reversal_reversal _

lemma sideProfile_hugs (b) : (d.sideProfile b).FixesEnd b 1 := by
  have w : (d.sideProfile false).FixesEnd false 1 := by
    rw [CollarProfile.fixesEnd_one_iff, endpoint]
    filter_upwards [eventually_le_nhds (show -1 < 1 - (8/3)*d.val by linarith [d.lt_quarter])]
      with x hx using d.make_sideProfile.choose_spec.2 x hx
  cases b
  · exact w
  exact CollarProfile.FixesEnd.reversal w

lemma sideProfile_fixedDeep (b) : FixedDeep d.val b (d.sideProfile b).bandMap := by
  have w : FixedDeep d.val false (d.sideProfile false).bandMap := by
    intro x hx
    rw [deep_false, contractProfile_apply, halfProfile_apply, endpoint] at hx
    exact Subtype.ext (d.make_sideProfile.choose_spec.2 x.val (by linarith))
  cases b
  · exact w
  exact w.reversal

def compression : CollarProfile where
  fn x := d.val*x
  smooth := by fun_prop
  speed := fun _ => by simpa [deriv_const_mul_field] using d.pos
  onto y := ⟨y/d.val, mul_div_cancel₀ _ d.pos.ne'⟩
  low := by linarith [d.lt_one]
  high := by linarith [d.lt_one]

lemma compression_apply (x) : d.compression x = d.val*x := rfl

lemma compression_reverse : d.compression.reversal = d.compression :=
  CollarProfile.ext fun x => by rw [CollarProfile.reversal_apply,d.compression_apply,d.compression_apply]; ring

lemma sideProfile_compression : (halfProfile false * d.sideProfile false).Before d.compression := by
  unfold CollarProfile.Before
  rw [CollarProfile.mul_apply, d.sideProfile_west, halfProfile_apply, endpoint, d.compression_apply]
  exact le_of_eq (by ring)

lemma compression_sideProfile : d.compression.Before (halfProfile true * d.sideProfile true) := by
  have h := d.sideProfile_compression.reversal
  rw [d.compression_reverse, CollarProfile.reversal_mul, reversal_halfProfile,
      d.sideProfile_reverse] at h
  exact h

lemma compression_aperture (x) : contractProfile (d.compression x) = d.bandScale.f x := by
  rw [contractProfile_apply, d.compression_apply]
  change _ = 0 + 3*_ / 4 * x
  ring

private theorem make_insertionProfile :
    ∃ p : CollarProfile, halfProfile false * p = d.compression * leftCup.strip := by
  apply CollarProfile.factor
  · have e : halfProfile false (-1) = -1 := by norm_num [halfProfile_apply,endpoint]
    rw [e]
    exact CollarProfile.low _
  · have u : leftCup.strip 1 ≤ 0 := by
      change leftCup.hi ≤ 0
      rw [LittleDisks.Homothety.hi_eq]
      norm_num [leftCup]
    have e : halfProfile false 1 = d.compression 0 := by rw [halfProfile_apply,endpoint,d.compression_apply]; ring
    rw [CollarProfile.mul_apply, e]
    exact d.compression.mono u

def insertionProfile : Bool → CollarProfile
  | false => d.make_insertionProfile.choose
  | true => d.make_insertionProfile.choose.reversal

lemma hemi_insertionProfile_west :
    halfProfile false * d.insertionProfile false = d.compression * leftCup.strip :=
  d.make_insertionProfile.choose_spec

lemma insertionProfile_reverse (b : Bool) :
    (d.insertionProfile b).reversal = d.insertionProfile (!b) := by
  cases b
  · rfl
  exact CollarProfile.reversal_reversal _

lemma hemi_insertionProfile_east :
    halfProfile true * d.insertionProfile true = d.compression * rightCup.strip := by
  have e : leftCup.strip.reversal = rightCup.strip := by
    apply CollarProfile.ext
    intro x
    change -(-(2/3) + (2/9)*(-x)) = 2/3 + (2/9)*x
    ring
  have h := congrArg CollarProfile.reversal d.hemi_insertionProfile_west
  rw [CollarProfile.reversal_mul, reversal_halfProfile, d.insertionProfile_reverse,
      CollarProfile.reversal_mul, d.compression_reverse, e] at h
  exact h

lemma sideProfile_insertionProfile : (d.sideProfile false).Before (d.insertionProfile false) := by
  apply (halfProfile false).strict.le_iff_le.mp
  rw [← CollarProfile.mul_apply, ← CollarProfile.mul_apply, d.hemi_insertionProfile_west]
  exact d.sideProfile_compression.inset 1 _

lemma insertionProfile_sideProfile : (d.insertionProfile true).Before (d.sideProfile true) := by
  have h := d.sideProfile_insertionProfile.reversal
  rw [d.sideProfile_reverse, d.insertionProfile_reverse] at h
  exact h

lemma insertionProfile_west (x) :
    contractProfile (halfProfile false (d.insertionProfile false x)) = d.west.f x := by
  rw [← CollarProfile.mul_apply (halfProfile _), d.hemi_insertionProfile_west,
      CollarProfile.mul_apply, d.compression_aperture,
    ← d.aperture_left, LittleDisks.Homothety.mul_f]
  rfl

lemma insertionProfile_east (x) :
    contractProfile (halfProfile true (d.insertionProfile true x)) = d.east.f x := by
  rw [← CollarProfile.mul_apply (halfProfile _), d.hemi_insertionProfile_east,
      CollarProfile.mul_apply, d.compression_aperture,
    ← d.aperture_right, LittleDisks.Homothety.mul_f]
  rfl

end Depth

end

end OAI.Geometry.Skein.SeamNormalization

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

open SeamGrammar Filter _root_.Topology

variable (d : Depth)

def Depth.step (b : Bool) : SideAttachment b where
  profile := d.sideProfile b
  intervalProfile := d.insertionProfile b
  fixesEnd := d.sideProfile_hugs b
  order := by
    cases b
    · exact d.sideProfile_insertionProfile
    · exact d.insertionProfile_sideProfile

lemma Depth.step_reverse (b) : (d.step b).reversal = d.step (!b) :=
  SideAttachment.ext (d.sideProfile_reverse b) (d.insertionProfile_reverse b)

def Depth.clip : ClosingLayout where
  profiles b := halfProfile b * d.sideProfile b
  intervalProfile := d.compression
  fixesEnd b := by
    simpa only [mul_one] using (halfProfile_fixesEnd b).mul (d.sideProfile_hugs b)
  west := d.sideProfile_compression
  east := d.compression_sideProfile

def nearZero : Filter Depth := comap Depth.val (𝓝 0)

lemma nearZero_lt {x : ℝ} (hx : 0 < x) :
    ∀ᶠ d in nearZero, d.val < x :=
  tendsto_comap.eventually (eventually_lt_nhds hx)

instance : nearZero.NeBot := by
  apply comap_neBot
  intro s hs
  obtain ⟨e, he, h⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨d, hd⟩ := Depth.exists_lt he
  refine ⟨d, h ?_⟩
  rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos d.pos]

end

end OAI.Geometry.Skein.SeamNormalization
