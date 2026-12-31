module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
public import OAI.NumberTheory.Langlands.TimeGroup.IsOpenRect.Rect
public import OAI.NumberTheory.Langlands.JordanStrip
public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.Profile.Zoom

/-! Cell and strip operations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

namespace Cell

variable (c : Cell G) (z x : TimeGroup G)

theorem area_pos : 0 < c.area :=
  ENNReal.toReal_pos (c.isOpen.measure_pos _ c.nonempty).ne' c.jordanSet.measure_lt_top.ne

@[simp] theorem mass_strip (a : ℝ) : (c.strip a).mass = c.area * max a 0 := by
  rw [strip, Profile.mass_strip, Real.coe_toNNReal']
  rfl

theorem strip_apply (a : ℝ) (x : TimeGroup G) :
    c.strip a x = c.set.indicator (fun _ ↦ max a 0) x := by
  rw [strip, Profile.coe_strip, Real.coe_toNNReal']

theorem jordan_strip (a : ℝ) : (c.strip a).Jordan :=
  Profile.jordan_strip c.jordanSet _

theorem lowerSemicontinuous_strip (a : ℝ) : LowerSemicontinuous (c.strip a) :=
  Profile.lowerSemicontinuous_strip c.isOpen _

private theorem tendsto_preimage (e : TimeGroup G ≃ₜ TimeGroup G)
    (F : Cell G → Cell G) (hF : ∀ c, (F c).set = e ⁻¹' c.set) (x) :
    Tendsto F (near x) (near (e.symm x)) := by
  intro S hS
  change ∀ᶠ c in near x, F c ∈ S
  obtain ⟨U, hU, h⟩ := hS
  filter_upwards [eventually_closure_subset (e.symm.continuous.continuousAt.preimage_mem_nhds hU)]
    with c hc
  apply h
  rw [hF, ← e.preimage_closure]
  intro y hy
  have : e.symm (e y) ∈ U := hc hy
  simpa using this

/-- Transport a cell by `x ↦ z * x`. -/
def left : Cell G where
  set := (z⁻¹ * ·) ⁻¹' c.set
  rect := c.rect.preimage_mul_left _
  nonempty := c.nonempty.preimage (Homeomorph.mulLeft z⁻¹).surjective

theorem set_left : (c.left z).set = (z⁻¹ * ·) ⁻¹' c.set := rfl

theorem closure_left :
    closure (c.left z).set = (z⁻¹ * ·) ⁻¹' closure c.set :=
  ((Homeomorph.mulLeft z⁻¹).preimage_closure _).symm

@[simp] theorem area_left : (c.left z).area = c.area :=
  congrArg ENNReal.toReal <| (measurePreserving_mul_left _ z⁻¹).measure_preimage
    c.jordanSet.measurableSet.nullMeasurableSet

theorem tendsto_left :
    Tendsto (fun c ↦ c.left z) (near x) (near (z * x)) := by
  have h := tendsto_preimage (Homeomorph.mulLeft z⁻¹) (fun c ↦ c.left z) (fun _ ↦ rfl) x
  change Tendsto _ _ (near ((z⁻¹)⁻¹ * x)) at h
  rwa [inv_inv] at h

theorem strip_left (a : ℝ) :
    (c.left z).strip a = (c.strip a).left z := by
  ext
  rw [Profile.left_apply, strip_apply, strip_apply, set_left]
  rfl

/-- Transport a cell by `x ↦ x * z`. -/
def right : Cell G where
  set := (· * z⁻¹) ⁻¹' c.set
  rect := c.rect.preimage_mul_right _
  nonempty := c.nonempty.preimage (Homeomorph.mulRight z⁻¹).surjective

theorem set_right : (c.right z).set = (· * z⁻¹) ⁻¹' c.set := rfl

theorem closure_right :
    closure (c.right z).set = (· * z⁻¹) ⁻¹' closure c.set :=
  ((Homeomorph.mulRight z⁻¹).preimage_closure _).symm

@[simp] theorem area_right : (c.right z).area = c.area :=
  congrArg ENNReal.toReal <| (measurePreserving_mul_right _ z⁻¹).measure_preimage
    c.jordanSet.measurableSet.nullMeasurableSet

theorem tendsto_right :
    Tendsto (fun c ↦ c.right z) (near x) (near (x * z)) := by
  have h := tendsto_preimage (Homeomorph.mulRight z⁻¹) (fun c ↦ c.right z) (fun _ ↦ rfl) x
  change Tendsto _ _ (near (x * (z⁻¹)⁻¹)) at h
  rwa [inv_inv] at h

theorem strip_right (a : ℝ) :
    (c.right z).strip a = (c.strip a).right z := by
  ext
  rw [Profile.right_apply, strip_apply, strip_apply, set_right]
  rfl

/-- Transport a cell by `x ↦ x⁻¹`. -/
def check : Cell G where
  set := Inv.inv ⁻¹' c.set
  rect := c.rect.preimage_inv
  nonempty := c.nonempty.preimage (Homeomorph.inv _).surjective

theorem set_check : (c.check).set = Inv.inv ⁻¹' c.set := rfl

theorem closure_check :
    closure (c.check).set = Inv.inv ⁻¹' closure c.set :=
  ((Homeomorph.inv _).preimage_closure _).symm

@[simp] theorem area_check : (c.check).area = c.area :=
  congrArg ENNReal.toReal <| (Measure.measurePreserving_inv _).measure_preimage
    c.jordanSet.measurableSet.nullMeasurableSet

theorem tendsto_check :
    Tendsto (fun c ↦ c.check) (near x) (near (x⁻¹)) :=
  tendsto_preimage (Homeomorph.inv _) _ (fun _ ↦ rfl) x

theorem strip_check (a : ℝ) :
    (c.check).strip a = (c.strip a).check := by
  ext
  rw [Profile.check_apply, strip_apply, strip_apply, set_check]
  rfl

@[simp] theorem left_one : c.left 1 = c := by
  ext; simp [set_left]

@[simp] theorem right_one : c.right 1 = c := by
  ext; simp [set_right]

@[simp] theorem left_left : (c.left z).left x = c.left (x * z) := by
  ext; simp [set_left, mul_assoc]

@[simp] theorem right_right : (c.right z).right x = c.right (z * x) := by
  ext; simp [set_right, mul_assoc]

@[simp] theorem check_check : c.check.check = c := by
  ext; simp [set_check]

end Cell

namespace Strip

variable (s : Strip G) (z x : TimeGroup G)

theorem profile_apply : s.profile x = s.cell.set.indicator (fun _ ↦ s.age) x := by
  rw [profile, Cell.strip_apply, max_eq_left s.pos.le]

theorem jordan_profile : s.profile.Jordan := s.cell.jordan_strip _

theorem lowerSemicontinuous_profile : LowerSemicontinuous s.profile :=
  s.cell.lowerSemicontinuous_strip _

@[simp] theorem mass_profile : s.profile.mass = s.mass := rfl

theorem mass_eq : s.mass = s.cell.area * s.age := by
  rw [mass, profile, Cell.mass_strip, max_eq_left s.pos.le]

theorem mass_pos : 0 < s.mass := by
  rw [mass_eq]
  exact mul_pos s.cell.area_pos s.pos

/-- Zoom on a strip. -/
def zoom : Strip G where
  cell := s.cell.left z
  age := s.age / scale z
  pos := div_pos s.pos (scale_pos _)

@[simp] theorem cell_zoom : (s.zoom z).cell = s.cell.left z := rfl

@[simp] theorem age_zoom : (s.zoom z).age = s.age / scale z := rfl

@[simp] theorem profile_zoom : (s.zoom z).profile = s.profile.zoom z := by
  ext x
  rw [profile_apply, Profile.zoom_apply, profile_apply, cell_zoom, age_zoom, Cell.set_left]
  by_cases h : z⁻¹ * x ∈ s.cell.set
  · rw [indicator_of_mem (mem_preimage.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (mt mem_preimage.mp h), indicator_of_notMem h, zero_div]

@[simp] theorem mass_zoom : (s.zoom z).mass = s.mass / scale z := by
  rw [mass_eq, cell_zoom, age_zoom, Cell.area_left, mass_eq, mul_div_assoc]

@[simp] theorem zoom_one : s.zoom 1 = s := by
  apply Strip.ext <;> simp

@[simp] theorem zoom_zoom : (s.zoom z).zoom x = s.zoom (x * z) := by
  apply Strip.ext
  · simp
  · rw [age_zoom, age_zoom, age_zoom, div_div, scale_mul, mul_comm]

theorem tendsto_zoom_tiny (c : Cell G) :
    Tendsto (fun s ↦ s.zoom z) c.tiny (c.left z).tiny := by
  rintro S ⟨δ, hδ, h⟩
  exact ⟨_, mul_pos hδ (scale_pos z), fun a ha ha' ↦
    h _ (div_pos ha (scale_pos _)) ((div_lt_iff₀ (scale_pos _)).mpr ha')⟩

theorem tendsto_zoom : Tendsto (fun s ↦ s.zoom z) (thin x) (thin (z * x)) := by
  intro S hS
  have h : ∀ᶠ c in Cell.near (z * x), ∀ᶠ s in c.tiny, s ∈ S := eventually_thin.mp hS
  change ∀ᶠ s in thin x, s.zoom z ∈ S
  rw [eventually_thin]
  filter_upwards [(Cell.tendsto_left z x).eventually h] with c hc
  exact (tendsto_zoom_tiny z c).eventually hc

theorem tendsto_mass_tiny (c : Cell G) :
    Tendsto Strip.mass c.tiny (𝓝 0) := by
  have h := (c.tendsto_age_tiny.mono_right nhdsWithin_le_nhds).const_mul c.area
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [c.eventually_tiny_cell] with s hs
  exact ((s.mass_eq).trans (by rw [hs])).symm

theorem tendsto_mass_thin (z : TimeGroup G) :
    Tendsto Strip.mass (thin z) (𝓝 0) := by
  intro V hV
  exact eventually_thin.mpr (show ∀ᶠ c in Cell.near z, ∀ᶠ s in c.tiny, s.mass ∈ V from
    .of_forall fun c ↦ tendsto_mass_tiny c hV)

end Strip

variable {s t : Strip G} {c : Cell G} {d : ℝ}

theorem MatchEarly.zoom (h : MatchEarly s t c d) (w : TimeGroup G) :
    MatchEarly (s.zoom w) (t.zoom w) c d := by
  simp only [MatchEarly, Strip.cell_zoom, Cell.closure_left, Strip.age_zoom]
  constructor
  · intro z hz x hx
    rw [Cell.set_left, mem_preimage]
    simpa only [mul_assoc] using h.1 z hz (mem_preimage.mp hx)
  · intro x hx
    have h' := h.2 _ (mem_preimage.mp hx)
    rw [scale_mul, scale_inv] at h'
    rwa [← sub_div, ← mul_div_assoc, div_eq_inv_mul, ← mul_assoc]

@[simp] theorem matchEarly_zoom_iff (w : TimeGroup G) :
    MatchEarly (s.zoom w) (t.zoom w) c d ↔ MatchEarly s t c d :=
  ⟨fun h ↦ by simpa using h.zoom w⁻¹, fun h ↦ h.zoom _⟩

theorem MatchLate.zoom (h : MatchLate s t c d) (w : TimeGroup G) :
    MatchLate (s.zoom w) (t.zoom w) c d := by
  simp only [MatchLate, Strip.cell_zoom, Cell.closure_left, Strip.age_zoom]
  constructor
  · intro z hz x hx
    rw [Cell.set_left, mem_preimage]
    simpa only [mul_assoc] using h.1 z hz (mem_preimage.mp hx)
  · intro x hx
    have h' := h.2 _ (mem_preimage.mp hx)
    rw [scale_mul, scale_inv] at h'
    rwa [← sub_div, ← mul_div_assoc, div_eq_inv_mul, ← mul_assoc]

@[simp] theorem matchLate_zoom_iff (w : TimeGroup G) :
    MatchLate (s.zoom w) (t.zoom w) c d ↔ MatchLate s t c d :=
  ⟨fun h ↦ by simpa using h.zoom w⁻¹, fun h ↦ h.zoom _⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
