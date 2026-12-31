module

public import OAI.NumberTheory.Langlands.PinPoint
public import OAI.NumberTheory.Langlands.MotionContact
public import OAI.NumberTheory.Langlands.Profile.Fee
public import OAI.NumberTheory.Langlands.ProfileFiber
public import OAI.NumberTheory.Langlands.BlochKato.TP.Anchor
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Edge guard geometry

Primitive money criteria for TP's guard rules. Orientation:
`F` is always in x magnitudes (`F(a)` has corresponding y
magnitude `scale a * F(a)`; `a` runs from y to x).
A cost Y for separating two seams is charged on y.
`Spray F Y X` is eroding a y pin to an x pin.
`Cover F Y X` similarly for anchors.

`SealAt F G x d` implies that at `x` the fee **of a cap** for
`F,G` fits duration `d` (for d ≥ 0); the cap bound need only
apply to displacements in the stabilizer, and may be witnessed
locally. Most applications to pulsed guards use `ShieldAt`
instead, a zero-slack condition protecting against the *maximum*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

open TimeGroup

section Seal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

def SealAt (F G : Profile K) (x : PlacePt K) (d : ℝ) : Prop :=
  ∃ U : Profile K, U.fee x.contact ≤ ENNReal.ofReal d ∧
    ∀ a z, z ∈ x.D → 0 < F a → 0 < G (a * z) →
      scale a * (F a + G (a * z)) ≤ U z

def Seal (F G : Profile K) (Y : Pin) : Prop :=
  ∀ x, SealAt F G x (Y x.pinPoint)

def ShieldAt (F G : Profile K) (x : PlacePt K) (d : ℝ) : Prop :=
  ∃ U : Profile K, U.fee x.contact ≤ ENNReal.ofReal d ∧
    ∀ a z, z ∈ x.D → 0 < F a → 0 < G (a * z) →
      scale a * max (F a) (G (a * z)) ≤ U z

def Shield (F G : Profile K) (Y : Pin) : Prop :=
  ∀ x, ShieldAt F G x (Y x.pinPoint)

variable {F G : Profile K} {x : PlacePt K} {d : ℝ} {Y : Pin}

lemma SealAt.shield (h : SealAt F G x d) : ShieldAt F G x d := by
  obtain ⟨U, hu, hc⟩ := h
  refine ⟨U, hu, fun a z hz hf hg ↦ le_trans ?_ (hc _ _ hz hf hg)⟩
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (scale_pos a).le

lemma Seal.shield (h : Seal F G Y) : Shield F G Y := fun x ↦ (h x).shield

lemma SealAt.miss (h : ∀ a z, z ∈ x.D → 0 < F a → ¬ 0 < G (a * z)) : SealAt F G x d :=
  ⟨0, by simp, fun _ _ hz hf hg ↦ (h _ _ hz hf hg).elim⟩

lemma SealAt.smul (h : SealAt F G x d) (s : ℝ≥0) :
    SealAt (s • F) (s • G) x (s * d) := by
  obtain ⟨U, hu, hc⟩ := h
  refine ⟨s • U, ?_, fun a z hz hf hg ↦ ?_⟩
  · rw [Profile.fee_smul, ENNReal.ofReal_mul s.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    gcongr
  rw [Profile.smul_apply, Profile.smul_apply, Profile.smul_apply, ← mul_add,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc _ _ hz (pos_of_mul_pos_right hf s.coe_nonneg)
    (pos_of_mul_pos_right hg s.coe_nonneg)) s.coe_nonneg

lemma Seal.smul (h : Seal F G Y) (s : ℝ≥0) : Seal (s • F) (s • G) (s • Y) :=
  fun x ↦ (h x).smul s

lemma ShieldAt.increase {d'} (h : ShieldAt F G x d) (hd : d ≤ d') : ShieldAt F G x d' := by
  obtain ⟨U, hu, hc⟩ := h
  exact ⟨U, hu.trans (ENNReal.ofReal_le_ofReal hd), hc⟩

lemma Shield.increase {Y'} (h : Shield F G Y) (hy : Y ≤ Y') : Shield F G Y' :=
  fun x ↦ (h x).increase (hy _)

end Seal

/-- Convexity engine behind pulsing. -/
lemma blend {s t : ℝ≥0} (hst : s + t = 1) (a b : ℝ) :
    s * a + t * b ≤ max a b := by
  calc
    _ ≤ s * max a b + t * max a b :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) s.coe_nonneg)
        (mul_le_mul_of_nonneg_left (le_max_right ..) t.coe_nonneg)
    _ = _ := by rw [← add_mul, ← NNReal.coe_add, hst, NNReal.coe_one, one_mul]

section Seal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma ShieldAt.seal {F G : Profile K} {x d} (h : ShieldAt F G x d)
    {s t : ℝ≥0} (hst : s + t = 1) : SealAt (s • F) (t • G) x d := by
  obtain ⟨U, hu, hc⟩ := h
  exact ⟨U, hu, fun _ _ hz hf hg ↦ (mul_le_mul_of_nonneg_left (blend hst _ _)
    (scale_pos _).le).trans (hc _ _ hz (pos_of_mul_pos_right hf s.coe_nonneg)
      (pos_of_mul_pos_right hg t.coe_nonneg))⟩

lemma Shield.seal {F G : Profile K} {Y} (h : Shield F G Y)
    {s t : ℝ≥0} (hst : s + t = 1) : Seal (s • F) (t • G) Y :=
  fun x ↦ (h x).seal hst

end Seal

section Cover

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]

/-- Erosion between two anchors; also used between profiles.
For profiles this is P2 Contact.Erodes. -/
def Cover (F : Profile K) (Y X : TimeGroup K → ℝ) : Prop :=
  ∀ a z, 0 < F a → 0 < Y z → F a + Y z / scale a ≤ X (a * z)

def MaxCover (F : Profile K) (Y X : TimeGroup K → ℝ) : Prop :=
  ∀ a z, 0 < F a → 0 < Y z → max (F a) (Y z / scale a) ≤ X (a * z)

variable {F : Profile K} {Y X : TimeGroup K → ℝ}

lemma Cover.smul (h : Cover F Y X) (s : ℝ≥0) : Cover (s • F) (s • Y) (s • X) := by
  intro a z hf hy
  change (s : ℝ) * _ + (s : ℝ) * _ / _ ≤ (s : ℝ) * _
  rw [mul_div_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h _ _ (pos_of_mul_pos_right hf s.coe_nonneg)
    (pos_of_mul_pos_right hy s.coe_nonneg)) s.coe_nonneg

lemma MaxCover.cover (h : MaxCover F Y X) {s t : ℝ≥0} (hst : s + t = 1) :
    Cover (s • F) (t • Y) X := by
  intro a z hf hy
  change (s : ℝ) * _ + (t : ℝ) * _ / _ ≤ _
  rw [mul_div_assoc]
  exact (blend hst ..).trans (h _ _ (pos_of_mul_pos_right hf s.coe_nonneg)
    (pos_of_mul_pos_right hy t.coe_nonneg))

end Cover

section Spray
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]

/-- At every possible y fiber, erode a profile covering the y-pin duration
to one covered by x-pin durations fiberwise. No synchronization. -/
def Spray (F : Profile K) (Y X : Pin) : Prop :=
  ∀ x : PlacePt K, ∃ U E : Profile K, Cover F U E ∧
    Y x.pinPoint ≤ U.fiber x x ∧ ∀ y, E.fiber x y ≤ X y.pinPoint

/-- Form for pulse guards. -/
def ConeSpray (F : Profile K) (Y X : Pin) : Prop :=
  ∀ ⦃s t : ℝ≥0⦄, s + t = 1 → Spray (s • F) (t • Y) X

variable {F : Profile K} {Y X : Pin}

lemma fiber_scale (s : ℝ≥0) (F : Profile K) (x y : PlacePt K) :
    (s • F).fiber x y = s * F.fiber x y := by
  unfold Profile.fiber
  split <;> simp only [Profile.smul_apply, MeasureTheory.integral_const_mul, mul_zero]

lemma Spray.smul (h : Spray F Y X) (s : ℝ≥0) : Spray (s • F) (s • Y) (s • X) := by
  intro x
  obtain ⟨U, E, h, hu, he⟩ := h x
  refine ⟨s • U, s • E, h.smul s, ?_, fun y ↦ ?_⟩
  · rw [fiber_scale]
    exact mul_le_mul_of_nonneg_left hu s.coe_nonneg
  rw [fiber_scale]
  exact mul_le_mul_of_nonneg_left (he _) s.coe_nonneg

lemma ConeSpray.of_max
    (h : ∀ x : PlacePt K, ∃ U E : Profile K, MaxCover F U E ∧
      Y x.pinPoint ≤ U.fiber x x ∧ ∀ y, E.fiber x y ≤ X y.pinPoint) :
    ConeSpray F Y X := by
  intro s t hst x
  obtain ⟨U, E, h, hu, he⟩ := h x
  refine ⟨t • U, E, h.cover hst, ?_, he⟩
  rw [fiber_scale]
  exact mul_le_mul_of_nonneg_left hu t.coe_nonneg

end Spray

section Plateau

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K]

/-- Sufficient seam over a pair of pure pin durations at a finite rational place. -/
def Plateau (F : Profile K) (v : Place ℚ) (x y : ℝ) : Prop :=
  0 < v.period ∧ ∃ b, ∀ a : TimeGroup K, a.1.toAdd ∈ Set.Ico b (b + v.period) →
    x + y / scale a ≤ v.period * F a

def MaxPlateau (F : Profile K) (v : Place ℚ) (x y : ℝ) : Prop :=
  0 < v.period ∧ ∃ b, ∀ a : TimeGroup K, a.1.toAdd ∈ Set.Ico b (b + v.period) →
    max x (y / scale a) ≤ v.period * F a

variable {F : Profile K} {v : Place ℚ} {x y : ℝ}

lemma Plateau.smul (h : Plateau F v x y) (s : ℝ≥0) :
    Plateau (s • F) v (s * x) (s * y) := by
  obtain ⟨hp, b, h⟩ := h
  refine ⟨hp, b, fun a ha ↦ ?_⟩
  rw [mul_div_assoc, ← mul_add, Profile.smul_apply, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h a ha) s.coe_nonneg

lemma MaxPlateau.plateau (h : MaxPlateau F v x y) {s t : ℝ≥0} (hst : s + t = 1) :
    Plateau F v (s * x) (t * y) := by
  obtain ⟨hp, b, h⟩ := h
  refine ⟨hp, b, fun a ha ↦ ?_⟩
  rw [mul_div_assoc]
  exact (blend hst ..).trans (h a ha)

end Plateau

end OAI.NumberTheory.Langlands.BlochKato.TP
