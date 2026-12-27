module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Plates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aster.CanSwitch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Change of scale, with different scales on different axes

In display geometry we run rectangular machinery with all widths the
same; physical performances in an arithmetic context can have a different
scale factor on each axis. On stars, like `Aster.scale`, **except** we don't
scale windows off the active face (so two scalings agreeing on that face
give literally the same star).

The nominal lens is definitionally the identity. In particular, the
arithmetic construction on mixed lists specializes to the ordinary
construction without casters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open P3.Stars Real

structure Lens where
  /-- Multiplicative factor: displayed → physical heights, frequencies,
  depths. -/
  factor : ℝ → ℝ
  pos : ∀ i, 0 < factor i
  /-- Log cutoffs. -/
  cut : ℝ → ℝ → ℝ
  cut_eq : ∀ i c, cut i c = c + log (factor i)
  depth : ℝ → ℝ → ℝ
  depth_eq : ∀ i x, depth i x = factor i * x
  wind : Scene → ℝ → Unit → Window
  on_face : ∀ s i, i ∈ s.face → wind s i =
    scaleWind (s.wind i) (log (factor i)) (log (factor s.root))
  off_face : ∀ s i, i ∉ s.face → wind s i = s.wind i

namespace Lens

def of (f : ℝ → ℝ) (h : ∀ i, 0 < f i) : Lens where
  factor := f
  pos := h
  cut i c := c + log (f i)
  cut_eq _ _ := rfl
  depth i x := f i * x
  depth_eq _ _ := rfl
  wind s i := if i ∈ s.face
    then scaleWind (s.wind i) (log (f i)) (log (f s.root))
    else s.wind i
  on_face _ _ h := _root_.ite_eq_left h
  off_face _ _ h := _root_.ite_eq_right h


def nominal : Lens where
  factor _ := 1
  pos _ := one_pos
  cut _ c := c
  cut_eq _ _ := by simp
  depth _ x := x
  depth_eq _ _ := by simp
  wind s := s.wind
  on_face _ _ _ := by simp
  off_face _ _ _ := rfl

variable (l : Lens)

theorem exp_cut (i c) : exp (l.cut i c) = l.factor i * exp c := by
  rw [l.cut_eq, exp_add, exp_log (l.pos i), mul_comm]

@[simp] theorem cut_le_cut (i) {x y} : l.cut i x ≤ l.cut i y ↔ x ≤ y := by
  simp [l.cut_eq]

@[simp] theorem cut_lt_cut (i) {x y} : l.cut i x < l.cut i y ↔ x < y :=
  lt_iff_lt_of_le_iff_le (l.cut_le_cut ..)

theorem cut_strictMono (i) : StrictMono (l.cut i) := fun _ _ h ↦ (l.cut_lt_cut i).mpr h

@[simp] theorem depth_zero (i) : l.depth i 0 = 0 := by simp [l.depth_eq]
@[simp] theorem depth_neg (i x) : l.depth i (-x) = -l.depth i x := by simp [l.depth_eq]

theorem depth_add (i x y) : l.depth i (x + y) = l.depth i x + l.depth i y := by
  simp [l.depth_eq, mul_add]

theorem depth_sub (i x y) : l.depth i (x - y) = l.depth i x - l.depth i y := by
  simp [l.depth_eq, mul_sub]

@[simp] theorem depth_le_depth (i) {x y} : l.depth i x ≤ l.depth i y ↔ x ≤ y := by
  rw [l.depth_eq, l.depth_eq, mul_le_mul_iff_right₀ (l.pos _)]


@[simp] theorem depth_lt_depth (i) {x y} : l.depth i x < l.depth i y ↔ x < y :=
  lt_iff_lt_of_le_iff_le (l.depth_le_depth ..)

theorem depth_strictMono (i) : StrictMono (l.depth i) :=
  fun _ _ h ↦ (l.depth_lt_depth i).mpr h

def star (s : Scene) : Scene := { s with wind := l.wind s }

@[simp] theorem face_star (s) : (l.star s).face = s.face := rfl
@[simp] theorem root_star (s) : (l.star s).root = s.root := rfl
@[simp] theorem leaf_star (s i) : (l.star s).Leaf i ↔ s.Leaf i := Iff.rfl

theorem wind_star (s) {i} (hi : i ∈ s.face) :
    (l.star s).wind i =
      scaleWind (s.wind i) (log (l.factor i)) (log (l.factor s.root)) :=
  l.on_face s i hi

theorem wind_star_congr (l' : Lens) (s)
    (h : ∀ i ∈ s.face, l.factor i = l'.factor i) :
    (l.star s).wind = (l'.star s).wind := by
  funext i
  by_cases hi : i ∈ s.face
  · rw [l.wind_star _ hi, l'.wind_star _ hi, h _ hi, h _ s.root_mem]
  · exact (l.off_face s i hi).trans (l'.off_face s i hi).symm

theorem star_congr (l' : Lens) (s)
    (h : ∀ i ∈ s.face, l.factor i = l'.factor i) :
    l.star s = l'.star s :=
  Aster.ext rfl rfl (l.wind_star_congr l' s h)


@[ext] theorem ext {l l' : Lens} (h : ∀ i, l.factor i = l'.factor i) : l = l' := by
  have cut : l.cut = l'.cut := by funext i x; rw [l.cut_eq, l'.cut_eq, h]
  have depth : l.depth = l'.depth := by funext i x; rw [l.depth_eq, l'.depth_eq, h]
  have wind : l.wind = l'.wind :=
    funext fun s ↦ l.wind_star_congr l' s fun i _ ↦ h i
  have factor := funext h
  cases l; cases l'; congr

theorem star_le_scale (s) : l.star s ≤ s.scale (log ∘ l.factor) :=
  Aster.le_root le_rfl rfl (fun _ hi ↦ (l.wind_star s hi.1).ge)

theorem scale_le_star (s) : s.scale (log ∘ l.factor) ≤ l.star s :=
  Aster.le_root le_rfl rfl (fun _ hi ↦ (l.wind_star s hi.1).le)

theorem mask_star (s) : (l.star s).mask = (s.scale (log ∘ l.factor)).mask :=
  (l.scale_le_star s).2.antisymm (l.star_le_scale s).2

@[simp] theorem mask_star_empty (s) : (l.star s).mask = ∅ ↔ s.mask = ∅ := by
  rw [l.mask_star, Aster.scale_mask_empty_iff]

@[simp] theorem star_le_star {s t} : l.star s ≤ l.star t ↔ s ≤ t :=
  ⟨fun h ↦ (Aster.scale_le_scale _).mp <|
      (l.scale_le_star s).trans (h.trans (l.star_le_scale t)),
    fun h ↦ (l.star_le_scale s).trans <|
      ((Aster.scale_le_scale _).mpr h).trans (l.scale_le_star t)⟩


@[simp] theorem star_single (i) : l.star (Aster.single i) = Aster.single i := by
  refine Aster.ext rfl rfl ?_
  funext j
  by_cases h : j ∈ (Aster.single i : Scene).face
  · rw [l.wind_star _ h]
    funext; apply Window.ext; funext
    simp [Aster.single]
  · exact l.off_face _ _ h

theorem short_star {s L} (h : base.Short L s) : base.Short L (l.star s) :=
  ⟨base_valid _, fun i hi ↦ by
    rw [l.wind_star s hi.1]
    exact (h.2 i hi).scale ..⟩

def slab (i : ℝ) (I : Slab) : Slab := ⟨l.cut i I.lo, l.cut i I.hi⟩

@[simp] theorem lo_slab (i I) : (l.slab i I).lo = l.cut i I.lo := rfl
@[simp] theorem hi_slab (i I) : (l.slab i I).hi = l.cut i I.hi := rfl

def plate (B : Plate) : Plate :=
  { B with slab := fun i ↦ l.slab i (B.slab i) }

@[simp] theorem face_plate (B) : (l.plate B).face = B.face := rfl
@[simp] theorem slab_plate (B i) : (l.plate B).slab i = l.slab i (B.slab i) := rfl

@[simp] theorem slab_le_slab (i) {I J} : l.slab i I ≤ l.slab i J ↔ I ≤ J := by
  simp [Slab.le_def]

@[simp] theorem plate_le_plate {A B} : l.plate A ≤ l.plate B ↔ A ≤ B := by
  simp [Plate.le_def]

@[simp] theorem live_plate (A) : (l.plate A).Live ↔ A.Live := by simp [Plate.Live]


theorem slab_left (i I c) : l.slab i (I.left c) = (l.slab i I).left (l.cut i c) :=
  Slab.ext rfl ((l.cut_strictMono i).monotone.map_min)

theorem slab_right (i I c) : l.slab i (I.right c) = (l.slab i I).right (l.cut i c) :=
  Slab.ext ((l.cut_strictMono i).monotone.map_max) rfl

theorem plate_replace (B i I) :
    l.plate (B.replace i I) = (l.plate B).replace i (l.slab i I) := by
  refine Plate.ext rfl ?_
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [Plate.replace_slab_ne _ h]

theorem plate_left (B i c) :
    l.plate (B.left i c) = (l.plate B).left i (l.cut i c) := by
  simp [Plate.left, plate_replace, slab_left]

theorem plate_right (B i c) :
    l.plate (B.right i c) = (l.plate B).right i (l.cut i c) := by
  simp [Plate.right, plate_replace, slab_right]


/-- Passing an offset from display to physical time
(equivalently a log-frequency difference root minus leaf). -/
def drift (i r x : ℝ) := x - (log (l.factor i) - log (l.factor r))

theorem cut_surj (i) : Function.Surjective (l.cut i) :=
  fun x ↦ ⟨_, (l.cut_eq _ _).trans (sub_add_cancel x _)⟩

theorem drift_surj (i r) : Function.Surjective (l.drift i r) :=
  fun x ↦ ⟨_, add_sub_cancel_right x _⟩

theorem cut_sub_cut (r i u v) :
    l.cut r u - l.cut i v = l.drift i r (u - v) := by
  rw [l.cut_eq, l.cut_eq, drift]
  ring

theorem cut_sub_drift (r i u x) :
    l.cut r u - l.drift i r x = l.cut i (u - x) := by
  rw [l.cut_eq, l.cut_eq, drift]
  ring

theorem exp_drift_mul (i r x) :
    exp (l.drift i r x) * l.factor i = l.factor r * exp x := by
  rw [drift, ← exp_log (l.pos i), ← exp_log (l.pos r),
    log_exp, log_exp, ← exp_add, ← exp_add]
  congr 1; ring

variable {s t : Scene} {i : ℝ}

theorem wind_star_drift (hi : i ∈ s.face) (x) :
    (l.star s).wind i () (l.drift i s.root x) =
      l.factor i * s.wind i () x := by
  rw [l.wind_star s hi]
  simp [drift, exp_log (l.pos _)]


theorem drift_mem (hi : i ∈ s.face) (x) :
    l.drift i s.root x ∈ tsupport ((l.star s).wind i () : ℝ → ℝ) ↔
      x ∈ tsupport (s.wind i () : ℝ → ℝ) := by
  let e := Homeomorph.subRight (log (l.factor i) - log (l.factor s.root))
  have h : e ⁻¹' Function.support ((l.star s).wind i () : ℝ → ℝ) =
      Function.support (s.wind i () : ℝ → ℝ) := by
    ext y
    change (l.star s).wind i () (l.drift i s.root y) ≠ 0 ↔ _
    simp [l.wind_star_drift hi, (l.pos _).ne']
  change x ∈ e ⁻¹' closure (Function.support ((l.star s).wind i () : ℝ → ℝ)) ↔ _
  rw [e.preimage_closure, h]; rfl

theorem thick {n B} (h : Thick n s B) : Thick n (l.star s) (l.plate B) := by
  refine ⟨h.face, ?_⟩
  simp only [leaf_star, root_star, slab_plate, lo_slab, hi_slab]
  intro i hi u hu v hv
  obtain ⟨u, rfl⟩ := l.cut_surj s.root u
  obtain ⟨v, rfl⟩ := l.cut_surj i v
  rw [l.cut_sub_cut, l.wind_star_drift hi.1, exp_cut, mul_left_comm,
    mul_lt_mul_iff_right₀ (l.pos i)]
  exact h.lt i hi u (by simpa using hu) v (by simpa using hv)


theorem thin {a} (h : Thin s a) : Thin (l.star s) (l.cut s.root a) := by
  intro i hi y
  change s.Leaf i at hi
  obtain ⟨x, rfl⟩ := l.drift_surj i s.root y
  rw [l.wind_star_drift hi.1, ← mul_assoc, l.exp_drift_mul, mul_assoc,
    l.exp_cut, mul_lt_mul_iff_right₀ (l.pos _)]
  exact h i hi x

theorem room (hi : i ∈ s.face) {I J} (h : Room (s.wind i ()) I J) :
    Room ((l.star s).wind i ()) (l.slab s.root I) (l.slab i J) := by
  intro y hy
  obtain ⟨x, rfl⟩ := l.drift_surj i s.root y
  rw [l.drift_mem hi] at hy
  simpa [l.cut_sub_drift] using h x hy

theorem gen {B} (h : Gen s B) : Gen (l.star s) (l.plate B) :=
  ⟨h.face, l.thin h.thin,
    fun i (hi : s.Leaf i) ↦ l.room hi.1 (h.generous i hi)⟩

theorem pass {I J} (h : Pass s t I J) :
    Pass (l.star s) (l.star t) (l.slab s.root I) (l.slab t.root J) := by
  refine ⟨l.star_le_star.mpr h.le, fun (e : s.root = t.root) ↦ ?_, fun ne ↦ ?_⟩
  · rw [e]; exact (l.slab_le_slab _).mpr (h.narrow e)
  · obtain ⟨hs,ht,r⟩ := h.move ne
    exact ⟨l.thin hs, l.thin ht, l.room (h.le.1 s.root_mem) r⟩

theorem canSwitch (st : s ≤ t) {c d} (h : s.CanSwitch t c d) :
    (l.star s).CanSwitch (l.star t) (l.cut s.root c) (l.cut t.root d) := by
  refine ⟨fun (e : s.root = t.root) ↦ ?_, ?_⟩
  · rw [e, cut_le_cut]; exact h.same e
  rw [root_star, root_star]
  intro ne _ y
  obtain ⟨x, rfl⟩ := l.drift_surj s.root t.root y
  rw [l.wind_star_drift (st.1 s.root_mem), ← mul_assoc, exp_drift_mul, mul_assoc,
    exp_cut, mul_le_mul_iff_right₀ (l.pos _), mul_pos_iff_of_pos_left (l.pos _)]
  intro p
  refine (h.move ne _ _ p).imp_right (fun a ↦ ?_)
  rw [drift, l.cut_eq, l.cut_eq]; linarith

end Lens
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
