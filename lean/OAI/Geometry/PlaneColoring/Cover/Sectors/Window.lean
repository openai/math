module

public import OAI.Geometry.PlaneColoring.Cover.LiftedSlots
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning

/-!
# Sector windows

* The front of one sector is the angular range in which a near
  contact can occur, as constrained by sector dot products.
* The slot for a diagonal is the intersection of the front of its
  first color with the rear of its second.
* Two colors in opposite sectors cannot give contacts of the same sign.
* If the contact of one color of the diagonal is accompanied by an
  opposite contact of an adjacent color, we can identify the endpoint
  of the slot.
-/

@[expose] public section
noncomputable section

open Set
open scoped RealInnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover.Sectors

variable {H : Cover} {x y z : ℂ} (S : H.Sectors x) {t : ℝ}

def front (i : ℤ) : ArcSlot where
  lo := S.angle (i+1) - 3/2
  hi := S.angle i + 3/2
  lt := by linarith [S.short i]
  short := by linarith [S.ang_mono (show i < i+1 by omega)]

private theorem lift_dot {r : ℝ} (hz : ‖z‖ = 1) (h : 0 ≤ ⟪ray r, z⟫) :
    ∃ t, |r - t| ≤ 3/2 ∧ ray t = z := by
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := exists_ray_eq_Ico (r-3) hz
  exact ⟨t,
    not_lt.mp (mt (inner_ray_neg (by rw [abs_le]; constructor <;> linarith)).mpr h.not_gt),rfl⟩

variable {i : ℤ}

private theorem front_mem (hz : ‖z‖ = 1)
    (h : ∀ u, H.ThroughHull x (S.color i) u → 0 ≤ ⟪ray u,z⟫) :
    z ∈ (S.front i).ran := by
  have lt := S.ang_mono (show i < i+1 by omega)
  obtain ⟨t,ht,ht'⟩ := lift_dot hz (h _ (S.inHull _ _ ⟨le_rfl,lt.le⟩))
  obtain ⟨u,hu,hu'⟩ := lift_dot hz (h _ (S.inHull _ _ ⟨lt.le,le_rfl⟩))
  rw [abs_le] at ht hu
  obtain rfl : t = u := ray_inj
    (by rw [abs_lt]; constructor <;> linarith [S.short i]) (ht'.trans hu'.symm)
  refine ⟨t,?_,ht'⟩
  simp only [front, ArcSlot.box, mem_Icc]
  constructor <;> linarith

theorem front_near (hn : H.Near x y (S.color i)) : y-x ∈ (S.front i).ran :=
  S.front_mem (by rw [← dist_eq_norm, dist_comm, hn.1.1]) (fun _ => hn.dot)

theorem front_far (hf : H.Far x y (S.color i)) : -(y-x) ∈ (S.front i).ran :=
  S.front_mem (by rw [norm_neg, ← dist_eq_norm, dist_comm, hf.1.1])
    (by intro _ ht; rw [inner_neg_right, neg_nonneg]; exact hf.dot ht)

theorem front_touch (ht : z ∈ (S.front i).ran) (hu : -z ∈ (S.front (i+1)).ran) :
    ray (S.front i).lo = z ∧ ray (S.front (i+1)).hi = -z := by
  obtain ⟨t,⟨ht,ht'⟩,htz⟩ := ht
  obtain ⟨u,⟨hu,hu'⟩,huz⟩ := hu
  have eq : (S.front i).lo + 3 = (S.front (i+1)).hi := by simp only [front]; ring
  have : t+3 = u := ray_inj (by
    rw [abs_lt]; constructor <;> linarith [(S.front i).short,(S.front (i+1)).short])
    (by rw [ray_add_three,htz,huz])
  rw [show (S.front i).lo = t by linarith,
       show (S.front (i+1)).hi = u by linarith]
  exact ⟨htz,huz⟩

variable (h4 : S.n = 4)
include h4

theorem color_period (i) : S.color (i+4) = S.color i := by
  simpa [h4] using S.period i

theorem angle_period (i) : S.angle (i+4) = S.angle i + 6 := by
  simpa [h4] using S.per i

private theorem gaps (i) :
    (S.front i).hi < (S.front (i+2)).lo ∧
    (S.front (i+2)).hi < (S.front i).lo+6 ∧
    (S.front i).lo < (S.front (i+2)).hi-3 ∧
    (S.front (i+2)).lo-3 < (S.front i).hi := by
  simp only [front]
  have a := S.short (i+2+1)
  rw [show i+2+1+1 = i+4 by omega, S.angle_period h4 i] at a
  have b := S.short (i+1)
  rw [show i+1+1=i+2 by omega] at b
  have c := S.ang_mono (show i+1 < i+2 by omega)
  have d := S.ang_mono (show i+2+1 < i+4 by omega)
  rw [S.angle_period h4 i] at d
  exact ⟨by linarith only [a],by linarith only [b],
    by linarith only [c], by linarith only [d]⟩

theorem front_sep (ht : z ∈ (S.front i).ran) : z ∉ (S.front (i+2)).ran := by
  rintro ⟨u,⟨hu,hu'⟩,rfl⟩
  obtain ⟨t,⟨ht,ht'⟩,e⟩ := ht
  obtain ⟨a,b,-⟩ := S.gaps h4 i
  have := ray_inj (by rw [abs_lt]; constructor <;> linarith) e
  linarith

def slot (i : ℤ) : ArcSlot where
  lo := max (S.front i).lo ((S.front (i+2)).lo - 3)
  hi := min (S.front i).hi ((S.front (i+2)).hi - 3)
  lt := by
    obtain ⟨-,-,a,b⟩ := S.gaps h4 i
    exact max_lt (lt_min (S.front i).lt a) (lt_min b (by linarith [(S.front (i+2)).lt]))
  short :=
    (min_le_left _ _).trans_lt ((S.front i).short.trans_le (by gcongr; exact le_max_left ..))

theorem slot_mem (ht : z ∈ (S.front i).ran) (hu : -z ∈ (S.front (i+2)).ran) :
    z ∈ (S.slot h4 i).ran := by
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := ht
  obtain ⟨u,⟨hu,hu'⟩,e⟩ := hu
  rw [← ray_add_three] at e
  obtain ⟨a,b,-⟩ := S.gaps h4 i
  have := ray_inj (by rw [abs_lt]; constructor <;> linarith) e
  exact ⟨_, ⟨max_le ht (by linarith), le_min ht' (by linarith)⟩, rfl⟩

theorem slot_opposite (i : ℤ) :
    (S.slot h4 i).Opposite (S.slot h4 (i+2)) := by
  constructor <;>
    simp only [slot,front, show i+2+2=i+4 by omega,
      show i+4+1=i+1+4 by omega,S.angle_period h4, ← max_add_add_right, ← min_add_add_right]
  · rw [max_comm]
    congr 1 <;> ring
  · rw [min_comm]
    congr 1 <;> ring

def step (b : Bool) : ℤ := cond b (-1) 1

theorem slot_sub : (S.slot h4 i).box ⊆ (S.front i).box :=
  fun _ ht => ⟨(le_max_left ..).trans ht.1, ht.2.trans (min_le_left ..)⟩

/-- Opposite sign contact in an adjacent sector forces a slot endpoint,
and gives the same endpoint even for the full front. -/
theorem slot_touch (ht : z ∈ (S.slot h4 i).ran)
    {b} (hu : -z ∈ (S.front (i + step b)).ran) :
    ray ((S.slot h4 i).tip b) = z ∧ ray ((S.front i).tip b) = z := by
  have hf : z ∈ (S.front i).ran := image_mono (S.slot_sub h4) ht
  have h : ray ((S.front i).tip b) = z := by
    cases b
    · exact (S.front_touch hf hu).1
    · have e : i + step true + 1 = i := by simp [step]
      have := (S.front_touch hu (by rwa [neg_neg, e])).2
      rwa [e, neg_neg] at this
  refine ⟨?_,h⟩
  obtain ⟨t,ht,rfl⟩ := ht
  obtain rfl := (S.front i).inj ((S.front i).tip_mem b) (S.slot_sub h4 ht) h
  congr 1
  cases b
  · exact le_antisymm ht.1 (le_max_left _ _)
  · exact le_antisymm (min_le_left _ _) ht.2

def turn (b : Bool) : ℝ := cond b (-(3/2)) (3/2)

omit h4 in
theorem turn_not (b : Bool) : ray (turn (!b)) = -ray (turn b) := by
  cases b
  · change ray (-(3/2)) = -ray (3/2)
    rw [← ray_sub_three]; norm_num
  · change ray (3/2) = -ray (-(3/2))
    rw [← ray_add_three]; norm_num

omit h4 in
theorem front_tangent (i : ℤ) (b : Bool) :
    H.Hull x (S.color i) ((S.front i).tip b + turn b) := by
  apply ThroughHull.hull
  apply S.inHull
  cases b <;> simp [ArcSlot.tip, front, turn, (S.ang_mono (show i < i+1 by omega)).le]

variable [H.Good] [H.HasParity]

theorem slot_signs (hn : H.Contact x y (S.color i)) (hf : H.Contact x y (S.color (i+2))) :
    y-x ∈ (S.slot h4 i).ran ∧ H.Near x y (S.color i) ∧ H.Far x y (S.color (i+2))
    ∨ -(y-x) ∈ (S.slot h4 i).ran ∧ H.Far x y (S.color i) ∧ H.Near x y (S.color (i+2)) := by
  rcases S.crown.signed hn with h|h <;> rcases S.crown.signed hf with h'|h'
  · exact (S.front_sep h4 (S.front_near h) (S.front_near h')).elim
  · exact .inl ⟨S.slot_mem h4 (S.front_near h) (S.front_far h'),h,h'⟩
  · exact .inr ⟨S.slot_mem h4 (S.front_far h) (by simpa using S.front_near h'),h,h'⟩
  · exact (S.front_sep h4 (S.front_far h) (S.front_far h')).elim

end OAI.Geometry.PlaneColoring.Cover.Sectors
