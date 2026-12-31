module

public import OAI.Geometry.PlaneColoring.Regal.IlluminatedArcs

/-!
# Shifted projections on sector boundaries
-/

open OAI.Tactic

public section

namespace OAI.Geometry.PlaneColoring.Regal

open Fan Fan.Schema FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

open Set

variable {H : Cover} {x : ℂ} (S : H.Sectors x)
variable {l r θ φ z : ℝ} {i j : ℤ}

lemma sector_lt (i : ℤ) : S.angle i < S.angle (i+1) :=
  S.ang_mono (by omega)

@[expose] def interiorArc (i : ℤ) : Set ℝ := Ioo (S.angle i) (S.angle (i+1))

private lemma per_many (i k : ℤ) :
    S.angle (i + S.n*k) = S.angle i + k * (6:ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, ← add_assoc, S.per, ih]
    push_cast
    ring
  | pred k ih =>
    rw [show -↑k = (-↑k - 1 : ℤ) + 1 by ring, mul_add,mul_one,← add_assoc,S.per] at ih
    push_cast at *
    linarith

lemma boundary_eq (e : S.color i = S.color j) :
    ray (S.angle i) = ray (S.angle j) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (S.eq_iff.mp e)
  rw [show j = i + S.n*k by linarith, per_many,ray_add_int_mul]

lemma boundary_next_eq (e : S.color i = S.color j) :
    ray (S.angle (i+1)) = ray (S.angle (j+1)) :=
  boundary_eq S (S.eq_iff.mpr ((S.eq_iff.mp e).add_right 1))

lemma interior_unique (hi : z ∈ interiorArc S i) (hj : z ∈ interiorArc S j) : i = j := by
  have := S.ang_mono.lt_iff_lt.mp (hi.1.trans hj.2)
  have := S.ang_mono.lt_iff_lt.mp (hj.1.trans hi.2)
  omega

lemma interior_color (hi : θ ∈ interiorArc S i) (hj : φ ∈ interiorArc S j)
    (e : ray θ = ray φ) : S.color i = S.color j := by
  obtain ⟨k,rfl⟩ := ray_eq_ray_iff.mp e
  have h : φ + k*(6:ℝ) ∈ interiorArc S (j + S.n*k) := by
    rw [interiorArc, add_right_comm j _ (1:ℤ), per_many,per_many]
    exact ⟨by gcongr; exact hj.1,by gcongr; exact hj.2⟩
  rw [interior_unique S hi h]
  symm
  exact S.eq_iff.mpr (Int.modEq_iff_dvd.mpr ⟨k,by ring⟩)

/-- The positive perpendicular tends into this sector. -/
@[expose] def Touch (θ : ℝ) (t : Bool) (i : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), shift θ t ε + 3/2 ∈ interiorArc S i

private lemma touch_left (hi : S.angle i < θ + 3/2) (hi' : θ + 3/2 ≤ S.angle (i+1)) :
    Touch S θ false i := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hi)] with ε h
  simp only [interiorArc, shift, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma touch_right (hi : S.angle i ≤ θ + 3/2) (hi' : θ + 3/2 < S.angle (i+1)) :
    Touch S θ true i := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hi')] with ε h
  simp only [interiorArc, shift, ↓reduceIte]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma touch_pair (θ : ℝ) :
    ∃ i j, Touch S θ false i ∧ Touch S θ true j ∧ (j = i ∨ j = i+1) := by
  obtain ⟨i,h,k⟩ := S.cover (θ + 3/2)
  rcases h.eq_or_lt with e|h
  · exact ⟨i-1,i,touch_left S (by rw [← e]; exact S.ang_mono (by omega)) (by simp [e]),
      touch_right S e.le (by rw [← e]; exact sector_lt S _), .inr (by omega)⟩
  rcases k.eq_or_lt with e|k
  · exact ⟨i,i+1,touch_left S h e.le,touch_right S e.ge (by rw [e]; exact sector_lt S _),.inr rfl⟩
  exact ⟨i,i,touch_left S h k.le,touch_right S h.le k,.inl rfl⟩

lemma exists_touch (θ : ℝ) (t : Bool) : ∃ i, Touch S θ t i := by
  obtain ⟨i,j,h,k,-⟩ := touch_pair S θ
  cases t
  · exact ⟨i,h⟩
  · exact ⟨j,k⟩

variable {S} {t u : Bool}

lemma Touch.unique (h : Touch S θ t i) (h' : Touch S θ t j) : i = j := by
  obtain ⟨ε,hi,hj⟩ := (h.and h').exists
  exact interior_unique _ hi hj

lemma Touch.change (hi : Touch S θ false i) (hj : Touch S θ true j) :
    j = i ∨ j = i+1 := by
  obtain ⟨i',j',hi',hj',h⟩ := touch_pair S θ
  rwa [hi.unique hi',hj.unique hj']

lemma Touch.limit (h : Touch S θ t i) : θ + 3/2 ∈ Icc (S.angle i) (S.angle (i+1)) :=
  isClosed_Icc.mem_of_tendsto ((shift_tendsto θ t).add_const (3/2))
    (h.mono fun _ hz => ⟨hz.1.le,hz.2.le⟩)

lemma Touch.lit (h : Touch S θ t i) : Lit (S.angle i) θ t := by
  filter_upwards [h] with ε hz
  exact before_pos rfl (by linarith [hz.2,S.short i]) hz.1

lemma Touch.not_lit (h : Touch S θ t i) : ¬ Lit (S.angle (i+1)) θ t := by
  intro k
  obtain ⟨ε,hz,pos⟩ := (h.and k).exists
  exact pos.asymm (after_neg rfl hz.2 (by linarith [hz.1,S.short i]))

lemma Touch.color_of_lit (h : Touch S θ t i)
    (l : Lit (S.angle j) θ t) (r : ¬ Lit (S.angle (j+1)) θ t) :
    S.color i = S.color j := by
  obtain ⟨ε,hz,pos,neg⟩ := (h.and (l.and (Regal.not_lit r))).exists
  obtain ⟨z,mem,e⟩ := crossing (sector_lt S j) pos neg
  exact interior_color _ hz mem e.symm

lemma Touch.lit_after (h : Touch S θ t i) (ha : Ahead θ t φ u) :
    Lit (S.angle i) φ u ∨ Lit (S.angle (i+1)) φ u := by
  apply lit_endpoint (S.short i)
  filter_upwards [h,ha] with ε hz pos
  exact ⟨_,⟨hz.1.le,hz.2.le⟩,pos⟩

end OAI.Geometry.PlaneColoring.Regal
