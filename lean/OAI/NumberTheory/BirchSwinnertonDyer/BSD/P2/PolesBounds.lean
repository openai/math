module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Size
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! Bounds on poles. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Bounding label support in controlled families: prime or 1; absolute time. -/
def Label.size : Label → ℝ := Sum.elim (fun x => x.base.size) (fun z => |z.t|)

@[simp] lemma Label.size_inl (x) : size (.inl x) = x.base.size := rfl
@[simp] lemma Label.size_inr (z) : size (.inr z) = |z.t| := rfl

lemma Label.size_nonneg (x : Label) : 0 ≤ size x := by cases x <;> simp

namespace Pole

/-- Absolute depths and support radius bounded by `B`. -/
structure BoundedBy (p : Pole) (B : ℝ) : Prop where
  depth (x) : |p x| ≤ B
  size {x} : p x ≠ 0 → Label.size x ≤ B

lemma exists_boundedBy (p : Pole) : ∃ B, p.BoundedBy B := by
  obtain ⟨D,_,hD⟩ := p.exists_bound
  obtain ⟨T,_,hT⟩ := p.exists_timeBound
  obtain ⟨S,hS⟩ := (p.finite_baseSupport.image (fun v => (v.size : ℝ))).bddAbove
  refine ⟨D ⊔ (S ⊔ T), fun x => (hD x).trans le_sup_left, ?_⟩
  rintro (x|z) h
  · exact (hS ⟨_, mem_baseSupport h, rfl⟩).trans (le_sup_left.trans le_sup_right)
  · exact (hT z h).le.trans (le_sup_right.trans le_sup_right)

namespace BoundedBy

variable {p q : Pole} {B C : ℝ}

lemma nonneg (hp : p.BoundedBy B) : 0 ≤ B := (abs_nonneg _).trans (hp.depth (.inr 1))

lemma mono (hp : p.BoundedBy B) (h : B ≤ C) : p.BoundedBy C where
  depth x := (hp.depth x).trans h
  size hx := (hp.size hx).trans h

lemma zero : (0 : Pole).BoundedBy 0 := ⟨by simp, by simp⟩

lemma of_le (hp : p.BoundedBy B) (h : |q| ≤ |p|) : q.BoundedBy B where
  depth x := (h x).trans (hp.depth x)
  size {x} hx := hp.size (abs_pos.mp ((abs_pos.mpr hx).trans_le (h x)))

lemma abs (hp : p.BoundedBy B) : |p|.BoundedBy B := hp.of_le (by simp)
lemma neg (hp : p.BoundedBy B) : (-p).BoundedBy B := hp.of_le (by simp)

lemma add (hp : p.BoundedBy B) (hq : q.BoundedBy C) : (p+q).BoundedBy (B+C) where
  depth x := (abs_add_le ..).trans (add_le_add (hp.depth x) (hq.depth x))
  size {x} hx := by
    by_cases h : p x = 0
    · exact (hq.size (by simpa [h] using hx)).trans (le_add_of_nonneg_left hp.nonneg)
    · exact (hp.size h).trans (le_add_of_nonneg_right hq.nonneg)

lemma smul (hp : p.BoundedBy B) (a : ℝ) : (a • p).BoundedBy (max (|a| * B) B) where
  depth x := by
    rw [smul_apply, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hp.depth x) (abs_nonneg _)).trans (le_max_left ..)
  size hx := (hp.size (right_ne_zero_of_mul hx)).trans (le_max_right ..)

lemma mul (hp : p.BoundedBy B) (hq : q.BoundedBy C) :
    (p*q).BoundedBy (max (B*C) B) where
  depth x := by
    rw [mul_apply, abs_mul]
    exact (mul_le_mul (hp.depth x) (hq.depth x) (abs_nonneg _) hp.nonneg).trans (le_max_left ..)
  size hx := (hp.size (left_ne_zero_of_mul hx)).trans (le_max_right ..)

lemma band (a b) : (band a b).BoundedBy (max 1 (max |a| |b|)) where
  depth x := by
    apply le_trans _ (le_max_left ..)
    cases x with
    | inl => simp
    | inr => rw [band_inr]; split <;> simp
  size {x} hx := by
    cases x with
    | inl => simp at hx
    | inr z =>
      rw [band_inr] at hx
      split at hx
      · rename_i h
        apply le_trans _ (le_max_right ..)
        exact abs_le.mpr ⟨(neg_le.mp ((neg_le_abs a).trans (le_max_left ..))).trans h.1,
          h.2.le.trans ((le_abs_self b).trans (le_max_right ..))⟩
      · contradiction

end BoundedBy

lemma boundedBy_atBase (v : Place ℚ) : (atBase v).BoundedBy v.size where
  depth x := by
    apply le_trans _ (show (1 : ℝ) ≤ v.size from by exact_mod_cast v.size_pos)
    rw [atBase_apply]; split <;> simp
  size {x} hx := by
    cases x with
    | inr => simp at hx
    | inl y =>
      rw [atBase_inl] at hx
      split at hx <;> simp_all

/-- Size box; one unit of depth. -/
def fence (B : ℝ) : Pole :=
  band (-B) B + ∑ v ∈ Place.small B, atBase v

lemma fence_inl (B x) : fence B (.inl x) = if (x.base.size : ℝ) ≤ B then 1 else 0 := by
  classical
  simp [fence, atBase_inl]

lemma fence_inr (B z) : fence B (.inr z) = if z.t ∈ Set.Ico (-B) B then 1 else 0 := by
  simp [fence, band_inr]

@[simp] lemma atLevel_fence (B F) : (fence B).AtLevel F :=
  (atLevel_band ..).add (.sum (by simp))

lemma fence_nonneg (B) : 0 ≤ fence B :=
  add_nonneg (band_nonneg _ _) (Finset.sum_nonneg (fun _ _ => atBase_nonneg _))

lemma boundedBy_fence (B) : (fence B).BoundedBy (max 1 B) where
  depth x := by
    apply le_trans _ (le_max_left ..)
    cases x with
    | inl => rw [fence_inl]; split <;> simp
    | inr => rw [fence_inr]; split <;> simp
  size {x} hx := by
    apply le_trans _ (le_max_right ..)
    cases x with
    | inl => rw [fence_inl] at hx; split at hx; assumption; contradiction
    | inr =>
      rw [fence_inr] at hx
      split at hx
      · rename_i h
        exact abs_le.mpr ⟨h.1,h.2.le⟩
      · contradiction

lemma width_fence {B} (h : 0 ≤ B) : (fence B).width ≤ 3 * B := by
  have hs : ((Place.small B).card : ℝ) ≤ B :=
    (Nat.cast_le.mpr (Place.card_small_le B)).trans (Nat.floor_le h)
  simp [fence, posPart_eq_self.mpr (add_nonneg h h)]
  linarith

lemma fence_of_lt {x B} (h : Label.size x < B) : fence B x = 1 := by
  cases x with
  | inl => rw [fence_inl]
           exact _root_.ite_eq_left h.le
  | inr => rw [fence_inr, _root_.ite_eq_left ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2⟩]

lemma abs_width_le (p : Pole) : |p.width| ≤ |p|.width := by
  have h := width_le_width (neg_le_abs p)
  rw [width_neg] at h
  exact abs_le.mpr ⟨neg_le.mp h, width_le_width (le_abs_self p)⟩

lemma BoundedBy.le_fence {p : Pole} {B C} (hp : p.BoundedBy B) (h : B < C) :
    |p| ≤ B • fence C := by
  intro x
  rw [abs_apply, smul_apply]
  by_cases hx : p x = 0
  · rw [hx, abs_zero]; exact mul_nonneg hp.nonneg (fence_nonneg _ _)
  · rw [fence_of_lt ((hp.size hx).trans_lt h), mul_one]
    exact hp.depth x

lemma BoundedBy.width {p : Pole} {B} (hp : p.BoundedBy B) :
    |p.width| ≤ B * (3 * (B+1)) := by
  refine (abs_width_le p).trans ((width_le_width (hp.le_fence (lt_add_one B))).trans ?_)
  rw [width_smul]
  exact mul_le_mul_of_nonneg_left (width_fence (add_nonneg hp.nonneg zero_le_one)) hp.nonneg

end Pole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
