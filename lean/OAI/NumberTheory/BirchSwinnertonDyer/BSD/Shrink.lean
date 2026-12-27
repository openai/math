module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonBasic

/-!
# Shrinking

Window restriction at fixed center and base (`Ribbon.Shrink`).
Also, time support of a star.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open P3.Stars P2

namespace P3.Stars.Aster

variable {ι κ G : Type}

variable (A : Aster ι G) {i : ι} {t : ι → ℝ}

/-- Time support: all leaves' windows have positive thickness
(each in some colour). -/
def times : Set (ι → ℝ) :=
  {t | ∀ i, A.Leaf i → ∃ g, 0 < A.wind i g (t i - t A.root)}

lemma mem_times :
    t ∈ A.times ↔ ∀ i, A.Leaf i → ∃ g, 0 < A.wind i g (t i - t A.root) := Iff.rfl

lemma mem_times_congr {t' : ι → ℝ}
    (h : ∀ i, A.Leaf i → t i - t A.root = t' i - t' A.root) :
    t ∈ A.times ↔ t' ∈ A.times := by
  simp +contextual only [mem_times, h]

variable [Group G]

lemma mem_times_positive :
    t ∈ A.times ↔ ∃ g, A.Positive t g := by
  classical
  refine ⟨fun h => ?_, fun ⟨_, p⟩ i hi => ⟨_, p i hi⟩⟩
  refine ⟨fun i => if hi : A.Leaf i then (h i hi).choose else 1, fun i hi => ?_⟩
  have r : ¬ A.Leaf A.root := fun h => h.2 rfl
  simpa only [_root_.dite_eq_left hi, _root_.dite_eq_right r, inv_one, mul_one] using (h i hi).choose_spec

lemma times_image : A.times = Box.t '' A.mask := by
  ext
  simp only [mem_times_positive, positive_iff]
  exact ⟨fun ⟨_, x, hx, xt, _⟩ => ⟨x, hx, xt⟩, fun ⟨x, hx, xt⟩ => ⟨_, x, hx, xt, rfl⟩⟩

lemma mem_times_of_mem {x} (h : x ∈ A.mask) : x.t ∈ A.times :=
  A.times_image ▸ Set.mem_image_of_mem _ h

lemma times_nonempty : A.times.Nonempty ↔ A.mask.Nonempty := by
  rw [times_image, Set.image_nonempty]

lemma times_anti {A B : Aster ι G} (h : A ≤ B) : B.times ⊆ A.times := by
  rw [times_image, times_image]
  exact Set.image_mono h.2

omit [Group G] in
@[simp] lemma mem_times_rename (e : ι ↪ κ) (x : κ → ℝ) :
    x ∈ (A.rename e).times ↔ (x ∘ e) ∈ A.times := by
  constructor
  · intro h i hi
    simpa using h _ ((A.rename_leaf ..).mpr hi)
  · intro h j hj
    obtain ⟨i, hi, rfl⟩ := A.exists_of_rename_leaf e hj
    simpa using h i hi

@[simp] lemma times_uniform (A : Aster ι Unit) :
    A.uniform.times = A.times := by
  ext
  exact ⟨fun h i hi => (h i hi).elim fun _ e => ⟨(), e⟩,
    fun h i hi => (h i hi).elim fun _ e => ⟨1, e⟩⟩

lemma mem_times_spoke (A : Aster ι GQ) :
    t ∈ A.times ↔ ∀ i, A.Leaf i → t i - t A.root ∈ (A.spoke i).times := Iff.rfl

end P3.Stars.Aster

namespace P4.Ribbon

/-- `Aster.times` on the underlying star. -/
def times (x : Ribbon) : Set (ℝ → ℝ) := x.star.times

lemma mem_times (x : Ribbon) {t : ℝ → ℝ} :
    t ∈ x.times ↔ ∀ i ∈ x.leaves, t i - t x.star.root ∈ (x.star.spoke i).times := by
  simp only [times, Aster.mem_times_spoke, mem_leaves]

/-- Window shrink at fixed face, center, bases, coefficient, and bookkeeping scale. -/
structure Shrink (x y : Ribbon) : Prop where
  face : x.star.face = y.star.face
  root : x.star.root = y.star.root
  base : x.base = y.base
  coeff : x.coeff = y.coeff
  scale : x.scale = y.scale
  spoke : ∀ i ∈ x.leaves, y.star.spoke i ≤ x.star.spoke i

variable {x y z : Ribbon} {i : ℝ} {d : Pole} {s : Set ℝ}

namespace Shrink

lemma refl (x : Ribbon) : x.Shrink x := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => le_rfl⟩

lemma leaves (h : x.Shrink y) : x.leaves = y.leaves := by
  simp only [Ribbon.leaves, h.root, h.face]

lemma leaf (h : x.Shrink y) (i : ℝ) : x.star.Leaf i ↔ y.star.Leaf i := by
  rw [← mem_leaves, ← mem_leaves, h.leaves]

lemma trans (h : x.Shrink y) (k : y.Shrink z) : x.Shrink z :=
  ⟨h.face.trans k.face, h.root.trans k.root, h.base.trans k.base,
    h.coeff.trans k.coeff, h.scale.trans k.scale,
    fun i hi => (k.spoke i (h.leaves ▸ hi)).trans (h.spoke i hi)⟩

lemma le (h : x.Shrink y) : x.star ≤ y.star :=
  Aster.le_root h.face.subset h.root fun i hi => h.spoke i (x.mem_leaves.mpr hi)

lemma times (h : x.Shrink y) : y.times ⊆ x.times := Aster.times_anti h.le

lemma word (h : x.Shrink y) : x.word = y.word := by
  simp only [Ribbon.word, h.coeff, h.root]

lemma width (h : x.Shrink y) : x.width = y.width := by
  ext; simp only [Ribbon.width, h.base]

lemma live (h : x.Shrink y) (d : Pole) : x.live d = y.live d := by
  simp only [Ribbon.live, h.face, h.base]

lemma support (h : x.Shrink y) (d : Pole) : x.support d = y.support d := by
  unfold Ribbon.support; rw [h.live]

lemma good (h : x.Shrink y) (hx : x.Good d s) (ha : y.star.Arithmetic) : y.Good d s :=
  hx.of (h.live d).symm.subset ha
    (fun i hi => h.width ▸ hx.spectator i (h.face ▸ hi)) (h.scale ▸ hx.pos)

lemma keep (h : x.Shrink y) (t : Set ℝ) : (x.keep t).Shrink (y.keep t) := by
  refine ⟨?_, h.root, h.base, h.coeff, h.scale, fun i hi => h.spoke i (x.leaves_keep t hi)⟩
  ext; simp only [mem_face_keep, h.face, h.root]

lemma of_le (le : x.star ≤ y.star) (face : x.star.face = y.star.face)
    (root : x.star.root = y.star.root) (base : x.base = y.base)
    (coeff : x.coeff = y.coeff) (scale : x.scale = y.scale)
    (hne : y.times.Nonempty) : x.Shrink y :=
  ⟨face, root, base, coeff, scale, fun _ hi => Aster.wind_le_of_le le root
    (y.star.times_nonempty.mp hne) (x.mem_leaves.mp hi)⟩

end Shrink

/-- All spokes short, using `Stars.ShortWind`. -/
def Short (x : Ribbon) (ℓ : ℝ) : Prop :=
  ∀ i ∈ x.leaves, ShortWind ℓ (x.star.spoke i)

/-- At a finite place p, each span of time strictly less than log p. -/
abbrev ShortAt (x : Ribbon) (p : Nat.Primes) : Prop :=
  x.Short (Real.log (p.val : ℝ))

variable {ℓ ℓ' : ℝ}

lemma Short.mono (h : x.Short ℓ) (k : ℓ ≤ ℓ') : x.Short ℓ' :=
  fun i hi => (h i hi).mono k

lemma Short.shrink (h : x.Short ℓ) (k : x.Shrink y) : y.Short ℓ :=
  fun i hi => (h i (k.leaves ▸ hi)).of_le (k.spoke i (k.leaves ▸ hi))

lemma Short.keep (h : x.Short ℓ) (t : Set ℝ) : (x.keep t).Short ℓ :=
  fun i hi => h i (x.leaves_keep t hi)

lemma short_iff (hx : x.star.Arithmetic) (hp : 0 < ℓ) :
    x.Short ℓ ↔ ∀ i ∈ x.leaves, (x.star.spoke i).span < ℓ :=
  forall₂_congr fun i hi => ((hx i (x.mem_leaves.mp hi)).span_lt_iff ℓ hp).symm

open Filter

lemma eventually_short (hx : x.star.Arithmetic) : ∀ᶠ ℓ in atTop, x.Short ℓ := by
  have m : ∀ᶠ ℓ in atTop, ∀ i ∈ x.leaves, (x.star.spoke i).span < ℓ :=
    (eventually_all_finset _).mpr fun _ _ => eventually_gt_atTop _
  filter_upwards [m, eventually_gt_atTop 0] with ℓ h hp
  exact (short_iff hx hp).mpr h

end P4.Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
