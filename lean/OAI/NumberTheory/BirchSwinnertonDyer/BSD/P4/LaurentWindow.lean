module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Proper

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.P4.Laurent
open Wide

variable {V : Type}



/-! Window parameters: finite open set s, closed poles a. -/

open Classical in
def patch (s : Finset V) (a : Pole V) (x : s → ℝ) : Pole V :=
  Finsupp.ofSupportFinite
    (fun v => if h : v ∈ s then x ⟨v,h⟩ else a v)
    ((s ∪ a.support).finite_toSet.subset fun v hv => by
      by_cases h : v ∈ s
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (by simpa [h] using hv))

def fill (s : Finset V) (a : Pole V) (z : ℝ) : Pole V :=
  patch s a (fun _ => z)

section
variable (s : Finset V) (a : Pole V) (x : s → ℝ) (z : ℝ) {v : V}

@[simp] lemma patch_mem (h : v ∈ s) : patch s a x v = x ⟨v,h⟩ :=
  _root_.dite_eq_left h

@[simp] lemma patch_notMem (h : v ∉ s) : patch s a x v = a v :=
  _root_.dite_eq_right h

@[simp] lemma patch_val (v : s) : patch s a x v = x v :=
  patch_mem _ _ _ v.2

@[simp] lemma fill_mem (h : v ∈ s) : fill s a z v = z :=
  patch_mem s a (fun _ => z) h

@[simp] lemma fill_notMem (h : v ∉ s) : fill s a z v = a v :=
  patch_notMem _ _ _ h

@[simp] lemma fill_val (v : s) : fill s a z v = z :=
  fill_mem _ _ _ v.2

@[simp] lemma fill_fill (w : ℝ) : fill s (fill s a z) w = fill s a w := by
  ext v; by_cases h : v ∈ s <;> simp [h]

@[simp] lemma fill_zero_zero : fill s 0 0 = 0 := by
  ext v; by_cases h : v ∈ s <;> simp [h]

lemma covers_patch : Covers s a (patch s a x) :=
  fun _ h => (patch_notMem _ _ _ h).le

lemma patch_covers : Covers s (patch s a x) a :=
  fun _ h => (patch_notMem _ _ _ h).ge

lemma covers_fill : Covers s a (fill s a z) :=
  covers_patch ..

lemma fill_covers : Covers s (fill s a z) a :=
  patch_covers ..

lemma fill_mono : Monotone (fill s a) := by
  intro z w h v
  by_cases e : v ∈ s
  · simpa [e] using h
  · simp [e]

lemma deg_fill_zero (z) : deg (fill s 0 z) = s.card * z := by
  unfold deg
  rw [Finsupp.sum_of_support_subset _ (s:=s)]
  · rw [Finset.sum_congr (g := fun _ => z) rfl (fun _ h => fill_mem _ _ _ h)]
    simp
  · intro v h
    by_contra e
    simp [e] at h
  · simp

lemma deg_fill : deg (fill s a z) = deg (fill s a 0) + s.card * z := by
  have : fill s a z = fill s a 0 + fill s 0 z := by
    ext v; by_cases h : v ∈ s <;> simp [h]
  rw [this,deg_add,deg_fill_zero]

end

end Laurent
namespace Wide.Covers

open Laurent

variable {V : Type} {s t : Finset V} {a b c : Pole V}

lemma refl (s : Finset V) (a : Pole V) : Covers s a a :=
  fun _ _ => le_rfl

lemma trans (h : Covers s a b) (g : Covers s b c) : Covers s a c :=
  fun _ e => (g e).trans (h e)

lemma of_le (h : b ≤ a) : Covers s a b :=
  fun _ _ => h _

lemma subset (h : Covers s a b) (hs : s ⊆ t) : Covers t a b :=
  fun _ e => h (fun x => e (hs x))

lemma sup (h : Covers s a b) (g : Covers s a c) : Covers s a (b ⊔ c) :=
  fun _ e => max_le (h e) (g e)

lemma le_of_mem (h : Covers s a b) (g : ∀ v ∈ s, b v ≤ a v) : b ≤ a :=
  fun v => by by_cases e : v ∈ s; exact g v e; exact h e

lemma le_fill (h : Covers s a b) {z : ℝ} (g : ∀ v ∈ s, b v ≤ z) : b ≤ fill s a z :=
  ((fill_covers s a z).trans h).le_of_mem (fun v e => by rw [fill_mem _ _ _ e]; exact g v e)

lemma fill_le (h : Covers s a b) {z : ℝ} (g : ∀ v ∈ s, z ≤ a v) : fill s b z ≤ a :=
  (h.trans (covers_fill s b z)).le_of_mem (fun v e => by rw [fill_mem _ _ _ e]; exact g v e)

lemma exists_fill (h : Covers s a b) (k : ℤ) : ∃ n : ℤ, k ≤ n ∧ b ≤ fill s a n :=
  let ⟨z,hz⟩ := (s.finite_toSet.image b).bddAbove
  ⟨max k ⌈z⌉,le_max_left ..,h.le_fill fun _ e =>
    (hz ⟨_,e,rfl⟩).trans (Int.ceil_le.mp (le_max_right ..))⟩

end Wide.Covers

namespace Wide.SmallPole

open Laurent

variable {V I : Type} {h : V → ℝ} {u : I → ℝ} {s : I → Finset V} {a : I → Pole V}

lemma patch (ha : SmallPole h u a) (hs : SmallSet h u s) {x : ∀ i, s i → ℝ}
    (hx : Moderate (fun p : Σ i, s i => u p.1) (fun p => x p.1 p.2)) :
    SmallPole h u (fun i => patch (s i) (a i) (x i)) := by
  classical
  obtain ⟨P,hp⟩ := hx.bound
  apply mk
  · refine (hs.union ha.support).subset (fun i v hv => ?_)
    by_cases e : v ∈ s i
    · exact Finset.mem_union_left _ e
    · exact Finset.mem_union_right _ (by simpa [e] using hv)
  · let b := ((Poly.refl u).abs.growth P).exp
    refine ((b.max ha.moderate).comp Sigma.fst).of_le' ?_
    rintro ⟨i,⟨v,_⟩⟩
    change |Laurent.patch (s i) (a i) (x i) v| ≤ _
    by_cases e : v ∈ s i
    · rw [patch_mem _ _ _ e]
      exact le_max_of_le_left (hp ⟨i,v,e⟩)
    · rw [patch_notMem _ _ _ e]
      exact le_max_of_le_right (abs_le_height ..)

lemma fill (ha : SmallPole h u a) (hs : SmallSet h u s) {z} (hz : Moderate u z) :
    SmallPole h u (fun i => fill (s i) (a i) (z i)) :=
  ha.patch hs (hz.comp Sigma.fst)

end Wide.SmallPole

namespace Laurent
open Wide

variable {C : Type*} [Category* C] [Preadditive C] {V I : Type}

/-- Canonical head magnitude for both sides of a Laurent model. -/
def radius (X : Wide V C) (s : Finset V) (a : Pole V) : ℤ :=
  max 1 ⌈max X.ceil (-X.floor) + |deg (fill s a 0)|⌉

section
variable (X : Wide V C) (s : Finset V) (a : Pole V)

lemma radius_pos : 0 < radius X s a :=
  lt_of_lt_of_le zero_lt_one (le_max_left ..)

lemma radius_lower :
    max X.ceil (-X.floor) + |deg (fill s a 0)| ≤ radius X s a :=
  Int.ceil_le.mp (le_max_right ..)

lemma radius_upper :
    (radius X s a : ℝ) ≤ max 1 (max X.ceil (-X.floor) + |deg (fill s a 0)| + 1) := by
  simp only [radius, Int.cast_max, Int.cast_one]
  exact max_le_max le_rfl (Int.ceil_lt_add_one _).le

lemma radius_le_card_mul (hs : s.Nonempty) :
    (radius X s a : ℝ) ≤ s.card * (radius X s a : ℝ) :=
  le_mul_of_one_le_left (by exact_mod_cast (radius_pos X s a).le)
    (by exact_mod_cast hs.card_pos)

variable {s}

lemma radius_high (hs : s.Nonempty) : X.High (fill s a (radius X s a)) := by
  change X.ceil ≤ _
  rw [deg_fill]
  linarith [radius_lower X s a, radius_le_card_mul X s a hs, le_max_left X.ceil (-X.floor),
    neg_le_abs (deg (fill s a 0))]

lemma radius_low (hs : s.Nonempty) : X.Low (fill s a (-(radius X s a : ℝ))) := by
  change _ ≤ X.floor
  rw [deg_fill]
  linarith [radius_lower X s a, radius_le_card_mul X s a hs, le_max_right X.ceil (-X.floor),
    le_abs_self (deg (fill s a 0))]

end

lemma moderate_radius {X : I → Wide V C} {s : I → Finset V} {a : I → Pole V} {u : I → ℝ}
    (hc : Moderate u fun i => (X i).ceil)
    (hf : Moderate u fun i => (X i).floor)
    (hd : Moderate u fun i => deg (fill (s i) (a i) 0)) :
    Moderate u (fun i => radius (X i) (s i) (a i)) :=
  (Moderate.const _ (1:ℤ)).int_max ((hc.max hf.neg).add hd.abs).ceil

end Laurent
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
