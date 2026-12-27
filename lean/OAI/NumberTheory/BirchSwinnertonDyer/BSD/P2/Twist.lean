module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BoxCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Box

@[expose] public section

noncomputable section


/-!
# Boxes on windows and as twists

Inflation on a larger axis set. Conversion to and from twists.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Box

open scoped Classical

variable {I J P : Type*} [AddCommGroup P] {r : P}
variable (k : I ↪ J)

def padded (D : Box I r) (j : J) : P :=
  (if h : ∃ i, k i = j then D h.choose - r else 0) + r

private lemma padded_hit (D : Box I r) (i : I) : padded k D (k i) = D i := by
  let h : ∃ a, k a = k i := ⟨_,rfl⟩
  rw [padded,_root_.dite_eq_left h,k.injective h.choose_spec,sub_add_cancel]

private lemma padded_miss (D : Box I r) {j : J} (h : j ∉ Set.range k) :
    padded k D j = r := by rw [padded,_root_.dite_eq_right (show ¬∃ i, k i = j from h),zero_add]

private lemma padded_live (D : Box I r) : {j | padded k D j ≠ r} = k '' D.live := by
  ext j
  by_cases h : j ∈ Set.range k
  · obtain ⟨i,rfl⟩ := h; simp [padded_hit]
  · exact iff_of_false (not_not.mpr (padded_miss k D h)) (fun hj => h (Set.image_subset_range _ _ hj))

/-- Extend with passive axes. Poles defeq those of Twist.inflate. -/
def inflate (D : Box I r) : Box J r :=
  ⟨padded k D, by rw [padded_live]; exact D.finite_live.image k⟩

@[simp] lemma inflate_hit (D : Box I r) (i) : inflate k D (k i) = D i := padded_hit ..

@[simp] lemma inflate_miss (D : Box I r) {j} (h : j ∉ Set.range k) :
    inflate k D j = r := padded_miss _ _ h

@[simp] lemma live_inflate (D : Box I r) : (inflate k D).live = k '' D.live := padded_live ..

@[simp] lemma inflate_base : inflate k (base : Box I r) = base := by
  ext j; by_cases h : j ∈ Set.range k
  · obtain ⟨_,rfl⟩ := h; simp
  · simp [h]

@[simp] lemma inflate_le [Preorder P] (D E : Box I r) :
    inflate k D ≤ inflate k E ↔ D ≤ E := by
  refine ⟨fun h i => by simpa using h (k i), fun h j => ?_⟩
  by_cases hj : j ∈ Set.range k
  · obtain ⟨i,rfl⟩ := hj; simpa using h i
  · simp [hj]

lemma inflate_update (D : Box I r) (i) (p) :
    inflate k (D.update i p) = (inflate k D).update (k i) p := by
  ext j
  by_cases hj : j ∈ Set.range k
  · obtain ⟨_,rfl⟩ := hj; simp [update_apply]
  · simp [hj, show j ≠ k i from fun e => hj ⟨_,e.symm⟩]

/-- Box on a finite window. -/
def window (r : P) {I J : Type*} [Finite I] (k : I ↪ J) (p : I → P) : Box J r :=
  inflate k ⟨p,Set.toFinite _⟩

section
variable [Finite I] (p : I → P)

@[simp] lemma window_hit (i) : window r k p (k i) = p i := inflate_hit ..

@[simp] lemma window_miss {j} (h : j ∉ Set.range k) : window r k p j = r := inflate_miss _ _ h

lemma window_live : (window r k p).live ⊆ Set.range k := by
  rw [window,live_inflate]
  exact Set.image_subset_range ..

@[simp] lemma window_base : window r k (fun _ => r) = base := inflate_base k

@[simp] lemma window_le [Preorder P] (q) :
    window r k p ≤ window r k q ↔ p ≤ q := inflate_le ..

lemma window_update [DecidableEq I] (i : I) (v : P) :
    window r k (Function.update p i v) = (window r k p).update (k i) v := by
  ext j
  by_cases hj : j ∈ Set.range k
  · obtain ⟨_,rfl⟩ := hj; simp [update_apply, Function.update_apply]
  · simp [hj, show j ≠ k i from fun e => hj ⟨_,e.symm⟩]

lemma window_self (D : Box J r) (h : D.live ⊆ Set.range k) :
    window r k (fun i => D (k i)) = D := by
  ext j
  by_cases hj : j ∈ Set.range k
  · obtain ⟨_,rfl⟩ := hj; simp
  · rw [window_miss _ _ hj]; exact (by_contradiction (fun e => hj (h e))).symm
end

variable (S : Type*) [AddCommGroup S] [PartialOrder S] [SeamFlip S]

section
omit [AddCommGroup P]

/-- Rectangle twist. -/
def twist (D : Box I r) : Twist I P S := .rectangle D.pole

@[simp] lemma twist_pole (D : Box I r) : (D.twist S).pole = D.pole := rfl

@[simp] lemma twist_seam (D : Box I r) : (D.twist S).seam = 0 := rfl

@[simp] lemma twist_le [PartialOrder P] (D E : Box I r) :
    D.twist S ≤ E.twist S ↔ D ≤ E := ⟨fun h => h.1, fun h => ⟨h,le_rfl⟩⟩

@[simp] lemma twist_base : (base : Box I r).twist S = .base r := rfl

end

@[simp] lemma twist_live (D : Box I r) : (D.twist S).live r = D.live := by
  ext i
  rw [← not_iff_not, Twist.notMem_live, twist_pole, mem_live, not_ne_iff]
  exact and_iff_left (fun _ => rfl)

lemma twist_inflate_pole (D : Box I r) :
    ((D.twist S).inflate r k).pole = (inflate k D).pole := rfl

end BSD.P2.Box

namespace BSD.P2.Twist

variable {I P S : Type*} [AddCommGroup P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable {r : P} (D : Twist I P S)

lemma box_support : {i | D.pole i ≠ r} ⊆ D.live r :=
  fun _ hi => by_contradiction (fun h => hi (pole_of_notMem_live h))

/-- Pole box. -/
@[instance_reducible]
def box (h : (D.live r).Finite) : Box I r :=
  ⟨D.pole, h.subset D.box_support⟩

@[simp] lemma box_pole (h : (D.live r).Finite) : (D.box h).pole = D.pole := rfl

lemma box_live (h : (D.live r).Finite) : (D.box h).live ⊆ D.live r := D.box_support

lemma twist_box (h : (D.live r).Finite) (e : D.seam = 0) :
    (D.box h).twist S = D := Twist.ext rfl e.symm

@[simp] lemma box_twist (D : Box I r) (h : ((D.twist S).live r).Finite) :
    (D.twist S).box h = D := rfl

end BSD.P2.Twist

end OAI.NumberTheory.BirchSwinnertonDyer
