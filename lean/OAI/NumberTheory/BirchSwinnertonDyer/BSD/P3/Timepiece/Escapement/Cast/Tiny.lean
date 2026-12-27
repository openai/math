module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Act
public import Mathlib.Order.Filter.Basic
public import Mathlib.Tactic.Linarith

/-!
# Tiny intervals: working modulo finite subdivision
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Ramp

namespace Cast

open Category Preadditive Filter Classical

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {s t : Seg} {a b : ℝ}

abbrev Within := Seg.In

def Has (s : Seg) (a : ℝ) : Prop := s.lo ≤ a ∧ a < s.hi

theorem Within.refl (s : Seg) : Within s s := ⟨le_rfl, le_rfl⟩

theorem Within.trans {u : Seg} (h : Within u t) (k : Within t s) : Within u s :=
  ⟨k.1.trans h.1, h.2.trans k.2⟩

theorem Within.has (h : Within t s) (k : Has t a) : Has s a :=
  ⟨h.1.trans k.1, k.2.trans_le h.2⟩

structure Cut (s p q : Seg) : Prop where
  left : s.lo = p.lo
  right : s.hi = q.hi
  joint : p.hi = q.lo

variable {p q : Seg}

theorem Cut.before (h : Cut s p q) : Within p s :=
  ⟨h.left.le, by rw [h.right, h.joint]; exact q.le⟩

theorem Cut.after (h : Cut s p q) : Within q s :=
  ⟨by rw [h.left, ← h.joint]; exact p.le, h.right.ge⟩

theorem Cut.has (h : Cut s p q) (ha : Has s a) : Has p a ∨ Has q a := by
  rcases lt_or_ge a p.hi with l|l
  · exact Or.inl ⟨h.left.ge.trans ha.1, l⟩
  exact Or.inr ⟨h.joint.ge.trans l, ha.2.trans_le h.right.le⟩

def Avoid (u : Seg) (a : ℝ) : Prop := a ≤ u.lo ∨ u.hi ≤ a

theorem Within.avoid (h : Within t s) (ha : Avoid s a) : Avoid t a := by
  rcases ha with l|l
  · exact Or.inl (l.trans h.1)
  exact Or.inr (h.2.trans l)

/-- Germs on *all* positive length intervals after arbitrarily many fixed cuts. -/
def tiny : Filter Seg where
  sets := {P | ∃ S : Finset ℝ, ∀ u : Seg, u.lo < u.hi → (∀ a ∈ S, Avoid u a) → u ∈ P}
  univ_sets := ⟨∅, fun _ _ _ ↦ trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨S, h⟩ k
    exact ⟨S, fun u hu hS ↦ k (h u hu hS)⟩
  inter_sets := by
    rintro _ _ ⟨S, h⟩ ⟨T, k⟩
    exact ⟨S ∪ T, fun u hu l ↦ ⟨h u hu fun _ ha ↦ l _ (Finset.mem_union_left T ha),
      k u hu fun _ ha ↦ l _ (Finset.mem_union_right S ha)⟩⟩

theorem tiny_pos : ∀ᶠ u in tiny, u.lo < u.hi :=
  ⟨∅, fun _ hu _ ↦ hu⟩

theorem tiny_avoid (a : ℝ) : ∀ᶠ u in tiny, Avoid u a :=
  ⟨{a}, fun _ _ h ↦ h a (by simp)⟩

theorem tiny_within (s : Seg) : ∀ᶠ u in tiny, Has s u.lo → Within u s := by
  filter_upwards [tiny_avoid s.hi] with u h k
  exact ⟨k.1, h.resolve_left (not_le_of_gt k.2)⟩

theorem tiny_induction {P : Seg → Prop} (h : ∀ᶠ u in tiny, P u)
    (zero : ∀ u : Seg, u.lo = u.hi → P u)
    (cut : ∀ {u p q}, Cut u p q → P p → P q → P u) (s : Seg) : P s := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ, ∀ u : Seg, (∀ a ∈ S, Avoid u a) → P u := by
    obtain ⟨S, h⟩ := h
    refine ⟨S, fun u hu ↦ ?_⟩
    rcases lt_or_eq_of_le u.le with l | l
    · exact h u l hu
    exact zero u l
  induction S using Finset.induction_on with
  | empty => exact hS s (by simp)
  | @insert a S _ ih =>
      apply ih
      intro u hu
      have sub (v) (hvu : Within v u) (ha : Avoid v a) : P v := by
        apply hS
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ha
        exact hvu.avoid (hu b hb)
      rcases le_total a u.lo with l | l
      · exact sub u (.refl _) (.inl l)
      rcases le_total u.hi a with r | r
      · exact sub u (.refl _) (.inr r)
      have c : Cut u ⟨_, _, l⟩ ⟨_, _, r⟩ := ⟨rfl, rfl, rfl⟩
      exact cut c (sub _ c.before (.inr le_rfl)) (sub _ c.after (.inl le_rfl))

/-- Lifted/loose stage, adjusted for the upper endpoint. -/
def lift (s : Seg) : Act where
  wet := -s.lo
  dry := s.hi
  gate := 0
  live := False
  depth := 0
  positive := le_rfl
  good _ := by linarith [s.le]

theorem width_lift (s : Seg) : (lift s).width = s.w := by
  simp [Act.width, lift, Seg.w, sub_eq_add_neg, add_comm]

theorem Within.le (h : Within t s) : lift t ≤ lift s :=
  ⟨neg_le_neg h.1, h.2, le_rfl, False.elim, False.elim⟩

theorem cut_lift (h : Cut s p q) :
    Delta (step (C := C) h.before.le) (step h.after.le) := by
  apply step_split
  exact ⟨id, Or.inl (congrArg Neg.neg h.left.symm), Or.inr h.right.symm, Or.inl rfl, by
    simp only [width_lift, Seg.w, h.left, h.right, h.joint]; linarith⟩

theorem lift_zero (h : s.lo = s.hi) : 𝟙 (mark C (lift s)) = 0 := by
  have c : Cut s s s := ⟨rfl, rfl, h.symm⟩
  have d := cut_lift (C := C) c
  exact d.i_proj.symm.trans d.j_proj

theorem lift_ext {x : Act} (f g : Hop C (lift s) x)
    (h : ∀ᶠ u in tiny, ∀ h : Within u s, step h.le ≫ f = step h.le ≫ g) :
    f = g := by
  have d := tiny_induction h ?_ ?_ s (.refl s)
  · simpa using d
  · intro u hu hus
    rw [← id_comp (step hus.le), lift_zero hu, zero_comp, zero_comp, zero_comp]
  · intro u p q c hp hq hus
    apply (cut_lift c).ext
    · simp only [step_comp_assoc]
      exact hp (c.before.trans hus)
    · simp only [step_comp_assoc]
      exact hq (c.after.trans hus)

/-- A prescription on tiny subsegments, compatible under further subdivision
(eventually), integrates on any segment. -/
theorem lift_exists {x : Act} (f : ∀ t, Hop C (lift t) x)
    (h : ∀ᶠ t in tiny, ∀ᶠ u in tiny, ∀ h : Within u t, step h.le ≫ f t = f u)
    (s : Seg) : ∃ g : Hop C (lift s) x, ∀ᶠ u in tiny, ∀ h : Within u s, step h.le ≫ g = f u := by
  refine tiny_induction (P := fun t ↦ ∃ g : Hop C (lift t) x, ∀ᶠ u in tiny,
    ∀ h : Within u t, step h.le ≫ g = f u) (h.mono (fun _ k ↦ ⟨_, k⟩)) ?_ ?_ s
  · intro t z
    refine ⟨0, ?_⟩
    filter_upwards [tiny_pos] with u hu hut
    exact (not_le_of_gt hu ((hut.2.trans z.ge).trans hut.1)).elim
  rintro t p q c ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨g, ga, gb⟩ := (cut_lift c).desc a b
  refine ⟨g, ?_⟩
  filter_upwards [ha, hb, tiny_avoid q.lo] with u hau hbu av hut
  rcases av with l|l
  · have hu : Within u q := ⟨l, hut.2.trans c.right.le⟩
    rw [← hbu hu, ← gb, step_comp_assoc]
  · have hu : Within u p := ⟨c.left.ge.trans hut.1, l.trans c.joint.ge⟩
    rw [← hau hu, ← ga, step_comp_assoc]

/-! Exchange through an auxiliary gate, spelling out both cuts. -/
namespace Bridge

def spanSeg (s t : Seg) : Seg where
  lo := min s.lo t.lo
  hi := max s.hi t.hi
  le := (min_le_left ..).trans (s.le.trans (le_max_left ..))

theorem left : Within s (spanSeg s t) := ⟨min_le_left .., le_max_left ..⟩

theorem right : Within t (spanSeg s t) := ⟨min_le_right .., le_max_right ..⟩

def dark (s t : Seg) : Act :=
  { lift (spanSeg s t) with
    gate := -s.w
    good := by
      intro _
      have h := left (s := s) (t := t)
      simp only [lift, Seg.w]
      linarith [h.1, h.2] }

theorem dark_le : dark s t ≤ lift (spanSeg s t) :=
  ⟨le_rfl, le_rfl, neg_nonpos.mpr (sub_nonneg.mpr s.le), id, False.elim⟩

theorem gate {u : Seg} (h : Within u (spanSeg s t)) (e : s.w = u.w) :
    Delta (step (C := C) h.le) (step dark_le) := by
  apply step_split
  exact ⟨id, Or.inr rfl, Or.inr rfl, Or.inl rfl, by
    rw [width_lift, ← e]
    simp [Act.width, dark, lift]⟩

end Bridge

def ferry (e : s.w = t.w) : mark C (lift s) ≅ mark C (lift t) :=
  (Bridge.gate Bridge.left rfl).exchange (Bridge.gate Bridge.right e)

end Cast

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
