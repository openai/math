module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Pack
public import OAI.NumberTheory.Langlands.FinPlace.Row
import OAI.NumberTheory.Langlands.FinPlace.InertiaRestrict
import OAI.NumberTheory.Langlands.Scout
import OAI.NumberTheory.Langlands.CopiesBill
import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.LFieldGroup

/-!
# Crossing test

To get the crossing arrow (on windows), it will suffice to include
the corresponding specialized slot cuts *on tape*, at sufficiently
large widths. Here we verify the test for the required range, by
pitch and refinements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed Price
open scoped Ac

set_option autoImplicit false

open Set

section
variable {F K : GField}

/-- Distinguished by unramified components. Inverted labels. -/
def RowsApart (v : FinPlace K) (A B : Set K.G) : Prop :=
  ∀ g ∈ A, ∀ h ∈ B, v.row g⁻¹ ≠ v.row h⁻¹

variable {v : FinPlace K} {x z : ℝ}

lemma RowsApart.away {A B : Set K.G} (h : RowsApart v A B)
    (hw : z - x ≤ logPrime v.p) (s t : ℝ) :
    Away v (.colored x z A s) (.colored x z B t) := by
  intro p q ho
  rw [mul_eq_zero]
  by_contra! hn
  obtain ⟨hp, ha⟩ := colored_mem hn.1
  obtain ⟨hq, hb⟩ := colored_mem hn.2
  exact h _ ha _ hb (by
    rw [FinPlace.row_eq, inv_inv, ← matched_zero]
    exact (orbit_small ho hw hp hq).2)

lemma apart_of_unram {A B : Set K.G} (hr : v.ramIdx ℚ = 1)
    (hd : Disjoint A B) : RowsApart v A B := by
  intro g hg h hh e
  rw [FinPlace.row_eq, inv_inv, ← matched_zero, matched_unram hr, zpow_zero, mul_one] at e
  exact Set.disjoint_left.mp hd hg (e ▸ hh)

lemma apart_pullback (h : F ≤ K) {A B : Set F.G}
    (hr : (v.restrict (GField.incl h)).ramIdx ℚ = 1)
    (hd : Disjoint A B) :
    RowsApart v (GField.res h ⁻¹' A) (GField.res h ⁻¹' B) := by
  intro g hg g' hg' e
  rw [FinPlace.row_eq, inv_inv] at e
  have e' := v.inertia_of_commutes _ (GField.incl_res h (g⁻¹ * g')) e
  refine apart_of_unram hr hd (GField.res h g) hg (GField.res h g') hg' ?_
  rw [FinPlace.row_eq, inv_inv, ← map_inv, ← map_mul]
  exact e'

lemma colored_sub (x z : ℝ) {A B : Set K.G} (h : A ⊆ B) (t : ℝ) :
    Profile.colored x z A t ≤ Profile.colored x z B t := by
  intro p
  by_cases hp : p ∈ TimeGroup.rect x z A
  · have hp' : p ∈ TimeGroup.rect x z B :=
      TimeGroup.mem_rect.mpr
        ⟨(TimeGroup.mem_rect.mp hp).1, h (TimeGroup.mem_rect.mp hp).2⟩
    simp [Profile.colored, Profile.coe_bar, hp, hp']
  · rw [Profile.colored, Profile.coe_bar, indicator_of_notMem hp]
    exact Profile.nonneg_apply ..

lemma colored_union {I : Type} [Fintype I] (x z : ℝ)
    {A : I → Set K.G} {B : Set K.G} (he : (⋃ i, A i) = B) (t : ℝ) :
    (Finset.univ.sup fun i => Profile.colored x z (A i) t) = Profile.colored x z B t := by
  apply colored_hull
  subst B
  ext p
  simp [TimeGroup.mem_rect, exists_and_left]

lemma refined_box (h : F ≤ K) (x z : ℝ) (A : Set F.G) (t : ℝ) :
    refineSlot h (.colored x z A t) = Profile.colored x z (GField.res h ⁻¹' A) t := by
  ext p
  rfl

end

/-- Duration through which crossings are asserted (`x` for thinner,
`x + j * logPrime v.p` for thicker). -/
def budget {K : GField} (v : FinPlace K) (j : ℤ) (x s t : ℝ) :=
  (t - s) * Real.exp (min x (x + j * logPrime v.p)) * logPrime v.p

namespace Yoke

open ArithmeticGeometry.Langlands

variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
  {W U : o.Width}
local notation "K" => T.K n

/-- Test for a crossing, dual direction; include the specializations through
a specified duration whenever the first request fits. -/
def Reach (v : FinPlace K) (D : ℝ) (f g : Profile (T.K n).G) : Prop :=
  ∀ (W : o.Width), f.mass ≤ W.w → ∀ a b : ℝ, a ≤ b → b - a ≤ D →
    y.M.sp n v (y.M.slot K y.m W f) a b ≤ y.M.sp n v (y.M.slot K y.m W g) a b

variable {y} {F : GField} {v : FinPlace (T.K n)} {D : ℝ}

lemma Reach.mono {f g g' : Profile (T.K n).G} (h : y.Reach v D f g)
    (hg : g.Step) (hg' : g'.Step) (hle : g ≤ g') :
    y.Reach v D f g' :=
  fun W hw a b hab hd => (h W hw a b hab hd).trans
    ((y.M.ar n).sp_mono v (y.full.toSlots.slot_mono hg hg' hle) a b)

lemma Reach.hull [BoxBranchAPI] {I : Type} [Fintype I]
    {f : I → Profile (T.K n).G} {g : Profile (T.K n).G}
    (hf : ∀ i, (f i).Step) (hd : Pairwise fun i j => Away v (f i) (f j))
    (h : ∀ i, y.Reach v D (f i) g) :
    y.Reach v D (Finset.univ.sup f) g := by
  intro W hw a b hab ht
  rw [← y.hull_sp v _ hf hd hw hab]
  exact Finset.sup_le (fun i hi => h i W
    ((Profile.mass_le_mass (Finset.le_sup (f := f) hi)).trans hw) a b hab ht)

variable (y v)

lemma transport_test (h : F ≤ K) {f g : Profile F.G}
    (hf : f.Step) (hg : g.Step)
    (htest : ∀ (W : o.Width) (a b : ℝ), a ≤ b → b - a ≤ D →
      y.M.sp n v (y.M.slot F y.m W f) a b ≤ y.M.sp n v (y.M.slot F y.m W g) a b) :
    y.Reach v D (refineSlot h f) (refineSlot h g) := by
  obtain ⟨c⟩ := y.full.amp h
  intro W _ a b hab hd
  let S := c.copy y.m W
  rw [← c.refine_slot hf, ← c.refine_slot hg]
  change (y.M.ar n).sp v
    ((S.map (y.M.ar n).gen).up _) a b ≤
    (y.M.ar n).sp v ((S.map (y.M.ar n).gen).up _) a b
  rw [Series.sp_up, Series.sp_up]
  exact (S.map ((y.M.ar n).winAt v a b)).up.monotone (htest W a b hab hd)

variable [BoxBranchAPI] {x z s t : ℝ}

/-- Reach along a pitched pair of subfield labels. -/
theorem reach_singleton (h : F ≤ K) (g : F.G) (j : ℤ)
    (hw : z - x ≤ logPrime v.p) (hs : 0 ≤ s) (ht : s ≤ t)
    (hr : (v.restrict (GField.incl h)).ramIdx ℚ = 1) :
    let g' := g * (v.restrict (GField.incl h)).arFrob ℚ ^ j
    let l := j * logPrime v.p
    y.Reach v (budget v j x s t)
      (.colored x z (GField.res h ⁻¹' {g}) s)
      (.colored (x+l) (z+l) (GField.res h ⁻¹' {g'}) t) := by
  intro g' l
  rw [← refined_box, ← refined_box]
  exact y.transport_test v h (Profile.step_bar ..) (Profile.step_bar ..)
    (fun W a b => y.full.pitch h v y.m W x z g j s t a b hr hw hs ht)

/-- Reach along unions of pitched pairs (may add colors to the thick box). -/
theorem reach_colors (h : F ≤ K) (A B : Set F.G) (j : ℤ)
    (hw : z - x ≤ logPrime v.p) (hs : 0 ≤ s) (ht : s ≤ t)
    (hr : (v.restrict (GField.incl h)).ramIdx ℚ = 1)
    (he : ∀ g ∈ A, g * (v.restrict (GField.incl h)).arFrob ℚ ^ j ∈ B) :
    let l := j * logPrime v.p
    y.Reach v (budget v j x s t)
      (.colored x z (GField.res h ⁻¹' A) s)
      (.colored (x+l) (z+l) (GField.res h ⁻¹' B) t) := by
  intro l
  let := Fintype.ofFinite A
  have eq : (⋃ g : A, GField.res h ⁻¹' {g.val}) = GField.res h ⁻¹' A := by
    ext a
    simp
  rw [← colored_union x z eq]
  apply Reach.hull (fun _ => Profile.step_bar ..)
  · intro g g' hn
    exact (apart_pullback h hr (by simpa using Subtype.val_injective.ne hn)).away hw s s
  · intro g
    exact (y.reach_singleton v h g.val j hw hs ht hr).mono (Profile.step_bar ..)
      (Profile.step_bar ..) (colored_sub _ _
        (preimage_mono (singleton_subset_iff.mpr (he _ g.property))) _)

/-- All colors. No unramified hypothesis. -/
theorem reach_all (j : ℤ) (hw : z - x ≤ logPrime v.p) (hs : 0 ≤ s) (ht : s ≤ t) :
    let l := j * logPrime v.p
    y.Reach v (budget v j x s t)
      (.slab x z s)
      (.slab (x+l) (z+l) t) := by
  have card : Nat.card (⊥ : GField).G = 1 := (GField.card_G _).trans LField.d_bot
  have := (Nat.card_eq_one_iff_unique.mp card).1
  exact y.reach_colors v bot_le univ univ j hw hs ht
    (by rw [← FinPlace.card_inertia]; exact Nat.card_unique) (fun _ _ => trivial)

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
