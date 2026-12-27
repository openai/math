module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ControlMore

/-!
# Width enlargement and chilled scenes

* A `Chill` condition for through-budget pricing on physical steps.
  For the prices themselves, see [Chill](Chill/Chill.lean) and
  [Sleet](Sleet.lean).
* Increasing backdrop width on a given face while preserving freezing,
  in particular to cover the bill for fresh axes on a frozen plate.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rect.Backdrop
open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2 P3.Stars

section
variable {C : Context} {ι J : Type} {u : ι → ℝ}

/-- Scenes with control appropriate to fixed-cutoff gauges.
Number of axes allowed to grow polynomially. -/
structure Chill (u : ι → ℝ) (D : ι → Backdrop C) (s : ι → Scene) : Prop where
  geo : Ribbon.Geo 0 (fun i => (D i).ribbon (s i))
  ctrl : Ribbon.Ctrl C u (fun i => (D i).ribbon (s i))

variable {D : ι → Backdrop C} {s : ι → Scene}

lemma Frozen.chill (d : Frozen u D) (hs : ∀ i, Here C (s i).face)
    (card : Poly u (fun i => (s i).face.card))
    (g : Ribbon.Geo 0 (fun i => (D i).ribbon (s i))) :
    Chill u D s := by
  have v i := (D i).ribbon_valid (hs i)
  refine ⟨g, g.mono (.const ..), v, (card.add d.card).of_le' (fun i => ?_)⟩
  rw [abs_of_nonneg (by positivity), ← Nat.cast_add, Nat.cast_le,
    ← Set.ncard_coe_finset, (v i).coe_support,
    ← Set.ncard_coe_finset]
  exact Set.ncard_union_le (s i).face (D i).live


namespace Chill
variable (h : Chill u D s)
include h

lemma here (i) : Here C (s i).face :=
  ((D i).face_foot _).trans (h.ctrl.valid i).subset

lemma reindex (f : J → ι) : Chill (u ∘ f) (D ∘ f) (s ∘ f) :=
  ⟨h.geo.comp f, h.ctrl.comp f⟩

end Chill
end

variable {C : Context} {ι : Type} {u : ι → ℝ}

namespace Clout
abbrev port : Place ℚ := .infinite ()
section
variable (D : Backdrop C) (s : Finset ℝ) (m : ℝ)

def shift (j : ℝ) :=
  if j ∈ s then m else 0

def newBase (j : ℝ) :=
  D.base j + shift s m j • P2.Pole.atBase port

lemma width (j : ℝ) :
    (newBase D s m j).width = D.width j + shift s m j := by
  simp [newBase, Backdrop.width]

lemma off {j} (h : j ∉ s) :
    newBase D s m j = D.base j := by
  simp [newBase, shift, h]

lemma live :
    {j | newBase D s m j ≠ C.R.ref} ⊆ D.foot s := by
  intro j (h : newBase D s m j ≠ _)
  by_cases hj : j ∈ s
  · exact Or.inl hj
  rw [off _ _ _ hj] at h
  exact Or.inr h

variable {s m} (hs : Here C s) (hm : 0 ≤ m)

include hm in
lemma nn (j : ℝ) : 0 ≤ shift s m j := by unfold shift; split <;> [exact hm; exact le_rfl]

include hs hm
def grow : Backdrop C where
  toLens := D.toLens
  box := ⟨newBase D s m, (D.foot_finite _).subset (live ..)⟩
  axes := (live ..).trans (D.foot_axes hs)
  nonneg j := (width ..).symm ▸ add_nonneg (D.nonneg j) (nn hm _)

lemma rises : D ≤ grow D hs hm :=
  fun _ => le_add_of_nonneg_right (smul_nonneg (nn hm _) (P2.Pole.atBase_nonneg _))

lemma same_off (j) (hj : j ∉ s) :
    D.base j = (grow D hs hm).base j :=
  (off D s m hj).symm

lemma pin (j) : ((grow D hs hm).base j - D.base j).IsPin := by
  change (newBase D s m j - _).IsPin
  unfold newBase
  rw [add_sub_cancel_left]
  exact (P2.Pole.isPin_atBase _).smul _

lemma same : D.SameOff (grow D hs hm) s :=
  ⟨same_off D hs hm, pin D hs hm⟩

lemma growth (j) (hj : j ∈ s) :
    m ≤ (grow D hs hm).width j := by
  change _ ≤ (newBase D s m j).width
  rw [width, shift, ite_eq_left hj]
  exact le_add_of_nonneg_left (D.nonneg _)
end
end Clout


variable {D : ι → Backdrop C}

lemma Frozen.clout (d : Frozen u D) {f : ι → Finset ℝ}
    (hf : ∀ i, Here C (f i)) (c : Poly u (fun i ↦ (f i).card)) {m} (hm : 0 ≤ m) :
    Frozen u (fun i ↦ Clout.grow (D i) (hf i) hm) where
  scale := d.scale
  card := (c.add d.card).of_le' (fun i ↦ by
    rw [abs_of_nonneg (by positivity), ← Nat.cast_add, Nat.cast_le,
      ← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (Clout.live ..) ((D i).foot_finite _)).trans
      (Set.ncard_union_le ..))
  range := by
    obtain ⟨S,hS,t⟩ := d.range
    refine ⟨_, hS.union (hS.image (fun z => z + m • P2.Pole.atBase Clout.port)), fun i j => ?_⟩
    change Clout.newBase _ _ _ _ ∈ _
    unfold Clout.newBase Clout.shift
    split
    · exact Or.inr ⟨_, t i j, rfl⟩
    rw [zero_smul, add_zero]
    exact Or.inl (t i j)


lemma Frozen.boost (d : Frozen u D) {A} (a : Plate.Frozen C u A) (m : ℝ) :
    ∃ E, Frozen u E ∧ (∀ i, D i ≤ E i) ∧ (∀ i, (D i).SameOff (E i) (A i).face) ∧
      ∀ i x, x ∈ (A i).face → m < (E i).width x := by
  obtain ⟨m',h⟩ := exists_gt (max 0 m)
  have hm := (max_lt_iff.mp h).1.le
  exact ⟨_,d.clout a.here a.card hm, fun _ ↦ Clout.rises _ _ _, fun _ ↦ Clout.same ..,
    fun _ x hx ↦ lt_of_lt_of_le (max_lt_iff.mp h).2 (Clout.growth _ _ _ _ hx)⟩

lemma Frozen.chill_single (d : Frozen u D) {x : ι → ℝ} (hx : ∀ i, x i ∈ C.model.axes) :
    Chill u D (fun i ↦ Aster.single (x i)) := by
  apply d.chill (fun i ↦ by simpa [Here,Aster.single] using hx i)
  · simp [Aster.single]; exact .const ..
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨_,s,k⟩ := d.range
    exact .of_finite_range (s.subset (Set.range_subset_iff.mpr fun _ ↦ k _ _))
  · simp [Ribbon.edge,Ribbon.leaves,Aster.single]
    exact .zero ..
  · exact .const ..
  · simp [d.scale]; exact .const ..
  · simp [d.scale]; exact .const ..

end BSD.P4.Rect.Backdrop
namespace BSD.P4.Rect.Backdrop.Frozen
variable {C : Context} {ι : Type} {u : ι → ℝ}
variable {D : ι → Backdrop C} (d : Frozen u D)
variable {B : ι → Plate} (b : Plate.Frozen C u B)
include d b in
lemma boost_paid (n : ℕ) :
    ∃ E, Frozen u E ∧ (∀ i, D i ≤ E i) ∧ (∀ i, (D i).SameOff (E i) (B i).face) ∧
      ∀ i R, (E i).PaidFresh n R (B i) := by
  obtain ⟨s,hs,k⟩ := b.range
  obtain ⟨m,hm⟩ := (hs.image (fun I ↦ (n:ℝ) * max 0 (Real.exp I.hi - Real.exp I.lo))).bddAbove
  obtain ⟨E,e,r,f,t⟩ := d.boost b (max 0 m)
  refine ⟨E,e,r,f,fun i R x hx _ ↦ ?_⟩
  obtain ⟨g,h⟩ := max_lt_iff.mp (t i x hx)
  exact lt_of_le_of_lt (hm ⟨_,k i x hx,rfl⟩) h

end BSD.P4.Rect.Backdrop.Frozen

end OAI.NumberTheory.BirchSwinnertonDyer
