module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Projection
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Independent

/-!
# Splitting a page by opposite labels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open OAI.NumberTheory.HeckeWeil.AR Set

section Slice
variable {ι : Type*} [DecidableEq ι]

/-- Evaluate at a threshold, resulting event ignores this axis. -/
def slice (i : ι) (d : ℝ) (U : Event ι) : Event ι :=
  {z | (z.1, Function.update z.2 i d) ∈ U}

lemma readsOnly_slice (i : ι) (d : ℝ) (U : Event ι) : ReadsOnly (slice i d U) {i}ᶜ := by
  intro u y z e
  have ueq : Function.update y i d = Function.update z i d := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simpa [hj] using e (show j ∈ ({i} : Set ι)ᶜ from hj)
  simp [slice, ueq]

lemma lower_slice (i : ι) (d : ℝ) {U : Event ι} (h : IsLowerSet U) :
    IsLowerSet (slice i d U) := by
  intro x y e hy
  refine @h (x.1, Function.update x.2 i d) (y.1, Function.update y.2 i d) ⟨e.1, fun j => ?_⟩ hy
  by_cases hj : j = i
  · simp [hj]
  · simpa [hj] using e.2 j

lemma slice_inter (i : ι) (d : ℝ) {U : Event ι} (h : IsLowerSet U) :
    slice i d U ∩ axisTest i d ⊆ U := by
  rintro ⟨u, y⟩ ⟨hy, (hd : y i ≤ d)⟩
  refine @h (u, Function.update y i d) (u,y) ⟨le_rfl, fun j => ?_⟩ hy
  by_cases hj : j = i
  · simp [hj, hd]
  · simp [hj]

lemma subset_slice_union (i : ι) (d : ℝ) {U : Event ι} (h : IsLowerSet U) :
    U ⊆ axisTest i d ∪ slice i d U := by
  rintro ⟨u, y⟩ hy
  rcases le_total (y i) d with hd|hd
  · exact Or.inl hd
  · refine Or.inr (@h (u,y) (u, Function.update y i d) ⟨le_rfl, fun j => ?_⟩ hy)
    by_cases hj : j = i
    · simp [hj, hd]
    · simp [hj]

end Slice

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : Page T E ι} {w : ℝ} {B : Box} {C : Set T.Color}
    {P Q R : Labels T E ι} {U : Event ι}

namespace Page.Geometry

variable (h : p.Geometry) (hw : B.mass ≤ w)
include h hw

lemma front_le_packet (C i) {X : T.Color → E.Point KB}
    (hX : ∀ g, X g ∈ E.rational T.K) (d) :
    p.front w B C i X d ≤ p.packet w B C :=
  h.event_le_packet hw C (fun g _ => hX g) (lower_axisTest i d)

lemma front_mono (C i) {X : T.Color → E.Point KB}
    (hX : ∀ g, X g ∈ E.rational T.K) : Monotone (p.front w B C i X) :=
  fun _ _ he => h.event_le hw C (fun g _ => hX g) (lower_axisTest i _) (lower_axisTest i _)
    (monotone_axisTest i he)

lemma front_independent_fraction (C) (hP : Named T P) (hU : IsLowerSet U)
    {i : ι} (hi : ReadsOnly U {i}ᶜ) {X : T.Color → E.Point KB}
    (hX : ∀ g, X g ∈ E.rational T.K) {d} (hd : d ∈ Icc 0 (p.span i)) :
    len (p.event w B C P U ⊓ p.front w B C i X d) =
      len (p.event w B C P U) * (d / p.span i) := by
  let S : Labels T E ι := fun g => Function.update (P g) i (X g)
  have hS : Named T S := by
    intro g j
    by_cases hj : j = i
    · simp [S, hj, hX]
    · simp [S, hj, hP g j]
  have eq : p.event w B C P U = p.event w B C S U :=
    h.event_congr w B hi (fun g _ j hj => (Function.update_of_ne hj ..).symm)
  rw [eq, (show X = fun g => S g i from by simp [S]), ← h.event_front w B C S i d,
    ← h.event_inter hw C hS hU (lower_axisTest i d),
    h.len_event hw C hS (hU.inter (lower_axisTest i d)),
    h.len_event hw C hS hU,
    fiber_axisTest (h.valid.pos i) hd hU hi, ← mul_assoc]

omit h hw in
private lemma pairwise {L : Type*} [RankLat L] {α : Type*} (f : α → ℝ → L)
    {X Y : α} {a b : ℝ}
    (h : iSupIndep (fun k : Bool => f (if k then X else Y) (if k then a else b))) :
    Disjoint (f X a) (f Y b) :=
  h.pairwiseDisjoint (show true ≠ false by simp)

lemma front_disjoint (i) {X Y : T.Color → E.Point KB}
    (hX : ∀ g, X g ∈ E.rational T.K) (hY : ∀ g, Y g ∈ E.rational T.K)
    (ne : ∀ g ∈ C, X g ≠ Y g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sum : a + b ≤ p.span i) :
    Disjoint (p.front w B C i X a) (p.front w B C i Y b) := by
  let P (k : Bool) := if k then X else Y
  let d (k : Bool) := if k then a else b
  have indep : iSupIndep (fun k => p.front w B C i (P k) (d k)) := by
    apply iSupIndep_iff_len.mpr
    refine h.front_free hw C i P ?_ ?_ d ?_ ?_
    · rintro (_|_)
      · exact hY
      · exact hX
    · intro g hg k l
      cases k <;> cases l <;> simp [P, ne g hg, (ne g hg).symm]
    · rintro (_|_)
      · exact hb
      · exact ha
    · simpa [d] using sum
  exact pairwise (p.front w B C i) indep

end Page.Geometry

/-- Axis threshold request: left label `P` to depth `d`, right label `Q` from there. -/
structure Axis (p : Page T E ι) (C : Set T.Color) (P Q : Labels T E ι) where
  i : ι
  d : ℝ
  hd : d ∈ Icc 0 (p.span i)
  ne : ∀ g ∈ C, Q g i ≠ P g i

namespace Axis

variable (m n : Axis p C P Q)

def left (w : ℝ) (B : Box) : p.L w :=
  p.front w B C m.i (fun g => P g m.i) m.d

def right (w : ℝ) (B : Box) : p.L w :=
  p.front w B C m.i (fun g => Q g m.i) (p.span m.i - m.d)

lemma right_ok : p.span m.i - m.d ∈ Icc 0 (p.span m.i) :=
  ⟨sub_nonneg.mpr m.hd.2, sub_le_self _ m.hd.1⟩

variable (h : p.Geometry) (hw : B.mass ≤ w) (hP : Named T P) (hQ : Named T Q)
include h hw hP hQ

lemma disjoint : Disjoint (m.left w B) (m.right w B) :=
  h.front_disjoint hw m.i (fun g => hP g m.i) (fun g => hQ g m.i)
    (fun g hg => (m.ne g hg).symm) m.hd.1 m.right_ok.1 (by linarith)

lemma split_irrelevant (hR : Named T R) (hU : IsLowerSet U) (hi : ReadsOnly U {m.i}ᶜ) :
    Split (m.left w B) (m.right w B) (p.event w B C R U) := by
  apply split_of_len (m.disjoint h hw hP hQ)
  rw [left, right,
    h.front_independent_fraction hw C hR hU hi (fun g => hP g m.i) m.hd,
    h.front_independent_fraction hw C hR hU hi (fun g => hQ g m.i) m.right_ok,
    ← mul_add, ← add_div, add_sub_cancel, div_self (h.valid.pos m.i).ne', mul_one]

omit hw hP hQ in
lemma left_eq :
    m.left w B = p.event w B C P (axisTest m.i m.d) :=
  (h.event_front w B C P m.i m.d).symm

omit hw hP hQ in
lemma right_eq :
    m.right w B = p.event w B C Q (axisTest m.i (p.span m.i - m.d)) :=
  (h.event_front w B C Q m.i _).symm

lemma split (hU : IsLowerSet U) :
    Split (m.left w B) (m.right w B) (p.event w B C P U) := by
  refine (m.split_irrelevant h hw hP hQ hP (lower_slice m.i m.d hU)
    (readsOnly_slice ..)).trace ?_ ?_
  · rw [m.left_eq h, ← h.event_inter hw C hP (lower_slice m.i m.d hU) (lower_axisTest ..)]
    exact h.event_le hw C hP ((lower_slice _ _ hU).inter (lower_axisTest ..)) hU
      (slice_inter m.i m.d hU)
  · rw [m.left_eq h, ← h.event_inter hw C hP hU (lower_axisTest ..),
      ← h.event_inter hw C hP hU (lower_slice m.i m.d hU),
      ← h.event_union hw C hP (hU.inter (lower_axisTest ..)) (hU.inter (lower_slice _ _ hU)),
      ← inter_union_distrib_left,
      inter_eq_self_of_subset_left (subset_slice_union m.i m.d hU)]

def duo (m : Axis p C P Q) (h : p.Geometry) (hw : B.mass ≤ w) (hP : Named T P)
    (hQ : Named T Q) : Duo (p.packet w B C) where
  l := m.left w B
  r := m.right w B
  disj := m.disjoint h hw hP hQ
  total := by
    refine le_antisymm (sup_le (h.front_le_packet hw C m.i (fun g => hP g m.i) _)
      (h.front_le_packet hw C m.i (fun g => hQ g m.i) _)) ?_
    rw [← h.event_univ hw C P]
    exact (m.split h hw hP hQ isLowerSet_univ).le

lemma fits : (m.duo h hw hP hQ).Fits (n.duo h hw hP hQ) := by
  by_cases e : m.i = n.i
  · wlog hd : m.d ≤ n.d generalizing m n
    · exact (this n m e.symm (le_of_not_ge hd)).symm
    apply Duo.fits_of_nested
    · dsimp only [duo, left]
      rw [e]
      exact h.front_mono hw C n.i (fun g => hP g n.i) hd
    · dsimp only [duo, right]
      rw [e]
      exact h.front_mono hw C n.i (fun g => hQ g n.i) (sub_le_sub_left hd _)
  · constructor
    · dsimp only [duo]
      rw [n.left_eq h]
      exact m.split h hw hP hQ (lower_axisTest ..)
    · dsimp only [duo]
      rw [n.right_eq h]
      exact m.split_irrelevant h hw hP hQ hQ (lower_axisTest ..)
        (readsOnly_axisTest (show n.i ∈ ({m.i} : Set ι)ᶜ from Ne.symm e) _)

end Axis

end OAI.NumberTheory.BSD.RADCOM.Jet
