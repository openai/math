module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Stand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Twist

/-!
# Paired addresses on the joint crate

An ordinary joint cell can have multiple pair labels, e.g. from
combining payloads differently off the filter. We use every address
in a twist.

The left word is optional. This remembers a choice of the
distinguished unshifted aperture (rather than prepending an empty
word).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory Filter LatticeModifications PIT Supply Galley Shuttle

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F G : Face} {W : Layout S}

set_option backward.isDefEq.respectTransparency.types false in
structure Address (z : Bow x) (F G : Face) (W : Layout S) where
  left : Option (z.Cell F W)
  right : z.Y G W

namespace Address

abbrev xcell (u : Address z F G W) := u.left.getD ⟨∅, tUnit _⟩
abbrev xword (u : Address z F G W) := u.xcell.y
abbrev V (u : Address z F G W) := u.xcell.X

variable (d : Disjoint F.slots G.slots) (u : Address z F G W)

@[instance_reducible]
def cell : z.Cell (F ∪ G) W :=
  ⟨u.xword.both u.right d,u.V⟩

lemma surjective : Function.Surjective (cell (z := z) (W := W) d) := by
  rintro ⟨l,V⟩
  obtain ⟨a,b,rfl⟩ := Lading.both_surjective d l
  exact ⟨⟨some ⟨a,V⟩,b⟩,rfl⟩

variable {Q : Crate (F ∪ G)}

abbrev Pitches (Q : Crate (F ∪ G)) := Q.inside (u.cell d).y.width

abbrev seat (h : u.Pitches d Q) := encode (u.cell d) h

inductive Seat (d : Disjoint F.slots G.slots) : Range z W Q → Type where
| make (u : Address z F G W) (h : u.Pitches d Q) : Seat d (u.seat d h)

abbrev SeatQ (z : Bow x) (W : Layout S) (Q : Crate (F ∪ G)) :=
  Sigma (Seat (z := z) (W := W) (Q := Q) d)

abbrev pick (h : u.Pitches d Q) : SeatQ d z W Q := ⟨_,.make u h⟩

abbrev spec : ∀ {q : Range z W Q}, Seat d q → Address z F G W
  | _, .make v _ => v

lemma nonempty (q : Range z W Q) : Nonempty (Seat d q) := by
  obtain ⟨v,e⟩ := surjective d (decode q)
  have k := core q
  rw [←e] at k
  have t : seat d v k.2 = q := by
    unfold seat
    simp only [e]
    rfl
  rw [←t]
  exact ⟨.make v k.2⟩

lemma request (h : u.Pitches d Q) :
    ∃ s : Sect (Seat (z := z) (W := W) (Q := Q) d), s (u.seat d h) = .make u h := by
  classical
  exact ⟨Function.update (fun q => (nonempty d q).some) _ (.make u h),Function.update_self ..⟩

omit [Serre.Available] in
lemma cols_disjoint (d : Disjoint F.slots G.slots) : Disjoint F G :=
  Finset.disjoint_left.mpr fun _ a b =>
    Finset.disjoint_left.mp d (Finset.mem_image_of_mem _ a) (Finset.mem_image_of_mem _ b)

/-- Rectangle product. -/
def rect (B : Crate F) (C : Crate G) : Crate (F ∪ G) where
  lower i := if i ∈ F then B.lower i else C.lower i
  upper i := if i ∈ F then B.upper i else C.upper i
  lt i h := by
    split
    · exact B.lt _ ‹_›
    exact C.lt _ ((Finset.mem_union.mp h).resolve_left ‹_›)

lemma rect_iff (B : Crate F) (C : Crate G) :
    u.Pitches d (rect B C) ↔ B.inside u.xword.width ∧ C.inside u.right.width := by
  change (rect B C).inside (u.xword.width + u.right.width) ↔ _
  unfold Crate.inside
  simp only [rect, Finset.mem_union, Pi.add_apply, or_imp]
  rw [forall_and]
  apply and_congr
  · apply forall₂_congr; intro i hi
    rw [ite_eq_left hi,ite_eq_left hi,u.right.has.supports _ (Finset.disjoint_left.mp (cols_disjoint d) hi),
      add_zero]
  apply forall₂_congr; intro i hi
  have n := Finset.disjoint_right.mp (cols_disjoint d) hi
  rw [ite_eq_right n,ite_eq_right n,u.xword.has.supports _ n,zero_add]

include d in
lemma apart : ∀ᶠ i in U.f, Disjoint (u.xword.w i) (u.right.w i) :=
  Lading.apart_slots _ _ d

omit [Serre.Available] in
private lemma split_le {p p' q q' : Col → ℚ} (a : F.supports p) (a' : F.supports p')
    (b : G.supports q) (b' : G.supports q') (h : p + q ≤ p' + q')
    (d : Disjoint F.slots G.slots) :
    p ≤ p' ∧ q ≤ q' := by
  constructor
  · intro i
    by_cases m : i ∈ F
    · have n := Finset.disjoint_left.mp (cols_disjoint d) m
      simpa [b _ n,b' _ n] using h i
    rw [a _ m,a' _ m]
  intro i
  by_cases m : i ∈ G
  · have n := Finset.disjoint_right.mp (cols_disjoint d) m
    simpa [a _ n,a' _ n] using h i
  rw [b _ m,b' _ m]

lemma ahead (v : Address z F G W)
    (f : z.Arrow (F ∪ G) W (u.cell d) (v.cell d)) :
    ∀ᶠ i in U.f, (u.xword.w i).width ≤ (v.xword.w i).width ∧
      (u.right.w i).width ≤ (v.right.w i).width := by
  filter_upwards [u.xword.has.current,v.xword.has.current,u.right.has.current,v.right.has.current,
    apart d u, apart d v, f.legal.width] with i k k' l l' m m' h
  refine split_le k k' l l' ?_ d
  rw [← Tokens.width_union m, ← Tokens.width_union m']
  exact h

end Address
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
