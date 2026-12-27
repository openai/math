module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4
open Category Limits Preadditive



namespace Petal

/-- Smaller petal with fixed center. -/
@[ext] structure Bud (A : Petal) where
  a : Petal
  center : a.center = A.center
  face : a.face ⊆ A.face

/-- Full bud. -/
@[instance_reducible] def crown (A : Petal) : A.Bud := ⟨A, rfl, Finset.Subset.rfl⟩

namespace Bud
variable {A : Petal}

lemma here (x : A.Bud) : A.center ∈ x.a.face :=
  x.center ▸ x.a.mem

lemma leaves (x : A.Bud) : x.a.leaves ⊆ A.leaves := by
  unfold Petal.leaves
  rw [x.center]
  exact Finset.erase_subset_erase _ x.face

def ofLeaves (s : Finset ℕ) (h : s ⊆ A.leaves) : A.Bud :=
  ⟨⟨insert A.center s, A.center, Finset.mem_insert_self ..⟩, rfl,
    Finset.insert_subset A.mem (h.trans <| Finset.erase_subset ..)⟩

def power (A : Petal) : A.Bud ≃ A.leaves.powerset where
  toFun x := ⟨x.a.leaves, Finset.mem_powerset.mpr x.leaves⟩
  invFun s := ofLeaves s (Finset.mem_powerset.mp s.property)
  left_inv x := by
    apply Bud.ext
    apply Petal.ext
    · change insert A.center (x.a.face.erase x.a.center) = _
      rw [← x.center, Finset.insert_erase x.a.mem]
    · exact x.center.symm
  right_inv s := by
    apply Subtype.ext
    have hs := Finset.mem_powerset.mp s.property
    exact Finset.erase_insert fun h => Finset.notMem_erase _ _ (hs h)

instance (A : Petal) : Fintype A.Bud :=
  Fintype.ofEquiv _ (power A).symm

lemma card (A : Petal) :
    Fintype.card A.Bud = 2 ^ A.leaves.card :=
  (Fintype.card_congr (power A)).trans <| (Fintype.card_coe _).trans (Finset.card_powerset _)

variable (x : A.Bud)

/-- Missing leaves. -/
def gaps := A.leaves \ x.a.leaves

variable {i : ℕ}

lemma dichotomy (hi : i ∈ A.leaves) : i ∈ x.gaps ∨ i ∈ x.a.leaves := by
  by_cases h : i ∈ x.a.leaves
  · exact .inr h
  · exact .inl (Finset.mem_sdiff.mpr ⟨hi,h⟩)

lemma fresh (h : i ∈ x.gaps) : i ∉ x.a.leaves :=
  (Finset.mem_sdiff.mp h).2

lemma not_face (h : i ∈ x.gaps) : i ∉ x.a.face := by
  obtain ⟨hi,e⟩ := Finset.mem_sdiff.mp h
  rwa [mem_leaves,x.center,and_iff_right (mem_leaves.mp hi).1] at e

lemma crown_gaps (A : Petal) : A.crown.gaps = ∅ :=
  Finset.sdiff_self _

lemma has_gap (hx : x ≠ A.crown) : ∃ i, i ∈ x.gaps := by
  by_contra! h
  apply hx
  apply (power A).injective
  refine Subtype.ext (Finset.Subset.antisymm x.leaves ?_)
  intro i hi
  exact (x.dichotomy hi).resolve_left (h i)

def grow (h : i ∈ x.gaps) : A.Bud :=
  let hi := mem_leaves.mp (Finset.mem_sdiff.mp h).1
  ⟨⟨insert i x.a.face,x.a.center,Finset.mem_insert_of_mem x.a.mem⟩,
    x.center, Finset.insert_subset hi.2 x.face⟩

def shed (h : i ∈ x.a.leaves) : A.Bud :=
  ⟨x.a.erase h, x.center, (Finset.erase_subset ..).trans x.face⟩

variable {x} {y z : A.Bud}

/-- Forward edge adding leaf i. -/
structure Step (x y : A.Bud) (i : ℕ) : Prop where
  add : x.a.Add y.a i

lemma up (h : i ∈ x.gaps) : x.Step (x.grow h) i :=
  ⟨⟨rfl,rfl,x.not_face h⟩⟩

lemma down (h : i ∈ y.a.leaves) : (y.shed h).Step y i :=
  ⟨add h⟩

variable (x) in
def sign (i : ℕ) : ℤ :=
  (-1) ^ (x.gaps.filter (· < i)).card

lemma sign_cases (x : A.Bud) (i) : x.sign i = 1 ∨ x.sign i = -1 :=
  neg_one_pow_eq_or _ _

namespace Step

variable (s : x.Step y i)
include s

lemma got : i ∈ y.a.leaves := s.add.leaf

lemma miss : i ∈ x.gaps :=
  Finset.mem_sdiff.mpr ⟨y.leaves s.got, fun h => s.add.fresh (mem_leaves.mp h).2⟩

lemma grow : x.grow s.miss = y :=
  Bud.ext <| Petal.ext s.add.face.symm s.add.center.symm

lemma shed : y.shed s.got = x :=
  Bud.ext s.add.erase_eq

variable {j : ℕ}

lemma leaf (h : i ≠ j) : j ∈ x.a.leaves ↔ j ∈ y.a.leaves := by
  rw [s.add.erase_leaves, Finset.mem_erase, and_iff_right h.symm]

lemma gap (h : i ≠ j) : j ∈ x.gaps ↔ j ∈ y.gaps := by
  rw [gaps,gaps,Finset.mem_sdiff,Finset.mem_sdiff,s.leaf h]

lemma swap : x.gaps = insert i y.gaps := by
  ext j
  rw [Finset.mem_insert]
  obtain rfl | h := eq_or_ne i j
  · simp [s.miss]
  · simp [h.symm, s.gap h]

lemma card : x.gaps.card = y.gaps.card + 1 := by
  rw [s.swap, Finset.card_insert_of_notMem]
  exact fun h => y.fresh h s.got

lemma sign (j) :
    x.sign j = if i < j then - y.sign j else y.sign j := by
  have f : i ∉ y.gaps.filter (· < j) := fun h => y.fresh (Finset.mem_filter.mp h).1 s.got
  rw [Bud.sign, s.swap, Finset.filter_insert]
  by_cases h : i < j
  · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem f, pow_succ, mul_neg_one]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]; rfl

lemma same : x.sign i = y.sign i := by simp [s.sign]

lemma crossing (t : x.Step z j) (h : i ≠ j) :
    x.sign i * y.sign j = -(x.sign j * z.sign i) := by
  rw [t.sign i,s.sign j]
  rcases h.lt_or_gt with h|h <;> simp [h, h.not_gt, mul_comm]

lemma diamond (t : x.Step z j) (h : i ≠ j) :
    ∃ w, y.Step w j ∧ z.Step w i := by
  have a := up ((s.gap h).mp t.miss)
  have b := up ((t.gap h.symm).mp s.miss)
  refine ⟨_, a, ⟨⟨?_, a.add.center.trans <| s.add.center.trans t.add.center.symm, b.add.fresh⟩⟩⟩
  rw [a.add.face, s.add.face, t.add.face, Finset.insert_comm]
end Step

end Bud
end Petal

namespace Basin

open Petal Bud

variable (B : Basin) (D : Design) (Y : Primary) (A : Petal)

/-- One component of the cube. -/
abbrev wool (x : A.Bud) :=
  B.skiff D Y x.a

/-- Sum over all buds. -/
abbrev luff :=
  Calm.fleet (B.wool D Y A)

/-- Signed insertion. -/
def gust (i : ℕ) : B.luff D Y A ⟶ B.luff D Y A :=
  ∑ x : {x : A.Bud // i ∈ x.gaps},
    x.val.sign i • (Calm.π (B.wool D Y A) x.val ≫
      B.insertLeaf D Y (up x.property).add ≫ Calm.ι (B.wool D Y A) (x.val.grow x.property))

/-- The cubical boundary. -/
def wind : B.luff D Y A ⟶ B.luff D Y A :=
  ∑ i : A.leaves, B.gust D Y A i

variable (p : Place ℚ)

/-- Signed removal, paying at p. -/
def lull (i : ℕ) : B.luff D Y A ⟶ B.luff D Y A :=
  ∑ x : {x : A.Bud // i ∈ x.a.leaves},
    x.val.sign i • (Calm.π (B.wool D Y A) x.val ≫
      B.deleteLeaf D Y p (down x.property).add ≫ Calm.ι (B.wool D Y A) (x.val.shed x.property))

/-- Peel off one coordinate. -/
def blockWind (i : ℕ) : B.luff D Y A ⟶ B.luff D Y A :=
  𝟙 _ - (B.wind D Y A ≫ B.lull D Y A p i + B.lull D Y A p i ≫ B.wind D Y A)

def shield (l : List ℕ) : B.luff D Y A ⟶ B.luff D Y A :=
  l.foldr (fun i t => t ≫ B.blockWind D Y A p i) (𝟙 _)

/-- Telescoping homotopy over a list of leaves. -/
def shelter (l : List ℕ) : B.luff D Y A ⟶ B.luff D Y A :=
  ∑ i : Fin l.length,
    B.shield D Y A p (l.drop (i.val+1)) ≫ B.lull D Y A p (l.get i)

abbrev sailback : B.luff D Y A ⟶ B.luff D Y A :=
  B.shelter D Y A p A.leaves.toList

lemma shield_nil : B.shield D Y A p [] = 𝟙 _ := rfl
lemma shield_cons (i l) :
    B.shield D Y A p (i :: l) = B.shield D Y A p l ≫ B.blockWind D Y A p i := rfl

lemma shelter_nil : B.shelter D Y A p [] = 0 := by simp [shelter]
lemma shelter_cons (i l) :
    B.shelter D Y A p (i :: l) =
      B.shield D Y A p l ≫ B.lull D Y A p i + B.shelter D Y A p l := by
  rw [shelter]
  refine (Fin.sum_univ_succ (n := l.length) _).trans ?_
  simp [shelter]

variable {A} {x y : A.Bud} {i : ℕ}

@[reassoc] theorem ι_gust (s : x.Step y i) :
    Calm.ι (B.wool D Y A) x ≫ B.gust D Y A i =
      x.sign i • (B.insertLeaf D Y s.add ≫ Calm.ι (B.wool D Y A) y) := by
  have h := s.miss
  have he : x.grow h = y := s.grow
  subst y
  rw [gust, comp_sum, Finset.sum_eq_single_of_mem ⟨x,h⟩ (Finset.mem_univ _)]
  · rw [comp_zsmul, Calm.ι_π_self_assoc]
  · rintro ⟨z,hz⟩ _ g
    rw [comp_zsmul, Calm.ι_π_ne_assoc _ (show x ≠ z from fun e => g (Subtype.ext e.symm)), zero_comp]
    exact smul_zero _

@[reassoc] theorem ι_gust_zero (e : i ∉ x.gaps) :
    Calm.ι (B.wool D Y A) x ≫ B.gust D Y A i = 0 := by
  rw [gust,comp_sum]
  apply Finset.sum_eq_zero
  rintro ⟨z,hz⟩ -
  rw [comp_zsmul, Calm.ι_π_ne_assoc _ (show x ≠ z from by rintro rfl; exact e hz), zero_comp]
  exact smul_zero _

@[reassoc] theorem ι_lull (s : y.Step x i) :
    Calm.ι (B.wool D Y A) x ≫ B.lull D Y A p i =
      x.sign i • (B.deleteLeaf D Y p s.add ≫ Calm.ι (B.wool D Y A) y) := by
  have h := s.got
  have he : x.shed h = y := s.shed
  subst y
  rw [lull, comp_sum, Finset.sum_eq_single_of_mem ⟨x,h⟩ (Finset.mem_univ _)]
  · rw [comp_zsmul, Calm.ι_π_self_assoc]
  · rintro ⟨z,hz⟩ _ g
    rw [comp_zsmul, Calm.ι_π_ne_assoc _ (show x ≠ z from fun e => g (Subtype.ext e.symm)), zero_comp]
    exact smul_zero _

@[reassoc] theorem ι_lull_zero (e : i ∉ x.a.leaves) :
    Calm.ι (B.wool D Y A) x ≫ B.lull D Y A p i = 0 := by
  rw [lull,comp_sum]
  apply Finset.sum_eq_zero
  rintro ⟨z,hz⟩ -
  rw [comp_zsmul, Calm.ι_π_ne_assoc _ (show x ≠ z from by rintro rfl; exact e hz), zero_comp]
  exact smul_zero _

end Basin
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
