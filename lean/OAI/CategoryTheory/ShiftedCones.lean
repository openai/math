import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.CategoryTheory.TwistedComplex.TensorFrames

/-!
The twist in a frame of shifted summands satisfies a sign rule obtained from the differentials of
the inclusions and projections.
-/

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG DGCat.TwistedComplex

variable {S : Morita.BundledCategory}

def BigradedDG.Morita.BundledCategory.ShiftedCone (S : Morita.BundledCategory) (z : S)
    (x : Bool → S) (p : Bool → Degree) :
    Prop :=
  ∃ (u : Bool → S) (_ : ∀ i, S.ShiftedIso (x i) (u i) (p i)) (v : S),
    S.Isomorphic v z ∧ ∃ f, Nonempty (ExtensionData S.dgCategory (u false) (u true) v f)

lemma BigradedDG.Morita.BundledCategory.ShiftedCone.isomorphic {z : S} {x y : Bool → S} {p}
    (h : S.ShiftedCone z x p) (l : ∀ i, S.Isomorphic (x i) (y i)) :
    S.ShiftedCone z y p := by
  obtain ⟨u, b, v, k⟩ := h
  refine ⟨u, fun i => ?_, v, k⟩
  simpa only [add_zero] using (l i).symm.some.change.trans (b i)

namespace TwistedComplex.Decomposition

section
variable {x y : S} {d} (j : ShiftIso S.dgCategory x y d)

private abbrev up : S.homComplex x y := j.hom

private abbrev down : S.homComplex y x := j.inv

private lemma high : Homogeneous d (up j) := j.hom_degree

private lemma low : Homogeneous (-d) (down j) := j.inv_degree

private lemma ud : up j ⊚₀ down j = unit S y := j.inv_hom

private lemma du : down j ⊚₀ up j = unit S x := j.hom_inv

end

section
variable {I : Type*} [Fintype I] {x y : I → S} {p : I → Degree} {z v : S}

def shiftFrame (A : Decomposition z x p) {d} (b : ShiftIso S.dgCategory z v d)
    (j : ∀ i, ShiftIso S.dgCategory (x i) (y i) (d + p i)) :
    Decomposition v y (fun _ => 0) where
  incl i := (up b ⊚₀ A.incl i) ⊚₀ down (j i)
  proj i := up (j i) ⊚₀ A.proj i ⊚₀ down b
  degree i := by
    simpa only [add_neg_cancel] using homogeneous_mul (homogeneous_mul (high b) (A.degree i))
      (low (j i))
  degreeProj i := by
    simpa only [neg_zero, ← neg_add_rev d, add_neg_cancel] using
      homogeneous_mul (high (j i)) (homogeneous_mul (A.degreeProj i) (low b))
  proj_incl_self i := by
    rw [assoc, assoc, ← assoc (down b), ← assoc (down b), du, left, ← assoc (A.proj _),
        A.proj_incl_self, left, ud]
  proj_incl_ne h := by
    rw [assoc, assoc, ← assoc (down b), ← assoc (down b), du, left, ← assoc (A.proj _),
        A.proj_incl_ne h]

    rw [zero_mul, map_zero]
  sum_id := by
    conv_rhs => rw [← ud b, ← left (down b), ← A.sum_id, sum_mul, map_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [assoc, ← assoc (down _), du, left, assoc, assoc])

variable (A : Decomposition z x (fun _ => 0))

private lemma degreeProj_zero (i) : Homogeneous 0 (A.proj i) := by simpa using A.degreeProj i

lemma degree_twist_zero (j i) : Homogeneous step (A.twist j i) := by
  simpa only [zero_add, Decomposition.twist] using homogeneous_mul (A.degreeProj_zero j)
    (homogeneous_d (A.degree i))

lemma d_proj_incl (i j) : ∂₀ (A.proj i) ⊚₀ A.incl j = - A.twist i j := by
  have h := d_mul (A.degreeProj_zero i) (A.incl j)
  have h' : ∂₀ (A.proj i ⊚₀ A.incl j) = 0 := by
    by_cases e : i = j
    · rw [e, A.proj_incl_self, d_unit]
    · rw [A.proj_incl_ne e, map_zero]
  rw [Algebra.BigradedComplex.sign_zero, one_smul, h'] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end

section
variable {x : Bool → S} {z : S} (A : Decomposition z x (fun _ => 0))

/-- An upper triangular wire matrix on a pair gives a strict two-term extension. -/
def cone_pair (h : ∀ i j, i = false ∨ j = true → A.twist i j = 0) :
    ExtensionData S.dgCategory (x false) (x true) z (A.twist true false) := by
  have l : ∂₀ (A.incl false) = A.incl true ⊚₀ A.twist true false := by
    rw [A.d_incl, Fintype.sum_bool, h false false (.inl rfl), map_zero, add_zero]
  have r : ∂₀ (A.incl true) = 0 := by
    rw [A.d_incl, Fintype.sum_bool, h true true (.inr rfl), h false true (.inr rfl),
      map_zero, map_zero, add_zero]
  exact {
    degree := A.degree_twist_zero ..
    cocycle := by
      have e : ∂₀ (∂₀ (A.incl false)) = 0 := Cochain.dd _ _
      rw [l, d_mul (A.degree true), r, zero_mul, zero_add, Algebra.BigradedComplex.sign_zero, one_smul] at e
      change ∂₀ (A.twist true false) = 0
      rw [← left (∂₀ _), ← A.proj_incl_self true, assoc, e, map_zero]
    inl := A.incl false
    inr := A.incl true
    fst := A.proj false
    snd := A.proj true
    inl_degree := A.degree false
    inr_degree := A.degree true
    fst_degree := A.degreeProj_zero false
    snd_degree := A.degreeProj_zero true
    d_inl := l
    d_inr := r
    d_fst := by
      change ∂₀ (A.proj false) = 0
      apply A.incl_ext
      intro j
      rw [A.d_proj_incl, h false j (.inl rfl), neg_zero, zero_mul]
    d_snd := by
      change ∂₀ (A.proj true) = - (A.twist true false ⊚₀ A.proj false)
      apply A.incl_ext
      intro j
      rw [A.d_proj_incl, map_neg, LinearMap.neg_apply, assoc]
      cases j with
      | false => rw [A.proj_incl_self,right]
      | true => rw [h true true (.inr rfl),A.proj_incl_ne Bool.false_ne_true,map_zero]
    inl_fst := A.proj_incl_self false
    inr_snd := A.proj_incl_self true
    inl_snd := A.proj_incl_ne (Ne.symm Bool.false_ne_true)
    inr_fst := A.proj_incl_ne Bool.false_ne_true
    total := by have e := A.sum_id; rw [Fintype.sum_bool,add_comm] at e; exact e
  }

end

private lemma shifted_nil {x y x' y' : S} {d e}
    (p : ShiftIso S.dgCategory x x' d) (q : ShiftIso S.dgCategory y y' e)
    (day : ConcentratedInZero (S.homComplex x y)) (h : e.1 ≤ d.1)
    {f : S.homComplex x' y'} (g : Homogeneous step f) : f = 0 := by
  have z : down q ⊚₀ f ⊚₀ up p = 0 := by
    by_contra n
    have e := day _ (homogeneous_mul (low q) (homogeneous_mul g (high p))) n
    simp only [Prod.fst_add, Prod.fst_neg] at e
    omega
  rw [← right f, ← ud p, ← assoc, ← left (f ⊚₀ up p), ← ud q, assoc (up q), z, map_zero, zero_mul]

lemma twist_sign {x : Bool → twisted S} {p} {z z' : twisted S} (A : Decomposition z x p)
    (day : ∀ i j, ConcentratedInZero ((twisted S).homComplex (x i) (x j)))
    (h : (p false).1 ≤ (p true).1)
    {d} (c : (twisted S).ShiftedIso z z' d) :
    (twisted S).ShiftedCone z' x (fun i => d + p i) := by
  obtain ⟨v, b⟩ := chooseShift z d
  let u i := (chooseShift (x i) (d+p i)).fst
  let t i : ShiftIso (twisted S).dgCategory (x i) (u i) (d+p i) := (chooseShift ..).snd
  let F := A.shiftFrame b t
  refine ⟨u, fun i => changeOf (t i), v, ⟨(changeOf b).compare c⟩, _, ⟨F.cone_pair ?_⟩⟩
  intro i j k
  refine shifted_nil (t j) (t i) (day j i) ?_ (F.degree_twist_zero ..)
  simp only [Prod.fst_add, add_le_add_iff_left]
  rcases k with rfl|rfl
  · cases j <;> first | exact h | exact le_rfl
  · cases i <;> first | exact h | exact le_rfl

end TwistedComplex.Decomposition

end

end OAI.CategoryTheory
