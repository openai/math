module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CardProduct

/-!
# Tensor coherence on columns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Blk Matrix
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B} {S : Sheet F}
  {p : B → ℕ+} {A D E A' D' : Row s.C}

namespace Assay

namespace Page

lemma byPermutation {R T C C' : Type} [Fintype R] [Fintype T] [Fintype C']
    {X : Matrix R C F} {Y : Matrix T C' F} {M : Matrix T R F}
    (N : Matrix R T F) (l : N * M = eye) (r : M * N = eye) {c : C ≃ C'}
    (h : ∀ i, ∃ j, (∀ k, M k i = if k = j then 1 else 0) ∧ ∀ v, X i v = Y j (c v)) :
    M * X = Y * move F c := by
  choose t m x using h
  have n (i j) : N i (t j) = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply,m,eye_eq,one_apply] using congrFun (congrFun l i) j
  have inj : Function.Injective t := by
    intro i j e
    have z := n i i
    rw [e,n] at z
    simpa using z
  have surj : Function.Surjective t := by
    intro j
    by_contra! bad
    simpa [Matrix.mul_apply,m,Ne.symm (bad _), eye_eq] using congrFun (congrFun r j) j
  ext j v
  obtain ⟨i,rfl⟩ := surj j
  rw [mul_move,Matrix.mul_apply]
  simp [m,inj.eq_iff,x]

lemma Match.ofPermutation {x : s.Page p A} {e : A.Iso D} {y : s.Page p D}
    {c : ∀ K, x.Col K ≃ y.Col K}
    (m : ∀ K (i : RT p A K), ∃ j : RT p D K,
        tapeCast p e.same i.2 = j.2 ∧
        (∀ k, s.ev e.hom K k i.1 = if k = j.1 then 1 else 0) ∧
        ∀ v, x.mat K i v = y.mat K j (c K v))
    (score : ∀ K v, x.score K v = y.score K (c K v)) :
    x.Match e.hom y c := by
  refine ⟨e.same,fun K => ?_,score⟩
  apply byPermutation (s.band p e.same.symm e.inv K)
  · rw [← s.band_seq,e.hom_inv,s.band_aid]
  · rw [← s.band_seq,e.inv_hom,s.band_aid]
  intro i
  obtain ⟨j,t,b,h⟩ := m K i
  refine ⟨j,fun k => ?_,h⟩
  simp [band,lane_apply,t,b,Prod.ext_iff,ite_and]
  split_ifs <;> rfl

variable (x : s.Page p A) (y : s.Page p D) (z : s.Page p E)

def swapCols (K) : (x.mul y).Col K ≃ (y.mul x).Col K :=
  (s.swapMix ..).prodCongr (.prodComm ..)

lemma swapMatch :
    (x.mul y).Match (Row.Iso.mulComm A D).hom (y.mul x) (x.swapCols y) := by
  apply Match.ofPermutation
  · intro K i
    obtain ⟨⟨m,i,j⟩,rfl⟩ := (glue p A D K (.refl _)).surjective i
    refine ⟨glue p D A K (.refl _) (s.swapMix _ _ m,j,i),
      s.tape_swap p m i.2 j.2, s.ev_tBraid A D K m i.1 j.1, ?_⟩
    rintro ⟨n,u,v⟩
    change _ = (y.mul x).mat K _ (s.swapMix _ _ n,v,u)
    rw [mat_mul_apply,mat_mul_apply]
    simp [mul_comm]
  · rintro K ⟨n,u,v⟩
    exact add_comm (x.score K u) (y.score K v)

def assocCols (K) : ((x.mul y).mul z).Col K ≃ (x.mul (y.mul z)).Col K where
  toFun
    | (n,(m,u,v),w) =>
      let q := s.assocMix A.grade D.grade E.grade (n,m)
      (q.1,u,q.2,v,w)
  invFun
    | (n,u,m,v,w) =>
      let q := (s.assocMix A.grade D.grade E.grade).symm (n,m)
      (q.1,(q.2,u,v),w)
  left_inv := by rintro ⟨_,⟨_,_,_⟩,_⟩; simp
  right_inv := by rintro ⟨_,_,_,_,_⟩; simp

lemma assocMatch :
    ((x.mul y).mul z).Match (Row.Iso.mulAssoc A D E).hom (x.mul (y.mul z))
      (x.assocCols y z) := by
  apply Match.ofPermutation
  · intro K i
    obtain ⟨⟨n,i,k⟩,rfl⟩ := (glue p (A*D) E K (.refl _)).surjective i
    obtain ⟨⟨m,i,j⟩,rfl⟩ := (glue p A D K (.refl _)).surjective i
    let q := s.assocMix A.grade D.grade E.grade (n,m)
    refine ⟨glue p A (D*E) K (.refl _) (q.1,i,glue p D E K (.refl _) (q.2,j,k)),
      s.tape_assoc p n m i.2 j.2 k.2, s.ev_tAssoc A D E K n m i.1 j.1 k.1, ?_⟩
    rintro ⟨n',⟨m',u,v⟩,w⟩
    let q' := s.assocMix A.grade D.grade E.grade (n',m')
    change _ = (x.mul (y.mul z)).mat K _ (q'.1,u,q'.2,v,w)
    rw [mat_mul_apply, mat_mul_apply, mat_mul_apply, mat_mul_apply]
    have iff : q.1 = q'.1 ∧ q.2 = q'.2 ↔ n = n' ∧ m = m' := by
      rw [← Prod.ext_iff]
      simp [q,q']
    simp only [ite_mul,mul_ite,mul_zero,zero_mul,← ite_and, iff, mul_assoc]
  · rintro K ⟨n,⟨m,u,v⟩,w⟩
    exact add_assoc (x.score K u) (y.score K v) (z.score K w)

local instance rtOne (s : Assay F B) (p : B → ℕ+) (K) :
    Unique (RT p (1 : Row s.C) K) := by
  letI : Unique (s.I (1 : Row s.C).obj K) := s.oneI K
  letI : Unique (s.Tape p (1 : Row s.C).grade) := s.uniqueTape p s.bare_one
  exact { default := (default,default)
          uniq := fun _ => Prod.ext (Unique.eq_default _) (Unique.eq_default _) }

local instance mixOne (s : Assay F B) (g : Rows.Grade s.C) :
    Unique (s.Mix (1 : Row s.C).grade g) := s.uniqueMix (.inl s.bare_one)
local instance oneMix (s : Assay F B) (g : Rows.Grade s.C) :
    Unique (s.Mix g (1 : Row s.C).grade) := s.uniqueMix (.inr s.bare_one)

lemma mat_base_one (K) (i j : RT p (1 : Row s.C) K) :
    (base s p 1).mat K i j = 1 := by
  rw [mat_base,Subsingleton.elim i j, eye_eq]
  exact one_apply_eq _

def leftCols (K) : ((base s p 1).mul x).Col K ≃ x.Col K :=
  (Equiv.uniqueProd _ (s.Mix (1 : Row s.C).grade A.grade)).trans
    (Equiv.uniqueProd _ (RT p (1 : Row s.C) K))

def rightCols (K) : (x.mul (base s p 1)).Col K ≃ x.Col K :=
  (Equiv.uniqueProd _ (s.Mix A.grade (1 : Row s.C).grade)).trans
    (Equiv.prodUnique _ (RT p (1 : Row s.C) K))

lemma leftMatch :
    ((base s p 1).mul x).Match (Row.Iso.oneMul A).hom x x.leftCols := by
  apply Match.ofPermutation
  · intro K i
    obtain ⟨⟨m,i,j⟩,rfl⟩ := (glue p 1 A K (.refl _)).surjective i
    refine ⟨j,s.tape_left p m i.2 j.2, s.ev_tLUnit A K m i.1 j.1, ?_⟩
    rintro ⟨n,u,v⟩
    rw [mat_mul_apply,ite_eq_left (Subsingleton.elim m n),mat_base_one,one_mul]
    rfl
  · rintro K ⟨n,u,v⟩
    exact zero_add (x.score K v)

lemma rightMatch :
    (x.mul (base s p 1)).Match (Row.Iso.mulOne A).hom x x.rightCols := by
  apply Match.ofPermutation
  · intro K i
    obtain ⟨⟨m,i,j⟩,rfl⟩ := (glue p A 1 K (.refl _)).surjective i
    refine ⟨i,s.tape_right p m i.2 j.2, s.ev_tRUnit A K m i.1 j.1, ?_⟩
    rintro ⟨n,u,v⟩
    rw [mat_mul_apply,ite_eq_left (Subsingleton.elim m n),mat_base_one,mul_one]
    rfl
  · rintro K ⟨n,u,v⟩
    exact add_zero (x.score K u)

lemma basesMatch :
    ((base s p A).mul (base s p D)).Match (aid _) (base s p (A*D))
      (fun K => glue p A D K (.refl _)) := by
  refine ⟨.rfl,fun K => ?_,?_⟩
  · rw [push_aid,mat_mul _ _ _ (.refl _),mat_base,mat_base,mat_base,
      eye_mul,kron_eye,stamp,kron_eye]
    let e := glue p A D K (.refl _)
    change reindex e (.refl _) eye = move F e
    ext
    simp [eye_eq,one_apply,move_apply,Equiv.symm_apply_eq]
  · rintro K ⟨_,_,_⟩
    exact add_zero 0

lemma shiftMatch (a b : ℝ) :
    ((x.shift a).mul (y.shift b)).Match (aid _) ((x.mul y).shift (a+b)) (fun _ => .refl _) := by
  refine ⟨.rfl,fun K => ?_,?_⟩
  · rw [push_aid,move_refl,mul_eye]
    rfl
  · rintro K ⟨m,u,v⟩
    exact add_add_add_comm (x.score K u) a (y.score K v) b

end Page
end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
