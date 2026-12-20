module

public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Split
import OAI.NumberTheory.BSD.RADCOM.EC.H.Exact
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Koszul

/-! Lifting sections through a short exact sequence. Pencil application. -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

variable {A : Type} [CommRing A] {X : Space A} [X.Admissible]

namespace Bundle

variable {m n k : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Fintype k] [DecidableEq k]
variable {V : Bundle X m} {W : Bundle X n} {Z : Bundle X k}

lemma Γmap_surjective_of_H1 {a b} (ha : a ∈ V.hom W) (hb : b ∈ W.hom Z)
    (h : Mat.Split a b) (hv : Subsingleton (V.H 1)) :
    Function.Surjective (Γmap hb) := by
  intro s
  obtain ⟨x,hx⟩ := ((les ha hb h).exact_c 0 (Z.toH0 s)).mp (Subsingleton.elim ..)
  obtain ⟨t,rfl⟩ := W.toH0_bijective.2 x
  rw [Hmap_toH0] at hx
  exact ⟨t, Z.toH0_bijective.1 hx⟩

lemma lift_sect {a b} (ha : a ∈ V.hom W) (hb : b ∈ W.hom Z)
    (h : Mat.Split a b) (hv : Subsingleton (V.H 1))
    {s} (hs : s ∈ Z.sects) :
    ∃ t ∈ W.sects, b*t = s :=
  let ⟨t,ht⟩ := Γmap_surjective_of_H1 ha hb h hv ⟨s,hs⟩
  ⟨_,t.property,congrArg Subtype.val ht⟩

end Bundle

lemma Line.pencil_surj {H L : Line X} {p q s : X.Fn}
    (hp : p ∈ H.sects) (hq : q ∈ H.sects) (h : IsCoprime p q)
    (hv : Subsingleton ((L-H).H 1)) (hs : s ∈ (L+H).sects) :
    ∃ u ∈ L.sects, ∃ v ∈ L.sects, p*u + q*v = s := by
  obtain ⟨t,ht,he⟩ := Bundle.lift_sect (Line.koszul_left L hp hq) (Line.koszul_right L hp hq)
    (Mat.koszul_split _ h) hv ((L+H).sectsEquiv ⟨s,hs⟩).property
  obtain ⟨hu,hv⟩ := Bundle.mem_biprod_right.mp ht
  refine ⟨_,L.mem_bundle_sects.mp hu,_,L.mem_bundle_sects.mp hv,?_⟩
  rw [Mat.koszulRight, ← Matrix.fromRows_toRows t, Matrix.fromCols_mul_fromRows,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at he
  exact Matrix.ext_iff.mpr he () ()

end OAI.NumberTheory.BSD.RADCOM.AG
