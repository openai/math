module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Exact
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Biprod

/-! # Split pullback squares -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {m n p q d : Type}
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
variable [Fintype d] [DecidableEq d]

namespace Mat

set_option linter.unusedSectionVars false

variable {R S : Type*} [CommRing R] [CommRing S] {F : Type*}
  [FunLike F R S] [RingHomClass F R S]

lemma map_neg (φ : F) (a : Matrix m n R) :
    (-a).map φ = -a.map φ := Matrix.ext fun _ _ => _root_.map_neg φ _

lemma SplitEpi.fromCols {a : Matrix p m R} (ha : SplitEpi a) (b : Matrix p n R) :
    SplitEpi (a.fromCols b) :=
  let ⟨s,e⟩ := ha; ⟨s.fromRows 0, by rw [Matrix.fromCols_mul_fromRows, e, Matrix.mul_zero, add_zero]⟩

lemma SplitMono.fromRows {a : Matrix m p R} (ha : SplitMono a) (b : Matrix n p R) :
    SplitMono (a.fromRows b) :=
  let ⟨r,e⟩ := ha; ⟨r.fromCols 0, by rw [Matrix.fromCols_mul_fromRows, e, Matrix.zero_mul, add_zero]⟩

def PB (f : Matrix p m R) (g : Matrix p n R) (i : Matrix m q R) (j : Matrix n q R) :=
  Split (i.fromRows j) (f.fromCols (-g))

variable {f : Matrix p m R} {g : Matrix p n R} {i : Matrix m q R} {j : Matrix n q R}

namespace PB

lemma split (h : PB f g i j) : Split (i.fromRows j) (f.fromCols (-g)) := h

lemma iff : PB f g i j ↔
    f*i=g*j ∧ SplitMono (i.fromRows j) ∧ SplitEpi (f.fromCols (-g)) ∧
    (Nontrivial R → Fintype.card m + Fintype.card n = Fintype.card q + Fintype.card p) := by
  rw [PB, split_iff, Matrix.fromCols_mul_fromRows, Matrix.neg_mul, ← sub_eq_add_neg,
    sub_eq_zero, Fintype.card_sum]

lemma comm (h : PB f g i j) : f*i=g*j := (iff.mp h).1

lemma card [Nontrivial R] (h : PB f g i j) :
    Fintype.card m + Fintype.card n = Fintype.card q + Fintype.card p :=
  (iff.mp h).2.2.2 ‹_›

lemma map (h : PB f g i j) (φ : F) : PB (f.map φ) (g.map φ) (i.map φ) (j.map φ) := by
  have k := h.split.map φ
  rwa [Matrix.fromRows_map, Matrix.fromCols_map, map_neg] at k

lemma ext (h : PB f g i j) {a b : Matrix q d R} (e : i*a=i*b) (k : j*a=j*b) :
    a=b := h.split.mono.cancel (by rw [Matrix.fromRows_mul, Matrix.fromRows_mul, e, k])

lemma lift (h : PB f g i j) {a : Matrix m d R} {b : Matrix n d R} (e : f*a=g*b) :
    ∃ c : Matrix q d R, i*c=a ∧ j*c=b := by
  obtain ⟨c,k⟩ := h.split.lift (a := a.fromRows b)
    (by rw [Matrix.fromCols_mul_fromRows, Matrix.neg_mul, e, add_neg_cancel])
  rw [Matrix.fromRows_mul, Matrix.fromRows_ext_iff] at k
  exact ⟨_,k⟩

lemma symm (h : PB f g i j) : PB g f j i := by
  obtain ⟨h,⟨r,u⟩,⟨s,v⟩,d⟩ := iff.mp h
  rw [← Matrix.fromCols_toCols r, Matrix.fromCols_mul_fromRows, add_comm] at u
  rw [← Matrix.fromRows_toRows s, Matrix.fromCols_mul_fromRows, Matrix.neg_mul, add_comm] at v
  rw [add_comm (Fintype.card m)] at d
  exact iff.mpr ⟨h.symm, ⟨r.toCols₂.fromCols r.toCols₁, by rw [Matrix.fromCols_mul_fromRows, u]⟩,
    ⟨(-s.toRows₂).fromRows (-s.toRows₁), by
      rw [Matrix.fromCols_mul_fromRows, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, v]⟩, d⟩

lemma epi (h : PB f g i j) (e : SplitEpi f) : SplitEpi j :=
  let ⟨s,k⟩ := e
  let ⟨_,_,z⟩ := h.lift (show f*(s*g)=g*1 by rw [← Matrix.mul_assoc,k,
    Matrix.one_mul,Matrix.mul_one])
  ⟨_,z⟩

/-- Pulling an epi along a mono preserves the mono on top. -/
lemma mono (h : PB f g i j) (e : SplitMono g) : SplitMono i := by
  obtain ⟨r,u⟩ := h.split.mono
  rw [← Matrix.fromCols_toCols r, Matrix.fromCols_mul_fromRows] at u
  obtain ⟨t,k⟩ := e
  refine ⟨r.toCols₁ + r.toCols₂ * (t*f), ?_⟩
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h.comm, ← Matrix.mul_assoc t,
    k, Matrix.one_mul, u]

lemma ker (h : PB f g i j) {k : Matrix q d R} (e : Split (i*k) f) (z : j*k=0) :
    Split k j := by
  refine split_iff.mpr ⟨z,e.mono.of_mul,h.epi e.epi,fun _ => ?_⟩
  have := h.card; have := e.card; omega

lemma coker (h : PB f g i j) {k : Matrix d p R} (e : Split g k) :
    Split i (k*f) := by
  refine split_iff.mpr ⟨?_,h.mono e.mono,?_,fun _ => ?_⟩
  · rw [Matrix.mul_assoc, h.comm, ← Matrix.mul_assoc, e.zero, Matrix.zero_mul]
  · obtain ⟨s,u⟩ := e.epi.mul h.split.epi
    rw [Matrix.mul_fromCols, Matrix.mul_neg, e.zero, neg_zero, ← Matrix.fromRows_toRows s,
      Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero] at u
    exact ⟨_,u⟩
  · have := h.card; have := e.card; omega

end PB

/-! ## Transport by changes of basis -/

lemma Split.conj {f : Matrix n m R} {g : Matrix p n R}
    (h : Split f g) {a : Matrix m m R} {b : Matrix n n R} {c : Matrix p p R}
    (ua : IsUnit a) (ub : IsUnit b) (uc : IsUnit c) :
    Split (b⁻¹*f*a) (c⁻¹*g*b) := by
  refine split_iff.mpr ⟨?_, ((SplitMono.of_unit (unit_inv ub)).mul h.mono).mul (.of_unit ua),
    ((SplitEpi.of_unit (unit_inv uc)).mul h.epi).mul (.of_unit ub), fun _ => h.card⟩
  simp_rw [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc b, mul_inv ub, Matrix.one_mul, ← Matrix.mul_assoc g, h.zero,
    Matrix.zero_mul, Matrix.mul_zero]

lemma block_inv {a : Matrix m m R} {b : Matrix n n R} (ua : IsUnit a) (ub : IsUnit b) :
    (block a b)⁻¹ = block a⁻¹ b⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [block_mul, inv_mul ua, inv_mul ub, block_one]

lemma PB.conj (h : PB f g i j)
    {a : Matrix m m R} {b : Matrix n n R} {c : Matrix p p R} {x : Matrix q q R}
    (ua : IsUnit a) (ub : IsUnit b) (uc : IsUnit c) (ux : IsUnit x) :
    PB (c⁻¹*f*a) (c⁻¹*g*b) (a⁻¹*i*x) (b⁻¹*j*x) := by
  have k := h.split.conj ux (block_unit ua ub) uc
  rwa [block_inv ua ub, block_mul_fromRows, Matrix.fromRows_mul, Matrix.mul_fromCols,
    fromCols_mul_block, Matrix.mul_neg, Matrix.neg_mul] at k

end Mat

namespace Bundle

variable {V : Bundle X m} {W : Bundle X n} {P : Bundle X p} {Q : Bundle X q} {D : Bundle X d}
variable {f : Matrix p m X.Fn} {g : Matrix p n X.Fn}
variable {i : Matrix m q X.Fn} {j : Matrix n q X.Fn}

lemma exists_pb (hf : f ∈ V.hom P) (hg : g ∈ W.hom P) (e : Mat.SplitEpi f) :
    ∃ (r : ℕ) (Q : Bundle X (Fin r)), ∃ i ∈ Q.hom V, ∃ j ∈ Q.hom W, Mat.PB f g i j := by
  obtain ⟨r,Q,k,hk,h⟩ := exists_ker (fromCols_mem hf ((W.hom P).neg_mem hg)) (e.fromCols _)
  obtain ⟨hi,hj⟩ := mem_biprod_right.mp hk
  exact ⟨_,Q,_,hi,_,hj,by rw [Mat.PB, Matrix.fromRows_toRows]; exact h⟩

lemma pb_mem (hi : i ∈ Q.hom V) (hj : j ∈ Q.hom W) (h : Mat.PB f g i j)
    {c : Matrix q d X.Fn} (ha : i*c ∈ D.hom V) (hb : j*c ∈ D.hom W) : c ∈ D.hom Q := by
  apply mem_of_mono (fromRows_mem hi hj) h.split.mono
  rw [Matrix.fromRows_mul, mem_fromRows]
  exact ⟨ha,hb⟩

lemma pb_lift (hi : i ∈ Q.hom V) (hj : j ∈ Q.hom W) (h : Mat.PB f g i j)
    {a : Matrix m d X.Fn} {b : Matrix n d X.Fn}
    (ha : a ∈ D.hom V) (hb : b ∈ D.hom W) (e : f*a=g*b) :
    ∃ c ∈ D.hom Q, i*c=a ∧ j*c=b := by
  obtain ⟨c,rfl,rfl⟩ := h.lift e
  exact ⟨_,pb_mem hi hj h ha hb,rfl,rfl⟩

lemma pb_ker (hi : i ∈ Q.hom V) (hj : j ∈ Q.hom W) (h : Mat.PB f g i j)
    {a : Matrix m d X.Fn} (ha : a ∈ D.hom V) (s : Mat.Split a f) :
    ∃ k ∈ D.hom Q, i*k=a ∧ Mat.Split k j := by
  obtain ⟨k,hk,rfl,z⟩ := pb_lift hi hj h ha ((D.hom W).zero_mem)
    (by rw [s.zero, Matrix.mul_zero])
  exact ⟨_,hk,rfl,h.ker s z⟩

end Bundle

end OAI.NumberTheory.BSD.RADCOM.AG
