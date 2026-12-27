module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.BlochPt

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace FrameGrid

variable {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  (P : FrameGrid R A B) {x y : P.E} {ι : Type} [Fintype ι]

namespace InterchangeAux

abbrev Pair (b c : B) := P.BlochPt (fun v : Bool => cond v c b)

def pair {b c : B} (s : P.snd x = b) (t : P.snd y = c) (eq : P.fst x = P.fst y) : Pair P b c :=
  ⟨P.fst y,fun v => cond v y x,fun | false => eq | true => rfl,fun | false => s | true => t⟩

def vAdd (b c : B) : Pair P b c →+ P.h.Slice (b+c) :=
  AddMonoidHom.mk'
    (fun u => ⟨P.v.add (u.frame false) (u.frame true), by simp⟩)
    (fun _ _ => Side.Slice.ext (P.interchange (by simp) (by simp) (by simp) (by simp)))

end InterchangeAux

open InterchangeAux

theorem vAdd_val (b c : B) (u : Pair P b c) :
    (vAdd P b c u).val = P.v.add (u.frame false) (u.frame true) := rfl

@[simp] theorem vadd_hzero (b b') :
    P.v.add (P.h.zero b) (P.h.zero b') = P.h.zero (b+b') :=
  congrArg Side.Slice.val (map_zero (vAdd P b b'))

@[simp] theorem hadd_vzero (a a') :
    P.h.add (P.v.zero a) (P.v.zero a') = P.v.zero (a+a') :=
  P.flip.vadd_hzero a a'

theorem hmul_vadd (n) (e : P.fst x = P.fst y) :
    P.h.mul n (P.v.add x y) = P.v.add (P.h.mul n x) (P.h.mul n y) := by
  simpa only [Side.val_zsmul,vAdd_val,BlochPt.zsmul_frame] using!
    congrArg Side.Slice.val (map_zsmul (vAdd P ..) n (pair P rfl rfl e)).symm

theorem vmul_hadd (n) (e : P.snd x = P.snd y) :
    P.v.mul n (P.h.add x y) = P.h.add (P.v.mul n x) (P.v.mul n y) :=
  P.flip.hmul_vadd n e

theorem hsum_vadd {x y : ι → P.E} {b b'}
    (s : ∀ i, P.snd (x i) = b) (t : ∀ i, P.snd (y i) = b') (e : ∀ i, P.fst (x i) = P.fst (y i)) :
    P.h.sum (b+b') (fun i => P.v.add (x i) (y i)) =
      P.v.add (P.h.sum b x) (P.h.sum b' y) := by
  simpa only [Side.val_sum, vAdd_val, BlochPt.sum_frame] using!
    congrArg Side.Slice.val
      (map_sum (vAdd P ..) (fun i => pair P (s i) (t i) (e i)) Finset.univ).symm

theorem vsum_hadd {x y : ι → P.E} {a a'}
    (s : ∀ i, P.fst (x i) = a) (t : ∀ i, P.fst (y i) = a') (e : ∀ i, P.snd (x i) = P.snd (y i)) :
    P.v.sum (a+a') (fun i => P.h.add (x i) (y i)) =
      P.h.add (P.v.sum a x) (P.v.sum a' y) :=
  P.flip.hsum_vadd s t e

def vZero : A →+ P.h.Slice 0 :=
  AddMonoidHom.mk'
    (fun a => ⟨P.v.zero a, by simp⟩)
    (fun _ _ => Side.Slice.ext (P.hadd_vzero ..).symm)

theorem vZero_val (a) : (P.vZero a).val = P.v.zero a := rfl

-- Not a simp lemma: both directions useful.
theorem zero_eq : P.h.zero 0 = P.v.zero 0 :=
  congrArg Side.Slice.val (map_zero P.vZero).symm

@[simp] theorem hmul_vzero (n a) :
    P.h.mul n (P.v.zero a) = P.v.zero (n • a) := by
  simpa only [Side.val_zsmul,vZero_val] using congrArg Side.Slice.val (map_zsmul P.vZero n a).symm

@[simp] theorem vmul_hzero (n b) :
    P.v.mul n (P.h.zero b) = P.h.zero (n • b) :=
  P.flip.hmul_vzero n b

@[simp] theorem hsum_vzero (a : ι → A) :
    P.h.sum 0 (fun i => P.v.zero (a i)) = P.v.zero (∑ i, a i) := by
  simpa only [Side.val_sum,vZero_val] using congrArg Side.Slice.val (map_sum P.vZero a Finset.univ).symm

@[simp] theorem vsum_hzero (b : ι → B) :
    P.v.sum 0 (fun i => P.h.zero (b i)) = P.h.zero (∑ i, b i) :=
  P.flip.hsum_vzero b

def vMul (n : ℤ) (b : B) : P.h.Slice b →+ P.h.Slice (n • b) :=
  AddMonoidHom.mk'
    (fun u => ⟨P.v.mul n u.val, by simp⟩)
    (fun _ _ => Side.Slice.ext (P.vmul_hadd n (by simp)))

theorem vMul_val (n b u) : (P.vMul n b u).val = P.v.mul n u.val := rfl

theorem hmul_vmul (n m x) : P.h.mul n (P.v.mul m x) = P.v.mul m (P.h.mul n x) := by
  simpa only [Side.val_zsmul,vMul_val] using
    congrArg Side.Slice.val (map_zsmul (P.vMul m (P.snd x)) n ⟨x,rfl⟩).symm

theorem vmul_hsum (n) {x : ι → P.E} {b} (s : ∀ i, P.snd (x i) = b) :
    P.v.mul n (P.h.sum b x) = P.h.sum (n • b) (fun i => P.v.mul n (x i)) := by
  simpa only [Side.val_sum,vMul_val] using
    congrArg Side.Slice.val (map_sum (P.vMul n b) (fun i => ⟨x i,s i⟩) Finset.univ)

theorem hmul_vsum (n) {x : ι → P.E} {a} (s : ∀ i, P.fst (x i) = a) :
    P.h.mul n (P.v.sum a x) = P.v.sum (n • a) (fun i => P.h.mul n (x i)) :=
  P.flip.vmul_hsum n s

def vSum (b : ι → B) : P.BlochPt b →+ P.h.Slice (∑ i, b i) :=
  AddMonoidHom.mk'
    (fun u => ⟨P.v.sum u.base u.frame, by simp⟩)
    (fun _ _ => Side.Slice.ext (P.vsum_hadd (by simp) (by simp) (by simp)))

theorem vSum_val (b : ι → B) (u) : (P.vSum b u).val = P.v.sum u.base u.frame := rfl

theorem hsum_vsum {J : Type} [Fintype J] {a : ι → A} {b : J → B}
    (x : ι → J → P.E)
    (s : ∀ i j, P.fst (x i j) = a i) (t : ∀ i j, P.snd (x i j) = b j) :
    P.h.sum (∑ j, b j) (fun i => P.v.sum (a i) (x i)) =
      P.v.sum (∑ i, a i) (fun j => P.h.sum (b j) (fun i => x i j)) := by
  let y : ι → P.BlochPt b := fun i => ⟨_,_,s i,t i⟩
  have h := congrArg Side.Slice.val (map_sum (P.vSum b) y Finset.univ).symm
  simp only [Side.val_sum,vSum_val,BlochPt.sum_base] at h
  refine h.trans ?_
  congr 1
  funext j
  rw [BlochPt.sum_frame]

end FrameGrid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
