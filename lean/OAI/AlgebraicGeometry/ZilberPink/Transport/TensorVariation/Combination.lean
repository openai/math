module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Products

/-!
Combining sparks of brightness.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec

namespace TensorPresentation

open VariationTuple
open scoped Kronecker
variable {O P : VariationTuple}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

variable {V : TensorPresentation O n} {W : TensorPresentation P m} {d e : ℕ}

lemma Drive.join
    {k : Type} [Fintype k] [DecidableEq k]
    (U : TensorPresentation (O.join P) k)
    (μ : GL n ℤ × GL m ℤ →* GL k ℤ)
    (shift : ∀ {x y} (e : (O.join P).Same x y), U.shift e = μ (V.shift e.l, W.shift e.r))
    {g h} (a : V.Drive d g) (b : W.Drive e h) :
    U.Drive (d+e) (μ (g,h)) := by
  rw [show (g,h) = (g,1)*(1,h) by simp, map_mul]
  apply Drive.mul
  · have l {x y : O.Mark} {c s} (p : V.Travel x y c s) :
        U.Travel (x.pair P.cp) (y.pair P.cp) c (μ (s,1)) := by
      induction p with
      | step j i t =>
        rw [show μ (1,1) = 1 from map_one μ]
        exact .step (j.pair (P.cheap_cp _)) (i.pair (P.cheap_cp _)) (t.pair .refl)
      | shift e j i =>
        have h := Travel.shift (V:=U) (e.pair (P.same P.cp))
          (j.pair (P.cheap_cp _)) (i.pair (P.cheap_cp _))
        rw [shift] at h
        rw [← W.shift_same P.cp]
        exact h
      | trans _ _ p q =>
        have h := p.trans q
        rwa [← map_mul, Prod.mk_mul_mk, one_mul] at h
    exact a.imp fun _ => And.imp_right fun h => pair_cp ▸ l h
  · have l {x y : P.Mark} {c s} (p : W.Travel x y c s) :
        U.Travel (O.cp.pair x) (O.cp.pair y) c (μ (1,s)) := by
      induction p with
      | step j i t =>
        rw [show μ (1,1) = 1 from map_one μ]
        exact .step ((O.cheap_cp _).pair j) ((O.cheap_cp _).pair i) (Step.refl.pair t)
      | shift e j i =>
        have h := Travel.shift (V:=U) ((O.same O.cp).pair e)
          ((O.cheap_cp _).pair j) ((O.cheap_cp _).pair i)
        rw [shift] at h
        rw [← V.shift_same O.cp]
        exact h
      | trans _ _ p q =>
        have h := p.trans q
        rwa [← map_mul, Prod.mk_mul_mk, one_mul] at h
    exact b.imp fun _ => And.imp_right fun h => pair_cp ▸ l h

lemma Drive.sum {g h} (a : V.Drive d g) (b : W.Drive e h) :
    (V.sum W).Drive (d+e) (glSum (g,h)) :=
  Drive.join _ _ (fun _ => rfl) a b

lemma Drive.tensor {g h} (a : V.Drive d g) (b : W.Drive e h) :
    (V.tensor W).Drive (d+e) (glTens (g,h)) :=
  Drive.join _ _ (fun _ => rfl) a b

lemma InvariantVector.zero : V.InvariantVector 0 where
  clef := by
    obtain ⟨q,g,h⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive (V.positive O.cp)
    exact ⟨q,g,0,h,by simp; rfl⟩
  fixed _ := by simp [show (fun _ : n => (0:ℤ_[2])) = 0 from rfl]

variable {v : n → ℤ} {w : m → ℤ}

omit [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] in
private lemma castE {R : Type} [CommRing R] :
    (fun i => ((Sum.elim v w i : ℤ) : R)) =
      Sum.elim (fun i => (v i : R)) (fun j => (w j : R)) :=
  funext (by rintro (_|_) <;> rfl)

lemma InvariantVector.sum (s : V.InvariantVector v) (t : W.InvariantVector w) :
    (V.sum W).InvariantVector (Sum.elim v w) where
  clef := by
    obtain ⟨p,g,x,G,hx,sx,bx⟩ := s.clef
    obtain ⟨q,h,y,H,hy,sy,by'⟩ := t.clef
    refine ⟨_,_,Sum.elim x y,G.sum H,?_,by rintro (i|i); exact sx i; exact sy i,
      by rintro (i|i); exact bx i; exact by' i⟩
    rw [castE,hx,hy]
    simp [fromBlocks_mulVec]
  fixed e := by
    change fromBlocks (V.tr e.l.route).val 0 0 (W.tr e.r.route).val *ᵥ _ = _
    rw [castE]
    simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
    exact congrArg₂ _ (s.fixed e.l) (t.fixed e.r)

lemma CuspComparison.zero : V.CuspComparison 1 0 :=
  ⟨0,1,.zero,V.drive_one,(mulVec_zero _).symm⟩

lemma CuspComparison.sum (s : V.CuspComparison d v) (t : W.CuspComparison e w) :
    (V.sum W).CuspComparison (d+e) (Sum.elim v w) := by
  obtain ⟨_,_,x,g,rfl⟩ := s
  obtain ⟨_,_,y,h,rfl⟩ := t
  exact ⟨_,_,x.sum y,g.sum h,by simp [glSum_val,fromBlocks_mulVec]⟩

omit [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] in
private lemma castT {R : Type} [CommRing R] :
    (fun i => ((vecTensor v w i : ℤ) : R)) =
      vecTensor (fun i => (v i : R)) (fun j => (w j : R)) :=
  funext fun _ => Int.cast_mul ..

lemma InvariantVector.tensor (s : V.InvariantVector v) (t : W.InvariantVector w) :
    (V.tensor W).InvariantVector (vecTensor v w) where
  clef := by
    obtain ⟨p,g,x,G,hx,sx,bx⟩ := s.clef
    obtain ⟨q,h,y,H,hy,sy,by'⟩ := t.clef
    refine ⟨_,_,vecTensor x y,G.tensor H,by rw [castT,hx,hy,kronecker_mulVec_vecTensor],?_,?_⟩
    · rintro ⟨i,j⟩ ne
      change p i + q j ≠ 0 at ne
      rw [vecTensor_apply]
      by_cases z : p i = 0
      · exact mul_eq_zero_of_right _ (sy j (by omega))
      exact mul_eq_zero_of_left (sx i z) _
    · intro i; rw [vecTensor_apply,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bx _)).trans (by' _)
  fixed e := by
    change ((V.tr e.l.route).val ⊗ₖ (W.tr e.r.route).val) *ᵥ _ = _
    rw [castT,kronecker_mulVec_vecTensor]
    exact congrArg₂ (fun a b => vecTensor a b) (s.fixed e.l) (t.fixed e.r)

lemma CuspComparison.tensor (s : V.CuspComparison d v) (t : W.CuspComparison e w) :
    (V.tensor W).CuspComparison (d+e) (vecTensor v w) := by
  obtain ⟨_,_,x,g,rfl⟩ := s
  obtain ⟨_,_,y,h,rfl⟩ := t
  exact ⟨_,_,x.tensor y,g.tensor h,(kronecker_mulVec_vecTensor ..).symm⟩

lemma CenteredVariation.sum (a : V.CenteredVariation d) (b : W.CenteredVariation e) :
    (V.sum W).CenteredVariation (d+e+1) where
  center := fun | .inl j => a.center j | .inr j => b.center j
  geometry := fun
    | .inl j => (a.geometry j).trans (by omega)
    | .inr j => (b.geometry j).trans (by omega)
  factors := (Fintype.card_sum).le.trans ((add_le_add a.factors b.factors).trans (by omega))
  width := (max_le_max a.width b.width).trans (by omega)
  rank := (Fintype.card_sum).le.trans ((add_le_add a.rank b.rank).trans (by omega))
  matrix := by
    obtain ⟨M,m,r,s⟩ := a.matrix
    obtain ⟨N,n,t,u⟩ := b.matrix
    refine ⟨fromBlocks M 0 0 N, by rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero m n, ?_, ?_⟩
    · rintro (i|i) (j|j) <;> simp
      · exact (r i j).trans (by omega)
      · exact (t i j).trans (by omega)
    · rintro (j|j)
      · rw [show (fromBlocks M 0 0 N).col (.inl j) = Sum.elim (M.col j) 0 from funext (by rintro (_|_) <;> rfl)]
        exact ((s j).sum .zero).mono (by omega)
      rw [show (fromBlocks M 0 0 N).col (.inr j) = Sum.elim (fun _ => (0:ℤ)) (N.col j) from funext (by rintro (_|_) <;> rfl)]
      exact (CuspComparison.zero.sum (u j)).mono (by omega)

lemma CenteredVariation.tensor (a : V.CenteredVariation d) (b : W.CenteredVariation e) :
    (V.tensor W).CenteredVariation (d+e+d*e) where
  center := fun | .inl j => a.center j | .inr j => b.center j
  geometry := fun
    | .inl j => (a.geometry j).trans (by omega)
    | .inr j => (b.geometry j).trans (by omega)
  factors := (Fintype.card_sum).le.trans ((add_le_add a.factors b.factors).trans (by omega))
  width := (add_le_add a.width b.width).trans (by omega)
  rank := (Fintype.card_prod ..).le.trans ((Nat.mul_le_mul a.rank b.rank).trans (by omega))
  matrix := by
    obtain ⟨M,m,r,s⟩ := a.matrix
    obtain ⟨N,n,t,u⟩ := b.matrix
    refine ⟨M ⊗ₖ N, ?_, ?_, fun j => ((s j.1).tensor (u j.2)).mono (by omega)⟩
    · rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ m) (pow_ne_zero _ n)
    · intro i j
      rw [kroneckerMap_apply,Int.natAbs_mul]
      exact (Nat.mul_le_mul (r ..) (t ..)).trans (by omega)

end TensorPresentation

end OAI.AlgebraicGeometry.ZilberPink.Transport
