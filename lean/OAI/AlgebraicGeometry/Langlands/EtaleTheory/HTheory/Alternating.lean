module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Moment

/-!
# Trace formula for two correspondences

The alternating trace with endomorphism pullback equals the external
integral of two kernels crossed with that endomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K R : Type} [Field K] [Field R]
  (T : HTheory K R)

private lemma rotate (A : GAlg R) {a b c r k l : ℕ}
    (p : a+b=k) (q : c+r=l) (ev : Even k) (ew : Even l)
    (x : A a) (y : A b) (z : A c) (w : A r) :
    A.cup rfl (A.cup p x y) (A.cup q z w) =
      ((-1:R)^r) • A.cup (by omega : (r+a)+(b+c)=k+l)
        (A.cup rfl w x) (A.cup rfl y z) := by
  have e : k+c+r=k+l := by omega
  have f : a+(b+c)=k+c := by omega
  rw [← A.cup_assoc rfl e q,A.cup_comm e,A.cup_assoc p rfl rfl]
  rw [A.cup_assoc rfl _ f]
  have s : (-1:ℤ)^((k+c)*r) = (-1)^r := by
    obtain ⟨h,hh⟩ := ev
    obtain ⟨j,hj⟩ := ew
    rcases Nat.even_or_odd r with h|h
    · rw [h.neg_one_pow,(h.mul_left _).neg_one_pow]
    · have : Odd (k+c) := by
        obtain ⟨m,hm⟩ := h; exact ⟨(k+c)/2,by omega⟩
      rw [h.neg_one_pow,(this.mul h).neg_one_pow]
  rw [s, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]


variable {X Y : Over (spec K)} {a b c r k l : ℕ}

/-- (x,y) ↦ (y,g x). -/
def cornerMap (Y : Over (spec K)) (g : X ⟶ X) : Box X Y ⟶ Box Y X :=
  paired rightProj (leftProj ≫ g)

private lemma pullCorner
    (g : X ⟶ X) (q : c+r=l) (z : T.H Y c) (w : T.H X r) :
    T.pull (cornerMap Y g) _
      (T.exterior Y X q z w) =
      (T.H (Box X Y)).cup q (T.pull rightProj _ z)
        (T.pull leftProj _ (T.pull g _ w)) := by
  simp only [exterior,cross,GAlg.cross_apply,GAlg.Hom.map_cup,
    ← T.pull_comp_apply]
  rfl

private lemma cornerRotate
    (g : X ⟶ X) (p : a+b=k) (q : c+r=l) (ev : Even k) (ew : Even l)
    (x : T.H X a) (y : T.H Y b) (z : T.H Y c) (w : T.H X r) :
    (T.H _).cup rfl (T.exterior X Y p x y)
        (T.pull (cornerMap Y g) _ (T.exterior Y X q z w)) =
      ((-1:R)^r) • T.exterior X Y (by omega)
        ((T.H X).cup rfl (T.pull g _ w) x)
        ((T.H Y).cup rfl y z) := by
  rw [pullCorner]
  simp only [exterior,cross,GAlg.cross_apply,GAlg.Hom.map_cup]
  exact rotate _ p q ev ew _ _ _ _


variable {T} {d e : ℕ}

private lemma alternating_pure
    [∀ i, Module.Finite R (T.H X i)]
    (h : T.Pairing X Y) (h' : T.Pairing Y X)
    (A : ∀ i, Module.End R (T.H X i))
    (p : a+b=k) (q : c+r=l)
    (x : T.H X a) (y : T.H Y b) (z : T.H Y c) (w : T.H X r) :
    T.alternating X Y d e (T.exterior X Y p x y)
        (T.exterior Y X q z w) A =
      (-1)^r * (T.integ X d _ ((T.H X).cup rfl (A _ w) x) *
          T.integ Y e _ ((T.H Y).cup rfl y z)) := by
  simp only [alternating,moment_cross h,LinearMap.comp_apply]
  unfold opr exterior
  simp only [T.operator_cross h']
  rw [Finset.sum_eq_single r]
  · rw [T.redirect_self, LinearMap.id_apply]
    by_cases er : r+a=2*d
    · rw [show r+k-2*d=b by omega,T.redirect_self,
        LinearMap.id_apply,map_smul,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]
      rw [mul_comm (T.integ Y e _ _)]
    · rw [T.integ_zero er]; simp
  · intro i _ hi
    rw [T.redirect_zero (Ne.symm hi)]
    simp
  · intro hr
    simp only [Finset.mem_range, not_lt] at hr
    rw [T.integ_zero (by omega : r+a≠2*d)]
    simp


theorem alternating_pull
    [∀ i, Module.Finite R (T.H X i)]
    (h : T.Pairing X Y) (h' : T.Pairing Y X)
    (g : X ⟶ X)
    (z : T.H (Box X Y) k) (z' : T.H (Box Y X) l)
    (d e : ℕ) (ev : Even k) (ew : Even l) :
    T.alternating X Y d e z z' (T.pull g) =
      T.external leftProj rightProj d e _
        ((T.H _).cup rfl z (T.pull (cornerMap Y g) _ z')) := by
  induction z using h.induction with
  | zero => simp [alternating,moment]
  | add _ _ hz hz' =>
    rw [map_add,LinearMap.add_apply,map_add, ← hz, ← hz']
    simp only [alternating,moment_add,mul_add,Finset.sum_add_distrib]
  | pure p x y =>
    induction z' using h'.induction with
    | zero => simp [alternating,moment]
    | add _ _ hz hz' =>
      rw [map_add,map_add,map_add, ← hz, ← hz']
      simp only [alternating,moment,map_add,LinearMap.comp_add,LinearMap.add_comp,
        mul_add,Finset.sum_add_distrib]
    | pure q x' y' =>
      rw [alternating_pure h h',cornerRotate T g p q ev ew,map_smul,smul_eq_mul]
      unfold exterior
      rw [T.external_cross h]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
