module
public import OAI.NumberTheory.EllipticRank.HX.Tel
public import OAI.NumberTheory.EllipticRank.HX.Integer

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

open Scale

namespace Hom
variable {X Y : C.Obj}

/-- Nonstandard telescoping of equality over the value-moderate integers.
In particular can identify a legal unital action with `scalar`. -/
theorem integer_constant (u : G.Integer → (X ⟶ₕ Y))
    (step : ∀ a, u (a+1) = u a) (a : G.Integer) (hu : Legal u := by legal) :
    u a = u 0 := by
  have bump (x z : G.Integer) :
      u (x+Integer.sum (fun _ : HFin (Integer.pos z) => 1)) = u x := by
    have k := ipred_constant
      (fun p : IPred (HFin (Integer.pos z)) => u (x+Integer.partSum (fun _ => 1) p))
      (fun p i hi => by rw [Integer.partSum_plus _ hi,add_comm 1,←add_assoc,step])
    rw [Integer.partSum_fullP,Integer.partSum_emptyP,add_zero] at k; exact k
  rw [←bump a (-a),←bump 0 a,zero_add,
    ← eq_add_of_sub_eq (Integer.pos_sub_neg a)]

variable (X)

def copies (n : ℕˢ) [G.Small (HFin n)] : X ⟶ₕ X := ∑ₕ _ : HFin n, id X

@[legal] theorem legal_copies : Legal (@copies G kx C) := by unfold copies; legal

theorem copies_congr {m n : ℕˢ} [G.Small (HFin m)] [G.Small (HFin n)] (e : m = n) :
    copies X m = copies X n := by cases e; rfl

theorem copies_step {m n : ℕˢ} [G.Small (HFin m)] [G.Small (HFin n)] (e : m = n+1) :
    copies X m = copies X n + id X := by
  classical
  obtain ⟨r,a,inj,cover⟩ :
      ∃ (r : HFin n ⟶ᵢ HFin m) (a : HFin m),
        (∀ i j, r i = r j → i = j) ∧ ∀ j, j ≠ a ↔ ∃ i, r i = j := by
    standardize with e; subst m
    exact ⟨Fin.succ,0,fun _ _ h => Fin.succ_injective n h,
      Fin.cases (by simp) (fun i => by simp)⟩
  have one (j : HFin m) :
      (∑ₕ i, if r i = j then id X else 0) + (if a = j then id X else 0) = id X := by
    by_cases h : j = a
    · subst j
      have nr i : r i ≠ a := fun hi => (cover _).mpr ⟨i,hi⟩ rfl
      simp [nr]
    rw [ite_eq_right (Ne.symm h),add_zero]
    obtain ⟨i,rfl⟩ := (cover j).mp h
    rw [sum_eq_single i,ite_eq_left rfl]
    intro i' h'; rw [ite_eq_right (mt (inj i' i) h')]
  unfold copies
  rw [←sum_congr one,sum_add,sum_comm]
  simp

/-- Natural action on `X` by a value-moderate integer. Laws via
  `integer_constant`, reducing to adding one (`scalar_step`). -/
def scalar (a : G.Integer) : X ⟶ₕ X := copies X a.pos - copies X (Integer.pos (-a))

@[legal] theorem legal_scalar : Legal (@scalar G kx C) := by unfold scalar; legal

@[simp] theorem scalar_zero : scalar X 0 = 0 := by
  unfold scalar; apply sub_eq_zero.mpr; apply copies_congr; rw [neg_zero]

theorem scalar_step (a : G.Integer) : scalar X (a+1) = scalar X a + id X := by
  have h :
      Integer.pos (a+1) = a.pos+1 ∧ Integer.pos (-(a+1)) = Integer.pos (-a) ∨
      Integer.pos (a+1) = a.pos ∧ Integer.pos (-a) = Integer.pos (-(a+1))+1 := by
    simp only [Integer.pos,Subring.coe_add,Subring.coe_neg,Subring.coe_one]
    generalize (a : ℤˢ) = z
    standardize; omega
  unfold scalar
  rcases h with h|h
  · rw [copies_step X h.1,copies_congr X h.2,add_sub_right_comm]
  · rw [copies_congr X h.1,copies_step X h.2,←sub_sub,sub_add_cancel]

@[simp] theorem scalar_one : scalar X 1 = id X := by
  have h := scalar_step X 0
  rw [zero_add,scalar_zero,zero_add] at h
  exact h

variable (a b : G.Integer)

@[simp] theorem scalar_add : scalar X (a+b) = scalar X a + scalar X b := by
  have h := integer_constant (fun z => scalar X (a+z) - scalar X z)
    (fun z => by rw [←add_assoc,scalar_step,scalar_step,add_sub_add_right_eq_sub]) b
  rw [add_zero,scalar_zero,sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

@[simp] theorem scalar_neg : scalar X (-a) = -scalar X a :=
  eq_neg_of_add_eq_zero_left (by rw [←scalar_add,neg_add_cancel,scalar_zero])

@[simp] theorem scalar_sub : scalar X (a-b) = scalar X a - scalar X b := by
  rw [sub_eq_add_neg,scalar_add,scalar_neg,sub_eq_add_neg]

@[simp] theorem scalar_mul : scalar X (a*b) = (scalar X a).comp (scalar X b) := by
  apply sub_eq_zero.mp
  rw [integer_constant (fun z => scalar X (a*z) - (scalar X a).comp (scalar X z)) (by
    intro z; rw [mul_add,mul_one,scalar_add,scalar_step]; ext; simp)]
  rw [mul_zero]; ext; simp

theorem scalar_natural {X : C.Obj} (f : X ⟶ₕ Y) (a : G.Integer) :
    f.comp (scalar X a) = (scalar Y a).comp f := by
  apply sub_eq_zero.mp
  rw [integer_constant (fun z => f.comp (scalar X z) - (scalar Y z).comp f)
    (fun z => by rw [scalar_step,scalar_step]; ext; simp)]
  ext; simp

theorem scalar_natural_apply {X : C.Obj} (f : X ⟶ₕ Y) (a : G.Integer) (x : X.El s) :
    f (scalar X a x) = scalar Y a (f x) := by
  rw [←comp_apply,scalar_natural,comp_apply]

theorem scalar_widen_sum {H : Scale} (h : H ≤ G)
    [H.Small I] [G.Small I] {u : I → H.Integer}
    (hu : Legal u := by legal) :
    scalar X ((Integer.sum u).widen h) = ∑ₕ i, scalar X ((u i).widen h) := by
  have e := sum_of_steps
    (fun p => scalar X ((Integer.partSum u p).widen h))
    (fun i => scalar X ((u i).widen h))
    (fun p i hi => by rw [Integer.partSum_plus u hi,←scalar_add]; rfl)
  rw [Integer.partSum_emptyP,Integer.partSum_fullP,
    show Integer.widen h 0 = 0 from rfl,scalar_zero,add_zero] at e
  exact e

theorem scalar_sum [G.Small I] {u : I → G.Integer}
    (hu : Legal u := by legal) :
    scalar X (Integer.sum u) = ∑ₕ i, scalar X (u i) :=
  scalar_widen_sum X (le_refl G) hu

end Hom
end OAI.NumberTheory.RankCircuits.HX
