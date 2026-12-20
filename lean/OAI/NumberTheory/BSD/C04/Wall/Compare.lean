module

public import OAI.NumberTheory.BSD.C04.Wall.Ray
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.Cat.Arrow.More
import OAI.NumberTheory.BSD.C04.Herm.RankOne
import OAI.NumberTheory.BSD.C04.Wall.Exists

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {ι : Type*} {C : Stage}

theorem WallAct.Intertwine.monomials_lift
    {R I : Type*} [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R] [AddCommGroup I]
    {w : WallPos ι R →+ I} {X Y : I → C.Obj} {D : WallAct w X} {E : WallAct w Y}
    {f : ∀ i, X i ⟶ₒ Y i} (hf : D.Intertwine E (GOp.lift f)) (p q n i j) :
    f j ∘ₒ (D p).monomials (D q) n i j =
      (E p).monomials (E q) n i j ∘ₒ Hom.piMap (fun _ => f i) := by
  ext x
  rw [Hom.comp_apply, Hom.comp_apply, GOp.monomials_apply, GOp.monomials_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← D.nsmul, ← D.nsmul, ← E.nsmul, ← E.nsmul, ← D.add, ← E.add,
    ← Hom.comp_apply, intertwine_lift.mp hf]
  rfl

namespace WallSys

variable [Finite ι] [C.Strict]
variable {c d : ℝ} (X : WallSys ι ℚ C c) (Y : WallSys ι ℚ C d)
variable {A B : Herm ι ℚ} {a b : Wall ι}

theorem monomials_bijective (h : a.Alt b) (hp : A.PD) {s : Thick ℚ}
    (hs : s.1 = A.span (a.col.vec ℚ)) (n : ℕ) (e : A + n • (s.1 • a.sq ℚ) = B) :
    Function.Bijective ((X.D.single a s).monomials (X.D.single b s) n A B) :=
  (X.deltaLine a.col).monomials_bijective (X.lex h s s) hp
    (by rw [X.D.deg_single, WallPos.weight_single, hs, a.sq_col ℚ])
    (by simp [WallPos.weight_single, h.sq ℚ]) n (by rw [X.D.deg_single, WallPos.weight_single, e])

variable (f : ∀ A, X.obj A ⟶ₒ Y.obj A) (hf : X.D.Intertwine Y.D (GOp.lift f))
include hf

theorem rk_mono_step (hp : A.PD) (a : Wall ι) (n : ℕ)
    (e : A + n • (A.span (a.col.vec ℚ) • a.sq ℚ) = B) :
    (f B).rk = (n+1 : ℝ) * (f A).rk := by
  obtain ⟨b,h⟩ := a.exists_alt
  let s : Thick ℚ := ⟨A.span (a.col.vec ℚ), (hp.span_pos (a.col.vec_ne_zero ℚ)).le⟩
  have hx := X.monomials_bijective h hp (s := s) rfl n e
  have hy := Y.monomials_bijective h hp (s := s) rfl n e
  unfold WallAct.single at hx hy
  rw [← Hom.rk_comp_of_surjective _ hx.surjective, hf.monomials_lift,
    Hom.rk_comp_of_injective hy.injective, Hom.rk_piMap]
  simp

end WallSys

namespace Herm
variable [Finite ι] {A B : Herm ι ℚ}

private theorem rat_multiple {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    ∃ m n : ℕ, x + m • x = y + n • y := by
  obtain ⟨m,hm⟩ := Int.eq_succ_of_zero_lt (Rat.num_pos.mpr (div_pos hy hx))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (y/x).den_pos.ne'
  refine ⟨m,n, ?_⟩
  have := (div_eq_div_iff (by exact_mod_cast (y/x).den_pos.ne') hx.ne').mp
    (Rat.num_div_den (y/x))
  rw [hm, hn] at this
  simpa [nsmul_eq_mul, add_mul, mul_add, add_comm, mul_comm] using this

theorem PD.delta_multiple (h : A.PD) (a : Wall ι) (n : ℕ) :
    (A + n • (A.span (a.col.vec ℚ) • a.sq ℚ)).delta = ((n : ℚ)+1) * A.delta := by
  have hv := a.col.vec_ne_zero ℚ
  have hp := h.span_pos hv
  rw [← a.sq_col ℚ, a.col.sq_eq ℚ, ← smul_assoc, h.delta_add_outer hv,
    max_eq_left (_root_.add_nonneg hp.le (nsmul_nonneg hp.le n)), nsmul_eq_mul,
    mul_add, div_mul_cancel₀ _ hp.ne', mul_left_comm, div_mul_cancel₀ _ hp.ne',
    add_mul, one_mul, add_comm]

variable {α : Sort*} (f : Herm ι ℚ → α)
  (step : ∀ {A}, A.PD → ∀ (a : Wall ι) (n : ℕ),
    f A = f (A + n • (A.span (a.col.vec ℚ) • a.sq ℚ)))
include step

private theorem PD.invariant_weight (h : A.PD) (p : WallPos ι ℚ) :
    f A = f (A + WallPos.weight p) := by
  induction p using WallPos.induction generalizing A with
  | zero => simp
  | add p q ih ih' =>
    rw [map_add, ← add_assoc]
    exact (ih h).trans (ih' (h.add_nonneg p.weight_nonneg))
  | single a s =>
    have h' := h.add_nonneg (WallPos.single a s).weight_nonneg
    rw [WallPos.weight_single, ← a.sq_col ℚ, a.col.sq_eq ℚ] at h' ⊢
    have hv := a.col.vec_ne_zero ℚ
    obtain ⟨m,n,e⟩ := rat_multiple (h.span_pos hv) (h'.span_pos hv)
    refine (step h a m).trans (Eq.trans ?_ (step h' a n).symm)
    rw [← a.sq_col ℚ, a.col.sq_eq ℚ, ← smul_assoc, ← smul_assoc, add_assoc, ← add_smul]
    have e' := h.span_add_outer hv h'
    rw [e', add_assoc, add_right_inj] at e
    rw [e', e]

/-- It suffices to show invariance on steps multiplying the span by a positive integer. -/
theorem PD.invariant (h : A.PD) (k : B.PD) : f A = f B := by
  obtain ⟨p,hp⟩ := WallPos.exists_weight h.nonneg
  obtain ⟨q,hq⟩ := WallPos.exists_weight k.nonneg
  refine (h.invariant_weight f step q).trans (Eq.trans ?_ (k.invariant_weight f step p).symm)
  rw [hp, hq, add_comm]

end Herm

theorem WallSys.rk_eq [Finite ι] [C.Strict]
    {c d} (X : WallSys ι ℚ C c) (Y : WallSys ι ℚ C d)
    (f : ∀ A, X.obj A ⟶ₒ Y.obj A) (hf : X.D.Intertwine Y.D (GOp.lift f)) (A) :
    (f A).rk = (f 1).rk * (A.delta : ℝ) := by
  by_cases h : A.PD
  · apply (div_eq_iff (by exact_mod_cast h.delta_pos.ne')).mp
    refine (h.invariant (fun B => (f B).rk / B.delta) ?_ Herm.pd_one).trans
      (by rw [Herm.delta_one, Rat.cast_one, div_one])
    intro B hB a n
    rw [X.rk_mono_step Y f hf hB a n rfl, hB.delta_multiple]
    push_cast
    rw [mul_div_mul_left _ _ (by positivity)]
  · rw [Herm.delta_of_not h, Rat.cast_zero, mul_zero]
    exact le_antisymm ((f A).rk_le_src.trans_eq (X.vol_of_not h)) (f A).rk_nonneg

end OAI.NumberTheory.BSD
