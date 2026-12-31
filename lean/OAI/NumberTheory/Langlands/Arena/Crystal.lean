module

public import OAI.NumberTheory.Langlands.Arena.Lefschetz
public import Mathlib.Analysis.InnerProductSpace.Continuous

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Positive Lefschetz systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena

open Hyper
open scoped InnerProductSpace ComplexConjugate ComplexOrder

structure Hil extends Arena where
  ip : V → V → ℂ
  norm_sq (x) : ‖x‖^2 = (ip x x).re
  symm (x y) : conj (ip y x) = ip x y
  add (x y z) : ip (x+y) z = ip x z + ip y z
  smul (x y) (z : ℂ) : ip (z • x) y = conj z * ip x y

instance : CoeSort Hil Type where coe B := B.V

instance (B : Hil) : InnerProductSpace ℂ B where
  inner := B.ip
  norm_sq_eq_re_inner := B.norm_sq
  conj_inner_symm := B.symm
  add_left := B.add
  smul_left := B.smul

abbrev JHom (A : Arena) := SHom (starRingEnd ℂ) A A

/-- A Hilbert completion, including continuous extensions of the product, grading,
integration and signed real structure. -/
structure Crystal (A : Arena) (j : JHom A) (tr : A →L[ℂ] ℂ) extends Hil where
  i : A.Hom toArena
  mono : Function.Injective i
  dense : DenseRange i
  op : toArena.JHom
  op_i (x : A) : op (i x) = i (j x)
  vol : V →L[ℂ] ℂ
  vol_i (x : A) : vol (i x) = tr x

/-- The sign of reversal (on `d` degree-one elements). -/
def turn (d : ℤ) : ℂ := sgn ℂ (d*(d-1)/2)

lemma turn_sq (d) : turn d * turn d = 1 := sgn_sq _

lemma turn_add (d e) : turn (d+e) = turn d * turn e * sgn ℂ (d*e) := by
  unfold turn
  rw [← sgn_add, ← sgn_add]
  congr 1
  have aux (x : ℤ) : x*(x-1) / 2 * 2 = x*(x-1) := by
    apply Int.ediv_mul_cancel
    by_cases h : 2 ∣ x
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega) _
  rw [show (d+e)*(d+e-1)=d*(d-1)+e*(e-1)+2*(d*e) by ring]
  have := aux d
  have := aux e
  omega

/-- Lefschetz isomorphism, strict positivity on primitives, and nondegeneracy
of the pairing (which is automatically continuous, being composite of
`tr` and the Banach multiplication). -/
structure Positive (A : Arena) (j : JHom A) (tr : A →L[ℂ] ℂ) (n : ℤ) (a : A) : Prop where
  lef {d : ℤ} {k : ℕ} : d+k = n →
    ∃ f : A.gr.piece d ≃L[ℂ] A.gr.piece (2*n-d), ∀ x, (f x).val = a^k * x.val
  pos {d : ℤ} {k : ℕ} {x : A} : d+k = n → A.gr.Homog d x → x ≠ 0 →
    a^(k+1) * x = 0 → 0 < turn d * tr (a^k * x * j x)
  nondeg {d : ℤ} {x : A} : A.gr.Homog d x → x ≠ 0 →
    ∃ y, A.gr.Homog (2*n-d) y ∧ tr (x*y) ≠ 0 ∧ tr (y*x) ≠ 0

variable {A : Arena} {j : JHom A} {tr : A →L[ℂ] ℂ} {n d : ℤ} {a : A}

lemma Weyl.positive (r : A.Weyl n a)
    (h : ∀ {d} {x}, A.gr.Homog d x → x ≠ 0 → 0 < turn d * tr (r.w x * j x)) :
    A.Positive j tr n a where
  lef := r.lef
  pos {d k x} hk hx hne hp := by
    have e := h hx hne
    rw [r.primitive hx hk hp,smul_mul_assoc,map_smul,smul_eq_mul,mul_left_comm] at e
    have hf : 0 < (k.factorial : ℂ) := by exact_mod_cast Nat.factorial_pos _
    simpa [← mul_assoc,hf.ne'] using mul_pos hf e
  nondeg {d x} hx hne := by
    refine ⟨_,j.homog (r.reverse_symm hx),?_⟩
    have e := h (r.reverse_symm hx) (by simpa)
    rw [r.w.apply_symm_apply] at e
    refine ⟨right_ne_zero_of_mul e.ne',?_⟩
    rw [A.comm hx (j.homog (r.reverse_symm hx)),map_smul,smul_eq_mul] at e
    exact right_ne_zero_of_mul (right_ne_zero_of_mul e.ne')

instance : CoeSort (Crystal A j tr) Type where coe C := C.V

/-- Density also on homogeneous subspaces. -/
lemma dense_homog {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : CGrade E} {f : A →L[ℂ] E}
    (hf : DenseRange f) (hf' : A.gr.Pres g f)
    {x} (hx : g.Homog d x) {P : E → Prop}
    (closed : IsClosed {x | P x}) (map : ∀ y, A.gr.Homog d y → P (f y)) :
    P x := by
  rw [← hx.proj_self]
  refine hf.induction_on x (closed.preimage (g.proj d).continuous) fun y => ?_
  rw [hf'.proj]
  exact map _ (A.gr.homog_proj _ _)

@[elab_as_elim] lemma Crystal.induction (C : A.Crystal j tr) (x) (hx : C.gr.Homog d x) {P : C → Prop}
    (closed : IsClosed {x | P x}) (map : ∀ y, A.gr.Homog d y → P (C.i y)) :
    P x := dense_homog C.dense C.i.pres hx closed map

/-- A Weyl system with extension and a positive metric identity. -/
structure Crystal.Polar (C : Crystal A j tr) (n : ℤ) (a : A) extends A.Weyl n a where
  big : C ≃L[ℂ] C
  big_i (x : A) : big (C.i x) = C.i (w x)
  s : C ≃L[ℂ] C
  polar {d : ℤ} {x} (hx : A.gr.Homog d x) (y : A) :
    tr (w x * j y) = turn d * ⟪s (C.i y), s (C.i x)⟫_ℂ

namespace Crystal.Polar
variable {C : Crystal A j tr} (p : C.Polar n a)


lemma big_symm_i (x) : p.big.symm (C.i x) = C.i (p.w.symm x) := by
  apply p.big.injective
  rw [p.big_i,p.big.apply_symm_apply,p.w.apply_symm_apply]

def extend : C.toArena.Weyl n (C.i a) where
  w := p.big
  ample := C.i.homog p.ample
  reverse {_ x} hx :=
    C.induction x hx ((C.gr.isClosed _).preimage p.big.continuous) fun x hx => by
      rw [p.big_i]
      exact C.i.homog (p.reverse hx)
  bruhat x := by
    have ha : A.gr.Homog 2 (-a) := by simpa using p.ample.smul (-1)
    refine C.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
    rw [← map_neg, ← A.map_expo C.i (A.nilpotent_two p.ample),
      ← A.map_expo C.i (A.nilpotent_two ha), ← map_mul,p.big_symm_i,p.big_symm_i,
      ← map_mul, ← map_mul,p.big_i,p.bruhat]

lemma big_polar {x} (hx : C.gr.Homog d x) (y) :
    C.vol (p.big x * C.op y) = turn d * ⟪p.s y, p.s x⟫_ℂ := by
  refine C.induction x hx (isClosed_eq (by fun_prop) (by fun_prop)) fun x hx => ?_
  refine C.dense.induction_on y (isClosed_eq ?_ (by fun_prop)) fun y => ?_
  · exact C.vol.continuous.comp (continuous_const.mul (map_continuous C.op))
  rw [p.big_i,C.op_i, ← map_mul,C.vol_i,p.polar hx]

private lemma inner_pos {x : C} (h : x ≠ 0) : 0 < ⟪x,x⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K]
  rw [sq]
  have hx : 0 < (‖x‖:ℂ) := Complex.zero_lt_real.mpr (norm_pos_iff.mpr h)
  exact mul_pos hx hx

include p

theorem positive : A.Positive j tr n a := by
  refine p.toWeyl.positive fun {d x} hx hne => ?_
  rw [p.polar hx, ← mul_assoc,turn_sq,one_mul]
  exact inner_pos (by simpa [map_eq_zero_iff _ C.mono])

theorem positive_extend : C.toArena.Positive C.op C.vol n (C.i a) := by
  refine p.extend.positive fun {d x} hx hne => ?_
  change 0 < turn d * C.vol (p.big x * C.op x)
  rw [p.big_polar hx, ← mul_assoc,turn_sq,one_mul]
  exact inner_pos (by simpa)

end Crystal.Polar

/-- Homogeneous linear functional. -/
def Focus (A : Arena) (tr : A →L[ℂ] ℂ) (d : ℤ) :=
  ∀ ⦃e x⦄, A.gr.Homog e x → e ≠ d → tr x = 0

lemma Focus.proj (h : A.Focus tr d) (x) : tr (A.gr.proj d x) = tr x := by
  induction x using A.gr.induction with
  | homog e x _ _ hx =>
    by_cases he : d = e
    · simp [he,hx.proj_self]
    · rw [hx.proj,ite_eq_right he,map_zero,h hx (Ne.symm he)]
  | add _ _ hx hy => simp [hx,hy]

lemma Crystal.focus (C : A.Crystal j tr) (h : A.Focus tr d) :
    C.toArena.Focus C.vol d := by
  intro e x hx he
  exact C.induction x hx (isClosed_eq (by fun_prop) continuous_const)
    fun x hx => (C.vol_i x).trans (h hx he)

/-- Perfectness (in the Hilbert completion). -/
def Perfect (A : Arena) (tr : A →L[ℂ] ℂ) (n : ℤ) :=
  ∀ d, ∃ f : A.gr.piece (2*n-d) ≃L[ℂ] (A.gr.piece d →L[ℂ] ℂ),
    ∀ y x, f y x = tr (x.val * y.val)

open InnerProductSpace

theorem Crystal.Polar.perfect {C : A.Crystal j tr} (p : C.Polar n a)
    (h : A.Focus tr (2*n)) : C.toArena.Perfect C.vol n := by
  intro d
  let f : C.gr.piece (2*n-d) →L[ℂ] C.gr.piece d →L[ℂ] ℂ :=
    ((ContinuousLinearMap.compL ℂ _ _ _ C.vol).comp C.mul.flip).bilinearComp
      (C.gr.piece _).subtypeL (C.gr.piece _).subtypeL
  refine ⟨ContinuousLinearEquiv.ofBijective (E := C.gr.piece (2*n-d)) (F := C.gr.piece d →L[ℂ] ℂ)
    (σ := RingHom.id ℂ) f (LinearMap.ker_eq_bot'.mpr ?_) (LinearMap.range_eq_top.mpr ?_),
    fun _ _ => rfl⟩
  · intro y hy
    by_contra! hne
    obtain ⟨x,hx,_,hxy⟩ := p.positive_extend.nondeg y.prop
      (fun e => hne (Subtype.ext e))
    rw [sub_sub_cancel] at hx
    exact hxy (DFunLike.congr_fun hy ⟨x,hx⟩)
  intro t
  let g : C →L[ℂ] ℂ := t.comp ((C.gr.proj d).codRestrict _ fun x => C.gr.homog_proj _ _)
  let z : C := (toDual ℂ C).symm ((g.comp p.big.toContinuousLinearMap).comp
    p.s.symm.toContinuousLinearMap)
  refine ⟨⟨_, C.gr.homog_proj (2*n-d) (turn (2*n-d) • C.op (p.s.symm z))⟩,?_⟩
  ext x
  change C.vol (x.val * C.gr.proj _ _) = _
  rw [← C.toArena.proj_mul_left x.prop, add_sub_cancel, (C.focus h).proj,
    mul_smul_comm,map_smul]
  have e := p.big_polar (p.extend.reverse_symm x.prop) (p.s.symm z)
  change C.vol (p.big (p.big.symm x.val) * _) =
    turn (2*n-d) * ⟪p.s (p.s.symm z), p.s (p.big.symm x.val)⟫_ℂ at e
  rw [p.big.apply_symm_apply, p.s.apply_symm_apply] at e
  rw [e,smul_eq_mul,← mul_assoc,turn_sq,one_mul]
  dsimp only [z]
  rw [toDual_symm_apply]
  change g (p.big (p.s.symm _)) = _
  rw [p.s.symm_apply_apply,p.big.apply_symm_apply]
  exact congrArg t (Subtype.ext (CGrade.Homog.proj_self x.prop))

end OAI.NumberTheory.Langlands.Arena
