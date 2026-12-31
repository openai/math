module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Pair
public import Mathlib.RingTheory.Ideal.Span
import OAI.ArithmeticGeometry.Langlands.PeriodRR.Extension.Large

/-!
# The affine ring is principal

The key lemma is a reduction step. If `c` is not affine, we can
find affine `a`, `b` so that `a - c*b` is nonzero but vanishes at
infinity. Over a larger pair we use two residue tests on affine
pairs: `a - c*b` and `t*b`. The lift obstruction to equivariantly
lifting residues will force a solution with residue of `t*b` over
base; this allows descent of both `a` and `b` to base.

Consequently a nonzero element of minimal pole order in an ideal
must be a generator.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

variable {K : Type} [Field K] {P : Pair K} (E : Extension P)

namespace Extension

/-- Two tests `f`, `g` on a stable subgroup; `f` wild.
We can obtain an element with zero `g` residue, old `f` residue,
such that either `g` is nonzero or the `f` value is nonzero of residue zero. -/
theorem two {ι : Type} {f g : E.Test ι} {U} (hu : E.Stable U)
    (fi : f.IntOn U) (gi : g.IntOn U) (fw : f.Wild U) :
    ∃ x ∈ U ∩ g.ker, ∃ a, E.Q.HasRes (f.val x) a ∧ E.Old a ∧
      (g.val x ≠ 0 ∨ (a = 0 ∧ f.val x ≠ 0)) := by
  by_cases h : f.Wild (U ∩ g.ker)
  · obtain ⟨x, ⟨hx, hf⟩, hn⟩ := h.nonzero (hu.inter g.ker_stable)
    exact ⟨x, hx, 0, hf, ⟨0, map_zero _⟩, Or.inr ⟨rfl, hn⟩⟩
  · have gw : g.Wild U := by
      by_contra hw
      exact h (fw.tame hu gi hw)
    obtain ⟨x, hx, hn⟩ := gw.nonzero hu
    obtain ⟨a, ha⟩ := Pair.hasRes (fi x hx.1)
    refine ⟨x, hx, a, ha, ?_, Or.inl hn⟩
    by_contra ha'
    exact h ⟨x, hx, a, ha, ha'⟩

theorem stable_int {ι : Type} (f : E.Test ι) :
    E.Stable {x | f.val x ∈ E.Q.O} where
  zero := by rw [Set.mem_ofPred, f.zero]; exact E.Q.O.zero_mem
  sub hx hy := by rw [Set.mem_ofPred, f.sub]; exact E.Q.O.sub_mem hx hy
  act i _ hx := by rw [Set.mem_ofPred, f.act]; exact (E.action i).int_mem hx

theorem stable_affine (ι : Type) :
    E.Stable {x : ι → E.L | ∀ j, x j ∈ E.Q.A} where
  zero _ := E.Q.A.zero_mem
  sub hx hy j := E.Q.A.sub_mem (hx j) (hy j)
  act i _ hx j := (E.action i).affine_mem (hx j)

theorem solution (c : K) :
    ∃ a ∈ E.Q.A, ∃ b ∈ E.Q.A, ∃ y, E.Q.HasRes (E.Q.t * b) y ∧ E.Old y ∧
      E.Q.HasRes (a - E.base.fieldMap c * b) 0 ∧
      (a - E.base.fieldMap c * b ≠ 0 ∨ (y = 0 ∧ E.Q.t * b ≠ 0)) := by
  let f : E.Test Bool :=
    { val := fun x => E.Q.t * x true
      sub := fun x y => mul_sub _ (x true) (y true)
      act := fun i x => by rw [map_mul, (E.action i).map_t]; rfl }
  let g : E.Test Bool :=
    { val := fun x => x false - E.base.fieldMap c * x true
      sub := fun x y => by rw [Pi.sub_apply, Pi.sub_apply, mul_sub, sub_sub_sub_comm]
      act := fun i x => by rw [map_sub, map_mul, E.fixed]; rfl }
  let U := {x : Bool → E.L | ∀ j, x j ∈ E.Q.A} ∩
    {x | f.val x ∈ E.Q.O} ∩ {x | g.val x ∈ E.Q.O}
  have hu : E.Stable U :=
    ((E.stable_affine Bool).inter (E.stable_int f)).inter (E.stable_int g)
  have fw : f.Wild U := by
    obtain ⟨y, hy⟩ := E.exists_new
    obtain ⟨b, hb, hr⟩ := Pair.leading 0 y
    rw [pow_one] at hr
    obtain ⟨a, ha, hi⟩ := E.Q.fundamental (E.base.fieldMap c * b)
    have hi' := E.Q.O.neg_mem hi
    rw [neg_sub] at hi'
    let x : Bool → E.L := fun j => cond j b a
    have hx (j) : x j ∈ E.Q.A := by cases j; exact ha; exact hb
    exact ⟨x, ⟨⟨hx, hr.int⟩, hi'⟩, y, hr, hy⟩
  obtain ⟨x, ⟨hx, hg⟩, y, hr, ho, hn⟩ :=
    E.two (g := g) hu (fun _ hx => hx.1.2) (fun _ hx => hx.2) fw
  exact ⟨_, hx.1.1 false, _, hx.1.1 true, y, hr, ho, hg, hn⟩

include E

theorem reduction (c : K) (hc : c ∉ P.A) :
    ∃ a ∈ P.A, ∃ b ∈ P.A, P.HasRes (a - c * b) 0 ∧ a - c * b ≠ 0 := by
  obtain ⟨a', ha', b', hb', y, hb, ho, hr, hn⟩ := E.solution c
  have hb0 := hb
  rw [← pow_one E.Q.t] at hb0
  obtain ⟨d, hd⟩ := ho.improve 0 hb0
  rw [pow_zero, one_mul] at hd
  obtain ⟨b, hbA, rfl⟩ := over_approx hb' hd
  rw [← map_mul] at hr hn
  obtain ⟨a, haA, rfl⟩ := over_approx ha' hr.int
  rw [← map_sub] at hr hn
  refine ⟨a, haA, b, hbA, E.base.res_descend hr, fun he => ?_⟩
  rw [he, map_zero] at hn
  obtain ⟨rfl, hbne⟩ := hn.resolve_left (not_not_intro rfl)
  have hbne' : b ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at hbne
    exact hbne rfl
  have bi := E.base.int_descend (Pair.res_self.mp hb)
  have h := P.A.mul_mem haA (P.constants hbA bi).1
  rw [sub_eq_zero.mp he, mul_inv_cancel_right₀ hbne'] at h
  exact hc h

end Extension

include E

/-- If an ideal has a nonzero element of pole order at most `n`,
it is principal. -/
theorem principal_aux (I : Ideal P.A) (n : ℕ) (x : P.A) (hx : x ∈ I)
    (hne : (x : K) ≠ 0) (hi : P.t ^ n * (x : K) ∈ P.O) : I.IsPrincipal := by
  induction n generalizing x
  all_goals
    by_cases hd : ∀ y ∈ I, (y : K) / x ∈ P.A
    · refine ⟨x, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hx)⟩
      intro y hy
      exact Ideal.mem_span_singleton.mpr
        ⟨⟨_, hd y hy⟩, Subtype.ext (mul_div_cancel₀ _ hne).symm⟩
  · rw [pow_zero, one_mul] at hi
    refine (hd (fun y _ => ?_)).elim
    rw [div_eq_mul_inv]
    exact P.A.mul_mem y.2 (P.constants x.2 hi).1
  · rename_i n ih
    push Not at hd
    obtain ⟨y, hy, hn⟩ := hd
    obtain ⟨a, ha, b, hb, hr, hn'⟩ := E.reduction _ hn
    let z : P.A := x * ⟨a, ha⟩ - y * ⟨b, hb⟩
    have hz : z ∈ I := I.sub_mem (I.mul_mem_right _ hx) (I.mul_mem_right _ hy)
    have ez : (z : K) = x * (a - (y : K) / x * b) := by
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hne]
      rfl
    refine ih z hz (by rw [ez]; exact mul_ne_zero hne hn') (Pair.res_pow.mp ?_)
    rw [ez, ← mul_assoc, mul_comm]
    exact hr.mul_zero hi

/-- Principality of the affine ring for pairs admitting the large
extension input. -/
public theorem principal : IsPrincipalIdealRing P.A := by
  refine ⟨fun I => ?_⟩
  by_cases hi : I = ⊥
  · rw [hi]
    exact ⟨0, Ideal.span_singleton_zero.symm⟩
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  obtain ⟨n, hi⟩ := P.clear x
  exact principal_aux E I n x hx (fun h => hn (Subtype.ext h)) hi

end OAI.ArithmeticGeometry.Langlands.PeriodRR
