module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.SymBasic
import OAI.NumberTheory.Langlands.LMS.ShearLe

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fork.Kit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.PolarCompare
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Polar repair and purity of a recovered chart system

Restrict to the generated subsystem. Fork tolls are repaired prices by
grading. To show purity under the geometric bridge assumptions, consider a
decomposition by two homs. The bridge forces identical ranks on charts.
On forks of charts, both prices are then candidates; hence minorize the
original by polarization, hence equal it since they average to it. The
propagation under grading to the entire generated subsystem is via chain
rules.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Repair

open scoped Ac
open Fork
set_option autoImplicit false

variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {H : Charts C} {V : H.Volume} {A : Row C} (R : V.Realization)

def Trim : Prop := R.S.Generates (fun x => ∃ a, R.point a = x)

theorem seed : Seed R.S (fun x => ∃ a, R.point a = x) where
  zero A := ⟨_,R.origin _⟩
  shift := by rintro _ _ _ ⟨a,rfl⟩; exact ⟨_,R.shift ..⟩
  act := by rintro _ _ _ _ ⟨a,rfl⟩; exact ⟨_,R.act ..⟩
  sum := by rintro _ _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_,R.sum ..⟩
  mul := by rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_,R.mul ..⟩

theorem val_point (a : H A) : val R.S (R.point a) = V.val a (.refl _) := by
  rw [val,R.value,Charts.Volume.v,mul_div_cancel₀ _ A.dim_ne_zero]

section
variable [Kit]
theorem repaired : Polar.Repaired V (fun a => toll R.S (R.point a)) where
  upper a p := R.upper a p ((Kit.laws R.S).pushed ..)
  approximate a p := R.approximate a p ((Kit.laws R.S).pushed ..) _
  split a p := by rw [R.mul, harmonic, val_point]

include R in
theorem trim : ∃ R' : V.Realization, Trim R' := by
  obtain ⟨S,e,he,g⟩ := Kit.cut (S := R.S) (fun x => ∃ a, R.point a = x)
  choose j hj using fun (A) (a : H A) => he _ ⟨a,rfl⟩
  let R' : V.Realization := {
    S := S
    point := j _
    origin A := e.map_eq_map.mp (by rw [hj,e.map_zero,R.origin])
    shift a t := e.map_eq_map.mp (by rw [hj,e.map_shift,hj,R.shift])
    act a k := e.map_eq_map.mp (by rw [hj,e.map_act,hj,R.act])
    sum h a b := e.map_eq_map.mp (by rw [hj,e.map_sum,hj,hj,R.sum])
    mul a b := e.map_eq_map.mp (by rw [hj,e.map_mul,hj,hj,R.mul])
    witness h _ _ _ w := by
      apply e.map_eq_map.mp
      rw [e.map_act,e.map_sum,hj,hj]
      exact R.witness h w
    value a := by rw [← e.rk_map,hj,R.value]
    upper a p _ h := by
      rw [(pushed_iff ..).mp h, ← e.rk_map, emb_pr,hj]
      exact R.upper a p ((Kit.laws R.S).pushed ..)
    approximate a p _ h := by
      rw [(pushed_iff ..).mp h, ← e.rk_map, emb_pr,hj]
      exact R.approximate a p ((Kit.laws R.S).pushed ..)
    cube a b k w v c h := by
      rw [← e.dist_map,hj,hj]
      exact R.cube a b k w v c h
  }
  refine ⟨R',fun F h => g F ?_⟩
  rintro A x ⟨a,k⟩
  exact h ⟨a,e.map_eq_map.mp ((hj A a).trans k)⟩

end

def Major (V : H.Volume) : Prop :=
  ∀ {A} (a : H A) (p : A.Fork), ∃ b, V.W a p.proj.hom b ∧ V.val b (.refl _) = V.val a p.proj

variable {S T : LMS C} (f : R.S.Hom S)

private theorem plain : HasBridge.Plain V (fun a => rk (f (R.point a))) where
  origin A := by rw [R.origin,f.map_zero,S.rk_zero]
  shift a t := by rw [R.shift,f.map_shift,rk_shift,S.mass]; ring
  square a := by rw [R.mul,f.map_mul,S.rk_mul]
  mono w := rk_mono (f.monotone _ ((R.S.shear_sum_eq_iff ..).mp (R.witness .rfl w)))

variable [Kit]

private theorem candidate (m : Major V)
    (eq : ∀ {A} (a : H A), val S (f (R.point a)) = val R.S (R.point a)) :
    Polar.Candidate V (fun a => toll S (f (R.point a))) where
  upper a p := by
    obtain ⟨b,w,hb⟩ := m a p
    rw [toll_eq_val, ← hb, ← val_point R, ← eq]
    apply mul_le_mul_of_nonneg_left _ p.L.dim_pos.le
    apply rk_mono
    apply ((Kit.laws S).pushed ..).2
    unfold Charts.Volume.Carries
    rw [← f.map_sum, ← f.map_act]
    exact congrArg f.toFun (R.witness p.proj.same w)
  split a p := by rw [R.mul,f.map_mul,harmonic,eq,val_point]

-- Knowing only ≤ propagates from pr; rs requires ≥ toll. After averaging,
-- have equality, so use equality.
private theorem stable (cf : ContinuousMap R.S S f) :
    Stable R.S (fun x =>
      val S (f x) = val R.S x ∧ ∀ p, toll S (f x) p = toll R.S x p) where
  pr p _ h := by
    rw [(Kit.natural f cf).map_pr]
    exact ⟨h.2 p,fun q => by rw [← toll_graft, ← toll_graft,h.2]⟩
  rs p x h := by
    rw [(Kit.natural f cf).map_rs]
    constructor
    · have k := (Kit.laws S).split p (f x)
      rw [h.2,h.1, ← (Kit.laws R.S).split p x] at k
      exact add_left_cancel k
    · intro q
      have k := h.2 (p.attach q)
      rw [toll_attach,toll_attach,h.2] at k
      exact add_left_cancel k
  closed A := by
    rw [Set.ofPred_and]
    refine (isClosed_eq ((continuous_val S).comp (cf A)) (continuous_val R.S)).inter ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun p =>
      isClosed_eq ((continuous_toll S p).comp (cf A)) (continuous_toll R.S p)

theorem pure (t : Trim R) (m : Major V) (b : HasBridge V) : R.S.Pure := by
  refine Kit.pure R.S ?_
  intro S T f g cf cg e
  have avg {A} (x : R.S A) : val S (f x) + val T (g x) = 2 * val R.S x := by
    unfold val
    rw [← mul_add,e]
    ring
  have agree {A} (a : H A) :
      val S (f (R.point a)) = val R.S (R.point a) ∧
      val T (g (R.point a)) = val R.S (R.point a) := by
    have hp : 0 < (1:ℝ)/2 := by norm_num
    have rank := b.identical (plain R f) (plain R g) hp hp
      (fun a => by rw [← R.value]; linarith only [e (R.point a)]) a
    have v : val S (f (R.point a)) = val T (g (R.point a)) := by rw [val,val,rank]
    constructor <;> linarith only [v,avg (R.point a)]
  have c := candidate R f m (fun a => (agree a).1)
  have d := candidate R g m (fun a => (agree a).2)
  intro A x
  have all := Kit.byGrading R.S (seed R) t (stable R f cf) (by
    rintro A x ⟨a,rfl⟩
    refine ⟨(agree a).1,fun p => ?_⟩
    have k : toll S (f (R.point a)) p + toll T (g (R.point a)) p =
        2 * toll R.S (R.point a) p := by
      rw [toll_eq_val,toll_eq_val, ← (Kit.natural f cf).map_pr,
        ← (Kit.natural g cg).map_pr,avg]
      rfl
    linarith only [k, Polar.maximal (repaired R) c a p, Polar.maximal (repaired R) d a p]) x
  have h : rk (f x) = rk x := mul_left_cancel₀ A.dim_ne_zero all.1
  linarith only [e x,h]

end Repair

namespace Panel

variable {F B : Type} [Field F] {s : Assay F B} {p : B → ℕ+} (P : Panel s p)

theorem major : Repair.Major P.sym.volume := by
  intro A x π
  change s.Page p A at x
  refine ⟨x.proj π.proj, Sheet.Witness.proj _, ?_⟩
  rw [P.sym.volume_val,P.sym.volume_val, Assay.Page.proj_refl]

theorem recovered [Fork.Kit] [CharZero F] (h : Charts.Volume.HasRealization) :
    ∃ R : P.sym.volume.Realization, Repair.Trim R := by
  obtain ⟨R⟩ := h P.sym.volume P.sym.bounded
  exact Repair.trim R

end Panel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
