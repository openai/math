module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Turn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid
import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom
import OAI.NumberTheory.Langlands.SectorAPI

/-! # Using the padded gate at the prime itself -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate

open EN Meters Digit

variable [Fire] {o : OrdFrame} {T : PlaceTower} {B : Base}
   {N : Sky o.kit B.R} [N.Good] {C : GField → ℝ}
   (P : Plate N T C) (p : Nat.Primes)

abbrev lamp : Disk o p where
  G := N.loc (B.prime p)
  hr := P.console.rated.ratesOK.solar (N.sun _)
  W := P.console.rated.windows _
  M := Ordinary.model (P.screen.prime p)

lemma lamp_valid : (P.lamp p).Valid := by
  refine Ordinary.valid_of_laws ?_ (P.valid.good_prime trivial) zero_lt_one
    (P.valid.rate_loc _)
  intro d _
  have := o.finiteRate d
  unfold OrdFrame.digit
  infer_instance

omit [N.Good] in
private lemma fiber_valid (i : (B.prime p).Eval) :
    (Ordinary.model (P.screen.eval i)).Valid 1 := by
  refine Ordinary.valid_of_laws ?_ (P.valid.good_eval trivial i) zero_lt_one
    (P.valid.rate_fiber _)
  intro d _
  have := o.finiteRate d
  unfold OrdFrame.digit
  infer_instance

variable {p} (F : GField) (m : o.Axes) {D V : o.Width} (h : D.w = V.w)
  [∀ i, PPower p ((vecRep F m D).seq i)] {x y : OShell p (vec F m D)}

local notation "R" => vecRep F m D
local notation "g" => o.digit p R
local notation "k" => N.evalGood (B.prime p)

abbrev light (x : OShell p (vec F m D)) := ((P.lamp p).turn F m h x).state

lemma pad (hx : (g).valid x) :
    push (rollerPivot F m h).σ.symm.gate (P.screen.sample (p := p) ⟨R,x⟩ ⊗ₑ 0) = P.light F m h x ⊗ₑ 0 :=
  (P.lamp p).pad F m h (P.lamp_valid p) hx

lemma light_reg (hx : (g).valid x) : N.reg (P.light F m h x) := by
  have t : N.reg (P.light F m h x ⊗ₑ (0 : State _ (vecLab F m D).lab)) := by
    rw [← P.pad F m h hx]
    exact (k).reg_push _ ((k).reg_tens (P.valid.reg trivial _) ((k).reg_zero _))
  simpa only [split_tens] using ((k).reg_split t).1

lemma eval_pad (i : (B.prime p).Eval) (hx : (g).valid x) :
    N.eval i (P.light F m h x) ⊗ₑ 0 =
      push (rollerPivot F m h).σ.symm.gate ((P.screen.eval i).sample ⟨R,x⟩ ⊗ₑ 0) := by
  have a := P.valid.reg (p := p) trivial ⟨R,x⟩
  rw [← (k).eval_zero i (vecLab F m D).lab, ← (k).eval_tens i (P.light_reg F m h hx) ((k).reg_zero _),
    ← P.pad F m h hx,(k).eval_push i _ ((k).reg_tens a ((k).reg_zero _)),
    (k).eval_tens i a ((k).reg_zero _),(k).eval_zero]
  rfl

lemma light_eval (i : (B.prime p).Eval) (hx : (g).valid x) (hy : (g).valid y) :
    dist (N.eval i (P.light F m h x)) (N.eval i (P.light F m h y))^2 = (g).dSq x y := by
  rw [← dist_tens_tens_right _ _ (0 : State _ (vecLab F m D).lab),
    P.eval_pad F m h i hx,P.eval_pad F m h i hy,(isometry_push _).dist_eq,
    dist_tens_tens_right]
  exact (((P.fiber_valid p i).laws R).dSq hx hy).trans (one_mul _)

lemma light_res [B.Regular] [N.Grouped] {j} (v : AbovePrime (T.K j) p) (hx : (g).valid x) :
    N.res _ (P.light F m h x) = ((P.console.disk v).turn F m h x).state := by
  have c := N.restricts (B.subsector_prime v.prop)
  have eq := (P.console.disk v).pad F m h (P.run trivial v) hx
  have a : N.res _ (P.light F m h x) ⊗ₑ (0 : State _ (vecLab F m D).lab) =
      ((P.console.disk v).turn F m h x).state ⊗ₑ 0 := by
    rw [← eq]
    nth_rw 1 [← c.zero (vecLab F m D).lab]
    rw [← c.tens, ← P.pad F m h hx,c.push,c.tens,c.zero]
    rfl
  have b := congrArg EN.split a
  rw [split_tens,split_tens] at b
  exact congrArg Prod.fst b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
