module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Presentation
import OAI.NumberTheory.BSD.C02.PriceSpace.Tester
import OAI.NumberTheory.BSD.C02.Studio.Pairing

/-!
# Assembling the presentation interface
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Studio

section
variable {I : Type 1} {K Z : Type} [Field K] {a : Atmos I K} {cat : Catalog Z}
variable {P : Panel a cat} (N : Paint P) [CharZero K] [a.Air] [N.Valid]
variable {R S : Rack cat} {A B : Row I}

open Dot

private abbrev field : WOps a cat where
  Pt := Dot N
  zero R A := ⟨rep N (P.o R A)⟩
  sh _ A := ⟨fun x t => act (.token a A t) x, 1⟩
  act := act
  sum := sum
  pr := pr
  res := res
  via := via
  ten := ten

private def tester (M : View P R) : (field N).Tester R where
  F := M.F
  eval x := eval x M
  stable x := stable x M
  zero_im {A B} m hm := by
    change M.F.im m ((rep N (P.o R A)).eval M) ≤ (rep N (P.o R B)).eval M
    rw [eval_rep (N.gen_o ..), eval_rep (N.gen_o ..)]
    exact M.respects m (P.post_o R hm)
  inf x y := eval_inf x y M
  sup x y := eval_sup x y M
  act g x := eval_act g x M
  sum h x y := eval_sum h x y M
  pr h x := eval_pr h x M
  res h x := eval_res h x M

private theorem rep_act (g : Change a A B) {x : P.T R A} (hx : N.Gen x) :
    rep N (P.act g x) = act g (rep N x) :=
  Dot.ext fun M => by rw [eval_rep (N.gen_act g hx), eval_act, eval_rep hx, M.see_act]

private theorem rep_via (p : Rack.Iso R S) {x : P.T R A} (hx : N.Gen x) :
    rep N (P.via p x) = via p (rep N x) :=
  Dot.ext fun M => by rw [eval_rep (N.gen_via p hx), eval_via, eval_rep hx]; rfl

private def readout : N.Readout (field N) where
  rep := rep N
  rep_mono hx hy h := le_iff.mpr fun M => by
    rw [eval_rep hx, eval_rep hy]
    exact M.see_mono h
  rep_o _ _ := rfl
  rep_act := rep_act N
  rep_shift hx _ := rep_act N _ hx
  rep_sum h _ _ hx hy := Dot.ext fun M => by
    change _ = (sum h _ _).eval M
    rw [eval_rep (N.gen_sum h hx hy), eval_sum, eval_rep hx, eval_rep hy, M.see_sum]
  rep_via := rep_via N
  rep_ten := rep_ten

private theorem algebra : WAlgebra (field N) where
  valid _ := WOps.Realizer.of_tests (fun _ _ h => le_iff.mpr fun M => h (tester N M))
  rate_one _ _ := rfl
  act_token _ _ := rfl
  via_refl := via_refl
  via_trans := via_trans
  via_zero p A := (rep_via N p (N.gen_o _ A)).symm.trans (congrArg (rep N) (P.via_o p))
  via_inf p x y := by
    change via p (_ ⊓ _) = via p _ ⊓ via p _
    exact Dot.ext fun M => by rw [eval_via, eval_inf, eval_inf, eval_via, eval_via]; rfl
  via_sup p x y := by
    change via p (_ ⊔ _) = via p _ ⊔ via p _
    exact Dot.ext fun M => by rw [eval_via, eval_sup, eval_sup, eval_via, eval_via]; rfl
  via_act := via_act
  via_sum p h x y := by
    change via p (sum h x y) = sum h (via p x) (via p y)
    exact Dot.ext fun M => by rw [eval_via, eval_sum, eval_sum, eval_via, eval_via]; rfl
  via_pr p h x := by
    change via p (pr h x) = pr h (via p x)
    exact Dot.ext fun M => by rw [eval_via, eval_pr, eval_pr, eval_via]; rfl
  via_res p h x := by
    change via p (res h x) = res h (via p x)
    exact Dot.ext fun M => by rw [eval_via, eval_res, eval_res, eval_via]; rfl
  via_ten := via_ten
  act_ten := act_ten
  ten_zero R S A B :=
    (rep_ten (N.gen_o R A) (N.gen_o S B)).symm.trans (congrArg (rep N) (P.ten_o ..))
  ten_unit := ten_unit
  unit_ten := unit_ten
  ten_assoc := ten_assoc
  ten_inf := ten_inf
  ten_sup := ten_sup
  ten_sum := ten_sum
  ten_pr := ten_pr
  ten_res := ten_res

private def initial : (field N).Eval := fun _ A x => value x / Row.wt a.U A

private theorem wt_initial (x : Dot N R A) :
    Row.wt a.U A * (initial N).v x = value x :=
  mul_div_cancel₀ _ (Row.wt_ne _ _)

private theorem init_zero (R A) : (initial N).v ((field N).o R A) = 0 := by
  change value (rep N (P.o R A)) / _ = 0
  rw [value_rep (N.gen_o ..), mass, N.v_o, mul_zero, zero_div]

private theorem init_act (g : Change a A B) (x : Dot N R A) :
    (initial N).v ((field N).act g x) = (initial N).v x + N.delta R g := by
  change value (act g x) / _ = value x / _ + _
  rw [value_act, ← g.wt_eq, add_div, mul_div_cancel_left₀ _ (Row.wt_ne _ _)]

private theorem law : WOps.Law (initial N) where
  mono := fun h =>
    div_le_div_of_nonneg_right (value_mono h) (Row.wt_pos ..).le
  zero := init_zero N
  shift x s := (init_act N (.token a _ s) x).trans (by rw [N.delta_token])
  act g x := by rw [init_act, init_act, init_zero, zero_add]
  via p x := by
    change value (via p x) / _ = value x / _
    rw [value_via]
  grade_wt h x := by rw [wt_initial, wt_initial, wt_initial]; exact value_grade h x

private def presentation : N.Presentation (field N) where
  toReadout := readout N
  init := initial N
  law := law N
  central := central
  calib h x hx := by
    change value (pr h (rep N x)) / _ = _
    rw [value_pr_rep h hx, mass, mul_div_cancel_left₀ _ (Row.wt_ne _ _)]
  normal := normal

end

public theorem presentationAPI : PresentationAPI where
  exists_presentation N _ := ⟨field N, algebra N, ⟨presentation N⟩⟩

end OAI.NumberTheory.BSD.C02.Studio
