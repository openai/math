module

public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C06.Poly.Tail
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
import OAI.NumberTheory.BSD.C06.Poly.Lattice
import OAI.NumberTheory.BSD.AG.Widths.Positive

/-!
# More formulas for Euler polynomials
-/

set_option autoImplicit false

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open Filter

namespace OAI.NumberTheory.BSD.LexMod

open EP

variable {E E' : Geo} {s : Scope} {C D : Stage}
variable {F G H : LexMod (widthChart E s) C}
variable {v v' : C.Obj → ℝ} {P : Poly}

theorem euler_eq (hp : P.On s)
    (h : ∀ᶠ W in tail s, v (F.eval W) = P W) : F.euler v = P :=
  interpolate_eq hp (h.mono (fun _ => Eq.symm))

theorem volEuler_eq (hp : P.On s)
    (h : ∀ᶠ W in tail s, (F.eval W).vol = P W) : F.volEuler = P :=
  euler_eq hp h

variable [EulerAPI]

/-- Addition of invariants. -/
theorem euler_add (h : F.HasGood) (hv : AdditiveInvariant v) (hv' : AdditiveInvariant v') :
    F.euler (v + v') = F.euler v + F.euler v' := by
  apply euler_eq ((F.euler_on v).add (F.euler_on v'))
  filter_upwards [h.eventually_euler hv, h.eventually_euler hv'] with W hw hw'
  rw [Poly.add_apply, hw, hw', Pi.add_apply]

theorem euler_smul (h : F.HasGood) (hv : AdditiveInvariant v) (r : ℝ) :
    F.euler (r • v) = r • F.euler v := by
  apply euler_eq ((F.euler_on v).smul r)
  filter_upwards [h.eventually_euler hv] with W hw
  rw [Poly.smul_apply, hw, Pi.smul_apply, smul_eq_mul]

theorem euler_sub (h : F.HasGood) (hv : AdditiveInvariant v) (hv' : AdditiveInvariant v') :
    F.euler (v - v') = F.euler v - F.euler v' := by
  apply euler_eq ((F.euler_on v).sub (F.euler_on v'))
  filter_upwards [h.eventually_euler hv, h.eventually_euler hv'] with W hw hw'
  rw [Poly.sub_apply, hw, hw', Pi.sub_apply]

/-- Additivity in a tailwise short exact sequence. Only need a good
width for each end term. -/
theorem euler_short (hv : AdditiveInvariant v) {f : F.Hom G} {g : G.Hom H}
    (hF : F.HasGood) (hH : H.HasGood)
    (h : ∀ᶠ W in tail s, (f.eval W).Short (g.eval W)) :
    G.euler v = F.euler v + H.euler v := by
  apply euler_eq ((F.euler_on v).add (H.euler_on v))
  filter_upwards [h, hF.eventually_euler hv, hH.eventually_euler hv] with W hw h₁ h₂
  rw [Poly.add_apply, h₁, h₂]
  exact hv.short hw

theorem volEuler_short {f : F.Hom G} {g : G.Hom H}
    (hF : F.HasGood) (hH : H.HasGood)
    (h : ∀ᶠ W in tail s, (f.eval W).Short (g.eval W)) :
    G.volEuler = F.volEuler + H.volEuler :=
  euler_short .vol hF hH h

variable {J : LexMod (widthChart E' s) D} {w : D.Obj → ℝ}

theorem euler_eq_smul (h : F.HasGood) (hv : AdditiveInvariant v)
    {r : ℝ} (he : ∀ᶠ W in tail s, w (J.eval W) = r * v (F.eval W)) :
    J.euler w = r • F.euler v := by
  apply euler_eq ((F.euler_on v).smul _)
  filter_upwards [he, h.eventually_euler hv] with W hw hv
  rw [Poly.smul_apply, hv, hw]

theorem volEuler_eq_smul (h : F.HasGood)
    {r : ℝ} (he : ∀ᶠ W in tail s, (J.eval W).vol = r * (F.eval W).vol) :
    J.volEuler = r • F.volEuler :=
  euler_eq_smul h .vol he

theorem Link.euler_push_eq_smul
    {J : LexMod (widthChart E s) D}
    {P : AddFun C D} [P.LExact] (l : Link P F J)
    (h : F.HasGood) (hv : AdditiveInvariant v) (hw : AdditiveInvariant w)
    {r : ℝ} (he : ∀ X, w (P.obj X) = r * v X) :
    J.euler w = r • F.euler v :=
  euler_eq_smul h hv (Eventually.of_forall (fun W => (hw.iso (l.eval W)).symm.trans (he _)))

theorem Link.volEuler_push_eq_smul
    {J : LexMod (widthChart E s) D}
    {P : AddFun C D} [P.LExact] (l : Link P F J)
    (h : F.HasGood) {r : ℝ} (he : ∀ X, (P.obj X).vol = r * X.vol) :
    J.volEuler = r • F.volEuler :=
  l.euler_push_eq_smul h .vol .vol he

open scoped ComplexOrder

theorem GoodPD.volEuler_nonneg (h : F.GoodPD) (ad : AllDiv s) :
    F.volEuler.Nonneg 0 := by
  refine .of_rat (V := projW s) (fun r hr => ?_)
  rw [zero_add]
  apply F.volEuler_nonneg
  refine h _ (.qsmul (.proj ad) ad r) ?_
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact FMat.PD.proj.smul (by exact_mod_cast hr : 0 < (r : ℝ))

/-- Exact functors have constant volume polynomial. -/
theorem Exact.volEuler_apply (h : F.Exact) (W : Width) :
    F.volEuler W = (F.eval 0).vol :=
  (F.volEuler_on.const_of_nonneg (fun _ g => (F.volEuler_nonneg (h.good g)).self) W).trans
    (F.volEuler_eval (h.good GoodWidthIn.zero))

theorem Exact.volEuler (h : F.Exact) :
    F.volEuler = (F.eval 0).vol • (1 : Poly) := by
  ext W
  rw [h.volEuler_apply, Poly.smul_apply, Poly.one_apply, mul_one]

variable [AG.stage.GradeAPI]

theorem euler_base (hv : AdditiveInvariant v) (h : F.Good 0) : F.euler v 0 = v F.base :=
  (F.euler_eval hv h).trans (hv.iso F.evalZero)

theorem volEuler_base (h : F.Good 0) : F.volEuler 0 = F.base.vol :=
  euler_base .vol h

theorem Exact.volEuler_base (h : F.Exact) (W : Width) : F.volEuler W = F.base.vol :=
  (h.volEuler_apply W).trans (AdditiveInvariant.vol.iso F.evalZero)

end OAI.NumberTheory.BSD.LexMod
