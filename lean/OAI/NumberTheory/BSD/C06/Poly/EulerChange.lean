module

public import OAI.NumberTheory.BSD.C06.Lex.WidthMove
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
import OAI.NumberTheory.BSD.C06.Poly.Change
import OAI.NumberTheory.BSD.C06.Poly.Tail

/-!
# Euler polynomials under affine changes

Suppose the affine image of a tail of widths lands in the good
locus. Then the Euler polynomial pulls back. In particular this
holds under the `ChangeGood` condition of `WidthMove`.
-/

set_option autoImplicit false

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open Filter

namespace OAI.NumberTheory.BSD.LexMod

open EP AG
open scoped ComplexOrder

variable {E : Geo} {C : Stage} {s t : Scope}
variable {c : WidthAffine s t} {F : LexMod (widthChart E t) C}
variable {v : C.Obj → ℝ} {W : Width}

section
variable [stage.GradeAPI] [EulerAPI]

theorem euler_change_of_tail (hv : AdditiveInvariant v)
    (h : ∀ᶠ V in tail s, F.Good (c.wt V)) :
    (F.change c).euler v = EP.pre c.A (EP.shift c.T • F.euler v) := by
  refine interpolate_eq (pre_on c.subst.toRealSubst c.shape.1 _) ?_
  filter_upwards [h, eventually_goodWidthIn s] with V hg hw
  change _ = v (F.eval (c.wt V))
  rw [pre_real c.subst.toRealSubst hw.1.toRealWidth, shift_apply', ← c.wt_eq hw]
  exact F.euler_eval hv hg

theorem volEuler_change_of_tail (h : ∀ᶠ V in tail s, F.Good (c.wt V)) :
    (F.change c).volEuler = EP.pre c.A (EP.shift c.T • F.volEuler) :=
  euler_change_of_tail .vol h

theorem HasGood.euler_shift (h : F.HasGood) (hv : AdditiveInvariant v)
    {T : Width} (ht : GoodWidthIn t T) :
    (F.shift ht).euler v = EP.shift T • F.euler v := by
  refine interpolate_eq ((F.euler_on v).op _) ?_
  filter_upwards [(tendsto_tail_add_const ht).eventually (h.eventually_euler hv)] with V hg
  rw [shift_apply']
  exact hg

theorem HasGood.volEuler_shift (h : F.HasGood) {T : Width} (ht : GoodWidthIn t T) :
    (F.shift ht).volEuler = EP.shift T • F.volEuler :=
  h.euler_shift .vol ht

theorem Exact.euler_change (h : F.Exact) (hv : AdditiveInvariant v) (c : WidthAffine s t) :
    (F.change c).euler v = EP.pre c.A (EP.shift c.T • F.euler v) :=
  euler_change_of_tail hv ((eventually_goodWidthIn s).mono
    (fun _ hw => h.good (c.wt_valid hw)))

end

variable [stage.GradeAPI] [LexSiteAPI] [stage.PDDAPI]

theorem ChangeGood.eventually (h : F.ChangeGood c W) :
    ∀ᶠ V in tail s, F.ChangeGood c V := by
  filter_upwards [eventually_goodWidthIn s, eventually_sub_pd h.valid.2 h.valid.1.herm]
    with V hv hp
  exact h.of_pd hv hp

variable [EulerAPI]

theorem ChangeGood.euler (h : F.ChangeGood c W) (hv : AdditiveInvariant v) :
    (F.change c).euler v = EP.pre c.A (EP.shift c.T • F.euler v) :=
  euler_change_of_tail hv (h.eventually.mono (fun _ g => g.good))

theorem ChangeGood.volEuler (h : F.ChangeGood c W) :
    (F.change c).volEuler = EP.pre c.A (EP.shift c.T • F.volEuler) :=
  h.euler .vol

theorem ChangeGood.euler_linear (h : F.ChangeGood c W) (hv : AdditiveInvariant v)
    (hz : c.T = 0) :
    (F.change c).euler v = EP.pre c.A (F.euler v) := by
  rw [h.euler hv, hz, shift_zero, one_smul]

theorem ChangeGood.volEuler_linear (h : F.ChangeGood c W) (hz : c.T = 0) :
    (F.change c).volEuler = EP.pre c.A F.volEuler :=
  h.euler_linear .vol hz

theorem Good.euler_shrink (h : F.Good W) (hv : AdditiveInvariant v)
    (hst : s ⊆ t) (hw : W.In s) :
    (F.shrink hst).euler v = cut s (F.euler v) :=
  (h.changeGood_shrink hst ⟨h.valid.1, hw⟩).euler_linear hv rfl

theorem Good.volEuler_shrink (h : F.Good W) (hst : s ⊆ t) (hw : W.In s) :
    (F.shrink hst).volEuler = cut s F.volEuler :=
  h.euler_shrink .vol hst hw

end OAI.NumberTheory.BSD.LexMod
