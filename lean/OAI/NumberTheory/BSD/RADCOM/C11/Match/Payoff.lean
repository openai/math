module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Arena
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.GradeCut
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Site
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.ShaFiniteness.Direct.Blocks

/-!
# Arena payoff locality

Arena-local cuts are lattice closed. They include all lane summands,
and any sub-lanes coming from external coefficients. The payoff on a
local cut is unchanged by lane grading, and vanishes on joins of
externally-induced sub-lanes.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Cut Arr

variable {C N : Sheet} [C.Tensor] [C.Rectangle] {Φ : N.Map C} [Φ.PP]
  {J R Λ : Type} [Fintype J] [Fintype Λ]
  {A : Arena Φ J R Λ} {B : Backdrop C} {U V : C.Cut}

theorem Backdrop.Local.sum {ι : Type*} {s : Finset ι} {y : Φ.Link} {f : ι → C.Cut}
    (h : ∀ i, B.Local J y (f i)) : B.Local J y (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact .bot
  | insert i _ _ ih => rw [Finset.sup_insert]; exact (h i).sup ih

variable [C.Length]

namespace Arena.Valid
variable (v : A.Valid B)
include v

theorem local_inf (u : A.Local B U) (w : A.Local B V) : A.Local B (U ⊓ V) :=
  ⟨inf_le_left.trans u.1, by rw [v.slice.pull_inf]; exact u.2.inf w.2⟩

theorem local_sup (u : A.Local B U) (w : A.Local B V) : A.Local B (U ⊔ V) :=
  ⟨sup_le u.1 w.1, by rw [v.slice.pull_sup]; exact u.2.sup w.2⟩

end Arena.Valid

variable [C.Ab] [C.Biexact]

namespace Backdrop.Good
variable (g : B.Good)
include g

theorem local_hi (y : Φ.Link) (π) (r) (U : N.Cut) :
    B.Local J y ((B.test J).siteHi π r * y.cut U) := by
  have h : (B.test J).siteHi π r ≤ (B.slots J).full := (g.valid J).siteHi_le π r
  rw [← Cut.exchange h (y.cut_le_full U)]
  exact .inf (.hi π r) (.external U)

theorem local_lo (y : Φ.Link) (π) (r) (U : N.Cut) :
    B.Local J y ((B.test J).siteLo π r * y.cut U) := by
  have h : (B.test J).siteLo π r ≤ (B.slots J).full :=
    ((g.valid J).siteLo_le π r).trans ((g.valid J).siteHi_le π r)
  rw [← Cut.exchange h (y.cut_le_full U)]
  exact .inf (.lo π r) (.external U)

end Backdrop.Good

namespace Arena.Valid
variable (v : A.Valid B)
include v

omit [C.Ab] [C.Biexact] in
theorem sub_full (l) :
    A.sub B l (A.E.part l).full = (A.lane.inc l).im := by
  let f := A.E.inc l ⊚ A.E.pr l
  let p := (B.slots J).id * A.y.arr A.y f
  have src := v.src
  have pf := projOn_of_retract (A.E.inc_on l) (A.E.pr_on l) (A.E.pr_inc l)
  have hf : f :ₒ A.y.src ⟶ A.y.src := by unfold f; wt
  have h := v.lane l
  have hp : p.Proj A.s.host := by
    unfold p
    refine ⟨h.span.arr, ?_⟩
    rwₒ [← id_mul_comp, ← A.y.arr_comp A.y A.y hf hf,
      show f ⊚ f = f from pf.idem]
  rw [← (projOn_of_retract (A.lane.inc_on l) (A.lane.pr_on l) (A.lane.pr_inc l)).im, h.im]
  change _ = A.s.push (p.map _)
  rw [hp.map_eq_inf h.span.hi, inf_comm, v.slice.push_inf_hi]
  unfold p
  rw [sub, map_full (A.E.inc_on l).src, im_mul, im_id, ← A.y.cut_im A.y hf,
    show f.im = _ from pf.im]

omit [C.Ab] [C.Biexact] in
theorem sub_le (l) {U : N.Cut} (u : U ≤ (A.E.part l).full) :
    A.sub B l U ≤ (A.lane.inc l).im := by
  rw [← v.sub_full]
  exact A.s.push_mono (mul_le_mul' le_rfl (A.y.cut_mono ((A.E.inc l).map_mono u)))

variable (g : B.Good)
include g

theorem local_push (u : B.Local J A.y U) : A.Local B (A.s.push U) := by
  refine ⟨by rw [← v.obj]; exact v.slice.push_le _, ?_⟩
  rw [v.slice.pull_push', v.hi, v.lo]
  exact .sup (.inf u (.sum fun _ => g.local_hi ..)) (.sum fun _ => g.local_lo ..)

theorem local_sub (l) (U) : A.Local B (A.sub B l U) :=
  v.local_push g (.external _)

theorem local_lane (l) : A.Local B (A.lane.inc l).im := by
  rw [← v.sub_full]; exact v.local_sub g _ _

theorem local_bot : A.Local B ⊥ := by
  rw [← v.slice.push_bot]; exact v.local_push g .bot

theorem local_sum {ι : Type*} (s : Finset ι) {f : ι → C.Cut}
    (h : ∀ i, A.Local B (f i)) : A.Local B (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact v.local_bot g
  | insert i _ _ ih => rw [Finset.sup_insert]; exact v.local_sup (h i) ih

theorem local_mask (S) : A.Local B (A.lane.mask S) := by
  classical
  rw [Stack.mask_eq_sup]
  exact v.local_sum g _ (v.local_lane g)

theorem local_grade [LinearOrder Λ] (u : A.Local B U) (l) :
    A.Local B ((A.lane.inc l).map (A.lane.gradeCut U l)) := by
  rw [Stack.map_inc_gradeCut]
  exact v.local_inf (v.local_lane g l) (v.local_sup (v.local_mask g _) u)

theorem local_graded [LinearOrder Λ] (u : A.Local B U) :
    A.Local B (A.lane.gradedCut U) := by
  rw [Stack.gradedCut, Stack.box_eq]
  exact v.local_sum g _ (v.local_grade g u)

end Arena.Valid

namespace Arena.Payoff
variable [Fintype R] {D : ℝ} {f : C.Cut → ℝ}
  (p : A.Payoff B D f) (v : A.Valid B) (g : B.Good)
include p v

omit [C.Ab] [C.Biexact] in
theorem lane (l) : f (A.lane.inc l).im = 0 := by
  rw [← v.sub_full]
  exact p.sub l _ le_rfl

include g

theorem sum_lanes {X : Λ → C.Cut} (loc : ∀ l, A.Local B (X l))
    (le : ∀ l, X l ≤ (A.lane.inc l).im) (s : Finset Λ) :
    f (s.sup X) = ∑ l ∈ s, f (X l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.bot]
  | insert l s h ih =>
    have a := p.valuation (loc l) (v.local_sum g s loc)
    have disj : X l ⊓ s.sup X = ⊥ := by
      have m : s.sup X ≤ A.lane.mask ↑s :=
        Finset.sup_le fun i hi => (le i).trans (by
          rw [← Stack.mask_singleton]
          exact A.lane.mask_mono (Set.singleton_subset_iff.mpr hi))
      refine le_bot_iff.mp ((inf_le_inf (le l) m).trans ?_)
      rw [← Stack.mask_singleton, ← Stack.mask_inter]
      simp [h]
    rw [Finset.sup_insert, Finset.sum_insert h, ← ih]
    rwa [disj, p.bot, zero_add] at a

theorem sum_sub {X : Λ → N.Cut} (x : ∀ l, X l ≤ (A.E.part l).full) :
    f (Finset.univ.sup fun l => A.sub B l (X l)) = 0 :=
  (p.sum_lanes v g (fun _ => v.local_sub g _ _) (fun l => v.sub_le l (x l)) _).trans
    (Finset.sum_eq_zero fun l _ => p.sub _ _ (x l))

theorem graded [LinearOrder Λ] (u : A.Local B U) :
    f (A.lane.gradedCut U) = f U := by
  rw [Stack.gradedCut, Stack.box_eq,
    p.sum_lanes v g (v.local_grade g u) (fun _ => map_le_im ..)]
  have tel := OAI.NumberTheory.ShaFiniteness.Blocks.sum_prefix_diff (fun S => -f (A.lane.mask S ⊔ U))
  rw [Stack.mask_univ, Stack.mask_empty, sup_of_le_left u.1, bot_sup_eq, p.top, neg_zero,
    zero_sub, neg_neg] at tel
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) tel
  have a := p.valuation (v.local_lane g l) (v.local_sup (v.local_mask g (Set.Iio l)) u)
  rw [p.lane v, zero_add, ← Stack.map_inc_gradeCut,
    ← sup_assoc, ← Stack.mask_singleton, ← Stack.mask_union,
    Set.singleton_union, show insert l (Set.Iio l) = Set.Iic l from
      Set.ext fun _ => le_iff_eq_or_lt.symm] at a
  rw [neg_sub_neg, eq_sub_iff_add_eq]
  exact a

end Arena.Payoff
end OAI.NumberTheory.BSD.RADCOM.C10
