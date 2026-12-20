module
public import OAI.NumberTheory.BSD.C04.RF.Action
public import OAI.NumberTheory.BSD.Cat.Exhaust
public import OAI.NumberTheory.BSD.C09.Chart.SubquotLink
public import OAI.NumberTheory.BSD.C09.Chart.SubquotSpan
import OAI.NumberTheory.BSD.C03.Strict

/-!
# Evaluating restriction family subquotients

Given a subquotient in the RF stage, obtain one at any vertex, generically
or at a point, via exact functors to the valuation stages. The resulting
generic subquotient respects prices, goodness and specialization, as the
maps in the span are strict.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.BSD OAI.NumberTheory.BSD.AC

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

variable {A : AC} [A.Tensor] [A.RFExact] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {X Y X' Y' : (rfStage V).Obj} (q : X.Subquot Y) (P : A.Point) (i : RV)

/-- Induced subquotient at a point (including the generic point). -/
def rfAt : (P.obj (X.rf.obj i)).Subquot (P.obj (Y.rf.obj i)) :=
  ((rfPoint V P i).root X).subquot ((rfPoint V P i).root Y) q

abbrev rfFiber : (X.rf.obj i).fiber.Subquot (Y.rf.obj i).fiber :=
  q.rfAt A.genPoint i

theorem rel_rfAt : ((rfPoint V P i).root X).relSubquot
    ((rfPoint V P i).root Y) q (q.rfAt P i) := rfl

theorem rfAt_top : (q.rfAt P i).pull ⊤ = (rfPoint V P i).cut (q.pull ⊤) :=
  (((q.rel_rfAt P i).pull ((rfPoint V P i).root Y).rel_top).unique
    ((rfPoint V P i).root_rel_cut _))

theorem rfAt_bot : (q.rfAt P i).pull ⊥ = (rfPoint V P i).cut (q.pull ⊥) :=
  (((q.rel_rfAt P i).pull ((rfPoint V P i).root Y).rel_bot).unique
    ((rfPoint V P i).root_rel_cut _))

theorem rfFiber_top : (q.rfFiber i).pull ⊤ = (rfG V i).cut (q.pull ⊤) :=
  q.rfAt_top A.genPoint i
theorem rfFiber_bot : (q.rfFiber i).pull ⊥ = (rfG V i).cut (q.pull ⊥) :=
  q.rfAt_bot A.genPoint i

theorem rfAt_span :
    (q.rfAt P i).Span (P.map (q.incl.rf.app i)) (P.map (q.proj.rf.app i)) := by
  have h := ((rfPoint V P i).root_rel_map q.incl).ofSpan
    ((rfPoint V P i).root_rel_map q.proj) q.incl_injective q.proj_surjective
  rw [q.canonical.ofSpan_eq] at h
  rw [(q.rel_rfAt P i).unique h]
  exact span_ofSpan ..

theorem rfFiber_span :
    (q.rfFiber i).Span (q.incl.rf.app i).fiber (q.proj.rf.app i).fiber :=
  q.rfAt_span A.genPoint i

theorem spec_pull (U : (Y.rf.obj i).Cut) :
    P.spec _ ((q.rfFiber i).pull U) = (q.rfAt P i).pull (P.spec _ U) := by
  rw [(q.rfFiber_span i).pull, (q.rfAt_span P i).pull,
    P.comap_spec_of_surjective (q.rfAt_span P i).surjective,
    P.map_spec_of_injective (q.rfAt_span P i).injective]

theorem good_pull {U} (hu : (Y.rf.obj i).Good U) :
    (X.rf.obj i).Good ((q.rfFiber i).pull U) := by
  rw [(q.rfFiber_span i).pull]
  exact (hu.comap _).map _

theorem good_part {U} (hu : (X.rf.obj i).Good U) :
    (Y.rf.obj i).Good ((q.rfFiber i).part U) := by
  rw [(q.rfFiber_span i).part]
  exact (hu.comap _).map _

theorem price_pull {U} (hu : (Y.rf.obj i).Good U) :
    (X.rf.obj i).price ((q.rfFiber i).pull U) =
      (X.rf.obj i).price ((q.rfFiber i).pull ⊥) + (Y.rf.obj i).price U := by
  have hi := (q.incl.rf.app i).price_map (rfC_range_tf i q.incl)
    ((rfC V i).map_injective q.incl_injective)
  rw [(q.rfFiber_span i).pull, (q.rfFiber_span i).pull_bot, hi, hi]
  exact (q.proj.rf.app i).price_comap ((rfC V i).map_surjective q.proj_surjective) hu

theorem le_price_part {U} (hu : (X.rf.obj i).Good U) :
    (X.rf.obj i).price ((q.rfFiber i).pull ⊤ ⊓ U) -
      (X.rf.obj i).price ((q.rfFiber i).pull ⊥ ⊓ U) ≤
      (Y.rf.obj i).price ((q.rfFiber i).part U) := by
  have h := (X.rf.obj i).price_super (q.good_pull i (Y.rf.obj i).good_bot)
    ((q.good_pull i (Y.rf.obj i).good_top).inf hu)
  rw [← inf_assoc, inf_eq_left.mpr ((q.rfFiber i).pull_mono bot_le),
    ← pull_part, price_pull _ _ (q.good_part i hu), add_assoc] at h
  exact sub_le_iff_le_add.mpr (le_of_add_le_add_left h)

variable {q} {q' : X'.Subquot Y'} {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}

theorem Sq.rfAt (h : q.Sq q' f g) :
    (q.rfAt P i).Sq (q'.rfAt P i) (P.map (f.rf.app i)) (P.map (g.rf.app i)) :=
  (q.rel_rfAt P i).sq (q'.rel_rfAt P i)
    ((rfPoint V P i).root_rel_map _) ((rfPoint V P i).root_rel_map _) h

theorem Sq.rfFiber (h : q.Sq q' f g) :
    (q.rfFiber i).Sq (q'.rfFiber i) (f.rf.app i).fiber (g.rf.app i).fiber :=
  h.rfAt A.genPoint i

namespace Exhaust

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {Z : ι → (rfStage V).Obj}
    {e : ∀ j, X.Subquot (Z j)}

theorem rfAt (h : Exhaust e) : Exhaust (fun j => (e j).rfAt P i) :=
  h.map _ (rfPoint V P i).cut_mono (rfPoint V P i).cut_bot (rfPoint V P i).cut_top
    (fun j => ((e j).rfAt_bot P i).symm) (fun j => ((e j).rfAt_top P i).symm)

theorem rfFiber (h : Exhaust e) : Exhaust (fun j => (e j).rfFiber i) :=
  h.rfAt A.genPoint i

theorem sum_mass (h : Exhaust e) :
    ∑ j, ((Z j).rf.obj i).mass = (X.rf.obj i).mass := by
  have htel := (h.rfFiber i).consecutive.tele (X.rf.obj i).price
  rw [Bundle.price_bot, Bundle.price_top, sub_zero] at htel
  refine (Finset.sum_congr rfl ?_).trans htel
  intro j _
  rw [(e j).price_pull i ((Z j).rf.obj i).good_top, add_sub_cancel_left, Bundle.price_top]

theorem le_sum_price (h : Exhaust e) {U} (hu : (X.rf.obj i).Good U) :
    (X.rf.obj i).price U ≤ ∑ j, ((Z j).rf.obj i).price (((e j).rfFiber i).part U) := by
  have htel := (h.rfFiber i).consecutive.tele (fun W => (X.rf.obj i).price (W ⊓ U))
  rw [top_inf_eq, bot_inf_eq, Bundle.price_bot, sub_zero] at htel
  exact htel.ge.trans (Finset.sum_le_sum fun j _ => (e j).le_price_part i hu)

end Exhaust

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
