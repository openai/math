module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.FeeTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PriceCtrl

/-!
# Estimates for the switch fees

`Spoke.Ctrl` controls the shift and the cost (any fixed Primary) or
charge (words: bare finite-range suffices). Full pole vectors and
totals estimated via `Wide.PoleCtrl`.

`Ribbon.Geo` on the target controls the shift and primary fees. If
also on the source, controls the switch fee.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.Bound P2 Real

variable {I L : Type} {u : I → ℝ}
namespace Spoke.Ctrl

variable {w : I → Spoke} {v : I → Place ℚ} {x : I → ℝ}

lemma height (h : Ctrl u w) : ExpLin u (fun i => (w i).height) := by
  obtain ⟨C,b,q⟩ := h.deriv 0
  simp only [iteratedDeriv_zero] at q
  refine (h.hi.exp.mul b.abs).of_le' fun i => ?_
  rw [abs_of_nonneg (h.valid i).height_nonneg]
  refine height_le_of_positive (by positivity) fun g t p => ?_
  exact mul_le_mul (exp_le_exp.mpr ((h.valid i).times_subset ⟨g,p⟩).2)
    (((le_abs_self _).trans (q i g t)).trans (le_abs_self _)) p.le (exp_pos _).le

lemma cost (h : Ctrl u w) (A : Primary) : Wide.PoleCtrl u (fun i => (w i).cost A) := by
  refine .of_bound ((h.height.mul (((ExpLin.const u 3).mul h.span.expLin).add
    (ExpLin.const u A.badBound))).max (((Lin.const u A.badBound).max h.span).exp)) ?_ ?_
  · intro i v
    apply le_max_of_le_left
    rw [abs_of_nonneg ((h.valid i).cost_nonneg A v)]
    exact (h.valid i).cost_le A v
  · intro i v n
    have hp : 0 < v.sizeR := by unfold Place.sizeR; exact_mod_cast v.size_pos
    exact le_max_of_le_right ((log_le_iff_le_exp hp).mp (cost_support A n))

lemma charge_const (h : Ctrl u w) (y : WW L) :
    Wide.PoleCtrl u (fun i => (w i).charge y) := by
  induction y with
  | base => exact .zero _
  | atom => exact h.cost _
  | mul _ _ ih ih' => exact ih.add ih'

lemma charge (h : Ctrl u w) {y : I → WW L} (hy : (Set.range fun i => (y i).bare).Finite) :
    Wide.PoleCtrl u (fun i => (w i).charge (y i)) := by
  classical
  let F (s : Finset (WW Unit)) i := if (y i).bare ∈ s then (w i).charge (y i) else 0
  have B (s) : Wide.PoleCtrl u (F s) := by
    induction s using Finset.induction_on with
    | empty => simp [F]; exact .zero _
    | insert t s ht ih =>
      refine ((h.charge_const t).ite (fun i => (y i).bare = t) ih).congr fun i => ?_
      by_cases e : (y i).bare = t
      · subst t; simp [F]
      · simp [F,e]
  exact (B hy.toFinset).congr fun i => ite_eq_left (hy.mem_toFinset.mpr ⟨i,rfl⟩)

lemma overhead (h : Ctrl u w) (hv : ExpLin u (fun i => (v i).sizeR)) :
    ExpLin u (fun i => (w i).overhead (v i)) :=
  (h.price hv (.const ..)).max (h.lo.exp.mul (h.revPrice hv (.const ..)))

lemma shift_eval (h : Ctrl u w) (hv : ExpLin u (fun i => (v i).sizeR))
    (hx : ExpLin u x) :
    ExpLin u (fun i => (w i).shiftFee (v i) (x i)) :=
  ((h.hi.exp.mul hx).add (h.overhead hv)).ite (fun i => 0 < x i)
    ((ExpLin.const u 0).min ((h.lo.exp.mul hx).add (h.overhead hv)))

lemma shift_eval_back (h : Ctrl u w) (hv : ExpLin u (fun i => (v i).sizeR))
    (hx : ExpLin u x) :
    ExpLin u (fun i => ((w i).shiftFee (v i)).back (x i)) :=
  ((((ExpLin.const u 0).min (h.lo.neg.exp.mul (hx.sub (h.overhead hv)))).abs).add
    (.const _ 1)).of_le' fun _ => Wide.Toll.abs_back_le _ (low_shiftPole ..)

variable {a : I → Wide.Pole (Place ℚ)}

lemma shift_pay (h : Ctrl u w) (ha : Wide.PoleCtrl u a) :
    Wide.PoleCtrl u (fun i => (w i).shiftFee.pay (a i)) := by
  refine Wide.PoleCtrl.mk ?_ ?_
  · exact (h.comp _).shift_eval ((ha.comp _).size (fun i e => i.2.2 (by simp [e]))) ((ha.comp _).eval _)
  · exact (ha.comp _).size (fun i e => i.2.2 (by simp [e]))

lemma shift_back (h : Ctrl u w) (ha : Wide.PoleCtrl u a) :
    Wide.PoleCtrl u (fun i => (w i).shiftFee.back (a i)) := by
  refine Wide.PoleCtrl.mk ?_ ?_
  · exact (h.comp _).shift_eval_back
      ((ha.comp _).size (fun i e => i.2.2 (Wide.Toll.back_of _ (by simp [e])))) ((ha.comp _).eval _)
  · exact (ha.comp _).size (fun i e => i.2.2 (Wide.Toll.back_of _ (by simp [e])))

lemma primary_pay (h : Ctrl u w) (A : Primary) (ha : Wide.PoleCtrl u a) :
    Wide.PoleCtrl u (fun i => ((w i).primaryFee A).pay (a i)) :=
  ((h.shift_pay ha).add (h.cost A)).congr fun _ => (primaryFee_pay ..).symm

lemma switch_pay (h : Ctrl u w) {y : I → WW L} (hy : (Set.range fun i => (y i).bare).Finite)
    (ha : Wide.PoleCtrl u a) :
    Wide.PoleCtrl u (fun i => ((w i).switchFee (y i)).pay (a i)) :=
  ((h.shift_pay ha).add (h.charge hy)).congr fun _ => (switchFee_pay ..).symm

end Spoke.Ctrl
namespace Wide.Fee

variable {a b : I → Wide.Pole (Place ℚ)}
variable {f : I → Wide.Fee (Place ℚ)}

lemma ctrl_back (ha : PoleCtrl u a) (e : ∀ i, (f i).pay (a i) ≤ b i) :
    PoleCtrl u (fun i => (f i).back (b i)) := by
  apply PoleCtrl.mk
  · refine (((ha.comp _).eval _).abs.add (.const _ 1)).of_le' fun i =>
      Toll.abs_back_le _ (e _ _)
  · exact (ha.comp _).size fun i p => i.2.2 (Toll.back_of _ (by simpa [p] using e i.1 i.2))

end Wide.Fee

namespace Spoke.Ctrl
variable {w : I → Spoke} {a : I → Wide.Pole (Place ℚ)}

lemma primary_back (h : Ctrl u w) (A : Primary) (ha : Wide.PoleCtrl u a) :
    Wide.PoleCtrl u (fun i => ((w i).primaryFee A).back (a i)) := by
  refine Wide.Fee.ctrl_back (h.shift_back (ha.sub (h.cost A))) fun i => ?_
  rw [primaryFee_pay, ← le_sub_iff_add_le]
  exact Wide.Fee.back_le _ _

lemma switch_back (h : Ctrl u w) {y : I → WW L} (hy : (Set.range fun i => (y i).bare).Finite)
    (ha : Wide.PoleCtrl u a) :
    Wide.PoleCtrl u (fun i => ((w i).switchFee (y i)).back (a i)) := by
  refine Wide.Fee.ctrl_back (h.shift_back (ha.sub (h.charge hy))) fun i => ?_
  rw [switchFee_pay, ← le_sub_iff_add_le]
  exact Wide.Fee.back_le _ _

lemma shift_tame (h : Ctrl u w) : Wide.Fee.Tame Place.sizeR u (fun i => (w i).shiftFee) := by
  intro J v r hv
  constructor
  · intro a ha
    apply Wide.SmallPole.of_boost
    filter_upwards [hv.boost,ha.boost] with _ e b
    exact (h.reindex r e).shift_pay b
  · intro a ha
    apply Wide.SmallPole.of_boost
    filter_upwards [hv.boost,ha.boost] with _ e b
    exact (h.reindex r e).shift_back b

lemma primary_tame (h : Ctrl u w) (A : Primary) :
    Wide.Fee.Tame Place.sizeR u (fun i => (w i).primaryFee A) :=
  (Wide.Fee.Tame.shift (h.cost A).smallPole).mul h.shift_tame

lemma switch_tame (h : Ctrl u w) {y : I → WW L} (hy : (Set.range fun i => (y i).bare).Finite) :
    Wide.Fee.Tame Place.sizeR u (fun i => (w i).switchFee (y i)) :=
  (Wide.Fee.Tame.shift (h.charge hy).smallPole).mul h.shift_tame

end Spoke.Ctrl

namespace Ribbon
open P3.Stars

variable {C : Context} {X Y : I → Ribbon} {a : I → Wide.Pole (Place ℚ)} {x : I → Wrd Unit}

lemma connector_edge {X Y : Ribbon} (le : X.star ≤ Y.star) :
    X.star.connector Y.star = Y.edge X.star.root := by
  by_cases e : X.star.root = Y.star.root
  · rw [Aster.connector_same e, e, edge_of_notMem _ (by simp [Aster.Leaf])]
  rw [Aster.connector_move e, edge_of_mem _ ((mem_leaves _).mpr ⟨le.1 X.star.root_mem,e⟩)]

lemma Geo.tag (h : Geo u X) (hx : WrdCtrl u x) : Geo u (fun i => (X i).tag (x i)) :=
  ⟨h.bases,h.edges,hx,h.scale,h.inv_scale⟩

lemma Ctrl.tag (h : Ctrl C u X) (hx : WrdCtrl u x) : Ctrl C u (fun i => (X i).tag (x i)) :=
  ⟨h.toGeo.tag hx,fun i => (h.valid i).tag _,h.card⟩

lemma Geo.prim (h : Geo u X) (A : Primary) {c} (hc : Lin u c) :
    Geo u (fun i => (X i).prim A (c i)) :=
  h.tag (.ins _ _ hc)

lemma Ctrl.prim (h : Ctrl C u X) (A : Primary) {c} (hc : Lin u c) :
    Ctrl C u (fun i => (X i).prim A (c i)) :=
  h.tag (.ins _ _ hc)

namespace Geo

lemma connector (hy : Geo u Y) (le : ∀ i, (X i).star ≤ (Y i).star) :
    Spoke.Ctrl u (fun i => (X i).star.connector (Y i).star) :=
  (hy.edge _).congr fun i => (connector_edge (le i)).symm

lemma shiftFee_tame (hy : Geo u Y) (le : ∀ i, (X i).star ≤ (Y i).star) :
    Wide.Fee.Tame Place.sizeR u (fun i => (X i).star.shiftFee (Y i).star) :=
  (hy.connector le).shift_tame

lemma primaryFee_tame (hy : Geo u Y) (le : ∀ i, (X i).star ≤ (Y i).star) (A) :
    Wide.Fee.Tame Place.sizeR u (fun i => (X i).star.primaryFee (Y i).star A) :=
  (hy.connector le).primary_tame _

variable (hx : Geo u X) (hy : Geo u Y) (le : ∀ i, (X i).star ≤ (Y i).star)
include hx hy le

lemma charge : Wide.PoleCtrl u (fun i => (X i).charge (Y i)) :=
  (hy.connector le).charge hx.coeff.bare

lemma switchFee_pay (ha : Wide.PoleCtrl u a) :
    Wide.PoleCtrl u (fun i => ((X i).switchFee (Y i)).pay (a i)) :=
  (hy.connector le).switch_pay hx.coeff.bare ha

lemma switchFee_back (ha : Wide.PoleCtrl u a) :
    Wide.PoleCtrl u (fun i => ((X i).switchFee (Y i)).back (a i)) :=
  (hy.connector le).switch_back hx.coeff.bare ha

lemma switchFee_tame : Wide.Fee.Tame Place.sizeR u (fun i => (X i).switchFee (Y i)) :=
  (hy.connector le).switch_tame hx.coeff.bare

end Geo
end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
