module
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay.Block
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay

open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Chart

variable {B : Bay} {W : Coh} [W.Zonal] (C : Chart B W)
variable {X Y Z : Batch B} {x y : X.Bits}

private def sum (X : Batch B) := stack (fun j => C.block (X.base j))
private def gen (X : Batch B) := (C.sum X).map W.η
private def cuts (X : Batch B) (x : X.Bits) (j : X.J) := C.cut (X.base j) (x j)

/-- Bundle of the batch. -/
def obj (X : Batch B) : W.C.Ob := (C.sum X).total

/-- Cut of the batch. -/
def box (X : Batch B) (x : X.Bits) : W.G.Cut := (C.gen X).box (C.cuts X x)

/-- Arrow induced by an injection of summands. -/
def arr (X Y : Batch B) (f : X.J → Y.J) : W.C.Arr :=
  (C.sum X).desc (C.sum Y).total fun j =>
    (C.sum Y).inc (f j) ⊚ C.step (X.base j) (Y.base (f j))

lemma neutral (ok : X.Ok) : W.Neutral (C.obj X) := by
  let : AdditiveDomain W.Neutral :=
    ⟨W.neutral_zero, Coh.Neutral.plus, fun i h => h.of_iso (by wt) i⟩
  exact AdditiveDomain.total _ (C.sum X) fun j => C.block_neutral (ok j)

lemma rank (ok : X.Ok) : W.r (C.obj X) = X.mass := by
  rw [obj, W.r_stack, Batch.mass]
  exact Finset.sum_congr rfl fun j _ => C.block_r (ok j)

private lemma stable (ok : X.Ok) : W.Stable (C.gen X) (C.sum X).part (C.obj X) :=
  W.stable_stack (C.sum X) fun j => (C.block_neutral (ok j)).bundle

private lemma regular (ok : X.Ok) (hx : X.Over x) (j : X.J) :
    W.Reg ((C.sum X).part j) (C.cuts X x j) :=
  C.cut_reg (ok j) (hx j)

lemma reg (ok : X.Ok) (hx : X.Over x) : W.Reg (C.obj X) (C.box X x) :=
  (C.stable ok).reg_box (C.regular ok hx)

lemma codim (ok : X.Ok) (hx : X.Over x) :
    (W.η.ob (C.obj X)).codim (C.box X x) = X.length x := by
  change (C.gen X).total.rk - len ((C.gen X).box _) = _
  rw [Stack.rk_total, Stack.len_box, ← Finset.sum_sub_distrib]
  · exact Finset.sum_congr rfl fun j _ => C.cut_codim (ok j) (hx j)
  · exact fun j => (C.regular ok hx j).le

lemma cost (ok : X.Ok) (hx : X.Over x) :
    W.qdeg (C.obj X) (C.box X x) ≤ X.bill x := by
  rw [Coh.qdeg, box, (C.stable ok).deg_box (C.regular ok hx), obj, W.d_stack,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ => C.cut_cost (ok j) (hx j)

lemma box_base (ok : X.Ok) : C.box X X.base = (W.η.ob (C.obj X)).full := by
  refine Eq.trans ?_ (C.gen X).box_full
  exact congrArg (C.gen X).box (funext fun j => C.cut_base (ok j))

lemma box_sup (hx : X.Over x) (hy : X.Over y) :
    C.box X (x ⊔ y) = C.box X x ⊓ C.box X y := by
  unfold box
  rw [← Stack.box_inf]
  exact congrArg (C.gen X).box (funext fun j => C.cut_sup (hx j) (hy j))

lemma box_inf (ok : X.Ok) (hx : X.Over x) (hy : X.Over y) :
    C.box X (x ⊓ y) = C.box X x ⊔ C.box X y := by
  unfold box
  rw [← Stack.box_sup]
  exact congrArg (C.gen X).box (funext fun j => C.cut_inf (ok j) (hx j) (hy j))

lemma box_le (hx : X.Over x) (hy : X.Over y) (l : x ≤ y) :
    C.box X y ≤ C.box X x :=
  (C.gen X).box_mono fun j => C.cut_le (hx j) (hy j) (l j)

section Arrows

lemma arr_on (f : X.J → Y.J) : C.arr X Y f :ₒ C.obj X ⟶ C.obj Y :=
  (C.sum X).desc_on _ _

private lemma arr_on' (f : X.J → Y.J) :
    C.arr X Y f :ₒ (C.sum X).total ⟶ (C.sum Y).total :=
  C.arr_on f

private lemma step_on' (j : X.J) (k : Y.J) :
    C.step (X.base j) (Y.base k) :ₒ (C.sum X).part j ⟶ (C.sum Y).part k :=
  C.step_on _ _

private lemma arr_inc (f : X.J → Y.J) (j : X.J) :
    C.arr X Y f ⊚ (C.sum X).inc j =
      (C.sum Y).inc (f j) ⊚ C.step (X.base j) (Y.base (f j)) := by
  apply Stack.desc_inc
  intro k
  have := C.step_on' k (f k)
  wt

lemma arr_id (X : Batch B) : C.arr X X id = (C.obj X).id := by
  change _ = (C.sum X).total.id
  refine (C.sum X).inc_ext (C.arr_on' id) (by wt) ?_
  intro j
  rw [C.arr_inc, id_eq, C.step_id]
  change _ ⊚ ((C.sum X).part j).id = _
  rwₒ [Arr.comp_id, Arr.id_comp]

lemma arr_comp (ox : X.Ok) (oy : Y.Ok) (oz : Z.Ok) {f g}
    (hf : X.MapsTo Y f) (hg : Y.MapsTo Z g) :
    C.arr X Z (g ∘ f) = C.arr Y Z g ⊚ C.arr X Y f := by
  have t := C.arr_on' f
  have u := C.arr_on' g
  refine (C.sum X).inc_ext (C.arr_on' _) (by wt) ?_
  intro j
  rw [C.arr_inc, Function.comp_apply,
    C.step_comp (ox j) (oy _) (oz _) (hf.le j) (hg.le _)]
  conv_rhs => rw [Arr.comp_assoc, C.arr_inc, ← Arr.comp_assoc, C.arr_inc, Arr.comp_assoc]

private lemma pr_arr {f} (hf : X.MapsTo Y f) (j : X.J) :
    (C.sum Y).pr (f j) ⊚ C.arr X Y f =
      C.step (X.base j) (Y.base (f j)) ⊚ (C.sum X).pr j := by
  have t := C.arr_on' f
  have u := C.step_on' j (f j)
  refine (C.sum X).inc_ext (X := (C.sum Y).part (f j)) (by wt) (by wt) ?_
  intro k
  rw [Arr.comp_assoc, Arr.comp_assoc, C.arr_inc, ← Arr.comp_assoc]
  by_cases e : j = k
  · subst k
    rwₒ [Stack.pr_inc, Stack.pr_inc, Arr.id_comp, Arr.comp_id]
  · rw [Stack.pr_inc_ne _ (hf.inj.ne e), Stack.pr_inc_ne _ e, Arr.zero_comp, Arr.comp_zero,
      (C.step_on' k (f k)).src, u.tgt]

lemma arr_mono (ox : X.Ok) (oy : Y.Ok) {f} (hf : X.MapsTo Y f) :
    (W.η.arr (C.arr X Y f)).Mono := by
  rw [Arr.mono_iff]
  intro e h he
  have t := C.arr_on' f
  have src : (W.η.arr (C.arr X Y f)).src = W.η.ob (C.sum X).total := by wt
  rw [src] at h
  refine (C.gen X).el_ext h (Cut.zero_mem _) ?_
  intro j
  have u := C.step_on' j (f j)
  have src' : (W.η.arr (C.step (X.base j) (Y.base (f j)))).src =
      W.η.ob ((C.sum X).part j) := by wt
  rw [map_zero]
  apply Arr.mono_iff.mp (C.step_mono (ox j) (oy _) (hf.le j))
  · rw [src']; exact (C.gen X).pr_mem j e
  · change (W.η.arr _) ((W.η.arr ((C.sum X).pr j)) e) = 0
    rwₒ [← Arr.comp_apply, ← W.η.arr_compT, ← C.pr_arr hf,
      W.η.arr_compT, Arr.comp_apply, he, map_zero]

lemma map_le (ox : X.Ok) (oy : Y.Ok)
    (hx : X.Over x) {z : Y.Bits} (hz : Y.Over z) {f} (hf : X.MapsTo Y f)
    (l : ∀ j, z (f j) ≤ x j) :
    (W.η.arr (C.arr X Y f)).map (C.box X x) ≤ C.box Y z := by
  rw [box, Stack.map_box_le_iff]
  intro j
  have t := C.arr_on' f
  have u := C.step_on' j (f j)
  change (_ ⊚ W.η.arr ((C.sum X).inc j)).map _ ≤ _
  rwₒ [← W.η.arr_compT, C.arr_inc, W.η.arr_compT, Arr.map_comp]
  exact le_trans (Arr.map_mono _ (C.step_map_le (ox j) (oy _) (hx j) (hz _) (hf.le j) (l j)))
    ((C.gen Y).map_inc_le_box (C.cuts Y z) (f j))

end Arrows

section Local

private def red (X : Batch B) (v : W.Place) (z : ℝ) :=
  (C.sum X).tensorLeft (v.tape z)

private def specs (X : Batch B) (v : W.Place) (z : ℝ) (x : X.Bits) (j : X.J) :=
  v.spec z ((C.sum X).part j) (C.cuts X x j)

/-- Specialization commutes with stacking. -/
private lemma spec_box (v : W.Place) {z : ℝ} (hz : 0 < z)
    (ok : X.Ok) (hx : X.Over x) :
    v.spec z (C.obj X) (C.box X x) = (C.red X v z).box (C.specs X v z x) := by
  have d := (C.reg ok hx).dom v
  have dj := fun j => (C.regular ok hx j).dom v
  apply le_antisymm
  · apply ((C.red X v z).le_box_iff (d.spec_le hz.le)).mpr
    intro j
    exact d.map_spec hz.le (dj j) ((C.sum X).pr_on j)
      (((C.gen X).map_pr_box' (C.cuts X x) j).le.trans inf_le_left)
  · rw [Stack.box_le_iff]
    intro j
    exact (dj j).map_spec hz.le d ((C.sum X).inc_on j)
      ((C.gen X).map_inc_le_box (C.cuts X x) j)

variable {p : Nat.Primes} {F : NF} {z : ℝ}
local notation "v" => W.place (some p)

lemma under_batch (ok : X.Ok) (hx : X.Over x) (hy : X.Over y)
    (s : Sector F (some p)) (hz : 0 < z)
    (hδ : ∀ j, B.δ p _ s z (x j) (y j) = z * len (y j)) :
    W.part s.zone ((v).red z (C.obj X)) ((v).spec z (C.obj X) (C.box X x)) ≤
      (v).spec z (C.obj X) (C.box X y) := by
  rw [C.spec_box v hz ok hx, C.spec_box v hz ok hy]
  apply ((C.red X v z).le_box_iff (W.part_le_full s.zone ((v).red z (C.obj X)) _)).mpr
  intro j
  rw [← W.part_map s.zone ((v).local_red hz.le (C.obj X))
    ((v).local_red hz.le (C.block (X.base j))) ((C.red X v z).pr_on j),
    Stack.map_pr_box']
  exact (W.part_mono _ _ inf_le_left).trans (C.under (ok j) (hx j) (hy j) s hz (hδ j))

lemma apart_batch (ok : X.Ok) (hx : X.Over x) (hy : X.Over y)
    (s : Sector ⊥ (some p)) (hz : 0 < z)
    (hδ : ∀ j, B.δ p _ s z (x j) (y j) = z * len (X.base j)) :
    (v).spec z (C.obj X) (C.box X x) ⊔ (v).spec z (C.obj X) (C.box X y) =
      ((v).red z (C.obj X)).full := by
  rw [C.spec_box v hz ok hx, C.spec_box v hz ok hy, ← Stack.box_sup]
  refine Eq.trans ?_ (C.red X v z).box_full
  exact congrArg (C.red X v z).box <| funext fun j =>
    C.apart (ok j) (hx j) (hy j) s hz (hδ j)

end Local
end Chart
end OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay
