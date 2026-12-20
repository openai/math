module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Run
import OAI.NumberTheory.BSD.RADCOM.C13.StockAPI
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD

/-!
# Geometry of the matched centering in a trial
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube Sheet

namespace Route
variable [EvalTheory] (r : Route)

abbrev left := vw r.d r.w
abbrev right := hw r.p r.A
abbrev tip := off r.w r.t

lemma split_pin : r.pin = r.left + r.right := rfl
lemma split_ctr : r.ctr = r.tip + r.ray := rfl

lemma valid : r.mkrs.Valid := marks_valid r.spread

lemma frame : Match.Frame r.mkrs.markers r.mkrs.free (r.ctr - r.pin) where
  disjoint := r.valid.disjoint
  color := r.valid.color
  width := (r.valid.width_center ..).sub (r.mkrs.width_diag_all ..)
  marker := by
    rw [HMat.onSet_sub, (r.mkrs.width_tail ..).on.onSet_eq, r.valid.center_onSet_markers]
    exact sub_self _
  markerless := by
    have nz : r.mkrs.markers.Nonempty :=
      (Y_nonempty r.stock.pos).mono Finset.subset_union_left
    exact fun h => (nz.ne_empty h).elim

variable (B : Box)

lemma v_mix : (r.ver B).IsMixed (Y r.d) {va} 0 :=
  r.stock.vertical.mixed ..

lemma left_mem : r.left ∈ (r.ver B).dom :=
  (r.v_mix B).mem ((diagWidth_mem_zero y_injective).mpr fun _ => r.wp)

lemma right_mem : r.right ∈ r.hz.dom :=
  (r.M.mem_dom (frames_valid r.p)).mpr (r.hw_ok r.Ap)

lemma tip_mem : r.tip ∈ (r.ver B).dom :=
  (r.v_mix B).mem ((centerWidth_mem_zero y_injective (r.v_mix B).disjoint (by simp)
    (by simp)).mpr fun _ => r.wp)

lemma ray_mem : r.ray ∈ r.hz.dom :=
  (r.M.mem_dom (frames_valid r.p)).mpr r.ray_ok

abbrev fromPin := r.src r.w r.A

lemma left_gen :
    r.D.η.ob ((r.ver B).obj r.left) = r.D.η.ob (r.fromPin.R.S B B.mass) := by
  rw [ver,left,r.stock.base_obj (vw_dp r.wp),r.model.retro.eta (vw_dp r.wp)]
  rfl

end Route

namespace Run
variable [EvalTheory] {r : Route} {B : Box} {ta tw : ℚ} {e L : ℝ}
    (x : Run r B ta tw e L)

lemma pin_mem : r.pin ∈ x.F₀.dom := x.diag_mem x.v x.z

lemma subset : x.F₀.dom ⊆ x.F.dom := by
  rw [x.deck.input.dom]
  exact mixedDom.antitone _ _ (by
    simpa only [Marks.tail_zero] using r.mkrs.tail_mono x.safe.ta_pos.le x.safe.tw_pos.le)

lemma pin_gen :
    r.D.η.ob (x.F.obj r.pin) = r.D.η.ob (r.fromPin.obj B B.mass * r.H) := by
  change r.D.η.ob (x.F₀.obj (r.diag r.w r.A)) = _
  rwₒ [x.diag_obj x.v x.z, Map.ob_mul, x.token_gen x.v, ← Map.ob_mul]

lemma ctr_obj : x.F.obj r.ctr = (r.ver B).obj r.tip * r.aim.Z :=
  x.deck.product.obj (r.tip_mem B) r.ray_mem

lemma ender_on : x.ender :ₒ x.F.obj r.ctr ⟶ r.aim.obj B B.mass := by
  rw [x.ctr_obj]
  exact x.opens.on.mul ⟨Ob.src_id _, Ob.tgt_id _⟩

lemma ender_iso : x.ender.Iso := x.opens.iso.mul (Ob.iso_id _)

lemma rank_diag {a c : Fin r.d → ℚ} (ha : ∀ i, ta < a i) (hc : ∀ i, tw < c i) :
    r.D.r (x.F₀.obj (r.mkrs.diag a c)) =
      B.mass * (∏ i, (a i : ℝ)) * ∏ i, (c i : ℝ) := by
  rw [← Marks.center_zero]
  exact x.deck.rank (fun i => x.vpos (ha i)) (fun i => x.zpos (hc i)) _

lemma rank_ctr : r.D.r (x.F₀.obj r.ctr) = r.D.r (x.F₀.obj r.pin) :=
  (x.deck.rank (fun _ => r.wp) (fun _ => r.Ap) _).trans
    (x.rank_diag (fun _ => x.v) (fun _ => x.z)).symm

end Run

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
