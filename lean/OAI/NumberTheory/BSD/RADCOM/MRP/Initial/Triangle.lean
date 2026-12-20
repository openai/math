module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.PairExact
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Word
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic

/-!
# Pair approximation from triangle incidence

Key quantitative estimate uniform in the pair: the diagonal wall image
is contained in each of a sequence of crosses, and intersecting enough
of them gets arbitrarily close in relative length. The error is small
because after quotienting out the diagonal image, each cross contains a
wall image with tiny excess. These wall images (varying label) have zero
intersection, by pencil left exactness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {T : Tower} {C : Sheet} {W : World T C} {R : ℕ}

/-! ## Images in products -/

namespace Cell

abbrev band (W : World T C) (x : Cell) (p : Wall ℤ) :=
  patch W x.axes x.face p x.width

def retreat (x : Cell) (p : Wall ℤ) : Cell :=
  { x with width := x.width - p.wt }

theorem advance_retreat (x : Cell) (p) : (x.retreat p).advance p = x :=
  Cell.ext rfl rfl (sub_add_cancel ..)

theorem band_advance (x : Cell) (p) :
    band W (x.advance p) p = (wall W x p).im := by
  change ((W.grid x.axes).d x.face p ((x.width + p.wt) - p.wt)).im = _
  rw [add_sub_cancel_right]

variable [C.Tensor] [C.Length] [C.Linear KB] [W.Good] {x y : Cell} {p : Wall ℤ}

private theorem band_product (hx : OK W x) (hy : OK W y) (hd : Apart x y)
    (hp : W.Step (x + y).axes p) :
    band W ((x + y).advance p) p = (wall W (x + y) p ⊚ mul W x y).im := by
  rw [band_advance]
  exact ((W.action.iso hx hy hd).epi.im_comp
    ((mul_on hx hy hd).tgt.trans (wall_on (ok_add hx hy hd) hp).src.symm)).symm

variable [C.Rectangle]

theorem band_left (hx : OK W x) (hy : OK W y) (hd : Apart x y)
    (hp : W.Step x.axes p) :
    band W (x + y) p = (mul W x y).map (band W x p * (obj W y).full) := by
  have hr : OK W (x.retreat p) := hx.sub_wt hp
  rw [← advance_retreat x p, ← advance_add,
    band_product hr hy hd (hp.kmono Finset.subset_union_left),
    wall_mul_left hr hy hd hp, Arr.im_comp, Arr.im_mul, Ob.im_id, band_advance]

theorem band_right (hx : OK W x) (hy : OK W y) (hd : Apart x y)
    (hp : W.Step y.axes p) :
    band W (x + y) p = (mul W x y).map ((obj W x).full * band W y p) := by
  have hr : OK W (y.retreat p) := hy.sub_wt hp
  rw [← advance_retreat y p, ← advance_add',
    band_product hx hr hd (hp.kmono Finset.subset_union_right),
    wall_mul_right hx hr hd hp, Arr.im_comp, Arr.im_mul, Ob.im_id, band_advance]

end Cell

/-! ## Single-axis patches -/

def singleWall (e : ℕ) (k : ℤ) (t : ℝ) : Wall ℤ :=
  ⟨QMat.unitRow e, k, t⟩

theorem single_wt (e k t) : (singleWall e k t).wt = t • atom e := by
  rw [atom_sq]; rfl

abbrev four (W : World T C) (e) := Cell.obj W (axisCell 4 e)

def strip (W : World T C) (e : ℕ) (k : ℤ) (t : ℝ) : C.Cut :=
  Cell.band W (axisCell 4 e) (singleWall e k t)

structure Thin (t : ℝ) : Prop where
  pos : 0 < t
  small : t < 1
  rat : RatReal t

namespace Thin

variable {t} (ht : Thin t)
include ht

theorem rest : Thin (1 - t) :=
  ⟨sub_pos.mpr ht.small, sub_lt_self _ ht.pos, RatReal.one.sub ht.rat⟩

theorem step (e k) : W.Step {e} (singleWall e k t) :=
  ⟨Kinds.RayOn.unitRow (Finset.mem_singleton_self _), trivial, ht.pos.le⟩

theorem new_wall {e} (he : e ∈ W.pool) (k) :
    NewWall W {e} ∅ (singleWall e k t) := by
  have hp : W.Step {e} _ := ht.step e k
  exact .empty (by simpa [World.Has]) hp (hp.singleton ht.pos (Kinds.RayOn.ne hp.ray))

variable [C.Tensor] [C.Length] [C.Linear KB] [W.Good] {e} (he : e ∈ W.pool)
include he

theorem le (k) : strip W e k t ≤ (four W e).full :=
  (ht.new_wall he k).le (Kinds.Valid.diagId.real_smul 4)

theorem len_strip [HMat.RegionTheory] (k) : len (strip W e k t) = 4 - t := by
  refine ((ht.new_wall he k).len_patch (Kinds.Valid.diagId.real_smul 4)).trans ?_
  rw [Face.cost_empty, single_wt, atom, ← sub_smul, cap_scalar _ (by linarith [ht.small])]
  simp

end Thin

theorem rk_four [HMat.RegionTheory] [C.Tensor] [C.Length] [C.Linear KB] [W.Good] {e} (he : e ∈ W.pool) :
    (four W e).rk = 4 :=
  rk_axis he (by norm_num)

/-! ## Triangles and crosses -/

namespace AxisPair

variable (a : AxisPair) (W : World T C)

abbrev center : HMat ℕ := (4 : ℝ) • a.I

def xPatch (k : ℤ) (t : ℝ) : C.Cut :=
  patch W a.axes ∅ (singleWall a.x k t) a.center

def both (k : ℤ) (t : ℝ) : C.Cut :=
  a.xPatch W k t ⊔ patch W a.axes ∅ (singleWall a.y (-k) (1-t)) a.center

/-- Face patch corresponding to xPatch. -/
def mark (k : ℤ) (t : ℝ) : C.Cut :=
  patch W a.axes {a.wall} (singleWall a.x k t) a.center

def bars [C.Tensor] [C.Rectangle] (k : ℤ) (t : ℝ) : C.Cut :=
  (four W a.x).cross (four W a.y) (strip W a.x k t) (strip W a.y (-k) (1-t))

theorem triWidth :
    WallRep.triWidth a.axes a.x a.y = a.center := by
  unfold WallRep.triWidth center I axes
  module

namespace Good

variable {a W} (h : a.Good W) {t} (ht : Thin t)
include h ht

theorem cut_le_both (htri : TensorTriangles W.empty W.k W.pool) (k) :
    a.cut W 4 ≤ a.both W k t := by
  have d := htri (W.k a.x) ⟨h.x, rfl⟩ ⟨h.y, h.kind.symm⟩ h.ne
  rw [← axes, triWidth] at d
  exact d k ht.rat ht.pos ht.small

variable [C.Tensor] [C.Length] [C.Linear KB] [W.Good]

section

variable [C.Rectangle]

theorem bars_le (k) : a.bars W k t ≤ (a.mul W 4).src.full := by
  rw [(h.mul_on 4).src]
  exact Ob.cross_le_full (ht.le h.x k) (ht.rest.le h.y (-k))

theorem map_bars (k) : (a.mul W 4).map (a.bars W k t) = a.both W k t := by
  have dx := Cell.band_left (h.x_ok 4) (h.y_ok 4) (h.apart ..) (ht.step a.x k)
  have dy := Cell.band_right (h.x_ok 4) (h.y_ok 4) (h.apart ..) (ht.rest.step a.y (-k))
  rw [← base_eq_add h.ne] at dx dy
  rw [bars, Ob.cross, Arr.map_sup]
  exact congrArg₂ (· ⊔ ·) dx.symm dy.symm

theorem back_le_bars (htri : TensorTriangles W.empty W.k W.pool) (k) :
    a.back W 4 ≤ a.bars W k t := by
  have d := (a.mul W 4).comap_mono (h.cut_le_both ht htri k)
  rw [← h.map_bars ht, (h.mul_iso 4).mono.comap_map (h.bars_le ht k)] at d
  exact d

theorem both_le (k) : a.both W k t ≤ (a.src W a.center).full := by
  change _ ≤ (Cell.obj W (a.base 4)).full
  rw [← h.map_bars ht, ← (h.mul_on 4).tgt]
  exact Arr.map_le_full ..

variable [HMat.RegionTheory] [C.ProductLength] [C.PureRects]

theorem len_both (k) : len (a.both W k t) = 16 - t * (1-t) := by
  rw [← h.map_bars ht, (h.mul_iso 4).mono.len_map (h.bars_le ht k),
    bars, Ob.len_cross (ht.le h.x k) (ht.rest.le h.y (-k)),
    ht.len_strip h.x k, ht.rest.len_strip h.y (-k), rk_four h.x, rk_four h.y]
  ring

end

/-! ## Face patches -/

omit [C.Tensor] [C.Length] [C.Linear KB] [W.Good] in
theorem x_wall (k) : NewWall W a.axes {a.wall} (singleWall a.x k t) := by
  have hp : W.Step a.axes (singleWall a.x k t) :=
    (ht.step a.x k).kmono (Finset.singleton_subset_iff.mpr a.x_mem)
  have hn : ¬(singleWall a.x k t).v.RowLE (Face.cost {a.wall}).mat := by
    rw [Face.cost_singleton]
    exact h.not_x
  exact ⟨h.has, h.singleton, hp, h.singleton.addWall hp ht.pos hn, h.singleton.notMem hn⟩

variable [HMat.RegionTheory]

theorem len_mark (k) : len (a.mark W k t) = 8 - t := by
  rw [mark, (h.x_wall ht k).len_patch (h.scalar 4),
    Face.cost_singleton, ← I, single_wt, h.cap_face_shift, max_eq_left]
  linarith [ht.small]

variable [C.Ranked]

theorem res_x_epi (k) : (a.res W (a.center - (singleWall a.x k t).wt)).Epi := by
  apply h.epi ((h.scalar 4).sub_wt (h.x_wall ht k).step)
  rw [single_wt, h.cap_face_shift, h.cap_base_shift]
  exact max_le_max (by linarith [ht.small]) le_rfl

theorem map_xPatch (k) : (a.res W a.center).map (a.xPatch W k t) = a.mark W k t := by
  have g := h.x_wall ht k
  have v := (h.scalar 4).sub_wt g.step
  have d := (W.regular h.has).res_d h.new_wall.face g.face (Face.refines_empty _) v g.step
  rw [sub_add_cancel] at d
  have e := congrArg Arr.im d
  rw [Arr.im_comp] at e
  exact e.trans ((h.res_x_epi ht k).im_comp
    ((h.res_on v).tgt.trans (g.on (h.scalar 4)).src.symm))

theorem mark_le (k) : a.mark W k t ≤ (a.res W a.center).map (a.both W k t) := by
  rw [← h.map_xPatch ht]
  exact Arr.map_mono _ le_sup_left

omit h ht [C.Tensor] [C.Length] [C.Linear KB] [W.Good] [HMat.RegionTheory] [C.Ranked] in
private theorem weight_x (x : ℕ) (t : ℝ) (l : List ℕ) :
    Wall.weight (l.map (fun i : ℕ => singleWall x (i : ℤ) t)) =
      (l.length * t) • atom x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp [single_wt, ih, add_mul, add_smul, add_comm]

theorem meet_zero {n : ℕ} (hn : n * t = 8) {U : C.Cut}
    (hu : U ≤ (a.tgt W a.center).full)
    (hall : ∀ i : ℕ, i < n → U ≤ a.mark W i t) : U = ⊥ := by
  let l := (List.range n).map (fun i : ℕ => singleWall a.x i t)
  have hr := W.regular h.has
  have dc := W.k.dom_closed a.axes true
  have hs : (W.k.dom a.axes true).Steps l := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact (h.x_wall ht i).step
  have ha : l.Pairwise Wall.Alt :=
    List.pairwise_map.mpr ((List.nodup_range (n := n)).imp
      (fun {i j} hij => ⟨rfl, Int.ofNat_inj.not.mpr hij⟩))
  refine (hr.wall h.singleton).meet_zero dc (h.scalar 4) hs
    ((hr.lex h.singleton).pairwise_cleans dc hs ha) ?_ hu ?_
  · dsimp only [l]
    rw [weight_x, List.length_range, hn]
    apply Cut.len_eq_zero.mp
    have hv := (h.scalar 4).sub ((atom_valid a.x_mem).real_smul 8)
    refine (h.rk_tgt hv).trans ?_
    rw [h.cap_face_shift]
    norm_num
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact hall i (List.mem_range.mp hi)

end Good
end AxisPair

/-! ## Excess estimate -/

private theorem loss_bound [C.Length] (Y Z : ℕ → C.Cut)
    (hy : ∀ i, Y i ≤ Z i) (e : ℝ) (hl : ∀ i, len (Z i) ≤ len (Y i) + e)
    (U : C.Cut) (n : ℕ) (hu : ∀ i, i < n → U ≤ Z i) :
    ∃ V ≤ U, (∀ i, i < n → V ≤ Y i) ∧ len U ≤ len V + n * e := by
  induction n with
  | zero => exact ⟨U, le_rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨V, hV, hv, d⟩ := ih (fun i hi => hu i (by omega))
    refine ⟨V ⊓ Y n, inf_le_left.trans hV, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with g|rfl
      · exact inf_le_left.trans (hv i g)
      · exact inf_le_right
    · have g := (len_mono (sup_le (hV.trans (hu n (by omega))) (hy n))).trans (hl n)
      push_cast
      linarith [len_val V (Y n)]

namespace AxisPair.Good

variable [HMat.RegionTheory] [C.Tensor] [C.Length] [C.Linear KB] [W.Good] {a : AxisPair} (h : a.Good W)
include h

theorem len_res {U : C.Cut} (hu : U ≤ (a.src W a.center).full)
    (hc : a.cut W 4 ≤ U) :
    len ((a.res W a.center).map U) = len U - 8 := by
  rw [Arr.len_map (by rw [(h.res_on (h.scalar 4)).src]; exact hu),
    h.res_ker (h.scalar 4), gap_eq_sup]
  change len (U ⊔ a.cut W 4) - len (a.cut W 4) = _
  rw [sup_eq_left.mpr hc, h.len_cut (by norm_num)]
  norm_num

variable [C.Ranked] [C.Rectangle] [C.PureRects] [C.ProductLength]
    (htri : TensorTriangles W.empty W.k W.pool) {t} (ht : Thin t)
include htri ht

theorem face_excess {n : ℕ} (hn : n * t = 8) {U : C.Cut}
    (hu : U ≤ (a.tgt W a.center).full)
    (hb : ∀ i : ℕ, i < n → U ≤ (a.res W a.center).map (a.both W i t)) :
    len U ≤ n * t^2 := by
  obtain ⟨V, hv, hv', d⟩ := loss_bound _ _ (fun i : ℕ => h.mark_le ht i) (t^2)
    (fun i => by
      rw [h.len_res (h.both_le ht i) (h.cut_le_both ht htri i),
        h.len_both ht i, h.len_mark ht i]
      exact le_of_eq (by ring))
    U n hb
  rwa [h.meet_zero ht hn (hv.trans hu) hv', Cut.len_bot, zero_add] at d

/-- Any cut sandwiched between the diagonal and the n crosses has small excess. -/
theorem excess {n : ℕ} (hn : n * t = 8) {U : C.Cut}
    (hl : a.back W 4 ≤ U) (hb : ∀ i : ℕ, i < n → U ≤ a.bars W i t) :
    len U ≤ len (a.back W 4) + 8*t := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hn)
  have hu := (hb 0 hn0).trans (h.bars_le ht _)
  have hsrc : (a.mul W 4).map U ≤ (a.src W a.center).full := by
    change _ ≤ (Cell.obj W (a.base 4)).full
    rw [← (h.mul_on 4).tgt]
    exact Arr.map_le_full ..
  have hc : a.cut W 4 ≤ (a.mul W 4).map U := by
    rw [← h.map_back]
    exact Arr.map_mono _ hl
  rw [h.len_back, add_comm, ← sub_le_iff_le_add, ← (h.mul_iso 4).mono.len_map hu,
    ← h.len_res hsrc hc, ← hn, mul_assoc, ← pow_two]
  apply h.face_excess htri ht hn
  · rw [← (h.res_on (h.scalar 4)).tgt]
    exact Arr.map_le_full ..
  · intro i hi
    rw [← h.map_bars ht]
    exact Arr.map_mono _ (Arr.map_mono _ (hb i hi))

end AxisPair.Good
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
