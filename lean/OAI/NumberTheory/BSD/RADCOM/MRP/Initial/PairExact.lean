module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.PairCaps
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# The pair SES and pair slices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {T : Tower} {C : Sheet} {W : World T C} {R : ℕ}

abbrev patch (W : World T C) (s F) := ((W.grid s).wall F).im
abbrev into (W : World T C) (s F) := ((W.grid s).wall F).into

/-- A wall we can cut on this face. -/
structure NewWall (W : World T C) (s : Finset ℕ) (F : Face) (p : Wall ℤ) : Prop where
  has : W.Has s
  face : W.IsFace s F
  step : W.Step s p
  larger : W.IsFace s (insert p F)
  fresh : p ∉ F

theorem NewWall.empty {s p} (h : W.Has s) (hp : W.Step s p) (hf : W.IsFace s {p}) :
    NewWall W s ∅ p :=
  ⟨h, WallDom.isFace_empty _, hp, by simpa, Finset.notMem_empty _⟩

namespace NewWall

variable [C.Tensor] [C.Length] [C.Linear KB] [W.Good] {s F p} (h : NewWall W s F p)
  {A} (hv : W.Valid s A)
include h hv

theorem on :
    into W s F p A :ₒ W.X s F (A - p.wt) ⟶ W.X s F A := by
  have d := ((W.regular h.has).wall h.face).on (hv.sub_wt h.step) h.step
  rw [sub_add_cancel] at d
  exact d

theorem le : patch W s F p A ≤ (W.X s F A).full := by
  rw [← (h.on hv).tgt]
  exact Arr.im_le_full _

theorem mono : (into W s F p A).Mono :=
  (W.cuts h.has h.face h.larger hv h.step h.fresh).1

theorem len_patch :
    len (patch W s F p A) =
      (HMat.diagId s).capacity F.cost (A - p.wt) := by
  change len (into W s F p A) = _
  rw [(h.mono hv).len_eq, (h.on hv).src]
  exact W.rk ⟨h.has, h.face, hv.sub_wt h.step⟩

theorem ker :
    ((W.grid s).res F (insert p F) A).ker = patch W s F p A :=
  (W.cuts h.has h.face h.larger hv h.step h.fresh).2.eq.symm

end NewWall

theorem rk_scalar [HMat.RegionTheory] [C.Tensor] [C.Length] [C.Linear KB] [W.Good] {s} (h : W.Has s)
    {w : ℝ} (hw : 0 ≤ w) :
    (W.X s ∅ (w • HMat.diagId s)).rk = w ^ s.card := by
  rw [W.rk (World.On.empty h (Kinds.Valid.diagId.real_smul w)), Face.cost_empty, cap_scalar _ hw]

theorem rk_axis [HMat.RegionTheory] [C.Tensor] [C.Length] [C.Linear KB] [W.Good] {e} (h : e ∈ W.pool)
    {w : ℝ} (hw : 0 ≤ w) :
    (Cell.obj W (axisCell w e)).rk = w :=
  (rk_scalar (show W.Has {e} by simpa [World.Has]) hw).trans (by simp)

namespace AxisPair

abbrev src (a : AxisPair) (W : World T C) := W.X a.axes ∅
abbrev tgt (a : AxisPair) (W : World T C) := W.X a.axes {a.wall}
abbrev res (a : AxisPair) (W : World T C) := (W.grid a.axes).res ∅ {a.wall}

namespace Good

variable {a : AxisPair} (h : a.Good W)
include h

theorem new_wall : NewWall W a.axes ∅ a.wall :=
  .empty h.has h.step h.singleton

theorem scalar (w : ℝ) : W.Valid a.axes (w • a.I) :=
  h.width w false

variable [C.Tensor] [C.Length] [C.Linear KB] [W.Good] {A : HMat ℕ}

theorem rk_src (hv : W.Valid a.axes A) : (a.src W A).rk = a.I.capacity 0 A :=
  (W.rk (World.On.empty h.has hv)).trans (by rw [Face.cost_empty, I])

theorem rk_tgt (hv : W.Valid a.axes A) : (a.tgt W A).rk = a.I.capacity a.wall.wt A :=
  (W.rk ⟨h.has, h.singleton, hv⟩).trans (by rw [Face.cost_singleton, I])

theorem res_on (hv : W.Valid a.axes A) : a.res W A :ₒ a.src W A ⟶ a.tgt W A :=
  (W.regular h.has).res_on h.new_wall.face h.singleton (Face.refines_empty _) hv

theorem res_ker (hv : W.Valid a.axes A) :
    (a.res W A).ker = patch W a.axes ∅ a.wall A := by
  simpa using h.new_wall.ker hv

theorem cut_le (w) : a.cut W w ≤ (Cell.obj W (a.base w)).full :=
  h.new_wall.le (h.scalar w)

variable [HMat.RegionTheory] {w : ℝ}

theorem len_cut (hw : 2 < w) : len (a.cut W w) = w ^ 2 - 2 * w :=
  (h.new_wall.len_patch (h.scalar w)).trans (by rw [Face.cost_empty]; exact h.cap_cut_base hw)

variable [C.Ranked]

/-- Epi criterion from capacity, using left exactness from cuts. -/
theorem epi (hv : W.Valid a.axes A)
    (hle : a.I.capacity a.wall.wt A ≤ a.I.capacity 0 A) :
    (a.res W A).Epi := by
  rw [Arr.epi_iff_len, (h.res_on hv).tgt, h.rk_tgt hv]
  have d := (a.res W A).len_add_ker
  rw [(h.res_on hv).src, h.rk_src hv, h.res_ker hv, h.new_wall.len_patch hv, Face.cost_empty,
    ← I, h.cap_cut, max_eq_left (sub_nonneg.mpr hle)] at d
  linarith

theorem res_epi (hw : 2 < w) : (a.res W (w • a.I)).Epi := by
  refine h.epi (h.scalar w) ?_
  rw [h.cap_face (by linarith), h.cap_base (by linarith)]
  nlinarith

end Good

namespace Good

variable [C.Tensor] [C.Length] [C.Linear KB] [W.Good] {a : AxisPair} (h : a.Good W) {w : ℝ}
include h

theorem slice_minus_p :
    (a.slice W w true false).p = (Cell.obj W (a.cell w true false)).id :=
  Cell.res_self (h.cell w true false)

theorem slice_valid [HMat.RegionTheory] [C.Ranked] (hw : 2 < w) (m : Bool) :
    (a.slice W w m (!m)).Valid := by
  cases m
  · exact ⟨⟨rfl, rfl⟩, h.res_on (h.scalar w), Ob.mono_id _, h.res_epi hw⟩
  · change (a.slice W w true false).Valid
    exact ⟨h.new_wall.on (h.scalar w), by rw [h.slice_minus_p]; exact ⟨rfl, rfl⟩,
      h.new_wall.mono (h.scalar w), by rw [h.slice_minus_p]; exact Ob.epi_id _⟩

theorem slice_lo (w) (m : Bool) :
    (a.slice W w m (!m)).lo = if m then ⊥ else a.cut W w := by
  cases m
  · change (Cell.obj W (a.base w)).id.map (a.res W (w • a.I)).ker = a.cut W w
    rw [h.res_ker (h.scalar w), Ob.map_id]
    exact inf_eq_left.mpr (h.cut_le w)
  · change (a.slice W w true false).i.map (a.slice W w true false).p.ker = ⊥
    rw [h.slice_minus_p, Ob.ker_id, Arr.map_bot]

end Good

theorem slice_hi (a : AxisPair) (W : World T C) (w) (m : Bool) :
    (a.slice W w m (!m)).hi = if m then a.cut W w else (Cell.obj W (a.base w)).full := by
  cases m
  · exact Ob.im_id _
  · rfl

abbrev mul (a : AxisPair) (W : World T C) (w) :=
  Cell.mul W (axisCell w a.x) (axisCell w a.y)

namespace Good

variable {a : AxisPair} (h : a.Good W)
include h

theorem x : a.x ∈ W.pool := h.has a.x_mem

theorem y : a.y ∈ W.pool := h.has a.y_mem

theorem x_ok (w) : Cell.OK W (axisCell w a.x) := axisCell_ok h.x _

theorem y_ok (w) : Cell.OK W (axisCell w a.y) := axisCell_ok h.y _

theorem apart (u v) : (axisCell u a.x).Apart (axisCell v a.y) := by
  simp [Cell.Apart, axisCell, h.ne]

variable [C.Tensor] [C.Length] [C.Linear KB] [W.Good]

theorem mul_on (w) :
    a.mul W w :ₒ Cell.obj W (axisCell w a.x) * Cell.obj W (axisCell w a.y)
      ⟶ Cell.obj W (a.base w) := by
  rw [base_eq_add h.ne]
  exact Cell.mul_on (h.x_ok w) (h.y_ok w) (h.apart ..)

theorem mul_iso (w) : (a.mul W w).Iso :=
  W.action.iso (h.x_ok w) (h.y_ok w) (h.apart w w)

theorem map_back (w) : (a.mul W w).map (a.back W w) = a.cut W w :=
  (h.mul_iso w).epi.map_comap (by rw [(h.mul_on w).tgt]; exact h.cut_le w)

theorem len_back [HMat.RegionTheory] : len (a.back W 4) = 8 := by
  rw [← (h.mul_iso 4).mono.len_map (U := a.back W 4) (Arr.comap_le_full _ _),
    h.map_back, h.len_cut (by norm_num)]
  norm_num

end Good
end AxisPair

namespace Layout

variable [C.Tensor] (L : Layout R) (W : World T C)

theorem pack_l (w i) :
    (L.test W w).pack.l i = Cell.obj W (axisCell w (L.axis (i, false))) :=
  L.site_obj W w _

theorem pack_r (w j) :
    (L.test W w).pack.r j = Cell.obj W (axisCell w (L.axis (j, true))) :=
  L.site_obj W w _

theorem pack_obj (w i j) :
    (L.test W w).pack.obj i j =
      Cell.obj W (axisCell w (L.pair i j).x) * Cell.obj W (axisCell w (L.pair i j).y) := by
  rw [Pack.obj, pack_l, pack_r]
  rfl

theorem T_eq (w) {i j : Pos R} (hk : i.1 = j.1) :
    (L.test W w).T i j = (L.pair i j).back W w :=
  ite_eq_left hk

namespace Ready

variable {L W} [C.Length] [C.Linear KB] [W.Good]
    (h : L.Ready W) {i j : Pos R}
include h

theorem map_T (hk : i.1 = j.1) (w) :
    ((L.test W w).V.pairMul i j).map ((L.test W w).T i j) = (L.pair i j).cut W w := by
  rw [T_eq _ _ _ hk, h.pairMul]
  exact (h.pair hk).map_back w

theorem map_pack_full (hk : i.1 = j.1) (w) :
    ((L.test W w).V.pairMul i j).map ((L.test W w).pack.full i j) =
      (Cell.obj W ((L.pair i j).base w)).full := by
  rw [h.pairMul, ← AxisPair.mul, Pack.full, pack_obj, Arr.map_full ((h.pair hk).mul_on w).src,
    ((h.pair hk).mul_iso w).epi, ((h.pair hk).mul_on w).tgt]

theorem slice_endpoints (hk : i.1 = j.1) (w) {b : Fin 3} (hb : b ≠ 0) :
    let m := b == 1
    let s := (L.pair i j).slice W w m (!m)
    s.lo = ((L.test W w).V.pairMul i j).map ((L.test W w).lo i j b) ∧
      s.hi = ((L.test W w).V.pairMul i j).map ((L.test W w).hi i j b) := by
  dsimp only
  rw [(h.pair hk).slice_lo, AxisPair.slice_hi, Test.lo, Test.hi, ite_eq_right hb, ite_eq_right hb]
  simp only [beq_iff_eq]
  split
  · exact ⟨(Arr.map_bot _).symm, (h.map_T hk w).symm⟩
  · exact ⟨(h.map_T hk w).symm, (h.map_pack_full hk w).symm⟩

variable [HMat.RegionTheory]

theorem rk_pair (hk : i.1 = j.1) :
    ((L.test W 4).pack.obj i j).rk = 16 := by
  have g := h.pair hk
  rw [pack_obj, ← (g.mul_on 4).src, (g.mul_iso 4).rk_eq, (g.mul_on 4).tgt]
  refine (g.rk_src (g.scalar 4)).trans ?_
  rw [g.cap_base (by norm_num)]
  norm_num

theorem weight (hk : i.1 = j.1) (b : Fin 3) :
    (L.test W 4).weight i j b = if b = 0 then 0 else 8 := by
  have hK : (L.test W 4).K i j = ⊥ := rfl
  rw [Test.weight, Test.lo, Test.hi, hK, T_eq _ _ _ hk]
  split
  · exact sub_self _
  · split
    · rw [Cut.len_bot, sub_zero, (h.pair hk).len_back]
    · rw [(h.pair hk).len_back, Pack.full]
      change ((L.test W 4).pack.obj i j).rk - 8 = 8
      rw [h.rk_pair hk]; norm_num

theorem testing : (L.plot W).Testing W where
  host _ := L.host W _
  size {w} hw := by
    rw [show ((L.plot W).test w).Z = _ from L.host W w]
    exact (rk_scalar h.has (by linarith : 0 ≤ w)).trans (by rw [L.axes_card])
  live := by
    change (L.test W 4).Live
    constructor
    · intro i
      rw [pack_l, rk_axis (h.mem _) (by norm_num)]
      norm_num
    · intro j
      rw [pack_r, rk_axis (h.mem _) (by norm_num)]
      norm_num
  weight σ i b := h.weight (i := i) (j := matchOf σ i) rfl b

end Ready
end Layout
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
