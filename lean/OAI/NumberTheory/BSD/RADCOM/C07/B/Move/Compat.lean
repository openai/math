module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Ops
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FunctorsLinear
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.StrongLinear
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Functor

/-!
# Transport of vertical markers: validity and compatibility

These assertions live already at the level of RF and vertical slot
pencils (no horizontal extension needed). The two operations both
consist of pushing all the data along compatible exact functors,
so in particular preserve column detection.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseV.Move

open Sheet

variable {T : Tower} {h : Color} {W U : Coh} [W.Coords] [U.Coords]
  {P : GoodSet} [W.RRegular P] [U.RRegular P] {G : QGroup}
  {y : Finset ℕ} {c c' K : ℝ}

/-- RF and generic functors acting compatibly on vertical data. -/
structure Across (F : (W.R P).Map (U.R P)) (L : W.G.Map U.G) [L.PP]
    (v : VMark T h W P) (u : VMark T h U P) : Prop where
  gv_ob (i X) : (U.gv P i).ob (F.ob X) = L.ob ((W.gv P i).ob X)
  gv_arr (i f) : (U.gv P i).arr (F.arr f) = L.arr ((W.gv P i).arr f)
  pen : u.V = v.V.push F
  ob (A) : u.q.X A = F.ob (v.q.X A)
  d (p A) : u.q.d p A = F.arr (v.q.d p A)
  axes (A i B w g b) : u.q.axes A i B w g b = L.cut (v.q.axes A i B w g b)

section
variable {A : HMat ℕ} {i : ℕ}

variable {v : VMark T h W P} (hv : v.Valid y c K)
include hv

lemma vertical_obj (ha : A.DP y) (B w) :
    (v.vertical B w).gen.obj A = v.q.gS A B w :=
  congrArg ((W.gv P (.slot B w)).ob) (hv.obj ha)

lemma axes_le (ha : A.DP y) (hi : i ∈ y) (B w g b) :
    v.q.axes A i B w g b ≤ (v.q.gS A B w).full :=
  hv.full.le ha.wallPD.valid (.axis hi) B w g b

end

namespace Across
variable {F : (W.R P).Map (U.R P)} {L : W.G.Map U.G} [L.PP]

section

variable {v : VMark T h W P} {u : VMark T h U P}
  (a : Across F L v u)
include a

lemma vertical (B w) :
    (u.vertical B w).gen = (v.vertical B w).gen.push L := by
  unfold VMark.vertical
  rw [a.pen]
  exact Pen.ext rfl rfl (fun A => a.gv_ob (.slot B w) (v.V.obj A))
    (fun A A' s => a.gv_arr (.slot B w) (v.V.map A A' s))

lemma valid [T.Laws] [F.Total] [F.PP] [F.Linear KB] [L.Total]
    (hv : v.Valid y c K) (full : u.q.Full y c' K) :
    u.Valid y c' K where
  full := full
  pd := a.pen.symm ▸ hv.pd.pushT F
  obj ha := by rw [a.pen, Pen.push_obj, hv.obj ha, a.ob]
  map_packet ha ha' hs hi B w g b := by
    have := axes_le hv ha hi B w g b
    have := vertical_obj hv ha B w
    rwₒ [a.vertical, a.axes, a.axes, Pen.push_map, ← L.cut_map]
    exact L.cut_mono (hv.map_packet ha ha' hs hi ..)
  detect_packet ha hi hr hp hb B w g := by
    rw [a.vertical, show u.yKer B w _ g _ =
      (fun A => L.cut (v.yKer B w _ g _ A)) from funext (fun _ => a.axes ..)]
    refine (hv.detect_packet ha hi hr hp hb B w g).push L (by wt) (by wt) ?_
    have ha' := ha.step hi hr.le
    rw [vertical_obj hv ha']
    exact axes_le hv ha' hi ..

end

attribute [local wt] src_proj tgt_proj

lemma masks [L.Total] {v : PhaseV T W P G} {u : PhaseV T U P G}
    (a : Across F L v.toVMark u.toVMark) (hv : v.Valid y c K) (hm : v.Masks y)
    (proj : ∀ A B w m, u.proj A B w m = L.arr (v.proj A B w m))
    (phase : ∀ ⦃A : HMat ℕ⦄, A.DP y → (u.phase A).Valid) :
    u.Masks y where
  phase ha := phase ha
  proj_packet {A} ha B w {m} hm' {i} hi g b := by
    have := axes_le hv ha hi B w g b
    rwₒ [proj, a.axes, ← L.cut_map]
    exact L.cut_mono (hm.proj_packet ha B w hm' hi g b)
  proj_map {A A' s} ha ha' hs B w {m} hm' := by
    have := vertical_obj hv ha B w
    have := vertical_obj hv ha' B w
    rwₒ [a.vertical, Pen.push_map, proj, proj, ← L.arr_comp, ← L.arr_comp,
      hm.proj_map ha ha' hs B w hm']
  proj_wall {A i r} ha hi hr hr' B w {m} hm' := by
    intro p
    dsimp only
    have wall := hv.full.wall.laws.on ha.wallPD.valid ((PacketRow.axis hi).step 0 hr hr')
    have : (W.gv P (.slot B w)).arr (v.q.d p A) :ₒ v.q.gS A B w ⟶ v.q.gS (A+p.wt) B w :=
      (W.gv ..).arr_on wall
    rw [a.d, a.gv_arr, proj, proj,
      ← L.arr_compT (this.tgt.trans (src_proj ..).symm),
      ← L.arr_compT ((tgt_proj ..).trans this.src.symm)]
    exact congrArg L.arr (hm.proj_wall ha hi hr hr' B w hm')

end Across

lemma across_right (v : VMark T h W P) (N : W.N.Ob) :
    Across ((W.ract P).right N) (W.νη.ob N).tensorRight v (v.right N) where
  gv_ob i X := W.ob_gv_star P i X N
  gv_arr i f :=
    (W.arr_gv_star P i f N.id).trans
      (congrArg _ (W.νη.arr_idT N))
  pen := rfl
  ob _ := rfl
  d _ _ := rfl
  axes _ _ _ _ _ _ := rfl

lemma across_push [RFTransport] (v : VMark T h W P) (f : W.Strong U) [f.Coords] :
    Across (f.rf P) f.g v (v.push f) where
  gv_ob := f.ob_gv_rf P
  gv_arr := f.arr_gv_rf P
  pen := rfl
  ob _ := rfl
  d _ _ := rfl
  axes _ _ _ _ _ _ := rfl

section
variable [T.Laws] [PacketRF.Transport] {v : VMark T h W P}

lemma valid_right (hv : v.Valid y c K) (N : W.N.Ob) :
    (v.right N).Valid y (c * N.rk) K :=
  (across_right v N).valid hv (hv.full.right N)

lemma valid_push [RFTransport] (hv : v.Valid y c K) (f : W.Strong U) [f.Coords] :
    (v.push f).Valid y c K :=
  (across_push v f).valid hv (hv.full.map f)

end

variable [PhaseRF.MoveTheory] {v : PhaseV T W P G}

lemma masks_right (hm : v.Masks y) (hv : v.Valid y c K) {N : W.N.Ob} (hN : 0 < N.rk) :
    (v.right N).Masks y := by
  refine (across_right v.toVMark N).masks hv hm (by intros; rfl) ?_
  intro A ha
  rw [right_phase]
  exact (hm.phase ha).right N.property ((W.r_widen N).symm ▸ hN)

lemma masks_push [RFTransport] (hm : v.Masks y) (hv : v.Valid y c K)
    (f : W.Strong U) [f.Coords] :
    (v.push f).Masks y := by
  refine (across_push v.toVMark f).masks hv hm (by intros; rfl) ?_
  intro A ha
  rw [push_phase]
  exact (hm.phase ha).push f

end OAI.NumberTheory.BSD.RADCOM.PhaseV.Move
