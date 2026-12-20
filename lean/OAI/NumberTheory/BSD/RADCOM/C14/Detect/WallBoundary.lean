module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.WallTest
public import OAI.NumberTheory.BSD.RADCOM.Mix.Core
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Walls
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API

/-!
# Wall boundaries

* `span`: In marker-only frames, packets for pairwise independent
  steps span when their collective decrement hits or crosses the
  singular boundary.
* `close`: To show a packet intersects an obstacle within a
  given cut, suffice all strictly shallower depths.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect.Step
open Mix Sheet

variable {a : ℕ} {b : Frame a} {Q : HMat ℕ}
variable {T : Tower} {W : Coh}

section Spanning

def wall {E : Curve} (f : Step E) : Wall (Color.E.curve E).dyadic :=
  ⟨f.v, f.g, f.r⟩

theorem wt {E : Curve} (f : Step E) : f.wall.wt = f.dec := by
  simp [Wall.wt, wall, dec, Rat.cast_smul_eq_qsmul]

theorem step {E : Curve} {f : Step E} {s} (fv : f.Valid s) :
    (WallDom.horizontal .E s).Step f.wall :=
  ⟨⟨fv.integral, fv.cols, fv.ne⟩, ⟨_, rfl⟩, Rat.cast_nonneg.mpr fv.pos.le⟩

theorem pd (hq : b.OK Q) (he : b.slots = ∅) : Q.PD b.mark :=
  ⟨by simpa [Frame.axes, Frame.aux, he] using hq.width, hq.pd⟩

theorem on_horizontal (s) : (WallDom.horizontal .E s).On s where
  rat := id
  add := RatReal.add
  neg := RatReal.neg
  step' {A v t} hA hv ht := by
    change A.Width s at hA
    change v.HorizontalRay .E s at hv
    obtain ⟨r,rfl⟩ := ht
    apply hA.add
    rw [Rat.cast_smul_eq_qsmul]
    exact (((HMat.Step.sq hv.integral.coeff).width hv.cols.sq).rat_smul r)
  valid := HMat.Width.on
  cols := QMat.HorizontalRay.cols
  ne := QMat.HorizontalRay.ne

variable [T.Laws] [T.CoreBridge] [W.Coords]
  (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer]
  [BackAPI] [PacketAPI] [LitMult.Arithmetic]

theorem orth_packet (he : b.slots = ∅) {f : Step T.E} (fv : f.Valid b.mark)
    (hf : b.Fits Q f.dec) :
    (W.η.ob (M.obj b Q)).orth (f.packet M b Q) =
      (W.hwalls T.E .E b.mark).im f.wall Q := by
  have hm : f.wall.multiplier T.E .E = f.m :=
    Wall.multiplier_mk T.E .E _ _ _
  rw [packet_eq M fv hf, short, Mix.short, (M.mult_on ..).orth_ker,
    M.mult_marker hf he fv.adm,
    WallRep.im, WallRep.into, wt, W.hwalls_d _ _ _ _ (pd hf.sub he),
    hm, wt, sub_add_cancel]

variable [Coh.HWallsAPI] [WallDetTheory]

public theorem span {ι : Type} [Fintype ι] {h : ι → Step T.E}
    (he : b.slots = ∅) (hq : b.OK Q)
    (hv : ∀ i, (h i).Valid b.mark)
    (hf : ∀ i, b.Fits Q (h i).dec)
    (sep : ∀ i j, i ≠ j → ∃ c : QCol ℕ, (h i).v * c ≠ 0 ∧ (h j).v * c = 0)
    (sing : ¬(Q - ∑ i, (h i).dec).PosDefOn b.mark) :
    (Finset.univ.sup fun i => (h i).packet M b Q) = (M.H b Q).full := by
  refine le_antisymm (Finset.sup_le fun i _ => packet_le ..) ?_
  change (W.η.ob (M.obj b Q)).back.full ≤ _
  rw [← Ob.perp_bot, Ob.perp_le_iff, le_bot_iff]
  have qa := pd hq he
  let l := Finset.univ.toList.map fun i => (h i).wall
  refine (W.hwalls_det T.E .E b.mark).meet_zero
    (on_horizontal _) (A := Q) (l := l) qa.toWidth ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact step (hv i)
  · refine List.pairwise_map.mpr (Finset.univ.nodup_toList.imp ?_)
    intro i j ne
    obtain ⟨c,nz,z⟩ := sep i j ne
    exact Wall.apart_of_column nz z
  · have we : Wall.weight l = ∑ i, (h i).wall.wt := by
      simp [Wall.weight, l, Function.comp_def]
    rw [we, Finset.sum_congr rfl (fun i _ => wt (h i))]
    exact sing
  · rw [W.hwalls_X _ _ _ qa, ← M.obj_marker hq.valid he]
    exact Ob.orth_le ..
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    rw [← orth_packet M he (hv i) (hf i)]
    exact Ob.orth_anti _ (Finset.le_sup (f := fun i => (h i).packet M b Q) (Finset.mem_univ i))

end Spanning

section Limit
open Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable [T.Laws] [W.Zonal]
  (M : Mix T W a) [M.Laws] [M.Action] [M.Energy] [M.Transfer]
  [PacketAPI] [BackAPI]

public theorem close (hq : b.OK Q) {f : Step T.E} (fv : f.Valid b.mark)
    {X Y}
    (h : ∀ r : ℚ, 0 < r → r < f.r →
      ({ f with r } : Step T.E).packet M b Q ⊓ X ≤ Y) :
    f.packet M b Q ⊓ X ≤ Y := by
  let p (r : ℚ) := M.dualPacket b Q f.v f.g r
  let d (r : ℚ) := ((Q - (r : ℝ) • f.v.sq).restr b.mark).detP
  have length (r : ℚ) (hr : 0 < r) : len (p r) = (Q.restr b.mark).det - d r :=
    M.packets.len_dualPacket hq fv.row (Rat.cast_nonneg.mpr hr.le)
  have event : ∀ᶠ r in 𝓝[<] f.r, 0 < r ∧ r < f.r := Ioo_mem_nhdsLT fv.pos
  have lim : Tendsto p (𝓝[<] f.r) (𝓝 (p f.r)) := by
    have cont : Continuous d := by unfold d; fun_prop
    have tend : Tendsto (fun r => d r - d f.r) (𝓝[<] f.r) (𝓝 0) := by
      rw [← sub_self (d f.r)]
      exact cont.continuousWithinAt.tendsto.sub tendsto_const_nhds
    rw [tendsto_iff_dist_tendsto_zero]
    apply tend.congr'
    filter_upwards [event] with r hr
    have le : p r ≤ p f.r :=
      M.dualPacket_mono _ _ _ _ (by exact_mod_cast hr.2.le)
    rw [Cut.dist_eq, d1_of_le le, length r hr.1, length f.r fv.pos,
      sub_sub_sub_cancel_left]
  change p f.r ⊓ X ≤ Y
  exact le_of_tendsto (lim.inf_nhds tendsto_const_nhds)
    (event.mono fun r hr => h r hr.1 hr.2)

end Limit

end OAI.NumberTheory.BSD.RADCOM.C14.Detect.Step
