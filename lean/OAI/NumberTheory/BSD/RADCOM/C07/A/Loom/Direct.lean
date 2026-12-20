module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Shuttle
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Narrow
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.DBTransfer
import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.AxisMap
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Cylinder

/-!
# Mixed directness

The third (auxiliary) axis is another unary horizontal thread in the
same stage. The triple uses vertical tensor (auxiliary tensor original).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Set

open Single

private theorem db_transfer {Λ L M : Type*} [Infinite Λ]
    [Lattice L] [SupSet L] [InfSet L] [Lattice M] [SupSet M] [InfSet M]
    {F : Frame Λ L} {G : Frame Λ M} {B : Box} {r r' m a c f k}
    (t : F.Transfer G B r r' m a c f k)
    (db : F.DB B r m a c) :
    G.DB B r' (k*m) a c :=
  Frame.Pull.db (f := f) (k := k)
    { src := t.reg
      tgt := t.regular
      root := le_rfl
      mult := rfl
      nonneg := t.scale.nonneg
      mapsTo := fun _ h => t.scale.mem h
      mono := t.scale.toLatMapOn.mono
      coscale := t.scale.monoScaleOn.coscale
      box_le := fun _ hA => (t.carries.box hA).ge
      y_le := fun _ _ => (t.carries.y ..).ge
      z_le := fun _ _ => (t.carries.z ..).ge }
    db

variable {W : Coh} [W.Here] [W.TorComplete] {Ps : GoodSet}
  {s : CombStage W Ps} {Λ : Type*} {v : Warp W Λ} {a j c : ℝ}

private theorem auxiliary [Infinite Λ] {D : Cell} {ε}
    {J Z : Weft s Λ} (warp : v.Good Ps a) (hj : J.Good j) (hz : Z.Good c)
    (db : (v.frame J).DB v.B s.q (v.mass s J.obj) a j)
    (axes : J.Axes Z j c)
    (pos : 0 < W.r J.obj)
    (band : j ∈ Icc (D.nuLo * a) (D.nuHi * a))
    (small : Prism.Small ε)
    (hD : D.box ≤ v.B) (h : 0 < D.h) (n : Narrow D a ε) :
    (v.frame Z).Estimate s.q (v.mass s Z.obj) a c ε D := by
  -- Extend mixed frames by the other horizontal thread.
  have TJ := warp.transfer_right hj hz.bundle
  obtain ⟨_,TZ⟩ := warp.transfer_left hz hj.bundle
  -- Relative versions of the horizontal pair via scale map to the cell.
  have fc : CompatibleFans ⊥ (s.hi (J.obj * Z.obj)) j c
      (J.right Z.obj).pkt (Z.left J.obj).pkt :=
    CompatibleFans.of_cylinder hj.fan hz.fan
      (s.scale_right hj.bundle hz.bundle).toLatMapOn
      (s.scale_left hj.bundle hz.bundle).toLatMapOn (fun _ _ => rfl) (fun _ _ => rfl)
  have xy : v.cut D.box ≤ v.cut D.floor :=
    (warp.basic .gen).anti D.floor_le hD
  have lift := s.scale_cell (warp.host _) xy (hj.bundle.mul hz.bundle)
  apply TZ.pull_estimate pos hD
  refine TZ.regular.estimate hD band small (TJ.regular.cell_fans hD)
    (fc.map lift.toLatMapOn (fun _ _ => inf_comm ..) (fun _ _ => inf_comm ..))
    ?_ ?_
  · exact TJ.regular.budget (db_transfer TJ db) hD small n h band
  · exact AxisDirect.map lift fc.left.mem fc.right.mem
      (fun _ _ => inf_comm ..) (fun _ _ => inf_comm ..) axes

theorem Weaves.direct [Infinite Λ] {z : ℝ → Weft s Λ}
    (w : Weaves v z a) (rc : RatReal c) (hc : 0 < c) :
    (v.frame (z c)).Direct v.B s.q (v.mass s (z c).obj) a c := by
  have hz := w.shuttle.good rc hc
  have f := w.good.regular hz
  refine f.direct_of_narrow ?_
  intro ε small D hD h n
  obtain ⟨j,l,hj⟩ := exists_rat_btwn
    (mul_lt_mul_of_pos_right D.nuLo_lt_nuHi f.a_pos)
  have rj : RatReal ↑j := ⟨j,rfl⟩
  have pj := (mul_pos D.nuLo_pos f.a_pos).trans l
  exact auxiliary w.good (w.shuttle.good rj pj) hz (w.db rj pj)
    (w.shuttle.axes rj pj rc hc) ((w.shuttle.rank rj pj).symm ▸ pj)
    ⟨l.le,hj.le⟩ small hD h n

end OAI.NumberTheory.BSD.RADCOM.Cones
