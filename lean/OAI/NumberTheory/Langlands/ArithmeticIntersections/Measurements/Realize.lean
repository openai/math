module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Realization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.BridgeSend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Coordinates.CoordArray
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ShelfLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WireBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

/-! # Constructing an arithmetic realization -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Arith Filter
open Arith.Bridge
open scoped Ac

variable {I : Type} {c : Clock I} {R : I → Arith} {J : ∀ i, Ribbon (R i).B}
  {S : Arith} {p : Passage c.U R S}

private structure Data (J : ∀ i, Ribbon (R i).B) (p : Passage c.U R S) where
  obj : PureWire c → S.B
  br (X : PureWire c) : Bridge p (fun i => (shelf (J i) X i).obj) (obj X)

namespace Data

variable (d : Data J p)

@[instance_reducible] private def frame : Frame c S.B where
  obj := d.obj
  map X Y m := (d.br X).sendB (d.br Y) (fun i => shelfMap (J i) X Y i (m i))
  mul X Y := ((d.br X).tenB (d.br Y)).sendIsoB (d.br _)
    (fun i => shelfMul (J i) X Y i)
  unit := (oneB p).sendIsoB (d.br _) (fun i => shelfUnit (J i) c i)

private theorem law : d.frame.Law where
  map_congr he := by
    dsimp only [frame]
    exact sendB_congr _ _ (he.mono fun i hi => congrArg _ hi)
  map_off {X Y} h m := by
    dsimp only [frame]
    rw [← sendB_zero (d.br X) (d.br Y)]
    apply sendB_congr
    exact ((Ultrafilter.eventually_not (f := c.U.ultra)).mpr h).mono fun i hi =>
      shelfMap_off _ i hi _
  map_id X := by
    dsimp only [frame]
    rw [← sendB_aid (d.br X)]
    exact sendB_congr _ _ (.of_forall fun i => shelfMap_id _ i X)
  map_seq h _ m n := by
    dsimp only [frame]
    rw [← sendB_seq]
    exact sendB_congr _ _ (h.mono fun i hi => shelfMap_seq _ i hi m n)
  map_add m n := by
    dsimp only [frame]
    rw [← sendB_add]
    exact sendB_congr _ _ (.of_forall fun i => shelfMap_add _ i _ _ _ _)
  mul_nat h k m n := by
    dsimp only [frame, sendIsoB]
    rw [← sendB_tensor, ← sendB_seq, ← sendB_seq]
    exact sendB_congr _ _ ((h.and k).mono fun i hi => shelfMul_nat _ i hi.1 hi.2 m n)
  assoc X Y Z := by
    dsimp only [frame, Frame.move, sendIsoB]
    rw [← sendB_wr _ (d.br Z), ← sendB_wl (d.br X),
      ← sendB_assoc (d.br X) (d.br Y) (d.br Z)]
    simp only [← sendB_seq]
    exact sendB_congr _ _ (.of_forall fun i => shelfMul_assoc _ i X Y Z)
  braid X Y := by
    dsimp only [frame, Frame.move, sendIsoB]
    rw [← sendB_braid (d.br X) (d.br Y)]
    simp only [← sendB_seq]
    exact sendB_congr _ _ (.of_forall fun i => shelfMul_braid _ i X Y)
  lunit X := by
    dsimp only [frame, Frame.move, sendIsoB]
    rw [← sendB_wr _ (d.br X), ← sendB_lunit (d.br X)]
    simp only [← sendB_seq]
    exact sendB_congr _ _ (.of_forall fun i => shelfMul_lunit _ i X)
  runit X := by
    dsimp only [frame, Frame.move, sendIsoB]
    rw [← sendB_wl (d.br X), ← sendB_runit (d.br X)]
    simp only [← sendB_seq]
    exact sendB_congr _ _ (.of_forall fun i => shelfMul_runit _ i X)

private theorem ground (hJ : ∀ i, (J i).Valid) : d.frame.Ground where
  toLaw := d.law
  valid := d.law.generic.valid fun X =>
    tendsto_nhds_unique (d.br X).tendsto_rank (X.tendsto_mass.congr fun i =>
      ((Coordinates.standard J X).rank hJ i).symm)
  neutral X := (d.br X).neutral (.of_forall ((Coordinates.standard J X).neutral hJ))

private theorem realization (hJ : ∀ i, (J i).Valid) :
    Nonempty (d.frame.Realization J p) := by
  have get (X) (a : Coordinates J X) :
      ∃ b : Bridge p (fun i => (a i).obj) (d.obj X),
        b.sendB (d.br X) (fun i => (a.toShelf i).hom) = aid _ :=
    (d.br X).adjustB (p.bridge (a.ui hJ)) _
  choose br h using get
  refine ⟨{
    bridge := br _
    map a b _ _ hf := sendB_compare _ _ _ _ (h _ a) (h _ b) hf.toShelf
    unit a _ hf := sendB_compare _ _ _ _ ((oneB p).sendB_aid) (h _ a) hf.toShelf
    mul := ?_
  }⟩
  intro X Y a b t f hf
  have e := sendB_tensor (br X a) (br Y b) (d.br X) (d.br Y)
    (fun i => (a.toShelf i).hom) (fun i => (b.toShelf i).hom)
  rw [h, h, tMap_aid] at e
  exact sendB_compare _ _ _ _ e (h _ t) hf.toShelf

end Data

public theorem realize (hJ : ∀ i, (J i).Valid) (p : Passage c.U R S) :
    ∃ F : Frame c S.B, F.Ground ∧ Nonempty (F.Realization J p) :=
  let u (X) := (Coordinates.standard J X).ui hJ
  let d : Data J p := ⟨fun X => (p.lim (u X)).inB, fun X => p.bridge (u X)⟩
  ⟨_, d.ground hJ, d.realization hJ⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
