module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Comet
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Adrift
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.CarrierAPI
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.Affine

/-! # Comet gyre, given descent and normal data -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open _root_.CategoryTheory AG Space

namespace AG

variable {k : Type} [Field k] {X : Space k}

lemma Pennon.bproper [ChowBM k] [Biv (Space k)] [Orientation k] [GrassChowAPI k] {M : QC X} (h : M.IsBundle) :
    BProper (π M) := by
  let b : Bund X := ⟨M,h⟩
  rw [← toProj_π b]
  exact (BProper.iso _).comp (grass_proper b.dual.property _)

end AG

namespace LatticeModifications.Wall.Shape.Center

open Langlands

variable {R : Roster} {S : Shape R} [Grass.API]
  (c : S.Center)

abbrev comY := c.a.gyre R.p R.k
abbrev comf := c.a.passage R.p R.k

abbrev comE := pb c.comf c.incision
abbrev comj := pb.fst c.comf c.incision
abbrev comp_tile := pb.snd c.comf c.incision

abbrev comd := c.a.galeStamp R.p R.k

lemma comsq : IsPullback c.comj c.comp_tile c.comf c.incision :=
  pb.isPullback ..

lemma comE_local : PerfectLocal R.p c.comE :=
  have := c.a.gyre_local R.p R.k
  inferInstanceAs (PerfectLocal R.p (pb c.comf c.incision))

lemma com_range : Set.range (ptMap c.comj) = c.comd.sec.zeroSet := by
  exact c.comsq.range_ptMap.trans (c.a.gale_zeroSet R.p R.k).symm

variable [ChowBM R.k] [Biv (Space R.k)]

lemma comf_proper [Orientation R.k] [GrassChowAPI R.k] [ChowModelAPI R.k] : BProper c.comf :=
  have := c.a.bearings_zariski R.p R.k
  (((c.a.needle_closed R.p R.k).bproper).comp
    (ChowModelAPI.proj_equiv R.p _).proper).comp
      (Pennon.bproper (c.a.sextant_bundle R.p R.k))

variable [Orientation R.k]

abbrev HasGyre :=
  RisingSquare c.comj c.comp_tile c.comf c.incision c.comd.L.dual c.ridge c.a.dim

def cometGyre [CarrierAPI R.k] (h : c.HasGyre) : c.Comet where
  Y := c.comY
  E := c.comE
  f := c.comf
  j := c.comj
  p := c.comp_tile
  sq := c.comsq
  d := c.comd
  carries := c.com_range ▸ ((c.a.tile_closed R.p R.k).base c.comsq.flip).carries
  range := c.com_range
  rise := h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
