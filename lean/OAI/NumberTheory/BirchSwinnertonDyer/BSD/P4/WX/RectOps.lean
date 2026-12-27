module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RectRep

/-!
# Scalar frame operations on rectangles in windows

Here we conjugate the unit/increase/tensor point formulas at
the frame presentation by the equality of concrete families
computed using physical axes vs local boxes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C)

abbrev physicalRect := C.R.frectBox W.b W.scalarAxes

structure Tile (d : W.I → W.P) (D : W.α → C.R.Rect) : Prop where
  width : W.wideRect d
  eq : D = W.physicalRect d

variable {W}

namespace Tile

variable {d e : W.I → W.P} {D E : W.α → C.R.Rect}
variable (x : Tile W d D) (y : Tile W e E)

include x in
lemma fits : Box.Fits W.b (fun i => (W.scalarAxes i).s) D := by
  rw [x.eq]
  exact C.R.frectFits W.b W.scalarAxes d

abbrev vp : W.vp := C.R.cert.obj x.fits

lemma eq_vp : x.vp = W.rectVP d := by cases x.eq; rfl

abbrev pt (v : Vec x.vp) : Pt W.scalarMat :=
  W.scalarRectPt x.width (v.ap (eqToHom x.eq_vp))

lemma pt_eq (x : Tile W d (W.physicalRect d)) (v : Vec x.vp) :
    x.pt v = W.scalarRectPt x.width v :=
  congrArg (W.scalarRectPt x.width) (Vec.ap_id (v : Vec (W.rectVP d)))

abbrev inc (h : ∀ i, D i ≤ E i) : x.vp ⟶ y.vp :=
  C.R.cert.map x.fits y.fits h

lemma pt_le (h : d ≤ e) (k : ∀ i, D i ≤ E i) (v) :
    x.pt v ≤ y.pt (v.ap (x.inc y k)) := by
  cases x.eq; cases y.eq
  rw [pt_eq, pt_eq]
  exact (C.R.frectPt_le W.b W.scalarAxes x.width y.width h v _).mpr rfl

abbrev unit (h : ∀ i, Box.base ≤ D i) : Vec x.vp :=
  Vec.mk (C.R.cert.unit x.fits h)

lemma pt_unit (x : Tile W (fun _ => W.ref) D) (h : ∀ i, Box.base ≤ D i) :
    W.scalarUnit = x.pt (x.unit h) := by
  cases x.eq; rw [pt_eq]
  exact C.R.unit_frectPt W.b W.scalarAxes

end Tile

abbrev Limb.Apart.scalarPair {L M : W.Limb} (a : L.Apart M)
    (p : Pt L.wx.scalarMat) (q : Pt M.wx.scalarMat) : Pt W.scalarMat :=
  let u := a.scalarStack.pt p q
  u

abbrev Limb.Apart.scalarFork {L M : W.Limb} (a : L.Apart M) (i) :=
  (L.step.scalarSub i).fork (M.step.scalarSub i) (a.scalarDisjoint i)

namespace Tile
variable {L M : W.Limb}
variable {d : L.wx.I → W.P} {e : M.wx.I → W.P} {f : W.I → W.P}
variable {D E F : W.α → C.R.Rect}
variable (x : Tile L.wx d D) (y : Tile M.wx e E) (z : Tile W f F)
variable (a : L.Apart M) (g : ∀ i, (D i).plus (E i) = F i)

abbrev mul : (a.tensorG (.clear _)).obj x.vp y.vp ⟶ z.vp :=
  C.R.cert.mul a.scalarFork x.fits y.fits z.fits (fun i => (g i).le)

lemma pt_mul (v w) :
    a.scalarPair (x.pt v) (y.pt w) =
      z.pt ((Vec.prod (a.tensorG (.clear _)) v w).ap (x.mul y z a g)) := by
  cases x.eq; cases y.eq; cases z.eq
  rw [pt_eq, pt_eq, pt_eq]
  exact C.R.stack_frectPt W.b L.step.scalarSub M.step.scalarSub a.scalarDisjoint
    x.width y.width z.width g v w

end Tile

namespace PlotsRect
section
variable {d e : W.I → W.P} {D E : W.α → C.R.Rect}
variable (h : W.PlotsRect d D) (k : W.PlotsRect e E)

include h in
lemma tile : Tile W d (fun i => (D i).physical) :=
  ⟨h.width,funext (fun i => (h.physical i).symm)⟩

abbrev inc (p : ∀ i, D i ≤ E i) : h.board ⟶ k.board :=
  h.tile.inc k.tile (fun i => Box.physical_mono (p i))

lemma raw_inc (p) (i) : (h.inc k p).raw i = Box.inc C.specs (p i) := rfl

lemma scalarPt_le (p) (v) : h.scalarPt v ≤ k.scalarPt (v.ap (h.inc k p)) :=
  h.tile.pt_le _ ((h.le_iff k).mpr p) _ v

variable (W)

lemma base_phys :
    Box.base ≤ (Box.base : C.R.Rect).physical := (Box.onAxes_base _).ge

abbrev unit : Vec W.plots_base.board :=
  W.plots_base.tile.unit (fun _ => base_phys)

lemma scalarPt_unit : W.plots_base.scalarPt (unit W) = W.scalarUnit :=
  (W.plots_base.tile.pt_unit (fun _ => base_phys)).symm
end

variable {L M : W.Limb}
variable {d : L.wx.I → W.P} {e : M.wx.I → W.P} {f : W.I → W.P}
variable {D E F : W.α → C.R.Rect}
variable (x : L.wx.PlotsRect d D) (y : M.wx.PlotsRect e E) (z : W.PlotsRect f F)
variable (a : L.Apart M) (g : ∀ i, (D i).Glue (E i) (F i))

abbrev pair : (a.tensorG (.clear _)).obj x.board y.board ≅ z.board :=
  C.R.cert.pairIso a.scalarFork x.tile.fits y.tile.fits z.tile.fits (fun i => (g i).physical)

lemma eq_pair :
    x.tile.mul y.tile z.tile a (fun i => (g i).physical.plus_eq) = (x.pair y z a g).hom := by
  refine VP.Hom.ext (fun i => ?_)
  exact congrArg (fun f => f.raw) (C.R.cert.supported.mul_glue
    (a.scalarFork i) (x.tile.fits.on i) (y.tile.fits.on i) (z.tile.fits.on i) (g i).physical)

lemma pair_hom (i) (a' b c) :
    ((x.pair y z a g).hom.raw i).matrix a' (b,c) =
      (z.board.raw i).proj a' ((g i).physical.pair b c) :=
  rfl

lemma scalarPt_pair (v w) :
    a.scalarPair (x.scalarPt v) (y.scalarPt w) =
      z.scalarPt ((Vec.prod (a.tensorG (.clear _)) v w).ap (x.pair y z a g).hom) := by
  rw [← x.eq_pair y z a g]
  exact x.tile.pt_mul ..

end PlotsRect
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
