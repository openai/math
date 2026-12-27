module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works.Inverted

/-!
# Ambient operations on a positive primary letter around a bead

Constant families. We check the unit, coefficient functoriality,
and cutoff relations on ambient sheaves, using the Station.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Bead _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Station WorksCoeff

@[expose] public noncomputable section

variable {C : Context} (W : WX C) (h : W.b.Light) (r : W.I)

abbrev beadPlus (V : Primary) (c : ℝ) (_ : W.α) := Wrd.ins (.plus V) r c

include h

theorem valid_beadPlus (V c) : W.station.Valid (W.beadPlus r V c) :=
  C.model.valid h W.allows (.const ..)

/-- Warrant for pmap. -/
theorem beadPlus_geo (V Y : Primary) (f : Coeff.GeoMap V.obj Y.obj)
    (c : ℝ) :
    W.station.WorksCoeff (W.beadPlus r V c) (W.beadPlus r Y c) (fun _ => f.matrix) :=
  Basic.geo (Wrd.ins (.plus V) r c) (Wrd.ins (.plus Y) r c) r
    (Lin.const ..) f (W.valid_beadPlus h r V c) (W.valid_beadPlus h r Y c)

theorem beadPlus_cutoff (s : Spec) (V : Primary) :
    W.station.WorksCoeff (W.beadPlus r V s.lo) (W.beadPlus r V s.hi) (fun _ => 1) :=
  Ports.cutoff (.plus V) r (fun _ => s.lo) (fun _ => s.hi)
    (fun _ => (Letter.before_plus ..).mpr s.lt.le) (W.valid_beadPlus h r V s.lo)
    (W.valid_beadPlus h r V s.hi)

theorem beadPlus_unit_out (c : ℝ) :
    W.station.WorksCoeff (W.beadPlus r .unit c) (fun _ => 1) (fun _ => 1) :=
  Basic.geo (Wrd.ins (.plus .unit) r c) (1 : Wrd Unit) r
    (Lin.const ..) (.id _) (W.valid_beadPlus h r .unit c)
    (C.model.valid h W.allows (.const ..))

theorem beadPlus_unit_in (c : ℝ) :
    W.station.WorksCoeff (fun _ => 1) (W.beadPlus r .unit c) (fun _ => 1) :=
  Basic.geo (1 : Wrd Unit) (Wrd.ins (.plus .unit) r c) r
    (Lin.const ..) (.id _) (C.model.valid h W.allows (.const ..))
    (W.valid_beadPlus h r .unit c)

omit h in
theorem bead_matcomp {x y z : W.α → Wrd W.I}
    {F : ∀ i, Matrix (y i).ι (x i).ι ℤ} {G : ∀ i, Matrix (z i).ι (y i).ι ℤ}
    (f : W.station.WorksCoeff x y F) (g : W.station.WorksCoeff y z G)
    (H : ∀ i, Matrix (z i).ι (x i).ι ℤ)
    (e : ∀ i, G i * F i = H i) :
    W.station.ofMatrix x y F ≫ W.station.ofMatrix y z G = W.station.ofMatrix x z H :=
  (g.ofMatrix_mul f).symm.trans (congrArg _ (funext e))

/-- Ambient station arrows. Types with `W.XG (.clear _)`. -/
abbrev beadGeo (V Y : Primary) (f : Coeff.GeoMap V.obj Y.obj) (c : ℝ) :
    W.XG (.clear _) (W.beadPlus r V c) ⟶ W.XG (.clear _) (W.beadPlus r Y c) :=
  W.station.ofMatrix (W.beadPlus r V c) (W.beadPlus r Y c) (fun _ => f.matrix)

abbrev beadAsc (s : Spec) (V : Primary) :
    W.XG (.clear _) (W.beadPlus r V s.lo) ⟶ W.XG (.clear _) (W.beadPlus r V s.hi) :=
  W.station.ofMatrix (W.beadPlus r V s.lo) (W.beadPlus r V s.hi) (fun _ => 1)

theorem beadGeo_comp (V Y Z : Primary) (f : Coeff.GeoMap V.obj Y.obj)
    (k : Coeff.GeoMap Y.obj Z.obj) (c) :
    W.beadGeo r V Z (k.comp f) c = W.beadGeo r V Y f c ≫ W.beadGeo r Y Z k c :=
  (W.bead_matcomp (W.beadPlus_geo h r V Y f c) (W.beadPlus_geo h r Y Z k c)
    (fun _ => (k.comp f).matrix) (fun _ => rfl)).symm

theorem beadGeo_id (V c) : W.beadGeo r V V (.id _) c = 𝟙 _ :=
  ofMatrix_one (W.valid_beadPlus h r V c)

theorem beadGeo_add (V Y : Primary) (f k : Coeff.GeoMap V.obj Y.obj) (c) :
    W.beadGeo r V Y (f + k) c = W.beadGeo r V Y f c + W.beadGeo r V Y k c :=
  ofMatrix_add (W.beadPlus_geo h r V Y f c) (W.beadPlus_geo h r V Y k c)

theorem beadGeo_asc (s : Spec) (V Y : Primary) (f : Coeff.GeoMap V.obj Y.obj) :
    W.beadGeo r V Y f s.lo ≫ W.beadAsc r s Y =
      W.beadAsc r s V ≫ W.beadGeo r V Y f s.hi :=
  (W.bead_matcomp (W.beadPlus_geo h r V Y f _) (W.beadPlus_cutoff h r s Y)
    (fun _ => f.matrix) (fun _ => Matrix.one_mul f.matrix)).trans
      (W.bead_matcomp (W.beadPlus_cutoff h r s V) (W.beadPlus_geo h r V Y f _)
        (fun _ => f.matrix) (fun _ => Matrix.mul_one f.matrix)).symm

/-- Removing a unit letter. -/
def beadUnit (c : ℝ) :
    W.XG (.clear _) (W.beadPlus r .unit c) ≅ W.XG (.clear _) (fun _ => 1) where
  hom := W.station.ofMatrix (W.beadPlus r .unit c) (fun _ => 1) (fun _ => 1)
  inv := W.station.ofMatrix (fun _ => 1) (W.beadPlus r .unit c) (fun _ => 1)
  hom_inv_id :=
    (W.bead_matcomp (W.beadPlus_unit_out h r c) (W.beadPlus_unit_in h r c)
      1 (fun _ => Matrix.one_mul 1)).trans
      (ofMatrix_one (W.valid_beadPlus h r .unit c))
  inv_hom_id :=
    (W.bead_matcomp (W.beadPlus_unit_in h r c) (W.beadPlus_unit_out h r c)
      1 (fun _ => Matrix.one_mul 1)).trans
      (ofMatrix_one (S := W.station) (C.model.valid h W.allows (.const ..)))

theorem beadAsc_unit (s : Spec) :
    W.beadAsc r s .unit ≫ (W.beadUnit h r s.hi).hom = (W.beadUnit h r s.lo).hom :=
  W.bead_matcomp (W.beadPlus_cutoff h r s .unit) (W.beadPlus_unit_out h r s.hi)
    (fun _ => 1) (fun _ => Matrix.one_mul 1)

variable (s : Spec) (V : Primary)

abbrev beadCutoffOp (i : W.α) :
    WOp (W.beadPlus r V s.lo i) (W.beadPlus r V s.hi i) :=
  .cutoff (.plus V) r s.lo s.hi

theorem bead_works_cutoff : W.station.Works .glob 0 (W.beadCutoffOp r s V) :=
  W.beadPlus_cutoff h r s V

abbrev beadAscSat :
    Sat (W.XG (.clear _) (W.beadPlus r V s.lo))
      (W.XG (.clear _) (W.beadPlus r V s.hi)) 0 :=
  W.station.evalX 0 (W.beadCutoffOp r s V)

omit h in
theorem beadAscSat_nat : (W.beadAscSat r s V).nat = W.beadAsc r s V := rfl

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
