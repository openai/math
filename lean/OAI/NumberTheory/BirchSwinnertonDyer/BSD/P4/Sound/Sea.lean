module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SoundPlay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatTowerLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Gauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red

/-!
# The adic realization on depth over lattices

At each finite precision the entries are specialized by reduction of
the integral disc realization. The denominator estimate controls
specialized ranks. Thus generic tape evaluation applies; in particular,
outgoing pins compute honest coordinates with no mesh errors.
We may then also pass to the adic limit.

`latTower`, `sea`.
-/

public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Sound
open P3.Vol SharedCat Depth
open SharedCat.Adic (FlatTower Red)

variable (P : Probe.{u}) [P.Saturated] (p : Nat.Primes)

abbrev LatDepth := ICat (Lat.tameSys P) .H

variable {P}

lemma integral_entry {X Y : LatDepth P} (f : X ⟶ Y) i j : (f i j).Integral :=
  let ⟨_,h⟩ := f.rbound
  h.int () i j

abbrev salt (n : ℕᵒᵖ) (X : Lat P) := Red (p.val ^ n.unop) X.disc

abbrev saltEntry (n : ℕᵒᵖ) {X Y : LatDepth P} (f : X ⟶ Y) :
    Mat (X.seq.map (salt p n)) (Y.seq.map (salt p n)) :=
  .of (fun i j => Red.map _ ((f i j).disc (integral_entry f i j)))

abbrev brine (X : LatDepth P) : ℕᵒᵖ ⥤ P.RAb :=
  tapeFamily X.toShape (fun i => Adic.tower p.val (X.obj i).disc)

variable (P) in
structure Spray where
  functor : LatDepth P ⥤ ℕᵒᵖ ⥤ P.RAb
  add : functor.Additive
  iso (X) : brine p X ≅ functor.obj X
  plays {X Y} (f : X ⟶ Y) (n) :
    Plays (saltEntry p n f) ((iso X).hom.app n ≫ (functor.map f).app n ≫ (iso Y).inv.app n)

namespace Spray

omit [P.Saturated] in
private lemma tf (X : Lat P) : Adic.TF p.val X.disc := by
  exact X.tf_disc _ p.prop.pos

lemma flat_brine (X : LatDepth P) : FlatTower p.val (brine p X) :=
  flat_tapeFamily _ _ (fun _ => (tf p _).flatTower)

variable {p} (s : Spray P p)

lemma flat (X : LatDepth P) : FlatTower p.val (s.functor.obj X) :=
  (flat_brine p X).of_iso (s.iso X).symm

/-- Realize a singleton sequence. -/
def solo (X : LatDepth P) [Subsingleton X.ι] (i : X.ι) :
    Adic.tower p.val (X.obj i).disc ≅ s.functor.obj X :=
  (NatIso.ofComponents (G := brine p X) (fun n => lonely (X.seq.map (salt p n)) i)
    (by
      intro m n f
      exact (pin_scale (S := X.toShape) (fun j => (Adic.tower p.val (X.obj j).disc).map f) i).symm)) ≪≫
    s.iso X

lemma solo_hom (X : LatDepth P) [Subsingleton X.ι] (i : X.ι) (n) :
    (s.solo X i).hom.app n =
      inPin (X.seq.map (salt p n)) i ≫ (s.iso X).hom.app n := by rfl

lemma solo_inv (X : LatDepth P) [Subsingleton X.ι] (i : X.ι) (n) :
    (s.solo X i).inv.app n =
      (s.iso X).inv.app n ≫ outPin (X.seq.map (salt p n)) i := by rfl

lemma solo_natural {X Y : LatDepth P} [Subsingleton X.ι] [Subsingleton Y.ι]
    (f : X ⟶ Y) (i : Y.ι) (j : X.ι) (n : ℕᵒᵖ) :
    Red.map _ ((f i j).disc (integral_entry f i j)) ≫ (s.solo Y i).hom.app n =
      (s.solo X j).hom.app n ≫ (s.functor.map f).app n := by
  erw [← cancel_mono ((s.solo Y i).inv.app n),
    Category.assoc, Iso.hom_inv_id_app, Category.comp_id, solo_inv, solo_hom]
  simpa only [Category.assoc] using! ((s.plays f n).entry i j).symm

end Spray

private lemma rankReduction (N : ℕ) (h : 0 < N) {X Y : Lat P}
    (f : X ⟶ Y) (a : f.Integral) :
    erk (Red.map N (f.disc a)) ≤ ENNReal.ofReal (f.rank * Real.log N) := by
  exact Lat.Hom.erk_red_map_le f a N h

variable (P)

private abbrev saltGauge (n : ℕᵒᵖ) : Gauge (Lat P) P.RAb where
  domain := Lat.integralAddSubgroup
  id_mem := Lat.integral_id
  comp_mem := Lat.Hom.Integral.comp
  obj := salt p n
  map f h := Red.map _ (f.disc h)
  map_id X := by rw [Lat.id_disc, Red.map_id]
  map_add a b := by rw [Lat.add_disc a b, Red.map_add]
  map_comp a b := by rw [Lat.comp_disc a b, Red.map_comp]
  rank := by
    refine ⟨Real.log (p.val ^ n.unop : ℕ), ?_⟩
    intro X Y f h
    rw [mul_comm]
    exact rankReduction _ (pow_pos p.prop.pos _) f h

private lemma covers (n : ℕᵒᵖ) :
    (saltGauge P p n).Covers (Lat.tameSys P).integral .H :=
  fun _ _ f => integral_entry f

private abbrev wash : ℕᵒᵖ ⥤ LatDepth P ⥤ P.RAb where
  obj n := (saltGauge P p n).hear (covers ..)
  map {m n} u :=
    Gauge.scaleTrans (saltGauge P p m) (covers ..)
      (saltGauge P p n) (covers ..)
      (fun X => (Adic.tower p.val X.disc).map u)
      (fun _ _ _ => Red.map_restrict _ (pow_dvd_pow _ (leOfHom u.unop)))
  map_id n := by
    refine NatTrans.ext (funext fun X => ?_)
    exact (brine p X).map_id n
  map_comp u v := by
    refine NatTrans.ext (funext fun X => ?_)
    exact (brine p X).map_comp u v

opaque spray : Spray P p := {
  functor := (wash P p).flip
  add := by
    constructor
    intro X Y f g
    refine NatTrans.ext (funext fun n => ?_)
    exact ((saltGauge P p n).hear (covers ..)).map_add
  iso _ := Iso.refl _
  plays f n := by
    erw [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, NatTrans.id_app,
      Category.id_comp, Category.comp_id]
    exact (saltGauge P p n).plays (covers ..) f
}

/-- The tower of finite precision integral realizations. -/
abbrev latTower : LatDepth P ⥤ ℕᵒᵖ ⥤ P.RAb := (spray P p).functor

instance : (latTower P p).Additive := (spray P p).add

lemma flat_latTower (X : LatDepth P) : FlatTower p.val ((latTower P p).obj X) :=
  (spray P p).flat X

/-- The adic realization of an integral lattice stream. -/
abbrev sea : LatDepth P ⥤ P.RAb := latTower P p ⋙ lim

instance : (sea P p).Additive := by
  let : (lim : (ℕᵒᵖ ⥤ P.RAb) ⥤ P.RAb).Additive :=
    Functor.additive_of_preserves_binary_products _
  unfold sea
  infer_instance

lemma tf_sea (X : LatDepth P) : Adic.TF p.val ((sea P p).obj X) :=
  (flat_latTower P p X).tf

lemma complete_sea (X : LatDepth P) : Adic.Complete p.val ((sea P p).obj X) :=
  (flat_latTower P p X).complete

variable {P}

def seaSolo (X : LatDepth P) [Subsingleton X.ι] (i : X.ι) :
    Adic.Hat p.val (X.obj i).disc ≅ (sea P p).obj X :=
  lim.mapIso ((spray P p).solo X i)

@[reassoc] lemma seaSolo_π (X : LatDepth P) [Subsingleton X.ι] (i : X.ι) (n : ℕᵒᵖ) :
    (seaSolo p X i).hom ≫ limit.π ((latTower P p).obj X) n =
      Adic.Hat.π p.val (X.obj i).disc n.unop ≫ ((spray P p).solo X i).hom.app n :=
  limMap_π _ _

lemma seaSolo_natural {X Y : LatDepth P} [Subsingleton X.ι] [Subsingleton Y.ι]
    (f : X ⟶ Y) (i : Y.ι) (j : X.ι) :
    Adic.Hat.map p.val ((f i j).disc (integral_entry f i j)) ≫ (seaSolo p Y i).hom =
      (seaSolo p X j).hom ≫ (sea P p).map f := by
  refine limit.hom_ext (F := (latTower P p).obj Y) (fun n => ?_)
  change (_ ≫ _) ≫ _ = (_ ≫ lim.map ((latTower P p).map f)) ≫ _
  erw [Category.assoc, seaSolo_π, Adic.Hat.map_π_assoc,
    (spray P p).solo_natural f i j n, Category.assoc (seaSolo p X j).hom, limMap_π, seaSolo_π_assoc]

end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
