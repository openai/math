module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Wake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Pupil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.PierDiagram

/-!
# The antenna

Common apertures for the two years. Calibrated horizontal comparison of
lights, respecting both page and raw readings. `AntennaLaw` is the seam
asserting successful comparison when both apertures open.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}
    {F : Face} {L : Layout S}
    {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D}

variable {σ : Type} {d : σ → ℕ}

structure Antenna (H : Flight z w b g) (a : Aperture z F d) (a' : Aperture w F d) where
  agreement : a.stencil = a'.stencil
  stamp : Folio H.helm a.stamp a'.stamp
  reel (t) : Folio H.helm (a.reel.packet t) (a'.reel.packet t)
  tick {t u} (k : t ⟶ u) : (reel t).Trades (reel u)
    ((a.reel.map k).tape (fun _ => ())) ((a'.reel.map k).tape (fun _ => ()))

namespace Antenna

variable {a : Aperture z F d} {a' : Aperture w F d}
    (r : Antenna H a a') (W : Wake H A B η)

@[instance_reducible] def box (v) (X : x.Spool) (X' : y.Spool)
    (p : Palm H.helm X.1 X'.1) (t) :
    Folio H.helm (a.box v X t) (a'.box (W.echo v) X' t) :=
  (r.stamp.mul (W.bud v X X' p).box).mul (r.reel t)

/-- Unprocessed page wires. -/
abbrev page (v) (t) :=
  (r.box W v (tUnit _) (tUnit _) H.helm.unit t).wire

/-- Calibration on a page. -/
abbrev Certified (v t) (e : Cover g (a.page v t) (a'.page (W.echo v) t)) :=
  H.Cert (r.page W v t) e

variable [Fintype σ]

include r in
theorem sees (v t) : a.Sees v t ↔ a'.Sees (W.echo v) t := by
  unfold Aperture.Sees Aperture.label
  rw [r.agreement]
  rfl

theorem exists_cert [CertLaw] (o : a.Opens A) (o' : a'.Opens B) {v t} (ht : a.Sees v t) :
    ∃ e, r.Certified W v t e :=
  H.exists_cert _ (o.short (tUnit _) ht).wind
    (o'.short (tUnit _) ((r.sees W v t).mp ht)).wind

variable [Db.Law] (m : S.Move)

/-- Tick value of a lamp comparison. -/
abbrev glider
    (i : (g.pour.post (shape ℚ d)).comp (a.lamp A m) ⟶ (a'.lamp B m).comp η)
    (t : Line ℚ d) (Y : A.D.Obj) :
    g.pour.ob ((a.snapshot A m t).obj Y) ⟶
      (a'.snapshot B m t).obj (η.ob Y) :=
  atV (atV i Y) (corner d t.level)

/-- Composite horizontal arrow to a given matched cell. -/
def reach
    (i : (g.pour.post (shape ℚ d)).comp (a.lamp A m) ⟶ (a'.lamp B m).comp η)
    (t : Line ℚ d) (v) {X X'} (c : Cover g X X') :
    g.pour.ob ((a.snapshot A m t).obj (A.cell v X)) ⟶
      (a'.snapshot B m t).obj (B.cell (W.echo v) X') :=
  glider m i t (A.cell v X) ≫ (a'.snapshot B m t).map (W.start v c)

structure Tuned (tag : Brand (Enh A.D (cat ℚ d y.C))) : Prop where
  fits : tag.Fits ((g.pour.post (shape ℚ d)).comp (a.lamp A m)) ((a'.lamp B m).comp η)
  ink (v) {X X'} (c : Cover g X X') {t e} : a.Sees v t → r.Certified W v t e →
    g.pour.h.map (a.ink A m v X t) ≫ reach W m fits.iso.hom t v c =
      (c.zip e).step.hom ≫ a'.ink B m (W.echo v) X' t
  raw (v) {X X'} {c : Cover g X X'} {p} {t} : a.Sees v t → H.Cert p c →
    H.Glints (a.pupil A m ⟨v, X⟩ t) (a'.pupil B m ⟨W.echo v, X'⟩ t)
      (r.box W v X X' p t).wire (reach W m fits.iso.hom t v c)

def tag := Classical.epsilon (r.Tuned W m)

@[instance_reducible] def leg : Hall.Leg W.pier (g.inlet.raise (shape ℚ d)) :=
  ⟨a.lamp A m, a'.lamp B m, r.tag W m⟩

abbrev Ready := r.Tuned W m (r.tag W m)

theorem ready (h : ∃ t, r.Tuned W m t) : r.Ready W m :=
  Classical.epsilon_spec h

variable {r W m}
theorem Ready.leg_fits (h : r.Ready W m) :
    (r.leg W m).Fits := h.fits

variable (r W m)

abbrev view (t : Line ℚ d) : Hall.Leg W.pier g.inlet :=
  (g.inlet.viewAt (corner d t.level)).comp (r.leg W m)

omit [Serre.Available] [Fintype σ] [Db.Law] in
private theorem view_map {M : Metal} {C : DGCat.{0}} (F : Enh C (cat ℚ d M.C))
    (t) {X Y : C.Obj} (f : X ⟶ Y) :
    ((vert M.C (corner d t)).enh.comp F).h.map f =
      atV (F.h.map f) (corner d t) := by
  rw [DGCat.Obj.comp_h_map, Strict.enh_h_map]
  rfl

theorem a_map (t : Line ℚ d) {X Y : A.D.Obj} (f : X ⟶ Y) :
    (r.view W m t).a.h.map f = (a.snapshot A m t).map f :=
  view_map (M := x.metal) (a.lamp A m) t.level f

theorem o_map (t : Line ℚ d) {X Y : B.D.Obj} (f : X ⟶ Y) :
    (r.view W m t).o.h.map f = (a'.snapshot B m t).map f :=
  view_map (M := y.metal) (a'.lamp B m) t.level f

variable {r W m}

open Brand

omit [Serre.Available] [Fintype σ] [Db.Law] in
private theorem vert_hom {K : DG.Shape} {C : DGCat.{0}} (i : K.Obj)
    {x y : Diag K C} (e : x ≅ y) :
    (vertexIso i e).hom = atV e.hom i := rfl

theorem view_tag (t : Line ℚ d) (Y : A.D.Obj) :
    vertex Y (r.view W m t).tag =
      vertex (corner d t.level) (vertex Y (r.tag W m)) := by
  dsimp only [view, leg, Hall.Pier.viewAt, Hall.Leg.comp]
  erw [map_one, one_mul, vertex_post]
  exact push_vert _ _

theorem Ready.view_fits (h : r.Ready W m) (t) : (r.view W m t).Fits :=
  (Hall.Leg.fits_viewAt ..).comp h.leg_fits

theorem Ready.view_hom (h : r.Ready W m) (t) (Y : A.D.Obj) :
    atV (Fits.iso (h.view_fits t)).hom Y = glider m h.fits.iso.hom t Y := by
  have e : sig (vertexIso Y (Fits.iso (h.view_fits t))) =
      sig (vertexIso (corner d t.level) (vertexIso Y h.fits.iso)) := by
    rw [sig_vertex, sig_vertex, sig_vertex, h.fits.sig_iso,
      Fits.sig_iso (h.view_fits t), view_tag]
  have k := congrArg Iso.hom (injective e)
  rw [vert_hom, vert_hom, vert_hom] at k
  exact k

end Antenna

/-- Antenna seam. -/
class AntennaLaw : Prop where
  holds {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    [Db.Law] [S.Pulls] [U.CI] [V.CI]
    {x : Brine K S U} {y : Brine K S V}
    {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
    {H : Flight z w b g}
    {F : Face} {L : Layout S}
    {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D}
    (W : Wake H A B η)
    {σ : Type} [Fintype σ] {d : σ → ℕ} {a : Aperture z F d} {a' : Aperture w F d}
    (r : Antenna H a a') {m} :
    a.Opens A → a'.Opens B → Bay L m → r.Ready W m

theorem Antenna.tune [AntennaLaw] [Db.Law] [S.Pulls] [U.CI] [V.CI] [Fintype σ]
    {a : Aperture z F d} {a' : Aperture w F d}
    (r : Antenna H a a') (W : Wake H A B η) {m} :
    a.Opens A → a'.Opens B → Bay L m → r.Ready W m :=
  AntennaLaw.holds W r

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
