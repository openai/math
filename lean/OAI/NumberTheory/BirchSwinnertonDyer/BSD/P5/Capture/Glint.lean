module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Solo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Plate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture.Plane.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Iso

/-!
# Matching a unary ribbon to the arithmetic Betti readings

These readings in arithmetic panes have exactly the sensed images,
and translate to the ribbon Betti
measurements at the cost of a scalar comparison (`glint`) good
even on heavy budgets.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture

open P4 P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
attribute [local irreducible] Γ Γmap

variable {C : Context}

@[expose] def start (C : Context) (a : FieldPole) := -a far - C.R.b

namespace Solo

variable {X : Ribbon} (h : Solo C X)

abbrev glass (C : Context) (X : Ribbon) (a : FieldPole) (k : ℝ) :=
  (C.R.arch X.star.root (start C a) (k - C.R.b)).raw

private abbrev plane : Plane C where
  α := Unit
  b := ⟨0,0⟩
  X _ := X
  solo _ := h
  ctrl := Ribbon.Ctrl.const _ h.valid
  support _ := C.model.pool X.star.root
  pool _ := subset_rfl

private abbrev ray (a : FieldPole) (k : ℝ) : h.plane.Ray := ⟨Ctrl.const _ a,Ctrl.const _ k⟩

def glint (a : FieldPole) (k : ℝ) : Capstone.band C X a k ≅ glass C X a k :=
  (VP.eval ()).mapIso (h.ray a k).angle

lemma over (a : FieldPole) (k : ℝ) :
    (h.glint a k).hom.over (C.R.live (C.model.spread {X.star.root})) ∧
    (h.glint a k).inv.over (C.R.live (C.model.spread {X.star.root})) := by
  rw [C.model.spread_singleton]
  exact ⟨(h.ray a k).angle.hom.over (), (h.ray a k).angle.inv.over ()⟩

end Solo

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

theorem glint_good
    {I : Type} {b : Budget I} {X : I → Ribbon}
    (h : ∀ i, Solo C (X i)) (hx : Ribbon.Ctrl C b.u X)
    {a : I → FieldPole} (ha : Wide.PoleCtrl b.u a)
    {k} (hk : ExpLin b.u k) :
    C.R.plot.Good b (fun i => ((h i).glint (a i) (k i)).hom.matrix) ∧
    C.R.plot.Good b (fun i => ((h i).glint (a i) (k i)).inv.matrix) := by
  let F : Plane C := ⟨I,b,X,h,hx,fun i => C.model.pool (X i).star.root, fun _ => subset_rfl⟩
  let r : F.Ray := ⟨⟨a,ha⟩,⟨k,hk⟩⟩
  have eq (i) : (h i).glint (a i) (k i) = (VP.eval i).mapIso r.angle :=
    (r.raw_focus i).symm
  simp_rw [eq]
  exact r.angle_good

abbrev page C P c X := (Capstone.active C P c X).E
abbrev high C P c X := (Capstone.active C P c X).High
abbrev stop (C : Context) (k : ℝ) := k - C.R.b

variable {X : Ribbon} {P : Primary} {a : FieldPole} {c : ℝ}

abbrev slot (C : Context) (P : Primary) (X : Ribbon) (a : FieldPole) (k : ℝ) :=
  C.R.archL X.star.root P.obj.ι (start C a) (stop C k)

abbrev row (C : Context) (P : Primary) (X : Ribbon) (a : FieldPole) (k : ℝ) (j : P.obj.ι) :
    slot C P X a k ⟶ Solo.glass C X a k :=
  Raw.sumProj (fun _ : P.obj.ι => _) j

abbrev col (C : Context) (P : Primary) (X : Ribbon) (a : FieldPole) (k : ℝ) (j : P.obj.ι) :
    Solo.glass C X a k ⟶ slot C P X a k :=
  Raw.sumIncl (fun _ : P.obj.ι => _) j

namespace Solo
open Plane

variable (h : Solo C X)

@[expose] def ink (ha : high C P c X a) (k : ℝ) : Capture.page C P c X a ⟶ slot C P X a k :=
  ∑ j, Capstone.read h.valid ha k j ≫ (h.glint a k).hom ≫ col C P X a k j

@[reassoc]
lemma ink_row (ha : high C P c X a) (k j) :
    h.ink ha k ≫ row C P X a k j = Capstone.read h.valid ha k j ≫ (h.glint a k).hom := by
  rw [ink,Preadditive.sum_comp]
  simp only [row,col,Category.assoc]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ e
    rw [Raw.sumIncl_proj_ne e]
    simp
  · simp

private lemma light : h.plane.b.Light :=
  letI : Fintype h.plane.α := inferInstanceAs (Fintype Unit)
  Budget.light_finite _

private abbrev cap (a : FieldPole) : h.plane.W.Cap := Ctrl.const _ a

private lemma fits (ha : high C P c X a) : h.plane.High h.light P c (h.cap a) :=
  (h.plane.high ..).mpr (fun _ => ha)

variable (p : Nat.Primes) (n : ℕ)

private abbrev probe : h.plane.W.Probe := Sonde.mk () p n
private abbrev sense := (h.probe p n).sense
private abbrev see (ha : high C P c X a) := look (h.probe p n) (h.fits ha)

private lemma eye_ink (ha : high C P c X a) (k) :
    (C.R.eye p n).map (h.ink ha k) =
      (h.see p n ha).hom ≫ (h.ray a k).slide (h.probe p n) P c := by
  apply (h.sense p n).eyeProj_ext
  intro i
  erw [Category.assoc]
  change _ ≫ (C.R.eye p n).map (row C P X a k i) = _
  erw [← (C.R.eye p n).map_comp,h.ink_row]
  exact (h.ray a k).view_ink (h.probe p n) (h.fits ha) i


private abbrev D (C : Context) (a : FieldPole) := C.R.ref + Pole.uniform a

private lemma loads (C : Context) (a : FieldPole) : (D C a).Loads (start C a) := by
  intro x; simp [D,start,Realization.ref,Pole.H,PlaceOver.lab,Pole.atBase,x.property,ratInf,far]

private lemma eye_roll (ha : high C P c X a) (k) :
    (C.R.eye p n).map (h.ink ha k) =
      (h.see p n ha).hom ≫ (h.sense p n).roll (word P c) (D C a) (start C a) (stop C k) := by
  rw [eye_ink,Ray.slide,((h.ray a k).filed _).eq]
  rfl


open Limits

lemma ink_image (ha : high C P c X a) (k) :
    imageSubobject ((C.R.eye p n).map (h.ink ha k)) =
      C.R.plate X.star.root (.ins (.plus P) () c) (C.R.ref + Pole.uniform a)
        (start C a) (stop C k) p n := by
  rw [eye_roll]
  erw [imageSubobject_iso_comp (h.see p n ha).hom]
  exact (C.R.plate_read (h.plane.W.B ()) p n (word P c) ((loads C a).files _)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture.Solo
