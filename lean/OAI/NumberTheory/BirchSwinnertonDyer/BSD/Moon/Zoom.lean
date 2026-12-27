module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RulerCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.View

/-!
# Projective coordinates under the microscope and two reciprocal windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

open CategoryTheory

open AlgebraicGeometry Common Land

variable {X : Land}

/-! ### Standard windows of absolute ruler -/

theorem Land.sec_ext {s t : X.Sec} (h : ∀ {R : Type} [CommRing R] [IsNoetherianRing R]
    [Countable R] (x : spec R ⟶ X), x.eval s = x.eval t) : s = t := by
  apply TopCat.Presheaf.section_ext X.scm.sheaf
  intro x hx
  let a : spec (X.scm.presheaf.stalk x) ⟶ X := arrow (X.scm.fromSpecStalk x)
  let e := Scheme.ΓSpecIso (X.scm.presheaf.stalk x)
  have k := h a
  change (a.scm.appTop ≫ e.hom) s = (a.scm.appTop ≫ e.hom) t at k
  erw [show a.scm = X.scm.fromSpecStalk x from arrow_scm _,
    Scheme.fromSpecStalk_appTop, (Spec (X.scm.presheaf.stalk x)).presheaf.map_id (.op ⊤),
    Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id] at k
  exact k

namespace ruler

attribute [local instance] dialSmall

section

variable {S T : Type} [CommRing S] [CommRing T]

/-- Homogeneous coordinates of a scheme point. -/
def zoom : (Spec (.of S) ⟶ ruler.scm) ≃ PS.Point Bool S :=
  (Equiv.ofBijective ((PS ℤ Bool).probe (f := Int.castRingHom S))
    ⟨Sch.probe_injective _, fun x =>
      Sch.exists_probe_of_over x (specZIsTerminal.hom_ext _ _)⟩).symm

theorem zoom_map (x : Spec (.of S) ⟶ ruler.scm) (i : S →+* T) :
    zoom (spMap i ≫ x) = (zoom x).map i := by
  apply zoom.symm.injective
  rw [Equiv.symm_apply_apply]
  nth_rw 1 [← zoom.symm_apply_apply x]
  exact (Sch.probe_map (X := PS ℤ Bool)
    (f := Int.castRingHom S) (g := Int.castRingHom T)
    i (Subsingleton.elim _ _) _).symm

end

variable {R S : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
  [CommRing S] [IsNoetherianRing S] [Countable S]

def target (u : PS.Point Bool R) : spec R ⟶ ruler :=
  arrow (zoom.symm u)

/-- Homogeneous coordinates of a land point. -/
def readPt : (spec R ⟶ ruler) ≃ PS.Point Bool R where
  toFun x := zoom x.scm
  invFun := target
  left_inv x := by simp [target]
  right_inv u := by simp [target]

theorem target_scm (u : PS.Point Bool R) :
    (target u).scm = (PS ℤ Bool).probe (f := Int.castRingHom R) u :=
  arrow_scm _

theorem target_bijective : Function.Bijective (target (R := R)) :=
  readPt.symm.bijective

@[simp] theorem readPt_target (u : PS.Point Bool R) : readPt (target u) = u :=
  readPt.apply_symm_apply u

@[simp] theorem target_readPt (x : spec R ⟶ ruler) : target (readPt x) = x :=
  readPt.symm_apply_apply x

@[simp] theorem readPt_comp (g : spec S ⟶ spec R) (x : spec R ⟶ ruler) :
    readPt (g ≫ x) = (readPt x).map g.ring := by
  change zoom _ = (zoom x.scm).map _
  rw [← zoom_map, comp_scm, show g.scm = spMap g.ring by
    simpa only [specMap_of_ring, spMap] using specMap_scm g.ring]

theorem comp_target (g : spec S ⟶ spec R) (u : PS.Point Bool R) :
    g ≫ target u = target (u.map g.ring) :=
  readPt.injective (by simp)

def reletter (i : Bool) :
    PS.Ring ℤ i ≃+* MvPolynomial Unit ℤ :=
  (MvPolynomial.renameEquiv ℤ (Fintype.equivOfCardEq (by cases i <;> decide)
    : {j // j ≠ i} ≃ Unit)).toRingEquiv

theorem countable_PS (i : Bool) : Countable (PS.Ring ℤ i) :=
  (reletter i).injective.countable

attribute [local instance] countable_PS

private theorem affine_op (i : Bool) : Op (target (PS.taut ℤ i).val) := by
  have he : Int.castRingHom (PS.Ring ℤ i) = MvPolynomial.C := Subsingleton.elim _ _
  unfold Op; rw [target_scm]
  change IsOpenImmersion ((PS ℤ Bool).probe (f := Int.castRingHom _) (PS.taut ℤ i).val)
  rw [he]
  exact (PS.aff ℤ i).openImmersion

/-- Standard window, chart i with coordinate 1 in position i. -/
def port (i : Bool) : dial ⟶ ruler :=
  specMap (reletter i).toRingHom ≫ target (PS.taut ℤ i).val

theorem port_op (i : Bool) : Op (port i) := by
  refine Op.comp ?_ (affine_op i)
  unfold Op; rw [specMap_scm]
  change IsOpenImmersion (Spec.map (reletter i).toCommRingCatIso.hom)
  infer_instance

theorem port_coords (i : Bool) (g : spec R ⟶ dial) :
    (readPt (g ≫ port i)).Coords (fun j => if j = i then 1 else specEquiv R (reading g)) := by
  rw [port, ← Category.assoc, comp_target, readPt_target, comp_ring, specMap_ring]
  let φ := g.ring.comp (reletter i).toRingHom
  have e : (fun j => φ ((PS.taut ℤ i).z j)) =
      (fun j => if j = i then 1 else specEquiv R (reading g)) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    rw [PS.z_taut ℤ j h, _root_.ite_eq_right h]
    dsimp [φ, reletter]
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rfl
  rw [← e]
  exact (PS.taut ℤ i).coords.map _

theorem port_range (i : Bool) (x : spec R ⟶ ruler) :
    (∃ g, g ≫ port i = x) ↔ (readPt x).InChart i := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [(port_coords i g).inChart_iff]
    simp
  · intro h
    refine ⟨showSec ((specEquiv R).symm (h.normed (!i))), readPt.injective ?_⟩
    apply (port_coords _ _).unique
    rw [reading_showSec, RingEquiv.apply_symm_apply, h.coords_iff _ (by simp)]
    funext j
    by_cases e : j = i
    · subst j; simp
    · rw [_root_.ite_eq_right e, show (!i) = j by cases i <;> cases j <;> simp_all]

theorem port_range_pt (i : Bool) (x : ruler.Pt) :
    x ∈ Set.range (port i) ↔ (readPt x.asArrow).InChart i := by
  rw [← port_range]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨g,h⟩
    exact ⟨⟨_,g⟩, congrArg (Pt.mk _) h⟩

theorem port_cover (x : ruler.Pt) : ∃ i, x ∈ Set.range (port i) := by
  simp_rw [port_range_pt]
  exact (readPt _).exists_inChart

theorem port_recip {i j : Bool} (h : i ≠ j) {x y : X ⟶ dial}
    (e : x ≫ port i = y ≫ port j) :
    reading x * reading y = 1 := by
  apply Land.sec_ext
  intro R _ _ _ t
  rw [map_mul, map_one]
  have a := port_coords i (t ≫ x)
  rw [Category.assoc, e, ← Category.assoc] at a
  have b := a.cross (port_coords j (t ≫ y)) j i
  simp only [reading_comp, _root_.ite_eq_right h, _root_.ite_eq_right h.symm, ↓reduceIte, one_mul] at b
  exact b

theorem port_overlap {i j : Bool} (h : i ≠ j) (x : dial.Pt) :
    port i x ∈ Set.range (port j) ↔
      specEquiv _ (reading x.asArrow) ≠ 0 := by
  rw [port_range_pt]
  exact ((port_coords i x.asArrow).inChart_iff j).trans (by
    rw [_root_.ite_eq_right h.symm]; exact isUnit_iff_ne_zero)

end ruler

end BSD.Moon

/-! ### Picard group and relative coordinates -/

namespace BSD.Moon

open CategoryTheory AlgebraicGeometry Common Land

namespace ruler

variable {R : Type} [CommRing R]

open LineMod

/-- Coincident points of projective line via the bracket equation. -/
theorem bracket {k : Type} [Field k] (x y : PS.Point Bool k)
    (h : tmul (x.coord false) (y.coord true) =
      tmul (x.coord true) (y.coord false)) : x = y := by
  obtain ⟨i,hi⟩ := x.exists_inChart
  let a := hi.frame
  let b : y.line.Frame := Classical.ofNonempty
  have hc (r s : Bool) :
      a.coord (x.coord r) * b.coord (y.coord s) =
      a.coord (x.coord s) * b.coord (y.coord r) := by
    rw [← Frame.coord_mul, ← Frame.coord_mul]
    exact congrArg _ (by cases r <;> cases s; rfl; exact h; exact h.symm; rfl)
  apply x.maps_id.unique
  refine ⟨a.coord.toLinearMap.smulRight (y.coord i), fun j => ?_⟩
  change a.coord (x.coord j) • y.coord i = y.coord j
  apply b.coord.injective
  have hi' : a.coord (x.coord i) = 1 := a.coord_val
  rw [map_smul, smul_eq_mul, hc, hi', one_mul]

theorem bracket_pic {Z : Sch R} (a b : Z ⟶ PS R Bool)
    (h : ∀ {k : Type} [Field k] {f : R →+* k} (z : Z.pt f),
      a.app f z ≠ b.app f z) :
    a.pullCls (PS.hyperplane R Bool).cl + b.pullCls (PS.hyperplane R Bool).cl = 0 := by
  let s (i j : Bool) :=
    ((PS.coord R i).pull a).mul ((PS.coord R j).pull b)
  have hh : (s false true - s true false).Everywhere := by
    refine LineBundle.Section.Everywhere.of_field _ ?_
    intro k _ f z hz
    have hz' : (s false true).app z = (s true false).app z :=
      sub_eq_zero.mp hz
    exact h z (bracket _ _ hz')
  exact hh.iso.cl

end ruler

section

open ruler

variable {X Y : Land} {R : Type} [CommRing R]

theorem IsRuler.zoom_ext {f : X ⟶ Y} {x : X ⟶ ruler}
    (h : IsRuler f x) {a b : Spec (.of R) ⟶ X.scm}
    (hb : a ≫ f.scm = b ≫ f.scm)
    (hx : zoom (a ≫ x.scm) = zoom (b ≫ x.scm)) : a = b :=
  h.pb.scm.hom_ext (zoom.injective hx) hb

theorem IsRuler.zoom_exists {f : X ⟶ Y} {x : X ⟶ ruler}
    (h : IsRuler f x) (a : Spec (.of R) ⟶ Y.scm) (z : PS.Point Bool R) :
    ∃ b : Spec (.of R) ⟶ X.scm, b ≫ f.scm = a ∧ zoom (b ≫ x.scm) = z := by
  obtain ⟨b,hb,hf⟩ := h.pb.scm.exists_lift (zoom.symm z) a
    (specZIsTerminal.hom_ext _ _)
  exact ⟨b,hf,by rw [hb, Equiv.apply_symm_apply]⟩

end

open Limits

namespace Land

/-- If two maps coincide after some scheme-valued input over a point,
they coincide at the geometric point. -/
theorem eq_apply_of_test {X Y : Land} (a b : X ⟶ Y) (x : X.Pt)
    {T : Scheme} (t : T ⟶ X.scm) (hx : x.top ∈ Set.range t)
    (h : t ≫ a.scm = t ≫ b.scm) :
    a x = b x := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨z,-⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback t x.scm) y (IsLocalRing.closedPoint _) hy
  have : Surjective (pullback.snd t x.scm) :=
    ⟨fun _ => ⟨z, Subsingleton.elim ..⟩⟩
  have := Flat.epi_of_flat_of_surjective (pullback.snd t x.scm)
  refine congrArg (Pt.mk x.color)
    (show x.asArrow ≫ a = x.asArrow ≫ b from arrow_ext ?_)
  rw [comp_scm, comp_scm, asArrow_scm, ← cancel_epi (pullback.snd t x.scm),
    ← pullback.condition_assoc, ← pullback.condition_assoc, h]

theorem ne_on_test {X Y : Land} (a b : X ⟶ Y)
    (h : ∀ x : X.Pt, a x ≠ b x)
    {T : Scheme} [Nonempty T] (t : T ⟶ X.scm) :
    t ≫ a.scm ≠ t ≫ b.scm := by
  intro he
  obtain ⟨y⟩ := ‹Nonempty T›
  obtain ⟨x,hx⟩ := X.top_surjective (t y)
  exact h x (eq_apply_of_test a b x t ⟨y,hx.symm⟩ he)

end Land

variable {X Y : Land} {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]

namespace ruler

/-- Absolute point-functor identification. -/
def focus : ruler.absolute ⟶ PS ℤ Bool where
  app _ := zoom
  naturality _ _ x := zoom_map x _

instance : IsIso focus :=
  (Sch.isIso_iff_app _).mpr fun _ => zoom.bijective

def horizon : ruler.Pic :=
  focus.pullCls (PS.hyperplane ℤ Bool).cl

/-- Cancellation in Pic via bracket. -/
theorem cancel (a b : X ⟶ ruler) (h : ∀ x : X.Pt, a x ≠ b x) :
    a.pic horizon + b.pic horizon = 0 := by
  simp only [Arrow.pic, horizon, Sch.pullCls_pullCls]
  apply bracket_pic
  intro k _ f x he
  exact ne_on_test a b h (T := Spec (.of k)) x (zoom.injective he)

end ruler

/-- Homogeneous coordinates over a ring. -/
def Land.Arrow.zoom (f : X ⟶ spec R) (z : X ⟶ ruler) : f.view ⟶ PS R Bool :=
  f.viewAbs ≫ (z.absolute ≫ ruler.focus).bc (algebraMap ℤ R)

theorem IsRuler.zoom_iso {f : X ⟶ spec R} {z : X ⟶ ruler}
    (h : IsRuler f z) : IsIso (f.zoom z) := by
  rw [Sch.isIso_iff_app]
  intro S _ i
  constructor
  · intro a b e
    exact Subtype.ext (h.zoom_ext (a.property.trans b.property.symm) e)
  · intro y
    obtain ⟨x,hx,rfl⟩ := h.zoom_exists (spMap i) y
    exact ⟨⟨x,hx⟩,rfl⟩

theorem ruler.view_horizon (f : X ⟶ spec R) (z : X ⟶ ruler) :
    f.viewPic (z.pic ruler.horizon) = (f.zoom z).pullCls (PS.hyperplane R Bool).cl := by
  rw [viewPic_def, Arrow.pic, ruler.horizon, Sch.pullCls_pullCls, Sch.bcCls_pullCls,
    Sch.pullCls_pullCls]
  rfl

theorem viewMap_zoom (g : X ⟶ Y) (f : Y ⟶ spec R) (z : Y ⟶ ruler) :
    g.viewMap (g := f) rfl ≫ f.zoom z = (g ≫ f).zoom (g ≫ z) := by
  apply Sch.hom_ext
  intro S _ i x
  change ruler.zoom ((x.val ≫ _) ≫ _) = ruler.zoom (x.val ≫ (g ≫ z).scm)
  rw [comp_scm g z, Category.assoc]

end BSD.Moon

/-! ### Standard windows of relative ruler; factoring charts -/

namespace BSD.Moon

open CategoryTheory Land ruler

variable {X Y : Land}

namespace ruler

def hair (Y : Land) : affine Unit Y ⟶ dial := showSec (spot Unit Y ())

theorem hair_reading (g : X ⟶ affine Unit Y) :
    reading (g ≫ hair Y) = g.res (spot Unit Y ()) := by
  simp [hair]

instance : IsIso (hair (spec ℤ)) := by
  let a := coord dial.endpt (fun _ : Unit => reading (𝟙 dial))
  refine ⟨a, affine_ext (Subsingleton.elim ..) ?_, reading_injective ?_⟩
  · rintro ⟨⟩
    rw [comp_res_apply, id_res_apply, show a.res (spot Unit (spec ℤ) ()) = _ from coord_res ..,
      ← reading_comp, Category.comp_id]
    exact reading_showSec _
  · rw [hair_reading]
    exact coord_res ..

theorem hair_pb (Y : Land) : PB (hair Y) (axis Unit Y) dial.endpt Y.endpt := by
  have h : PB (hair (spec ℤ)) (axis Unit (spec ℤ)) dial.endpt (𝟙 _) :=
    PB.of_horiz_isIso (Subsingleton.elim ..)
  have e : affineMap Unit Y.endpt ≫ hair (spec ℤ) = hair Y := by
    apply reading_injective
    rw [hair_reading, affineMap_res]
    exact (reading_showSec _).symm
  simpa only [Category.comp_id, e] using (affineMap_pb Unit Y.endpt).paste_horiz h

end ruler

namespace IsRuler

variable {f : X ⟶ Y} {z : X ⟶ ruler} (h : IsRuler f z)
include h

/-- One of the two standard windows on a relative ruler. -/
def window (i : Bool) : affine Unit Y ⟶ X :=
  h.lift (axis Unit Y) (hair Y ≫ port i)

theorem window_axis (i : Bool) : h.window i ≫ f = axis Unit Y :=
  h.lift_base ..

theorem window_port (i : Bool) : h.window i ≫ z = hair Y ≫ port i :=
  h.lift_coord ..

theorem window_pb (i : Bool) : PB (hair Y) (h.window i) (port i) z :=
  PB.of_bot (by rw [h.window_axis, comp_endpt]; exact hair_pb Y) (h.window_port i).symm h.pb

theorem window_op (i : Bool) : Op (h.window i) :=
  (port_op i).bc (h.window_pb i)

theorem window_cover (x : X.Pt) : ∃ i, x ∈ Set.range (h.window i) :=
  let ⟨i,hi⟩ := port_cover (z x)
  ⟨i, ((h.window_pb i).mem_range _).mpr hi⟩

theorem window_recip {T : Land} {i j : Bool} (hne : i ≠ j) {a b : T ⟶ affine Unit Y}
    (he : a ≫ h.window i = b ≫ h.window j) :
    a.res (spot Unit Y ()) * b.res (spot Unit Y ()) = 1 := by
  rw [← hair_reading, ← hair_reading]
  apply port_recip hne
  rw [Category.assoc, Category.assoc, ← h.window_port, ← h.window_port,
    ← Category.assoc, he, Category.assoc]

theorem window_overlap {i j : Bool} (hne : i ≠ j) (x : (affine Unit Y).Pt) :
    h.window i x ∈ Set.range (h.window j) ↔ x.eval (spot Unit Y ()) ≠ 0 := by
  rw [(h.window_pb j).mem_range, ← comp_apply, h.window_port, comp_apply, port_overlap hne]
  change _ ↔ specEquiv _ (x.asArrow.res _) ≠ 0
  rw [← hair_reading]
  rfl

theorem window_not_surj (i : Bool) (y : Y.Pt) :
    ¬Function.Surjective (h.window i) := by
  intro hs
  let x := coord (𝟙 Y) (fun _ : Unit => 0)
  have e := (h.window_overlap (show (!i) ≠ i by simp) (x y)).mp (hs _)
  exact e ((eval_apply x y _).trans (by simp [x]))

theorem stepP {T : Land} {g : T ⟶ Y} {d : ℕ} (hg : Chart (d+1) g) :
    ∃ a : T ⟶ X, Chart d a ∧ a ≫ f = g := by
  obtain ⟨a,ha,hg⟩ := hg.step
  exact ⟨_,ha.post_op (h.window_op false), by rw [Category.assoc, window_axis, hg]⟩

end IsRuler

theorem Chart.stepP {f : X ⟶ Y} {d : ℕ} (hf : Chart (d+1) f) :
    ∃ (P : Land) (p : P ⟶ Y) (a : X ⟶ P), IsP p ∧ Chart d a ∧ a ≫ p = f := by
  obtain ⟨P,p,z,h⟩ := exists_ruler Y
  obtain ⟨a,ha⟩ := h.stepP hf
  exact ⟨P,p,a,h.isP,ha⟩

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
