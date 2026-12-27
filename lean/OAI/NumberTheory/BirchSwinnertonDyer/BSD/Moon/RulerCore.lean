module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties

/-!
# The projective line as a land
Absolute (`ruler`); relative with a chosen coordinate map into the absolute (`IsRuler`),
relative without choice (`IsP`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory

open AlgebraicGeometry Common Land

variable {X Y Z T : Land}

/-- Absolute projective line. -/
def ruler : Land := over (spec ℤ) (PS ℤ Bool).scheme.hom

structure IsRuler (f : X ⟶ Y) (x : X ⟶ ruler) : Prop where
  pb : PB x f ruler.endpt Y.endpt

def IsP (f : X ⟶ Y) : Prop := ∃ x, IsRuler f x

namespace ruler

theorem endpt_eq : ruler.endpt.scm = (PS ℤ Bool).scheme.hom :=
  specZIsTerminal.hom_ext _ _

theorem isRuler : IsRuler ruler.endpt (𝟙 ruler) := by
  constructor
  rw [show (spec ℤ).endpt = 𝟙 _ from Subsingleton.elim _ _]
  exact PB.id_horiz _

theorem proper : Proper ruler.endpt := by
  change IsProper _
  rw [endpt_eq]
  exact inferInstanceAs (IsProper (PS ℤ Bool).scheme.hom)

theorem sm : SM ruler.endpt := by
  change Smooth _
  rw [endpt_eq]
  exact inferInstanceAs (Smooth (PS ℤ Bool).scheme.hom)

theorem ft : Ft ruler.endpt := by
  have := proper
  infer_instance

end ruler

theorem exists_ruler (Y : Land) :
    ∃ (X : Land) (f : X ⟶ Y) (x : X ⟶ ruler), IsRuler f x := by
  obtain ⟨X,x,f,h⟩ := ruler.ft.pb Y.endpt
  exact ⟨X,f,x,⟨h⟩⟩

theorem exists_P (Y : Land) : ∃ (X : Land) (f : X ⟶ Y), IsP f :=
  exists_ruler Y

variable {f : X ⟶ Y} {x : X ⟶ ruler}

namespace IsRuler

theorem isP (h : IsRuler f x) : IsP f := ⟨x,h⟩

theorem proper (h : IsRuler f x) : Proper f := ruler.proper.bc h.pb

theorem sm (h : IsRuler f x) : SM f := ruler.sm.bc h.pb

theorem ft (h : IsRuler f x) : Ft f := h.proper.ft

theorem bc (h : IsRuler f x) {g : Z ⟶ Y} {a : T ⟶ X} {b : T ⟶ Z}
    (hp : PB a b f g) : IsRuler b (a ≫ x) :=
  ⟨by simpa only [comp_endpt] using hp.paste_horiz h.pb⟩

theorem hom_ext (h : IsRuler f x) {a b : Z ⟶ X}
    (hf : a ≫ f = b ≫ f) (hx : a ≫ x = b ≫ x) : a = b :=
  h.pb.hom_ext hx hf

def lift (h : IsRuler f x) (g : Z ⟶ Y) (y : Z ⟶ ruler) : Z ⟶ X :=
  h.pb.lift y g (Subsingleton.elim _ _)

@[simp] theorem lift_base (h : IsRuler f x) (g : Z ⟶ Y) (y : Z ⟶ ruler) :
    h.lift g y ≫ f = g :=
  h.pb.lift_snd _ _ _

@[simp] theorem lift_coord (h : IsRuler f x) (g : Z ⟶ Y) (y : Z ⟶ ruler) :
    h.lift g y ≫ x = y :=
  h.pb.lift_fst _ _ _

theorem pb_of (h : IsRuler f x) {g : Z ⟶ Y} {a : T ⟶ X} {b : T ⟶ Z}
    (w : a ≫ f = b ≫ g) (h' : IsRuler b (a ≫ x)) : PB a b f g :=
  PB.of_right (by rw [comp_endpt]; exact h'.pb) w h.pb

theorem pb_lift (h : IsRuler f x) {b : T ⟶ Z} {y : T ⟶ ruler}
    (h' : IsRuler b y) (g : Z ⟶ Y) :
    PB (h.lift (b ≫ g) y) b f g :=
  h.pb_of (lift_base ..) (by rw [lift_coord]; exact h')

end IsRuler

namespace IsP

theorem proper (h : IsP f) : Proper f :=
  h.choose_spec.proper

theorem sm (h : IsP f) : SM f :=
  h.choose_spec.sm

theorem ft (h : IsP f) : Ft f :=
  h.choose_spec.ft

theorem bc (h : IsP f) {g : Z ⟶ Y} {a : T ⟶ X} {b : T ⟶ Z}
    (hp : PB a b f g) : IsP b :=
  (h.choose_spec.bc hp).isP

end IsP

namespace ruler

theorem dialSmall : Countable (MvPolynomial Unit ℤ) :=
  countable_of_finiteType (algebraMap ℤ _) (by
    rw [RingHom.finiteType_algebraMap]; infer_instance)

attribute [local instance] dialSmall

/-- An affine line. -/
abbrev dial : Land := spec (MvPolynomial Unit ℤ)

def showSec (s : X.Sec) : X ⟶ dial :=
  toSpec (MvPolynomial.aeval fun _ => s).toRingHom

def reading (g : X ⟶ dial) : X.Sec :=
  g.resSpec (MvPolynomial.X ())

@[simp] theorem reading_showSec (s : X.Sec) : reading (showSec s) = s := by
  simp [reading, showSec]

theorem reading_injective : Function.Injective (@reading X) := by
  intro g h e
  apply ext_resSpec
  apply MvPolynomial.ringHom_ext
  · intro r
    exact DFunLike.congr_fun (Subsingleton.elim
      (g.resSpec.comp MvPolynomial.C) (h.resSpec.comp MvPolynomial.C)) r
  · rintro ⟨⟩; exact e

@[simp] theorem showSec_reading (g : X ⟶ dial) : showSec (reading g) = g :=
  reading_injective (reading_showSec _)

@[simp] theorem reading_comp (g : X ⟶ Y) (k : Y ⟶ dial) :
    reading (g ≫ k) = g.res (reading k) := comp_resSpec ..

theorem comp_showSec (g : X ⟶ Y) (s : Y.Sec) : g ≫ showSec s = showSec (g.res s) :=
  reading_injective (by simp)

theorem has_window : ∃ j : dial ⟶ ruler, Op j := by
  let c := PS.aff ℤ false
  let e : {i : Bool // i ≠ false} ≃ Unit :=
    Fintype.equivOfCardEq (by decide)
  let d : c.S ≃+* MvPolynomial Unit ℤ :=
    (MvPolynomial.renameEquiv ℤ e).toRingEquiv
  let iso : dial.scm ≅ Spec (.of c.S) := Scheme.Spec.mapIso d.toCommRingCatIso.op
  let j := (PS ℤ Bool).probe c.pt
  have hj : IsOpenImmersion j := c.openImmersion
  have : IsOpenImmersion (iso.hom ≫ j) := inferInstance
  refine ⟨arrow (iso.hom ≫ j), ?_⟩
  unfold Op; rw [arrow_scm]; exact this

/-- Fix affine line as an open of projective line (coordinate normalization immaterial). -/
def window : dial ⟶ ruler := has_window.choose

theorem window_op : Op window := has_window.choose_spec

instance : Mono window := by
  have := window_op
  exact mono_of_scm _

end ruler

open ruler (window showSec reading reading_showSec comp_showSec)

/-- The projective coordinate coming from a regular function. -/
def ofSection (s : X.Sec) : X ⟶ ruler := showSec s ≫ window

theorem comp_ofSection (f : X ⟶ Y) (s : Y.Sec) :
    f ≫ ofSection s = ofSection (f.res s) := by
  rw [ofSection, ← Category.assoc, comp_showSec]; rfl

theorem ofSection_injective : Function.Injective (@ofSection X) := by
  intro s t e
  have h : showSec s = showSec t := (cancel_mono window).mp e
  simpa using congrArg reading h

theorem ofSection_ext [IsAffine X.scm] {a b : Y ⟶ X}
    (h : ∀ s : X.Sec, a ≫ ofSection s = b ≫ ofSection s) : a = b :=
  ext_res (RingHom.ext fun s =>
    ofSection_injective (by rw [← comp_ofSection, ← comp_ofSection, h]))

theorem ext_of_ruler [IsAffine X.scm] {a b : Y ⟶ X}
    (h : ∀ x : X ⟶ ruler, a ≫ x = b ≫ x) : a = b :=
  ofSection_ext fun _ => h _

theorem pt_ext_of_ruler [IsAffine X.scm] {a b : X.Pt}
    (h : ∀ x : X ⟶ ruler, x a = x b) : a = b := by
  obtain ⟨c,a⟩ := a
  obtain ⟨d,b⟩ := b
  obtain rfl : c = d := congrArg Pt.color (h (ofSection 0))
  congr
  apply ext_of_ruler
  intro x
  have hx : Pt.mk c (a ≫ x) = Pt.mk c (b ≫ x) := h x
  injection hx

namespace IsRuler

/-- Relative affine opener via the window. -/
theorem op_lift (h : IsRuler f x) {g : Z ⟶ Y} {z : Z ⟶ ruler.dial}
    (hp : PB z g ruler.dial.endpt Y.endpt) :
    Op (h.lift g (z ≫ window)) := by
  have h' : PB z (h.lift g (z ≫ window)) window x := by
    apply PB.of_bot _ (lift_coord ..).symm h.pb
    rw [lift_base, comp_endpt]
    exact hp
  exact ruler.window_op.bc h'

theorem op_section (h : IsRuler f x) {g : Z ⟶ Y} {s : Z.Sec}
    (hp : PB (showSec s) g ruler.dial.endpt Y.endpt) :
    Op (h.lift g (ofSection s)) := h.op_lift hp

end IsRuler

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
