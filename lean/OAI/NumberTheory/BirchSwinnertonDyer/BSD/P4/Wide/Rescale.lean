module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Dilation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category

/-!
## Changing units in a wide system

Scale the *inputs*: new pole x means old pole d.s * x. Likewise
for depths. Morphisms are scaled with independent choices of source
and target factor. With both factors one, we get definitionally the
original system and morphism.
-/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]
variable (d e r : Dilation)
variable {k l k' l' : ℝ}

namespace Band

variable (X : Band C)

@[instance_reducible] def rescale : Band C where
  B k l := X.B (d.val k) (d.val l)
  tr hk hl := X.tr (d.mono hk) (d.mono hl)
  empty h := X.empty (d.mono h)
  tr_refl _ _ := X.tr_refl ..
  tr_tr _ _ _ _ := X.tr_tr ..
  concat _ _ _ hk hl := X.concat (d.mono hk) (d.mono hl)

theorem rescale_one : X.rescale 1 = X := rfl
@[simp] theorem rescale_B (k l) : (X.rescale d).B k l = X.B (d.val k) (d.val l) := rfl
@[simp] theorem rescale_tr (hk : k' ≤ k) (hl : l' ≤ l) :
    (X.rescale d).tr hk hl = X.tr (d.mono hk) (d.mono hl) := rfl


namespace Hom
variable {X} {Y Z : Band C} (m p : X ⟶ Y) (n : Y ⟶ Z)

@[instance_reducible] def rescale : X.rescale d ⟶ Y.rescale e where
  rep := {
    Allows k k' := m.Allows (d.val k) (e.val k')
    mono h a b := h.mono (d.mono a) (e.mono b)
    exists_toll := by
      obtain ⟨t,h⟩ := m.fits
      exact ⟨t.rescale d e, fun k => by simpa using h (d.val k)⟩
    app hk hl := m.app hk hl
    tr_app _ _ _ _ := m.tr_app ..
    app_tr _ _ _ _ := m.app_tr ..
  }
  maximal _ _ w := by
    obtain ⟨_,_,a,b,h⟩ := w
    exact m.maximal ⟨_,_,a,b,h⟩

theorem rescale_one : m.rescale 1 1 = m := rfl
@[simp] theorem rescale_allows :
    (m.rescale d e).Allows k k' ↔ m.Allows (d.val k) (e.val k') := Iff.rfl

@[reassoc (attr := simp)]
theorem rescale_app (hk : (m.rescale d e).Allows k k') (hl : (m.rescale d e).Allows l l') :
    (m.rescale d e).app hk hl =
      m.app ((rescale_allows ..).mp hk) ((rescale_allows ..).mp hl) := rfl

@[simp] theorem rescale_fits (t) :
    (m.rescale d e).Fits (t.rescale d e) ↔ m.Fits t := by
  simp only [Fits, rescale_allows, Toll.rescale_edge, Dilation.val_down]
  exact ⟨fun h k => by simpa using h (d.down k), fun h _ => h _⟩

theorem Fits.rescale {m : X ⟶ Y} {t} (h : m.Fits t) :
    (m.rescale d e).Fits (t.rescale d e) := (rescale_fits ..).mpr h

@[simp] theorem rescale_fits_one : (m.rescale d d).Fits 1 ↔ m.Fits 1 := by
  simpa using m.rescale_fits d d 1

@[simp] theorem rescale_id (X : Band C) : rescale d d (𝟙 X) = 𝟙 _ := by
  refine ext _ _ fun k l => ⟨k,l,Allows.id X le_rfl,Allows.id X le_rfl,
    Allows.id _ le_rfl,Allows.id _ le_rfl,?_⟩
  simp

@[simp] theorem rescale_zero : rescale d e (0 : X ⟶ Y) = 0 :=
  ext_app _ _ (by simp)


@[reassoc]
theorem rescale_comp :
    m.rescale d e ≫ n.rescale e r = rescale d r (m ≫ n) := by
  refine ext _ _ fun k l => ?_
  obtain ⟨i,a⟩ := (m.rescale d e).low k
  obtain ⟨_,c⟩ := (n.rescale e r).low i
  obtain ⟨j,h⟩ := (n.rescale e r).high l
  obtain ⟨_,b⟩ := (m.rescale d e).high j
  have a' := (rescale_allows ..).mp a
  have b' := (rescale_allows ..).mp b
  have c' := (rescale_allows ..).mp c
  have h' := (rescale_allows ..).mp h
  exact ⟨_,_,a.comp c,b.comp h,a'.comp c',b'.comp h',
    (app_app a b c h).symm.trans (app_app a' b' c' h')⟩

@[simp] theorem rescale_add : (m+p).rescale d e = m.rescale d e + p.rescale d e := by
  obtain ⟨_,hm,hp⟩ := m.both p
  have a := hm.rescale d e
  have b := hp.rescale d e
  refine ext_fits ((hm.add hp).rescale d e) (a.add b) fun k l =>
    Eq.trans ?_ (app_add (a k) (a l) (b k) (b l)).symm
  exact app_add ((rescale_allows ..).mp (a k)) ((rescale_allows ..).mp (a l))
    ((rescale_allows ..).mp (b k)) ((rescale_allows ..).mp (b l))


def rescaleAdd : (X ⟶ Y) →+ (X.rescale d ⟶ Y.rescale e) :=
  ⟨⟨rescale d e,rescale_zero ..⟩,fun x y => rescale_add d e x y⟩

@[simp] theorem rescale_neg : (-m).rescale d e = -(m.rescale d e) :=
  map_neg (rescaleAdd (X:=X) (Y:=Y) d e) _

@[simp] theorem rescale_sub : (m-p).rescale d e = m.rescale d e - p.rescale d e :=
  map_sub (rescaleAdd (X:=X) (Y:=Y) d e) _ _

@[simp] theorem rescale_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).rescale d e = ∑ i ∈ s, (f i).rescale d e :=
  map_sum (rescaleAdd (X:=X) (Y:=Y) d e) _ _

end Hom

def rescaleIso : X.rescale d ≅ X.rescale e where
  hom := Hom.rescale d e (𝟙 X)
  inv := Hom.rescale e d (𝟙 X)
  hom_inv_id := by simp [Hom.rescale_comp]
  inv_hom_id := by simp [Hom.rescale_comp]

end Band

variable {a b : Pole V} (X : Wide V C)

theorem Bump.rescale {v} (h : Bump v a b) : Bump v (d.pole a) (d.pole b) :=
  ⟨d.pole_mono h.le, fun w => by simp [h.away w]⟩


theorem high_rescale : d.down X.ceil ≤ deg a ↔ X.High (d.pole a) := by
  simp only [Data.High, Dilation.deg_pole]
  rw [← d.val_le, d.val_down]

theorem low_rescale : deg a ≤ d.down X.floor ↔ X.Low (d.pole a) := by
  simp only [Data.Low, Dilation.deg_pole]
  rw [← d.val_le, d.val_down]

theorem ses_bump' {v} (ha : X.High a) (h : Bump v a b)
    (hk : k = -b v) (hl : l = -a v) :
    SES (X.inc ha h.le) (X.read v l (ha.mono h.le) hk.le) := by
  subst k l; exact X.exact.bump ha h

theorem mono_detect' {v} (ha : X.Low a) (hb : X.High b) (h : Bump v a b)
    (hk : k = -b v) (hl : l = -a v) : Mono (X.read v l hb hk.le) := by
  subst k l; exact X.exact.detect ha hb h


@[instance_reducible] def rescale : Wide V C where
  ceil := d.down X.ceil
  floor := d.down X.floor
  localData v := ((X.band v).rescale d).toBandData
  E a := X.E (d.pole a)
  inc ha ab := X.inc ((high_rescale ..).mp ha) (d.pole_mono ab)
  read v _ l _ ha hk := X.read v (d.val l) ((high_rescale ..).mp ha) (d.read_le hk)
  inc_refl _ := X.inc_refl _
  inc_inc _ _ _ := X.inc_inc ..
  inc_read _ _ _ _ _ _ := X.inc_read ..
  read_tr _ _ _ _ _ _ _ _ _ _ := X.read_tr ..
  exact := {
    band v := ((X.band v).rescale d).concat
    bump ha h := X.ses_bump' ((high_rescale ..).mp ha) (h.rescale d)
      (d.depth_pole ..) (d.depth_pole ..)
    detect ha hb h := X.mono_detect' ((low_rescale ..).mp ha) ((high_rescale ..).mp hb)
      (h.rescale d) (d.depth_pole ..) (d.depth_pole ..)
  }

theorem rescale_one : X.rescale 1 = X := rfl

theorem rescale_high : (X.rescale d).High a ↔ X.High (d.pole a) := high_rescale ..
theorem rescale_low : (X.rescale d).Low a ↔ X.Low (d.pole a) := low_rescale ..

theorem Data.High.of_rescale {d} {X : Wide V C} (ha : (X.rescale d).High a) :
    X.High (d.pole a) := (rescale_high ..).mp ha

theorem Data.Low.of_rescale {d} {X : Wide V C} (ha : (X.rescale d).Low a) :
    X.Low (d.pole a) := (rescale_low ..).mp ha


@[simp] theorem rescale_ceil : (X.rescale d).ceil = d.down X.ceil := rfl
@[simp] theorem rescale_floor : (X.rescale d).floor = d.down X.floor := rfl
@[simp] theorem rescale_band (v) : (X.rescale d).band v = (X.band v).rescale d := rfl
@[simp] theorem rescale_localData (v) :
    (X.rescale d).localData v = ((X.band v).rescale d).toBandData := rfl
@[simp] theorem rescale_E (a) : (X.rescale d).E a = X.E (d.pole a) := rfl
@[simp] theorem rescale_inc (ha : (X.rescale d).High a) (ab : a ≤ b) :
    (X.rescale d).inc ha ab = X.inc ha.of_rescale (d.pole_mono ab) := rfl
@[simp] theorem rescale_read (v) (l) (ha : (X.rescale d).High a) (hk : k ≤ -a v) :
    (X.rescale d).read v l ha hk = X.read v (d.val l) ha.of_rescale (d.read_le hk) := rfl

variable {Y Z : Wide V C}

theorem Intertwines.rescale {X : Wide V C}
    {m : ∀ v, X.band v ⟶ Y.band v} {f}
    (ha : (X.rescale d).High a) (hb : (Y.rescale e).High b)
    (h : Intertwines m ha.of_rescale hb.of_rescale f) :
    Intertwines (fun v => (m v).rescale d e) ha hb f where
  allows v := by
    rw [Band.Hom.rescale_allows, d.depth_pole, e.depth_pole]
    exact h.allows v
  test v l' :=
    let ⟨_,hl⟩ := ((m v).rescale d e).high l'
    ⟨_,hl,h.square' v (d.read_le le_rfl) (e.read_le le_rfl) _ hl⟩

namespace Hom
variable {X} (m p : X ⟶ Y) (n : Y ⟶ Z)

@[instance_reducible] def rescale : X.rescale d ⟶ Y.rescale e where
  localMap v := (m.localMap v).rescale d e
  fee := let ⟨f,h⟩ := m.fits; ⟨f.rescale d e,fun v => (h v).rescale d e⟩
  preserves ha := by
    obtain ⟨c,hc,f,h⟩ := m.preserves ha.of_rescale
    obtain ⟨b,rfl⟩ : ∃ b, e.pole b = c := ⟨_,e.pole_inv c⟩
    exact ⟨_,_,_,h.rescale d e ha ((rescale_high ..).mpr hc)⟩


theorem rescale_one : m.rescale 1 1 = m := rfl

@[simp] theorem rescale_localMap (v) :
    (m.rescale d e).localMap v = (m.localMap v).rescale d e := rfl

@[simp] theorem rescale_fits (f : Fee V) :
    (m.rescale d e).Fits (f.rescale d e) ↔ m.Fits f := by simp [Fits]

theorem Fits.rescale {m : X ⟶ Y} {f} (h : m.Fits f) :
    (m.rescale d e).Fits (f.rescale d e) := (rescale_fits ..).mpr h

@[simp] theorem rescale_fits_one : (m.rescale d d).Fits 1 ↔ m.Fits 1 := by simp [Fits]

@[simp] theorem rescale_allows :
    (m.rescale d e).Allows a b ↔ m.Allows (d.pole a) (e.pole b) := by simp [Allows]

@[reassoc (attr := simp)] theorem rescale_onE [Nonempty V]
    (ha : (X.rescale d).High a) (hb : (Y.rescale e).High b) (h : (m.rescale d e).Allows a b) :
    (m.rescale d e).onE ha hb h =
      m.onE ha.of_rescale hb.of_rescale ((rescale_allows ..).mp h) :=
  (intertwines ..).unique ((m.intertwines ..).rescale d e ha hb)

@[simp] theorem rescale_id (X : Wide V C) : rescale d d (𝟙 X) = 𝟙 _ :=
  ext _ _ fun v => Band.Hom.rescale_id d (X.band v)

@[reassoc]
theorem rescale_comp :
    m.rescale d e ≫ n.rescale e r = rescale d r (m ≫ n) :=
  ext _ _ fun v => Band.Hom.rescale_comp d e r (m.localMap v) (n.localMap v)


variable [Nonempty V]

@[simp] theorem rescale_zero : rescale d e (0 : X ⟶ Y) = 0 :=
  ext _ _ fun _ => Band.Hom.rescale_zero d e

@[simp] theorem rescale_add : (m+p).rescale d e = m.rescale d e + p.rescale d e :=
  ext _ _ fun v => Band.Hom.rescale_add d e (m.localMap v) (p.localMap v)

def rescaleAdd : (X ⟶ Y) →+ (X.rescale d ⟶ Y.rescale e) :=
  ⟨⟨rescale d e,rescale_zero ..⟩,fun x y => rescale_add d e x y⟩

@[simp] theorem rescale_neg : (-m).rescale d e = -(m.rescale d e) :=
  map_neg (rescaleAdd (X:=X) (Y:=Y) d e) _

@[simp] theorem rescale_sub : (m-p).rescale d e = m.rescale d e - p.rescale d e :=
  map_sub (rescaleAdd (X:=X) (Y:=Y) d e) _ _

@[simp] theorem rescale_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).rescale d e = ∑ i ∈ s, (f i).rescale d e :=
  map_sum (rescaleAdd (X:=X) (Y:=Y) d e) _ _

end Hom

def rescaleIso : X.rescale d ≅ X.rescale e where
  hom := Hom.rescale d e (𝟙 X)
  inv := Hom.rescale e d (𝟙 X)
  hom_inv_id := by simp [Hom.rescale_comp]
  inv_hom_id := by simp [Hom.rescale_comp]

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
