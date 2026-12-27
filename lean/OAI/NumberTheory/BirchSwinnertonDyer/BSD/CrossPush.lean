module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ExactTransport
import OAI.NumberTheory.BirchSwinnertonDyer.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Coeff

/-!
# Crossing after evaluation

Push forward a kernel comparison on split raw wide systems. Also the
coefficient exactness criterion, a special property of arithmetic evaluation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw

open CategoryTheory Limits SharedCat
open P4 Wide

universe v u
variable {A : Type u} [Category.{v} A] [Abelian A]
variable {X Y Z T : Wide (Place ℚ) A}

/-- Two short exact rows; first terms identified up to a fee.
```
     src → X → Z
      ↓    ↓
     tgt → Y → T
```
-/
structure Crossing (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ T) (fee : Fee (Place ℚ)) where
  strict : f.Fits 1
  src : Wide (Place ℚ) A
  tgt : Wide (Place ℚ) A
  top : src ⟶ X
  bot : tgt ⟶ Y
  iso : src ≅ tgt
  forward : iso.hom.Fits 1
  backward : iso.inv.Fits fee
  topSES : WSES top g
  botSES : WSES bot h
  square : top ≫ f = iso.hom ≫ bot

namespace Panel
variable (p : Panel)

def Affords (fee : Fee (Place ℚ)) : Prop :=
  ∀ v d, p.Wants v d → d ≤ (fee v).edge d

lemma Affords.ready {p} {fee} (h : Affords p fee) {f : X ⟶ Y} (k : f.Fits fee) :
    p.Ready f :=
  fun v d t => (k v).allows (h v d t)

end Panel


/-- Taking a panel-like component of wides, in any target. -/
structure Portico (p : Panel) (A B : Type*) [Category* A] [Category* B]
    [Abelian A] [Abelian B] where
  obj : Wide (Place ℚ) A → B
  map {X Y : _} (f : X ⟶ Y) : p.Ready f → (obj X ⟶ obj Y)
  map_id (X : _) : map (𝟙 X) (.id _ _) = 𝟙 _
  map_zero (X Y : _) : map (0 : X ⟶ Y) (.zero _ _ _) = 0
  map_map {X Y Z : _} {f : X ⟶ Y} {g : Y ⟶ Z} (h : p.Ready f) (k : p.Ready g) :
    map _ h ≫ map _ k = map _ (h.comp k)
  isSES {X Y Z : _} {f : X ⟶ Y} {g : Y ⟶ Z} (w : WSES f g) :
    IsSES (map _ (p.ready w.left)) (map _ (p.ready w.right))

namespace Portico

variable {p : Panel} {D : Type*} [Category* D] [Abelian D]
variable (F : Portico p A D)

lemma congr_map {f g : X ⟶ Y} (e : f = g) (h : p.Ready f) :
    F.map _ h = F.map g (e ▸ h) := by subst g; rfl

def iso (i : X ≅ Y) (h : p.Ready i.hom) (k : p.Ready i.inv) : F.obj X ≅ F.obj Y where
  hom := F.map _ h
  inv := F.map _ k
  hom_inv_id := by rw [map_map, F.congr_map i.hom_inv_id, map_id]
  inv_hom_id := by rw [map_map, F.congr_map i.inv_hom_id, map_id]

lemma isZero (h : IsZero X) : IsZero (F.obj X) := by
  rw [IsZero.iff_id_eq_zero, ← F.map_id, F.congr_map (h.eq_of_src (𝟙 _) 0), map_zero]

end Portico

namespace Crossing
variable {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ T} {fee : Fee (Place ℚ)}
variable (c : Crossing f g h fee)

/-- The eastern square becomes cartesian in panels which can afford
the crossing. -/
theorem pullback {D : Type*} [Category* D] [Abelian D] {p : Panel}
    (F : Portico p A D) (a : p.Affords fee)
    {j : Z ⟶ T} (r : p.Ready j) (w : f ≫ h = g ≫ j) :
    IsPullback (F.map f (p.ready c.strict)) (F.map g (p.ready c.topSES.right))
      (F.map h (p.ready c.botSES.right)) (F.map j r) := by
  let i := F.iso c.iso (p.ready c.forward) (a.ready c.backward)
  have t := F.isSES c.topSES
  have := t.epi
  refine IsPullback.flip (QSlot.isPullback_of_same_kernel (i := i.hom ≫ F.map _ (p.ready c.botSES.left))
    t.toExactPair ?_ ?_ ?_)
  · exact (F.isSES c.botSES).of_iso i.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  · exact (F.map_map ..).trans
      ((F.congr_map c.square _).trans
        (F.map_map (p.ready c.forward) (p.ready c.botSES.left)).symm)
  · rw [F.map_map, F.map_map, F.congr_map w]

end Crossing

variable [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A] [AB5OfSize.{0,0} A]

variable [Replete A] [CountableAB4Star A]

lemma Panel.isSES [SubobjectComplete A] (p : Panel) {f : X ⟶ Y} {g : Y ⟶ Z}
    (w : WSES f g) :
    IsSES (p.map f (p.ready w.left)) (p.map g (p.ready w.right)) := by
  cases p with
  | mero S => exact w.mapM _
  | laur v => exact w.mapL _
  | jet v d => exact w.mapJ v d
  | prin S => exact w.mapY _


abbrev Panel.portico [SubobjectComplete A] (p : Panel) : Portico p A A where
  obj := p.obj
  map := p.map
  map_id := p.map_id
  map_zero := p.map_zero
  map_map := Panel.map_map
  isSES := p.isSES

namespace Crossing
variable {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ T} {fee : Fee (Place ℚ)}
variable (c : Crossing f g h fee)

open FM

section
variable {B D E : Band A} {i : B ⟶ D} {j : D ⟶ E} {d d' : ℝ}

omit [AB5OfSize.{0,0} A] [Replete A] [CountableAB4Star A] in
private lemma mem {x : El B.L} :
    x ∈ B.depth d ↔ ∃ t, ap (B.jetι d) t = x := by
  rw [Band.depth_eq_image, mem_imageSubobject]

omit [CountableAB4Star A] in
private lemma mem_map (a : i.Allows d d') {x : El B.L} (t : x ∈ B.depth d) :
    ap i.mapL x ∈ D.depth d' :=
  (mem_pull ..).mp (mem_of_le ((i.allows_iff_depth _ _).mp a) t)

private lemma mem_left (w : Band.BSES i j) {x : El B.L} (t : ap i.mapL x ∈ D.depth d) :
    x ∈ B.depth d := by
  obtain ⟨y,e⟩ := mem.mp t
  have s := w.mapJ d
  have k : ap (j.mapJ (w.right.refl d)) y = 0 := by
    apply injective_ap (E.jetι d)
    rw [← ap_comp, ← Band.Hom.jetι_mapL, ap_comp, e, ← ap_comp, w.mapL.zero]
    simp
  obtain ⟨z,rfl⟩ := (exact_mk_iff ..).mp s.exact y k
  exact mem.mpr ⟨z,(FM.mono_iff_injective _).mp w.mapL.mono (by
    rw [← ap_comp, i.jetι_mapL (w.left.refl d), ap_comp, e])⟩

private lemma mem_right (w : Band.BSES i j) {x : El D.L} (t : ap j.mapL x ∈ E.depth d) :
    ∃ y ∈ D.depth d, ∃ z, x = y + ap i.mapL z := by
  obtain ⟨v,g⟩ := mem.mp t
  obtain ⟨y,rfl⟩ := (FM.epi_iff_surjective _).mp (w.mapJ d).epi v
  have k : ap j.mapL (x - ap (D.jetι d) y) = 0 := by
    rw [map_sub, ← ap_comp, j.jetι_mapL (w.right.refl d), ap_comp, g, sub_self]
  obtain ⟨z,hz⟩ := (exact_mk_iff ..).mp w.mapL.exact _ k
  exact ⟨_, mem.mpr ⟨y,rfl⟩, z, by rw [hz, add_sub_cancel]⟩

end

include c

/-- Depth detection from two restrictions, with loss at most the reverse fee. -/
theorem detect (v : Place ℚ) {d d' : ℝ} (hd : d' ≤ d) (ha : d' ≤ (fee v).edge d) :
    ((Y.band v).depth d).pull (f.localMap v).mapL ⊓
      ((Z.band v).depth d).pull (g.localMap v).mapL ≤ (X.band v).depth d' := by
  rw [FM.le_iff]
  intro x hx
  rw [mem_inf, mem_pull, mem_pull] at hx
  obtain ⟨y,hy,z,rfl⟩ := mem_right (c.topSES.bands v) hx.2
  have t := Subobject.sub_mem _ hx.1 (mem_map ((c.strict v).refl d) hy)
  rw [map_add, add_sub_cancel_left, ← ap_comp, ← Band.Hom.mapL_comp, ← Hom.localMap_comp,
    c.square, Hom.localMap_comp, Band.Hom.mapL_comp, ap_comp] at t
  have s := mem_map ((c.backward v).allows ha) (mem_left (c.botSES.bands v) t)
  rw [← ap_comp, ← Band.Hom.mapL_comp, ← Hom.localMap_comp, c.iso.hom_inv_id,
    Hom.localMap_id, Band.Hom.mapL_id, ap_id] at s
  exact Subobject.add_mem _ (mem_of_le (Band.depth_anti _ hd) hy)
    (mem_map ((c.topSES.left v).refl _) s)

end Crossing

end BSD.P3.Raw

namespace BSD.P4.Wide

variable {V : Type} {A B : Type*} [Category* A] [Preadditive A] [Category* B]

section
variable [Abelian B] [Nontrivial V]
lemma ESES.wses {X Y Z : Wide V B} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ESES f g) (x : X.Frame) (y : Y.Frame) (z : Z.Frame) : WSES f g where
  left := h.first
  right := h.second
  band v k l := (h.band x y z v k l).ses.isSES
  sections hx hy hz := (h.full x y z hx hy hz).ses.isSES

variable {X Y Z : Wide V A} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma ESES.push_wses (h : ESES f g) (F : A ⥤ B) [F.Additive]
    (x : X.Frame) (y : Y.Frame) (z : Z.Frame) :
    WSES (f.push F (x.canPush F) (y.canPush F)) (g.push F (y.canPush F) (z.canPush F)) :=
  (h.push F _ _ _).wses (x.push F) (y.push F) (z.push F)

end

def pushIso [Preadditive B] {X Y : Wide V A} (i : X ≅ Y) (F : A ⥤ B) [F.Additive]
    (x : X.CanPush F) (y : Y.CanPush F) :
    X.push F x ≅ Y.push F y where
  hom := i.hom.push F x y
  inv := i.inv.push F y x
  hom_inv_id := by rw [← Hom.push_comp, i.hom_inv_id, Hom.push_id]
  inv_hom_id := by rw [← Hom.push_comp, i.inv_hom_id, Hom.push_id]

end BSD.P4.Wide

namespace BSD.P3.Raw
open P4 Wide

section
variable {A B : Type*} [Category* A] [Preadditive A] [Category* B] [Abelian B]
variable {X Y Z T K L : Wide (Place ℚ) A}
variable (F : A ⥤ B) [F.Additive]

theorem Crossing.of_push
    (x : X.Frame) (y : Y.Frame) (z : Z.Frame) (t : T.Frame)
    (k : K.Frame) (l : L.Frame)
    {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ T} {u : K ⟶ X} {v : L ⟶ Y}
    {fee} (i : K ≅ L)
    (top : ESES u g) (bot : ESES v h) (s : u ≫ f = i.hom ≫ v)
    (hf : f.Fits 1) (a : i.hom.Fits 1) (b : i.inv.Fits fee) :
    Nonempty (Crossing (f.push F (x.canPush F) (y.canPush F))
      (g.push F (x.canPush F) (z.canPush F)) (h.push F (y.canPush F) (t.canPush F)) fee) := by
  exact ⟨{
    strict := hf.push _ _ _
    src := K.push F (k.canPush F)
    tgt := L.push F (l.canPush F)
    top := u.push F _ _
    bot := v.push F _ _
    iso := pushIso i F _ _
    forward := a.push _ _ _
    backward := b.push _ _ _
    topSES := top.push_wses F k x z
    botSES := bot.push_wses F l y t
    square := by
      rw [← Hom.push_comp, s]
      exact Hom.push_comp F _ (l.canPush F) _ _ _
  }⟩

end

namespace Sheet
variable {C : Context} (D : Sheet C)

lemma coeff_wses (a : Spokes) {M N P : FAb} {f : M ⟶ N} {g : N ⟶ P}
    (h : IsSES f.hom g.hom) :
    WSES (D.coeff a f) (D.coeff a g) := by
  unfold coeff wide
  rw [motor_eq C]
  exact pushNat_wses (α := C.R.eval.map f.hom) (β := C.R.eval.map g.hom)
    (D.can a M) (D.can a N) (D.can a P) (fun X => h.map (C.R.eval.flip.obj X))

lemma coeff_isSES (p : Panel) (a : Spokes) {M N P : FAb} {f : M ⟶ N} {g : N ⟶ P}
    (h : IsSES f.hom g.hom) :
    IsSES ((D.view p a).map f) ((D.view p a).map g) :=
  p.isSES (D.coeff_wses a h)

end Sheet
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
