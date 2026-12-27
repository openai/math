module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PB
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density

/-!
Picard groups of lands; bridge to the functor-of-points geometry in Common
(used e.g. in curve theory).

A land morphism `f : X ⟶ spec R` yields `f.view : Sch R`; and `f.viewPic`
identifies `X.Pic` with `f.view.Pics`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

open Common

/-! ### Walking between point functors

Technical helper for Pic transport: the Picard group of `X : Sch R` is naturally
attached to X seen as a functor on *all* rings.
-/

section
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
variable {X : Sch R} {Y : Sch S} {Z : Sch T}

structure AllPt (X : Sch R) (A : Type) [CommRing A] where
  addr : R →+* A
  val : X.pt addr

structure AllPt.Maps (i : A →+* B) (x : AllPt X A) (y : AllPt X B) : Prop where
  addr : i.comp x.addr = y.addr
  val : X.map i addr x.val = y.val

structure Walk (X : Sch R) (Y : Sch S) where
  app {A : Type} [CommRing A] : AllPt X A → AllPt Y A
  maps {A B : Type} [CommRing A] [CommRing B] {i : A →+* B} {x : AllPt X A} {y : AllPt X B} :
    AllPt.Maps i x y → AllPt.Maps i (app x) (app y)

namespace Walk

def thenWalk (u : Walk X Y) (v : Walk Y Z) : Walk X Z :=
  ⟨fun x => v.app (u.app x), fun h => v.maps (u.maps h)⟩

@[ext] lemma ext {u v : Walk X Y}
    (h : ∀ {A : Type} [CommRing A] (x : AllPt X A), u.app x = v.app x) :
    u = v := by
  cases u
  cases v
  congr
  funext _ _ x
  exact h x

lemma along (u : Walk X Y) {a : R →+* A} {b : R →+* B} {x : X.pt a} {y : X.pt b}
    (i : A →+* B) (h : i.comp a = b) (e : X.map i h x = y) :
    AllPt.Maps i (u.app ⟨_, x⟩) (u.app ⟨_, y⟩) :=
  u.maps ⟨h, e⟩

def line (u : Walk X Y) (L : LineBundle Y) : LineBundle X where
  fiber x := L.fiber (u.app ⟨_, x⟩).val
  map i h e := L.map i (u.along i h e).addr (u.along i h e).val
  map_id _ := L.map_id _
  map_map i h e j g d := L.map_map i _ (u.along i h e).val j _ (u.along j g d).val

def iso (u : Walk X Y) {L M : LineBundle Y} (e : L.Iso M) :
    (u.line L).Iso (u.line M) where
  app x := e.app (u.app ⟨_, x⟩).val
  naturality i h d := e.naturality i _ (u.along i h d).val

def read (u : Walk X Y) : Y.Pics → X.Pics :=
  Quotient.map u.line fun _ _ ⟨e⟩ => ⟨u.iso e⟩

lemma read_read (u : Walk X Y) (v : Walk Y Z) (p : Z.Pics) :
    u.read (v.read p) = (u.thenWalk v).read p := by
  induction p using Sch.Pics.induction; rfl

@[instance_reducible]
def of (a : S →+* R) (u : X ⟶ Y.bc a) : Walk X Y where
  app x := ⟨_, u.app _ x.val⟩
  maps h := ⟨right_whisker a h.addr, point_naturality u h.val⟩

lemma read_of (a : S →+* R) (u : X ⟶ Y.bc a) (p : Y.Pics) :
    (of a u).read p = u.pullCls (Y.bcCls a p) := by
  induction p using Sch.Pics.induction; rfl

lemma bijective (u : Walk X Y) (v : Walk Y X)
    (hu : ∀ {A : Type} [CommRing A] (x : AllPt X A), v.app (u.app x) = x)
    (hv : ∀ {A : Type} [CommRing A] (x : AllPt Y A), u.app (v.app x) = x) :
    Function.Bijective u.read := by
  have left : Function.LeftInverse v.read u.read := by
    intro p
    rw [read_read, show v.thenWalk u = of (.id S) (𝟙 Y) from ext hv, read_of]
    exact (Sch.id_pullCls (X := Y) _).trans (Sch.id_bcCls p)
  refine ⟨left.injective, fun p => ⟨v.read p, ?_⟩⟩
  rw [read_read, show u.thenWalk v = of (.id R) (𝟙 X) from ext hu, read_of]
  exact (Sch.id_pullCls (X := X) _).trans (Sch.id_bcCls p)

end Walk
end

namespace Land
variable {X Y Z : Land} {A B : Type} [CommRing A] [CommRing B]

/-! ### Absolute point functor -/

@[instance_reducible]
def repAbsolute (X : Land) : SchemeModel (R := ℤ)
    (fun {A} [_] _ => Spec (.of A) ⟶ X.scm)
    (fun i _ x => spMap i ≫ x) where
  obj := Over.mk (specZIsTerminal.from X.scm)
  equiv _ := {
    toFun := fun x => Over.homMk x (specZIsTerminal.hom_ext ..)
    invFun := fun x => x.left
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  naturality _ _ _ := rfl

/-- Point functor of a land, over ℤ. -/
@[instance_reducible]
def absolute (X : Land) : Sch ℤ where
  pt {A} _ _ := Spec (.of A) ⟶ X.scm
  map i _ x := spMap i ≫ x
  representable := ⟨X.repAbsolute⟩

abbrev absoluteModel (X : Land) : X.absolute.Model := X.repAbsolute

@[instance_reducible]
def Arrow.absolute (u : X ⟶ Y) : X.absolute ⟶ Y.absolute where
  app _ x := x ≫ u.scm
  naturality _ _ _ := Category.assoc _ _ _

@[simp] lemma id_absolute (X : Land) : (𝟙 X : X ⟶ X).absolute = 𝟙 X.absolute :=
  Sch.hom_ext fun _ x => by
    change x ≫ _ = x
    rw [id_scm, Category.comp_id]

@[simp] lemma comp_absolute (u : X ⟶ Y) (v : Y ⟶ Z) :
    (u ≫ v).absolute = u.absolute ≫ v.absolute :=
  Sch.hom_ext fun _ x => by
    change x ≫ _ = (x ≫ _) ≫ _
    rw [comp_scm, Category.assoc]

/-- Picard group. -/
abbrev Pic (X : Land) := X.absolute.Pics

/-- Pullback in Pic. -/
def Arrow.pic (u : X ⟶ Y) : Y.Pic →+ X.Pic := u.absolute.pullCls

@[simp] lemma id_pic (x : X.Pic) : (𝟙 X : X ⟶ X).pic x = x := by
  rw [Arrow.pic, id_absolute]; exact Sch.id_pullCls x

@[simp] lemma pic_pic (u : X ⟶ Y) (v : Y ⟶ Z) (z : Z.Pic) :
    u.pic (v.pic z) = (u ≫ v).pic z := by
  unfold Arrow.pic
  rw [comp_absolute]
  exact Sch.pullCls_pullCls ..

lemma pic_bijective (u : X ⟶ Y) [IsIso u] : Function.Bijective u.pic :=
  (show X.Pic ≃ Y.Pic from
    ⟨(inv u).pic, u.pic, fun _ => by simp, fun _ => by simp⟩).symm.bijective

/-! ### Relative point functor -/

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]

abbrev Arrow.ViewPt (f : X ⟶ spec R) (k : R →+* A) :=
  {x : Spec (.of A) ⟶ X.scm // x ≫ f.scm = spMap k}

@[instance_reducible]
def Arrow.ViewPt.map (f : X ⟶ spec R) {k : R →+* A} {l : R →+* B}
    (i : A →+* B) (h : i.comp k = l) (x : f.ViewPt k) : f.ViewPt l :=
  ⟨spMap i ≫ x.val, by rw [Category.assoc, x.property, ← spMap_comp, h]⟩

@[instance_reducible]
def Arrow.ViewPt.model (f : X ⟶ spec R) :
    SchemeModel (R := R) (fun k => f.ViewPt k) (fun i h => map f i h) where
  obj := Over.mk f.scm
  equiv _ := {
    toFun := fun x => Over.homMk x.val x.property
    invFun := fun x => ⟨x.left, Over.w x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  naturality _ _ _ := rfl

/-- Point functor over R. -/
@[instance_reducible]
def Arrow.view (f : X ⟶ spec R) : Sch R where
  pt k := f.ViewPt k
  map i h := ViewPt.map f i h
  representable := ⟨ViewPt.model f⟩

abbrev Arrow.viewModel (f : X ⟶ spec R) : f.view.Model := ViewPt.model f

variable {f : X ⟶ spec R} {g : Y ⟶ spec R} {e : Z ⟶ spec R}

@[instance_reducible]
def Arrow.viewMap (u : X ⟶ Y) {f : X ⟶ spec R} {g : Y ⟶ spec R}
    (h : u ≫ g = f) : f.view ⟶ g.view where
  app _ x := ⟨x.val ≫ u.scm, by rw [Category.assoc, ← comp_scm, h, x.property]⟩
  naturality _ _ _ := Subtype.ext (Category.assoc _ _ _)

lemma id_viewMap (f : X ⟶ spec R) :
    (𝟙 X : X ⟶ X).viewMap (Category.id_comp f) = 𝟙 f.view :=
  Sch.hom_ext fun _ x => Subtype.ext (by
    change x.val ≫ _ = x.val
    rw [id_scm, Category.comp_id])

lemma viewMap_comp (u : X ⟶ Y) (h : u ≫ g = f) (v : Y ⟶ Z) (k : v ≫ e = g) :
    u.viewMap h ≫ v.viewMap k = (u ≫ v).viewMap (by rw [Category.assoc, k, h]) :=
  Sch.hom_ext fun _ x => Subtype.ext (by
    change (x.val ≫ _) ≫ _ = x.val ≫ _
    rw [comp_scm, Category.assoc])

/-- The tautological comparison (graph) from the relative to the absolute functor. -/
@[instance_reducible]
def Arrow.viewAbs (f : X ⟶ spec R) : f.view ⟶ X.absolute.bc (algebraMap ℤ R) where
  app _ x := x.val
  naturality _ _ _ := rfl

lemma viewMap_abs (u : X ⟶ Y) (h : u ≫ g = f) :
    u.viewMap h ≫ g.viewAbs = f.viewAbs ≫ u.absolute.bc (algebraMap ℤ R) := rfl

/-! ### Comparison isomorphism on Pic

Every absolute point is already a relative point for a unique R-algebra structure.
-/

def Arrow.viewPtOf (f : X ⟶ spec R) (x : Spec (.of A) ⟶ X.scm) : AllPt f.view A :=
  ⟨spPreimage (x ≫ f.scm), ⟨x, (spMap_spPreimage _).symm⟩⟩

lemma view_all_ext {x y : AllPt f.view A} (h : x.val.val = y.val.val) : x = y := by
  have h' : x.addr = y.addr :=
    spMap_injective (by rw [← x.val.property, ← y.val.property, h])
  obtain ⟨k, x⟩ := x
  obtain ⟨l, y⟩ := y
  obtain rfl : k = l := h'
  exact congrArg _ (Subtype.ext h)

lemma absolute_all_ext {x y : AllPt X.absolute A} (h : x.val = y.val) : x = y := by
  obtain ⟨k, x⟩ := x
  obtain ⟨l, y⟩ := y
  obtain rfl : k = l := Subsingleton.elim _ _
  exact congrArg _ h

lemma view_all_maps {x : AllPt f.view A} {y : AllPt f.view B} {i : A →+* B}
    (h : spMap i ≫ x.val.val = y.val.val) : AllPt.Maps i x y where
  addr := spMap_injective (by
    rw [spMap_comp, ← x.val.property, ← y.val.property, ← Category.assoc, h])
  val := Subtype.ext h

def Arrow.absViewWalk (f : X ⟶ spec R) : Walk X.absolute f.view where
  app x := f.viewPtOf x.val
  maps h := view_all_maps h.val

def Arrow.viewAbsWalk (f : X ⟶ spec R) : Walk f.view X.absolute :=
  Walk.of (algebraMap ℤ R) f.viewAbs

lemma viewAbsWalk_bijective (f : X ⟶ spec R) :
    Function.Bijective f.viewAbsWalk.read :=
  Walk.bijective _ f.absViewWalk (fun _ => view_all_ext rfl) (fun _ => absolute_all_ext rfl)

/-- Picard group comparison isomorphism. -/
def Arrow.viewPic (f : X ⟶ spec R) : X.Pic ≃+ f.view.Pics :=
  AddEquiv.ofBijective
    (f.viewAbs.pullCls.comp (X.absolute.bcCls (algebraMap ℤ R)))
    (by
      change Function.Bijective (fun x => f.viewAbs.pullCls (X.absolute.bcCls (algebraMap ℤ R) x))
      simp_rw [← Walk.read_of]
      exact viewAbsWalk_bijective f)

lemma viewPic_def (f : X ⟶ spec R) (p : X.Pic) :
    f.viewPic p = f.viewAbs.pullCls (X.absolute.bcCls (algebraMap ℤ R) p) := rfl

lemma viewPic_walk (f : X ⟶ spec R) (p : X.Pic) :
    f.viewPic p = f.viewAbsWalk.read p := (Walk.read_of _ f.viewAbs _).symm

@[simp] lemma viewMap_pullCls (u : X ⟶ Y) (h : u ≫ g = f) (p : Y.Pic) :
    (u.viewMap h).pullCls (g.viewPic p) = f.viewPic (u.pic p) := by
  rw [viewPic_def, viewPic_def, Sch.pullCls_pullCls, viewMap_abs]
  unfold Arrow.pic
  rw [Sch.bcCls_pullCls, Sch.pullCls_pullCls]

lemma viewMap_pullCls' (u : X ⟶ Y) (h : u ≫ g = f) (p : g.view.Pics) :
    (u.viewMap h).pullCls p = f.viewPic (u.pic (g.viewPic.symm p)) := by
  rw [← viewMap_pullCls u h, AddEquiv.apply_symm_apply]

end Land
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
