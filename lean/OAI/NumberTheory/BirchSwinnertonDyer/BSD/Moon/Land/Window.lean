module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd

/-!
Further API for viewing lands over an affine base as point functors:

* probe and property compatibility;
* base change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon.Land
open Common

variable {X Y Z : Land} {A B : Type} [CommRing A] [CommRing B]

/-! ### Absolute model isomorphism -/

/-- The identification of the chosen model of the absolute point functor
with the underlying scheme. -/
def absoluteIso (X : Land) : X.absolute.scheme.left ≅ X.scm :=
  (Over.forget _).mapIso (Sch.compareModel X.absolute.model X.absoluteModel)

lemma absoluteIso_probe {a : ℤ →+* A} (x : X.absolute.pt a) :
    X.absolute.probe x ≫ X.absoluteIso.hom = x :=
  congrArg (·.left) (Sch.compareModel_app X.absolute.model X.absoluteModel a x)

lemma absolute_square (u : X ⟶ Y) :
    u.absolute.scheme.left ≫ Y.absoluteIso.hom = X.absoluteIso.hom ≫ u.scm := by
  apply AffineDensity.ext
  intro S x
  obtain ⟨a, p, rfl⟩ := Sch.exists_probe x
  rw [← Category.assoc, ← Sch.probe_app, absoluteIso_probe, ← Category.assoc,
    absoluteIso_probe]
  rfl

lemma prop_absolute (P : MorphismProperty Scheme.{0}) [P.RespectsIso] (u : X ⟶ Y) :
    P u.absolute.scheme.left ↔ P u.scm := by
  rw [← P.cancel_right_of_respectsIso _ Y.absoluteIso.hom,
    absolute_square, P.cancel_left_of_respectsIso]

/-! ### Relative model isomorphism -/

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable [IsNoetherianRing R] [IsNoetherianRing S] [IsNoetherianRing T]
variable [Countable R] [Countable S] [Countable T]
variable {f : X ⟶ spec R} {g : Y ⟶ spec R} {e : Z ⟶ spec R}

/-- The identification of the chosen model of the relative point functor
with the underlying scheme. -/
def Arrow.viewIso (f : X ⟶ spec R) : f.view.scheme.left ≅ X.scm :=
  (Over.forget _).mapIso (Sch.compareModel f.view.model f.viewModel)

lemma viewIso_hom (f : X ⟶ spec R) :
    f.viewIso.hom ≫ f.scm = f.view.scheme.hom :=
  Over.w (Sch.compareModel f.view.model f.viewModel).hom

lemma prop_view (P : MorphismProperty Scheme.{0}) [P.RespectsIso] (f : X ⟶ spec R) :
    P f.view.scheme.hom ↔ P f.scm := by
  rw [← viewIso_hom, P.cancel_left_of_respectsIso]

lemma viewIso_probe {a : R →+* A} (x : f.view.pt a) :
    f.view.probe x ≫ f.viewIso.hom = x.val :=
  congrArg (·.left) (Sch.compareModel_app f.view.model f.viewModel a x)

lemma viewMap_square (u : X ⟶ Y) (h : u ≫ g = f) :
    (u.viewMap h).scheme.left ≫ g.viewIso.hom = f.viewIso.hom ≫ u.scm := by
  apply AffineDensity.ext
  intro S x
  obtain ⟨a, p, rfl⟩ := Sch.exists_probe x
  rw [← Category.assoc, ← Sch.probe_app, viewIso_probe, ← Category.assoc,
    viewIso_probe]
  rfl

lemma prop_viewMap (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    (u : X ⟶ Y) (h : u ≫ g = f) :
    P (u.viewMap h).scheme.left ↔ P u.scm := by
  rw [← P.cancel_right_of_respectsIso _ g.viewIso.hom,
    viewMap_square, P.cancel_left_of_respectsIso]

lemma viewMap_inj {u v : X ⟶ Y} {hu : u ≫ g = f} {hv : v ≫ g = f}
    (h : u.viewMap hu = v.viewMap hv) : u = v := by
  apply arrow_ext
  rw [← cancel_epi f.viewIso.hom,
    ← viewMap_square u hu, ← viewMap_square v hv, h]

lemma exists_viewMap (j : f.view ⟶ g.view) :
    ∃ (u : X ⟶ Y) (h : u ≫ g = f), u.viewMap h = j := by
  let u : X ⟶ Y := arrow (Sch.modelHom f.viewModel g.viewModel j).left
  have hu : u ≫ g = f := by
    apply arrow_ext
    rw [comp_scm, arrow_scm]
    exact Over.w (Sch.modelHom _ _ j)
  refine ⟨u, hu, Sch.hom_ext fun a x => Subtype.ext ?_⟩
  change x.val ≫ u.scm = _
  rw [arrow_scm]
  exact congrArg (·.left) (Sch.modelHom_app f.viewModel g.viewModel j a x)

lemma isIso_viewMap_iff (u : X ⟶ Y) (h : u ≫ g = f) :
    IsIso (u.viewMap h) ↔ IsIso u := by
  rw [← Sch.isIso_scheme_iff, isIso_iff_scm]
  exact prop_viewMap (MorphismProperty.isomorphisms _) u h

instance (u : X ⟶ Y) (h : u ≫ g = f) [IsIso u] : IsIso (u.viewMap h) :=
  (isIso_viewMap_iff u h).mpr inferInstance

lemma view_prod {a : X ⟶ Y} {b : X ⟶ Z} (hp : PB a b g e)
    (ha : a ≫ g = f) (hb : b ≫ e = f) :
    IsIso (Sch.prodLift (a.viewMap ha) (b.viewMap hb)) := by
  rw [Sch.isIso_iff_app]
  intro S _ t
  change Function.Bijective (fun x : f.view.pt t =>
    ((a.viewMap ha).app _ x, (b.viewMap hb).app _ x))
  constructor
  · intro x y h
    exact Subtype.ext (hp.scm.hom_ext (congrArg (·.1.val) h) (congrArg (·.2.val) h))
  · rintro ⟨y, z⟩
    obtain ⟨x, xa, xb⟩ := hp.scm.exists_lift y.val z.val (by rw [y.property, z.property])
    have hx : x ≫ f.scm = spMap t := by
      rw [← ha, comp_scm, ← Category.assoc, xa, y.property]
    exact ⟨⟨x, hx⟩, Prod.ext (Subtype.ext xa) (Subtype.ext xb)⟩

/-! ### Change of base -/

lemma specMap_spMap (i : R →+* S) : (specMap i).scm = spMap i := specMap_scm i

/-- Comparison morphism induced by a commutative square. -/
@[instance_reducible]
def Arrow.viewBc (u : X ⟶ Y) (i : S →+* R) {f : X ⟶ spec R} {g : Y ⟶ spec S}
    (h : u ≫ g = f ≫ specMap i) : f.view ⟶ g.view.bc i where
  app _ x := ⟨x.val ≫ u.scm, by
    rw [Category.assoc, scm_sq h, ← Category.assoc, x.property, specMap_spMap, spMap_comp]⟩
  naturality _ _ _ := Subtype.ext (Category.assoc _ _ _)

variable {q : Y ⟶ spec S} {r : Z ⟶ spec T} {u : X ⟶ Y} {v : Y ⟶ Z} {i : S →+* R} {j : T →+* S}

lemma viewBc_comp (h : u ≫ q = f ≫ specMap i) (k : v ≫ r = q ≫ specMap j) :
    u.viewBc i h ≫ (v.viewBc j k).bc i =
      ((u ≫ v).viewBc (i.comp j) (f := f) (g := r)
        (by rw [Category.assoc, k, ← Category.assoc, h, Category.assoc, specMap_comp]) :
        f.view ⟶ (r.view.bc j).bc i) :=
  Sch.hom_ext fun _ x => Subtype.ext (by
    change (x.val ≫ _) ≫ _ = x.val ≫ _
    rw [comp_scm, Category.assoc])

lemma viewBc_isIso (hp : PB u f q (specMap i)) : IsIso (u.viewBc i hp.w) := by
  rw [Sch.isIso_iff_app]
  intro A _ k
  constructor
  · intro x y he
    exact Subtype.ext (hp.scm.hom_ext (congrArg (·.val) he) (by rw [x.property, y.property]))
  · intro y
    have vy : y.val ≫ q.scm = spMap k ≫ (specMap i).scm := by
      rw [specMap_spMap, ← spMap_comp]; exact y.property
    obtain ⟨x, xu, xf⟩ := hp.scm.exists_lift _ _ vy
    exact ⟨⟨x, xf⟩, Subtype.ext xu⟩

lemma viewBc_square (h : u ≫ q = f ≫ specMap i) :
    (u.viewBc i h).scheme.left ≫ q.view.bcProj i ≫ q.viewIso.hom = f.viewIso.hom ≫ u.scm := by
  apply AffineDensity.ext
  intro A x
  obtain ⟨a, p, rfl⟩ := Sch.exists_probe x
  rw [← Category.assoc, ← Sch.probe_app, ← Category.assoc, Sch.probe_bc, viewIso_probe,
    ← Category.assoc, viewIso_probe]
  rfl

lemma walk_read_pic (u : X ⟶ Y) (p : Y.Pic) :
    (Walk.of (.id ℤ) u.absolute).read p = u.pic p := by
  rw [Walk.read_of, Sch.id_bcCls]; rfl

lemma viewBc_pullCls (h : u ≫ q = f ≫ specMap i) (p : Y.Pic) :
    (u.viewBc i h).pullCls (q.view.bcCls i (q.viewPic p)) = f.viewPic (u.pic p) := by
  rw [← Walk.read_of, viewPic_walk, viewPic_walk, ← walk_read_pic, Walk.read_read, Walk.read_read]
  congr 1
  exact Walk.ext fun _ => absolute_all_ext rfl

/-! ### Global functions -/

/-- Evaluate a global function on a probe, even a probe outside Land. -/
def inspect (X : Land) (x : Spec (.of A) ⟶ X.scm) : X.Sec →+* A :=
  (x.appTop ≫ (Scheme.ΓSpecIso _).hom).hom

lemma inspect_comp (u : X ⟶ Y) (x : Spec (.of A) ⟶ X.scm) (b : Y.Sec) :
    Y.inspect (x ≫ u.scm) b = X.inspect x (u.res b) :=
  rfl

lemma inspect_map (x : Spec (.of A) ⟶ X.scm) (i : A →+* B) (b : X.Sec) :
    X.inspect (spMap i ≫ x) b = i (X.inspect x b) := by
  rw [inspect, Scheme.Hom.comp_appTop, Category.assoc, spMap, Scheme.ΓSpecIso_naturality]
  rfl

lemma inspect_eval (x : spec R ⟶ X) : X.inspect x.scm = x.eval := rfl

def extract (X : Land) (j : X.scm ⟶ Spec (.of B)) : B →+* X.Sec :=
  ((Scheme.ΓSpecIso _).inv ≫ j.appTop).hom

lemma inspect_extract {x : Spec (.of A) ⟶ X.scm} {j : X.scm ⟶ Spec (.of B)}
    {a : B →+* A} (h : x ≫ j = spMap a) (b : B) :
    X.inspect x (X.extract j b) = a b := by
  change ((Scheme.ΓSpecIso _).inv ≫ (x ≫ j).appTop ≫ (Scheme.ΓSpecIso _).hom) b = _
  rw [h, spMap, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

lemma inspect_ext {s t : X.Sec}
    (h : ∀ {A : Type} [CommRing A] (x : Spec (.of A) ⟶ X.scm), X.inspect x s = X.inspect x t) :
    s = t := by
  apply Scheme.OpenCover.ext_elem s t X.scm.affineCover
  intro i
  exact (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective (h (X.scm.affineCover.f i))

section
-- Generic comparison, for both the absolute and relative cases.
variable {D : Type} [CommRing D] {Z : Sch D} (j : Z.scheme.left ≅ X.scm)

def readFunc : Z.Func →+* X.Sec :=
  X.extract (j.inv ≫ Z.funcProbe)

lemma inspect_readFunc {a : D →+* A} (z : Z.pt a) (s : Z.Func) :
    X.inspect (Z.probe z ≫ j.hom) (readFunc j s) = Z.eval z s :=
  inspect_extract (by rw [Category.assoc, Iso.hom_inv_id_assoc]; exact (Sch.spMap_eval z).symm) s

lemma readFunc_bijective : Function.Bijective (readFunc j) := by
  refine ⟨fun s t h => Sch.func_ext fun z => by
    rw [← inspect_readFunc j z s, ← inspect_readFunc j z t, h], fun s => ?_⟩
  obtain ⟨t, ht⟩ := Z.exists_func (fun z => X.inspect (Z.probe z ≫ j.hom) s)
    (fun i w z => by rw [Sch.probe_map, Category.assoc, inspect_map])
  refine ⟨t, inspect_ext fun x => ?_⟩
  obtain ⟨a, z, hz⟩ := Sch.exists_probe (x ≫ j.inv)
  rw [← j.eq_comp_inv.mp hz, inspect_readFunc, ht]

end

/-- Comparison between global functions and those on the absolute point functor. -/
def absoluteFunc (X : Land) : X.Sec ≃+* X.absolute.Func :=
  (RingEquiv.ofBijective _ (readFunc_bijective X.absoluteIso)).symm

/-- Comparison between global functions and those on the relative point functor. -/
def Arrow.viewFunc (f : X ⟶ spec R) : X.Sec ≃+* f.view.Func :=
  (RingEquiv.ofBijective _ (readFunc_bijective f.viewIso)).symm

lemma eval_absoluteFunc {a : ℤ →+* A} (x : X.absolute.pt a) (s : X.Sec) :
    X.absolute.eval x (X.absoluteFunc s) = X.inspect x s := by
  rw [← inspect_readFunc X.absoluteIso, absoluteIso_probe]
  exact congrArg _ (X.absoluteFunc.symm_apply_apply s)

lemma eval_viewFunc {a : R →+* A} (x : f.view.pt a) (s : X.Sec) :
    f.view.eval x (f.viewFunc s) = X.inspect x.val s := by
  rw [← inspect_readFunc f.viewIso, viewIso_probe]
  exact congrArg _ (f.viewFunc.symm_apply_apply s)

lemma absoluteFunc_res (u : X ⟶ Y) (s : Y.Sec) :
    X.absoluteFunc (u.res s) = u.absolute.pullFun (Y.absoluteFunc s) :=
  Sch.func_ext fun _ => by rw [Sch.eval_pullFun, eval_absoluteFunc, eval_absoluteFunc]; rfl

lemma viewBc_pullFun (h : u ≫ q = f ≫ specMap i) (s : Y.Sec) :
    (u.viewBc i h).pullFun (q.view.funcBc i (q.viewFunc s)) = f.viewFunc (u.res s) :=
  Sch.func_ext fun _ => by
    rw [Sch.eval_pullFun, Sch.eval_funcBc, eval_viewFunc, eval_viewFunc]
    rfl

end BSD.Moon.Land

end OAI.NumberTheory.BirchSwinnertonDyer
