module

public import OAI.NumberTheory.Langlands.AG.Grass.Lift
public import OAI.NumberTheory.Langlands.AG.QC.TensorHom
public import OAI.NumberTheory.Langlands.AG.BundTensor
public import OAI.NumberTheory.Langlands.AG.QC.Total
public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
public import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Cutting out a section of a Grassmannian

Geometry used to normalize a certain operational Euler class without
reducing to a local situation or an ordinary scheme test.

Given a quotient `p : E → L` of rank `r`, with kernel `R`, the corresponding
section of Gr(E,r) is precisely the zero locus of the canonical section of
Hom(R,Q). To compare to a *fixed* bundle on the base, take `T` to be the space
over the Grassmannian of isomorphisms Q ≅ L. It is equally the open of
surjections in Hom(E,L).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space QC Grass

variable {k : Type} [CommRing k] {X : Space k}
variable {A : CommAlgCat.{0} k}

namespace PB

open Algebra.Langlands

variable (E : Bund X) {M : QC X} {r : ℕ}

/-- Map as a section. -/
def homSec (p : E.obj ⟶ M) : (homObj E M).Sec where
  eval x := p.appL x
  naturality φ h := (E.obj.isBC φ h).ext fun m =>
    ((E.obj.isBC φ h).mapHom_apply (M.mapL φ h) _ _).trans (p.naturality φ h m).symm

/-- Tautological morphism over the Hom bundle. -/
def tautHom (M : QC X) :
    (pull (homObj E M).totalProj).obj E.obj ⟶ (pull (homObj E M).totalProj).obj M :=
  QC.Hom.mk' (fun x => x.2) (by
    rintro A B x _ φ rfl m
    exact happ_map φ rfl x.2 m)

variable (R : Bund X) (L : QC X)

/-- Bundle with the canonical section. -/
abbrev cutBundle (r : ℕ) : QC (Grass E.obj r) :=
  homObj ((Bund.pull (π E.obj r)).obj R) (Q E.obj r)

/-- Section. -/
def sigma (i : R.obj ⟶ E.obj) (r : ℕ) : (cutBundle E R r).Sec :=
  homSec _ ((pull (π E.obj r)).map i ≫ q E.obj r)

variable (hL : L.HasRank r) (p : E.obj ⟶ L) (hp : Surjective p)
    (i : R.obj ⟶ E.obj)
    (hi : ∀ ⦃A⦄ (x : X A), Function.Injective (i.app x))
    (h : ∀ ⦃A⦄ (x : X A), Function.Exact (i.app x) (p.app x))

/-- The section of the Grassmannian. -/
abbrev sectionMap (hL : L.HasRank r) (p : E.obj ⟶ L) (hp : Surjective p) :
    X ⟶ Grass E.obj r :=
  lift (𝟙 X) E.obj hL p hp

private lemma ker_eq {S : Type} [CommRing S] {M N P : Type}
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P]
    {f : M →ₗ[S] N} {g : M →ₗ[S] P} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hn : HasRank S N r) (hp : HasRank S P r)
    (h : f.ker ≤ g.ker) :
    f.ker = g.ker := by
  have hs : Function.Surjective (descLinear hf g h) := by
    intro y
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨_, descLinear_apply ..⟩
  refine le_antisymm h fun x hx => hn.injective_of_surjective hp hs ?_
  rw [descLinear_apply, map_zero]
  exact hx

include h in
private lemma sigma_zero (x : X A) :
    (sigma E R i r).eval ((sectionMap E L hL p hp).app x) = 0 := by
  refine LinearMap.ext fun v => ?_
  let y := (sectionMap E L hL p hp).app x
  change i.app x v ∈ ((q E.obj r).appL y).ker
  rw [ker_q]
  exact (h x _).mpr ⟨v, rfl⟩

include h in
private lemma eq_of_zero (y : Grass E.obj r A) (hy : (sigma E R i r).eval y = 0) :
    (sectionMap E L hL p hp).app y.base = y := by
  refine congrArg (Point.mk y.base) (QuotientPoint.ext ?_)
  change (p.appL y.base).ker = y.pt.kernel
  rw [← ker_q]
  refine ker_eq (hp _) (surjective_q_app y) (hL _) (hasRank_Q _ _ _) ?_
  intro v hv
  obtain ⟨w, rfl⟩ := (h _ _).mp hv
  exact LinearMap.congr_fun hy w

include h in
lemma section_pb :
    IsPullback (sectionMap E L hL p hp) (sectionMap E L hL p hp)
      (totalLift (M := cutBundle E R r) (𝟙 _) 0)
      (totalLift (𝟙 _) (sigma E R i r)) := by
  refine isPullback_of_app ?_ ?_ ?_
  · exact hom_ext fun _ x => congrArg (Sigma.mk _) (sigma_zero E R L hL p hp i h x).symm
  · intro A x y e _
    exact congrArg Point.base e
  · intro A y y' e
    obtain ⟨rfl, hs⟩ := Sigma.mk.inj e
    exact ⟨_, eq_of_zero E R L hL p hp i h y hs.eq.symm,
      eq_of_zero E R L hL p hp i h y hs.eq.symm⟩

/-- Restrict along `i`. -/
abbrev restriction (i : R.obj ⟶ E.obj) : homObj E L ⟶ homObj R L :=
  homObjMap _ _ i (𝟙 _)

private lemma exists_left {S : Type} [CommRing S] {M N P : Type}
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P]
    {f : M →ₗ[S] N} {g : N →ₗ[S] P} (he : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hp : Module.Projective S P) :
    ∃ l : N →ₗ[S] M, ∀ m, l (f m) = m := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  obtain ⟨e, h, -⟩ := he.splitSurjectiveEquiv hf ⟨s, hs⟩
  refine ⟨LinearMap.fst .. |>.comp e.toLinearMap, fun m => ?_⟩
  rw [h]
  simp

include hi h hp hL in
lemma restriction_surjective : Surjective (restriction E R L i) := by
  intro A x (g : R.obj.obj x →ₗ[A] L.obj x)
  obtain ⟨l, hl⟩ := exists_left (f := i.appL x) (g := p.appL x)
    (h x) (hi x) (hp x) (hL x).projective
  refine ⟨g.comp l, LinearMap.ext fun v => ?_⟩
  exact congrArg g (hl v)

/-- Tautological quotient as bundle. -/
abbrev quot (r : ℕ) : Bund (Grass E.obj r) := ⟨_, (hasRank_Q _ _).isBundle⟩

/-- Bundle of homomorphisms Q → L. -/
abbrev target (r : ℕ) : QC (Grass E.obj r) :=
  homObj (quot E r) ((pull (π _ _)).obj L)

/-- Compose precomposition and forget base point. -/
def forget (r : ℕ) : (target E L r).total ⟶ (homObj E L).total :=
  totalMap (homObjMap (quot E r) ((Bund.pull (π _ _)).obj E)
    (q E.obj r) (𝟙 ((pull (π _ _)).obj L))) ≫
  totalPull (π _ _) (homObj E L)

private lemma forget_kernel (y : Grass E.obj r A) (g : (target E L r).obj y)
    (hg : Function.Surjective (happL g)) (hL : L.HasRank r) :
    ((happL g).comp ((q E.obj r).appL y)).ker = y.pt.kernel := by
  rw [← ker_q]
  have hi := (hasRank_Q E.obj r y).injective_of_surjective (hL y.base) hg
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  exact ⟨fun e => hi (e.trans (map_zero _).symm), fun e => by rw [e, map_zero]⟩

include hL in
private lemma forget_inj (u v : (target E L r).total A)
    (hu : Function.Surjective (happL u.2)) (hv : Function.Surjective (happL v.2))
    (e : (forget E L r).app u = (forget E L r).app v) : u = v := by
  obtain ⟨⟨x,y⟩, f⟩ := u
  obtain ⟨⟨_,z⟩, g⟩ := v
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e
  have h : (happL f).comp ((q E.obj r).appL ⟨x,y⟩) =
           (happL g).comp ((q E.obj r).appL ⟨x,z⟩) := e.eq
  have : y = z := QuotientPoint.ext <|
    (forget_kernel E L _ f hu hL).symm.trans
      ((congrArg LinearMap.ker h).trans (forget_kernel E L _ g hv hL))
  subst z
  refine congrArg (Sigma.mk _) (LinearMap.ext fun w => ?_)
  obtain ⟨m,rfl⟩ := surjective_q_app (M := E.obj) (r := r) ⟨x,y⟩ w
  exact LinearMap.congr_fun h m

include hL in
private lemma forget_range (v : (homObj E L).total A) :
    (∃ u : (target E L r).total A, Function.Surjective (happL u.2) ∧
      (forget E L r).app u = v) ↔ Function.Surjective (happL v.2) := by
  constructor
  · rintro ⟨u, h, rfl⟩
    exact h.comp (surjective_q_app u.1)
  · obtain ⟨x, (g : E.obj.obj x →ₗ[A] L.obj x)⟩ := v
    intro hg
    let e := g.quotKerEquivOfSurjective hg
    let y : Grass E.obj r A := ⟨x, g.ker, (hL x).equiv e.symm⟩
    exact ⟨⟨y, e.toLinearMap⟩, e.surjective, rfl⟩

variable (k) in
/-- Input on openness of surjectivity. -/
def SurjOpen : Prop :=
  ∀ (Y : Space k) (M N : QC Y) (f : M ⟶ N), N.IsBundle →
    ∃ s : Set Y.Pt, IsOpen s ∧ ∀ ⦃A⦄ (y : Y A),
      Function.Surjective (f.app y) ↔ ∀ z, point y z ∈ s

private lemma surjOpen (L : QC X) (so : SurjOpen k) (hL : L.IsBundle) :
    ∃ s : Set (homObj E L).total.Pt, IsOpen s ∧ ∀ ⦃A⦄ (y : (homObj E L).total A),
      Function.Surjective (happL y.2) ↔ ∀ z, point y z ∈ s :=
  so _ _ _ (tautHom E L) (hL.pull _)

variable {T : Space k}

/-- Projection back to the Grassmannian. -/
abbrev back (j : T ⟶ (target E L r).total) : T ⟶ Grass E.obj r :=
  j ≫ (target E L r).totalProj

lemma torsor (so : SurjOpen k) :
    ∃ (T : Space k) (j : T ⟶ (target E L r).total), OpenImm j ∧
      OpenImm (j ≫ forget E L r) ∧
      (∀ ⦃A⦄ (t : T A), Function.Surjective (happL (j.app t).2)) ∧
      ∃ u : X ⟶ T, u ≫ back E L j = sectionMap E L hL p hp := by
  obtain ⟨s,hs,es⟩ := surjOpen (quot E r) _ so (hL.isBundle.pull (π E.obj r))
  obtain ⟨t,ht,et⟩ := surjOpen E L so hL.isBundle
  let D := (target E L r).total.onSet s
  have surj {A} (x : D.space A) := (es x.val).mpr x.property
  have : Mono (D.ι ≫ forget E L r) := (Space.mono_iff_injective _).mpr fun _ x y h =>
    Subtype.ext (forget_inj E L hL _ _ (surj x) (surj y) h)
  refine ⟨_, D.ι, openImm_onSet hs, .of_open _ ht ?_, @surj, ?_⟩
  · intro A v
    rw [← et, ← forget_range E L hL]
    exact ⟨fun ⟨x,h⟩ => ⟨_,surj x,h⟩, fun ⟨x,h,e⟩ => ⟨⟨x,(es x).mp h⟩,e⟩⟩
  · let d := sectionMap E L hL p hp
    let e : (pull d).obj (Q E.obj r) ≅ L := liftIso _ _ _ _ _
    let v : X ⟶ (target E L r).total :=
      totalLift d (homSec ((Bund.pull d).obj (quot E r)) e.hom)
    obtain ⟨u,hu⟩ := exists_lift_of_mono D.ι v
      (fun x => ⟨⟨_, (es (v.app x)).mp (Surjective.of_isIso e.hom x)⟩, rfl⟩)
    exact ⟨u, by rw [back, ← Category.assoc, hu]; rfl⟩

include hL in
lemma compare (j : T ⟶ (target E L r).total)
    (hj : ∀ ⦃A⦄ (t : T A), Function.Surjective (happL (j.app t).2)) :
    ∃ e : (pull (back E L j)).obj (cutBundle E R r) ≅
        (pull (back E L j ≫ π E.obj r)).obj (homObj R L),
      totalLift (back E L j ≫ π E.obj r)
          (((sigma E R i r).pull (back E L j)).map e.hom) =
        (j ≫ forget E L r) ≫ totalMap (restriction E R L i) := by
  let m : (pull (back E L j)).obj (Q E.obj r) ⟶
      (pull (back E L j ≫ π E.obj r)).obj L :=
    (pull j).map (tautHom (quot E r) _)
  have : IsIso m := isIso_of_app_bijective m fun _ t =>
    ⟨(hasRank_Q _ _ _).injective_of_surjective (hL _) (hj t), hj t⟩
  exact ⟨homObjIso ((Bund.pull (back E L j ≫ π E.obj r)).obj R)
    _ (Iso.refl _) (asIso m), rfl⟩

end PB
end OAI.NumberTheory.Langlands.AG
