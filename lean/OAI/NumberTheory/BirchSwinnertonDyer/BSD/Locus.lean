module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Hyper

/-! # Non-vanishing loci of maps of vector bundles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory

universe v u

namespace BSD.Plate.QP
open AlgebraicGeometry Sch
open scoped BSD.P6.PathMark.VB

variable {X Y Z : QP ℚ}


theorem lift_range_test (i : Y ⟶ X) [IsImmersion i.hom.scheme.left]
    (u : Z ⟶ X) (h : ∀ x, u.hom.allApp x ∈ Set.range i.hom.allApp) :
    ∃ v, v ≫ i = u :=
  lift_test _ _ fun r x => (i.hom.mem_range_allApp _).mp (h ⟨r,x⟩)

/-- A specified open locus. -/
structure Aperture (X : QP ℚ) where
  space : QP ℚ
  ι : space ⟶ X
  [imm : IsOpenImmersion ι.hom.scheme.left]

attribute [instance] Aperture.imm

namespace Aperture

def range (A : Aperture X) := Set.range A.ι.hom.allApp

instance (A : Aperture X) : Mono A.ι where
  right_cancellation := by
    intro _ u v h
    have := (mono_scheme_iff A.ι.hom).mp inferInstance
    exact hom_ext ((cancel_mono A.ι.hom).mp (congrArg Hom.hom h))

theorem exists_open {S : Set X.space.All} (h : IsOpen S) :
    ∃ A : Aperture X, A.range = S := by
  obtain ⟨U,hU,rfl⟩ := h
  let V := OpenSub.ofOpens (X := X.space) ⟨U,hU⟩
  let i := X.incl V inferInstance
  refine ⟨⟨_,i⟩, ?_⟩
  change Set.range V.ι.allApp = _
  rw [V.ι.range_allApp,V.range_ι,OpenSub.opens_ofOpens]
  rfl

def ofOpen {S : Set X.space.All} (h : IsOpen S) : Aperture X :=
  (exists_open h).choose

theorem range_ofOpen {S : Set X.space.All} (h : IsOpen S) :
    (ofOpen h).range = S :=
  (exists_open h).choose_spec

theorem factors (A : Aperture X) (u : Y ⟶ X) :
    (∃ v, v ≫ A.ι = u) ↔ ∀ x, u.hom.allApp x ∈ A.range :=
  ⟨by rintro ⟨v,rfl⟩ x; exact ⟨v.hom.allApp x,rfl⟩,lift_range_test _ _⟩

def lift (A : Aperture X) (u : Y ⟶ X) (h : ∀ x, u.hom.allApp x ∈ A.range) :
    Y ⟶ A.space :=
  ((A.factors u).mpr h).choose

theorem lift_ι (A : Aperture X) (u : Y ⟶ X) (h) :
    A.lift u h ≫ A.ι = u :=
  ((A.factors u).mpr h).choose_spec

end Aperture

variable {C : Type u} [Category.{v} C]

/-- Open subfamily of a diagram. -/
structure Apertures (X : C ⥤ QP ℚ) where
  obj i : Aperture (X.obj i)
  respects {i j} (f : i ⟶ j) :
    Set.MapsTo (X.map f).hom.allApp (obj i).range (obj j).range

namespace Apertures
variable {X Y : C ⥤ QP ℚ}
variable (A : Apertures X)

def map {i j} (f : i ⟶ j) : (A.obj i).space ⟶ (A.obj j).space :=
  (A.obj j).lift ((A.obj i).ι ≫ X.map f) fun x => A.respects f ⟨x,rfl⟩

theorem naturality {i j} (f : i ⟶ j) :
    A.map f ≫ (A.obj j).ι = (A.obj i).ι ≫ X.map f :=
  Aperture.lift_ι ..

@[instance_reducible]
def space : C ⥤ QP ℚ where
  obj i := (A.obj i).space
  map := A.map
  map_id i := by
    rw [← cancel_mono (A.obj i).ι,A.naturality,X.map_id]
    rfl
  map_comp {i j k} f g := by
    rw [← cancel_mono (A.obj k).ι,A.naturality,X.map_comp,
      Category.assoc,A.naturality,← Category.assoc (A.map f),A.naturality]
    rfl

def ι : A.space ⟶ X := ⟨fun i => (A.obj i).ι,fun _ _ => A.naturality⟩

theorem factors (u : Y ⟶ X) (h : ∀ i x, (u.app i).hom.allApp x ∈ (A.obj i).range) :
    ∃ v, v ≫ A.ι = u := by
  choose v k using fun i => ((A.obj i).factors _).mpr (h i)
  exact ⟨⟨v, by
    intro i j f
    erw [← cancel_mono (A.obj j).ι, Category.assoc,k,Category.assoc,A.naturality,
      ← Category.assoc (v i),k,u.naturality]⟩,NatTrans.ext (funext k)⟩

end Apertures
end BSD.Plate.QP

namespace BSD.P6.PathMark
namespace VB
open Sch Filter Topology
variable {X Y : QP ℚ} {E F L : VB X}

theorem event_nonzero {v : E.Raw} {x} (hv : E.Valid v x) (hx : v x ≠ 0) :
    ∀ᶠ y in 𝓝 x, v y ≠ 0 := by
  obtain ⟨I,_,s,hs⟩ := E.ribbon x
  obtain ⟨a,ha,k⟩ := hs.self_of_nhds.spans hv
  obtain ⟨i,hi⟩ : ∃ i, a i x ≠ 0 := by
    contrapose! hx
    simpa [hx] using k.self_of_nhds.symm
  filter_upwards [hs,k,(ha i).eventually_ne hi] with y hy ky ny he
  exact ny ((Fintype.linearIndependent_iff.mp hy.linear) _ (ky.trans he) i)

theorem Hom.isOpen_ne (f : E ⟶ F) : IsOpen {x | f.atPt x ≠ 0} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨I,_,s,hs⟩ := E.ribbon x
  have b := hs.self_of_nhds
  obtain ⟨i,hi⟩ : ∃ i, f.atPt x (s i x) ≠ 0 := by
    by_contra! k
    exact hx (b.basis.ext fun i => by rw [b.basis_apply]; exact k i)
  filter_upwards [event_nonzero (f.valid (b.valid i)) hi] with y hy
  intro he
  exact hy (by rw [act_apply,he]; rfl)

theorem surject_ne (l : L.Rank 1) (f : E ⟶ L) (x) :
    Function.Surjective (f.atPt x) ↔ f.atPt x ≠ 0 := by
  constructor
  · intro h e
    have := l.nontrivial x
    obtain ⟨y,hy⟩ := exists_ne (0 : L.fiber x)
    obtain ⟨v,rfl⟩ := h y
    exact hy (by rw [e]; rfl)
  · intro h
    obtain ⟨v,hv⟩ : ∃ v, f.atPt x v ≠ 0 := by
      by_contra! k
      exact h (LinearMap.ext k)
    exact surjective_of_nonzero (l x) hv

/-- Locus where both maps are nonzero. -/
def aperture (f : E ⟶ L) (g : F ⟶ L) : QP.Aperture X :=
  .ofOpen (f.isOpen_ne.inter g.isOpen_ne)

theorem mem_aperture (f : E ⟶ L) (g : F ⟶ L) (x) :
    x ∈ (aperture f g).range ↔ f.atPt x ≠ 0 ∧ g.atPt x ≠ 0 := by
  rw [aperture, QP.Aperture.range_ofOpen]
  rfl

theorem through_aperture (l : L.Rank 1) (f : E ⟶ L) (g : F ⟶ L) (u : Y ⟶ X) :
    (∀ y, u.hom.allApp y ∈ (aperture f g).range) ↔ Surj (f.pull u) ∧ Surj (g.pull u) := by
  simp only [mem_aperture, Surj, pull_atPt, ← surject_ne l, forall_and]
  rfl

/-! ### Nonzero tuple -/
open QP
variable (I : Type) [Finite I]

def puncturedOpen : Aperture (affine ℚ I) :=
  aperture (affineTuple I) (affineTuple I)

@[instance_reducible]
def punctured := (puncturedOpen I).space

def puncturedι : punctured I ⟶ affine ℚ I := (puncturedOpen I).ι

instance : Mono (puncturedι I) := (inferInstance : Mono (puncturedOpen I).ι)

instance : AlgebraicGeometry.IsOpenImmersion (puncturedι I).hom.scheme.left :=
  Aperture.imm _

theorem punctured_factor (u : X ⟶ affine ℚ I) :
    (∃ v, v ≫ puncturedι I = u) ↔ Surj ((affineTuple I).pull u) := by
  unfold puncturedι punctured
  rw [Aperture.factors,puncturedOpen,through_aperture (one_rank _),and_self]

theorem punctured_range (a : ℚ →+* ℂ) (x : I → ℂ) :
    x ∈ Set.range ((puncturedι I).hom.app a) ↔ x ≠ 0 := by
  let y : (affine ℚ I).space.All := ⟨a,x⟩
  rw [← (puncturedι I).hom.mem_range_allApp y]
  change y ∈ (puncturedOpen I).range ↔ _
  rw [puncturedOpen,mem_aperture,and_self]
  rw [Ne,Ne, not_iff_not]
  constructor
  · intro h
    exact funext fun i => (affineTuple_gen y i).symm.trans (by rw [comp_value,h]; rfl)
  · intro h
    let f := affineTuple I
    change f.atPt y = 0
    rw [← write_gen f]
    cases nonempty_fintype I
    refine LinearMap.ext fun v => ?_
    rw [write_atPt]
    have k i : (gen _ i ≫ f).value y = 0 := (affineTuple_gen y i).trans (congrFun h i)
    simp [k]

end VB
namespace VRep
open QP
variable {C : Type u} [Category.{v} C] {X Y : C ⥤ QP ℚ} {E F L : VRep X}

theorem arrow_nonzero (f : E ⟶ L) {i j} (a : i ⟶ j)
    (x) (h : (f.app i).atPt x ≠ 0) :
    (f.app j).atPt ((X.map a).hom.allApp x) ≠ 0 := by
  intro he
  refine h (LinearMap.ext fun v => VB.inj (L.arrow a) x ?_)
  have k := congrArg (fun t => t.atPt x v) (f.arrow a)
  erw [VB.comp_atPt,VB.pull_atPt,he,LinearMap.zero_comp,VB.comp_atPt] at k
  simpa using k.symm

def aperture (f : E ⟶ L) (g : F ⟶ L) : Apertures X where
  obj i := VB.aperture (f.app i) (g.app i)
  respects a x h := by
    rw [VB.mem_aperture] at h ⊢
    exact ⟨arrow_nonzero _ _ _ h.1,arrow_nonzero _ _ _ h.2⟩

theorem aperture_lift (l : L.Rank 1) (f : E ⟶ L) (g : F ⟶ L)
    (u : Y ⟶ X) (h : Surj (f.pull u)) (k : Surj (g.pull u)) :
    ∃ v, v ≫ (aperture f g).ι = u :=
  Apertures.factors _ _ fun i => (VB.through_aperture (l i) _ _ _).mpr ⟨h i,k i⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep
