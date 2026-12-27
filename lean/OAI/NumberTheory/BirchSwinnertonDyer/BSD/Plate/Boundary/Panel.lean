module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TailBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Words
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GAGALocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Expansion

/-!
# Algebraic sections on plaques as modules

Write sections over a plaque on the monomial basis (`panel`),
identifying them linearly over the base ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


open BSD.Common
open scoped BSD.Common.Analytic

namespace Boundary.Plaque

variable {R : Type} [CommRing R] {X : QP R}
         {D : Boundary X} (p : D.Plaque)

def panelRaw (f : Finset p.ι → p.c.S) : X.Raw :=
  ∑ s, p.c.value (f s) • p.mono s

lemma panelRaw_apply (f) (x : X.space.All) :
    p.panelRaw f x = ∑ s, p.c.value (f s) x • p.mono s x := by
  simp only [panelRaw,Finset.sum_apply,Pi.smul_apply']

lemma valid_panelRaw (f) :
    ∀ x ∈ p.c.region, D.Valid .alg (p.panelRaw f) x := by
  intro x hx
  unfold panelRaw
  refine Valid.sum _ (fun s _ => ?_)
  have hp : (View.alg (R := R)).atPt (X := X) x ∈ p.c.region := hx
  refine (p.valid_mono hp s).smul ?_
  exact .of_algAt (p.c.algAt hx (f s))

/-- Basis description of sections over a plaque. -/
def panel : letI := p.c.a.toAlgebra
    (Finset p.ι → p.c.S) →ₗ[R] (D.forms .alg).ΓOn p.c.region := by
  letI := p.c.a.toAlgebra
  refine { toFun := fun f => D.secOn .alg _ _ (p.valid_panelRaw f)
           map_add' := ?_
           map_smul' := ?_ }
  · intro f g
    rw [D.secOn_add, D.secOn_eq _ _ _ p.c.isOpen_region]
    intro x _ _
    simp only [Pi.add_apply, panelRaw_apply,p.c.value_add,add_smul,Finset.sum_add_distrib]

  · intro r f
    refine Eq.trans ?_ (D.smul_secOn .alg (p.valid_panelRaw f) r).symm
    apply (D.secOn_eq _ _ _ p.c.isOpen_region).mpr
    intro x hx _
    change p.panelRaw (r • f) x = x.r r • p.panelRaw f x
    rw [panelRaw_apply,panelRaw_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    change p.c.value (p.c.a r * f s) x • p.mono s x = _
    rw [p.c.value_mul, Pi.mul_apply, p.c.value_a hx, mul_smul]

lemma panel_bijective [GoodBase R] : Function.Bijective p.panel := by
  have claim (s) : ∃! f, p.panel f = s := by
    obtain ⟨α,ha,rfl⟩ := D.exists_secOn _ p.c.isOpen_region s
    apply (existsUnique_congr _).mp (p.existsUnique_mono α ha)
    intro f
    rw [eq_comm, show p.panel f = D.secOn .alg _ _ (p.valid_panelRaw f) from rfl,
      D.secOn_eq _ _ _ p.c.isOpen_region]
    simp only [panelRaw_apply]
    rfl
  exact ⟨fun _ _ e => (claim _).unique e rfl, fun s => (claim s).exists⟩


variable {S : Type} [CommRing S] (a : R →+* S)

lemma bc_maps : Set.MapsTo (X.bcAll a) (p.bc a).c.region p.c.region :=
  by rw [p.bc_region]; exact fun _ hx => hx

lemma panel_bc (f) :
    (D.formsBC a).ΓOn (p.bc_maps a) (p.panel f) =
      (p.bc a).panel (fun s => p.c.bcMap a (f s)) := by
  refine ((D.actsBC a).secOn (p.bc_maps a) (p.valid_panelRaw f)).trans ?_
  apply ((D.bc a).secOn_eq .alg _ ((p.bc a).valid_panelRaw _) (p.bc a).c.isOpen_region).mpr
  intro x _ _
  change X.rawBC a (p.panelRaw f) x = _
  rw [QP.rawBC_apply,panelRaw_apply,panelRaw_apply]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [p.mono_bc a s, QP.rawBC_apply]
  congr 1
  exact (congrFun (p.c.bc_value a _) x).symm

lemma panel_countable {k : Type} [Field k] {X : QP k} {D : Boundary X}
    [GoodBase k] (p : D.Plaque) :
    CountableRank k ((D.forms .alg).ΓOn p.c.region) := by
  let := p.c.a.toAlgebra
  have : Algebra.FiniteType k p.c.S := p.c.finiteType
  exact CountableRank.of_surjective p.panel p.panel_bijective.surjective
    (CountableRank.pi (fun _ => CountableRank.of_finiteType))

open CategoryTheory CommRingCat in
private lemma of_pushout
    {A B : Type} [CommRing A] [CommRing B]
    (i : R →+* A) (j : S →+* B) (b : A →+* B)
    (h : IsPushout (ofHom a) (ofHom i) (ofHom j) (ofHom b)) :
    letI := i.toAlgebra
    letI := j.toAlgebra
    IsBC a b := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := a.toAlgebra
  let := b.toAlgebra
  let := (j.comp a).toAlgebra
  have : IsScalarTower R S B := .of_algebraMap_eq' rfl
  have : IsScalarTower R A B := .of_algebraMap_eq' (congrArg Hom.hom h.w)
  have hp : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp h
  exact IsBC.of_isBaseChange hp.out

lemma bc_panel [GoodBase R] [GoodBase S] :
    ((D.formsBC a).ΓOn (p.bc_maps a)).BC a := by
  let := p.c.a.toAlgebra
  let := (p.bc a).c.a.toAlgebra
  have hp : IsBC a (p.c.bcMap a) :=
    of_pushout a _ _ _ (p.c.bc_pushout a)
  exact (IsBC.pi (fun _ : Finset p.ι => hp)).transport
    (.of_linear p.panel) (.of_linear (p.bc a).panel)
    p.panel_bijective (p.bc a).panel_bijective
    (fun f => (p.panel_bc a f).symm)


lemma panel_countable_tail {k : Type} [Field k] [GoodBase k] {X : QP k} {D : Boundary X}
    (p : D.Plaque) (i : ℤ) :
    CountableRank k (((D.forms .alg).tail i).sheaf.ΓOn p.c.region) :=
  let u := (D.forms .alg).tail i
  CountableRank.of_injective ((u.ι_linear k).on _).map (u.injective_ι.on _) p.panel_countable

lemma bc_panel_preimage [GoodBase R] [GoodBase S] :
    ((D.formsBC a).ΓOn (Set.mapsTo_preimage (X.bcAll a) p.c.region)).BC a := by
  suffices ∀ (U) (h : Set.MapsTo (X.bcAll a) U p.c.region),
      (p.bc a).c.region = U → ((D.formsBC a).ΓOn h).BC a from this _ _ (p.bc_region a)
  rintro _ _ rfl
  exact p.bc_panel a

end Boundary.Plaque

theorem Boundary.countable_sections_panel {k : Type} [Field k] [GoodBase k]
    {X : QP k} (D : Boundary X) : CountableRank k (D.forms .alg).Γ :=
  CountableRank.sections D _ (fun p => p.panel_countable)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
