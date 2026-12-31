module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Good
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
public import OAI.NumberTheory.Langlands.ResidueGal
import OAI.NumberTheory.Langlands.ResidueGalSurjective

/-!
# Passing to the residue field

A finite type stage in a number field lands in the integers at almost
all places. There is then a connecting diagram of geometric points.
The criterion for specialization we will use: an intertwiner for
the Galois actions and endomorphism on realizations.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open NumberTheory.Langlands

open Filter IsLocalRing CategoryTheory

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

structure Landing (R : Stage F) (v : FinPlace F) where
  lift : R →+* integers v.Comp
  lift_coe (x) : (lift x : v.Comp) = v.loc.base (R.inc x)

lemma eventually_landing (R : Stage F) : ∀ᶠ v in cofinite, Nonempty (Landing R v) := by
  obtain ⟨s,e⟩ := R.property
  have hs : ∀ᶠ v : FinPlace F in cofinite,
      ∀ x ∈ s, v.loc.base x ∈ integers v.Comp := by
    rw [eventually_all_finset]
    exact fun x _ => Place.eventually_iff_finite.mp (Place.eventually_algebraMap_mem_ring x)
  refine hs.mono fun v h => ?_
  let u := (integers v.Comp).toSubring.comap v.loc.base
  let t : Subalgebra ℤ F := ⟨u.toSubsemiring, intCast_mem u⟩
  have hr : R.val ≤ t := e ▸ Algebra.adjoin_le (show (s : Set F) ⊆ t from h)
  exact ⟨⟨(v.loc.base.comp R.inc).codRestrict _ (fun x => hr x.property), fun _ => rfl⟩⟩

namespace Landing

variable {R : Stage F} {v : FinPlace F} (d : Landing R v)

def red : R →+* resField v.Comp := (residue _).comp d.lift

abbrev L (v : FinPlace F) := AlgClosure v.Comp

def mid : R →+* integers (L v) := (algebraMap _ _).comp d.lift

lemma red_bar : (algebraMap _ (resField (L v))).comp d.red = (residue _).comp d.mid :=
  RingHom.ext (fun x => ResidueField.algebraMap_residue (d.lift x))

lemma inc_bar : v.loc.bar.comp ((algebraMap _ _).comp R.inc) =
    (algebraMap _ (L v)).comp d.mid := by
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply,RingHom.comp_apply,v.loc.commutes,← d.lift_coe]
  exact (integers.coe_algebraMap (L v) (d.lift x)).symm

lemma gal_mid (σ : AbsGal v.Comp) :
    (integers.gal _ _ σ).toRingEquiv.toRingHom.comp d.mid = d.mid :=
  RingHom.ext (fun x => (integers.gal _ _ σ).commutes (d.lift x))

include d in
lemma neZero {l : ℕ} (h : IsUnit (l : R)) : NeZero (l : resField (L v)) := by
  have h' := (h.map ((algebraMap _ (resField (L v))).comp d.red)).ne_zero
  rw [map_natCast] at h'
  exact ⟨h'⟩

end Landing

open Landing

variable [Cohomology] [FiniteDimensionality]

lemma specializes {v : FinPlace F} {X : Var F} {g : End X.obj}
    {Y : Var (resField v.Comp)} {h : End Y.obj}
    {l : ℕ} [Fact l.Prime] [NeZero (l : resField (L v))] {i : ℕ}
    (e : X.realization l i (AlgClosure F) ≃ₗ[ℚ_[l]] Y.realization l i (resField (L v)))
    (galois : ∀ σ : AbsGal v.Comp, Matches e
      ((X.realization l i _).ρ (v.loc.galMap σ))
      ((Y.realization l i _).ρ (residueGal _ _ σ)))
    (endo : Matches e (pull l i _ g).toLinearMap (pull l i _ h).toLinearMap) :
    X.Specializes g l i v Y h (resField (L v)) := by
  refine ⟨?_, e.baseChange .., ?_, endo.base _⟩
  · intro σ hσ
    have m := galois σ
    rw [residueGal_eq_frob,(AbsGal.mem_inertia _ _).mp hσ,map_one,map_one] at m
    have h := m.symm.eq_conj.trans (LinearEquiv.conj_id _)
    change ((X.realization l i _).ρ (v.loc.galMap σ)).baseChange _ = _
    rw [h]
    exact LinearMap.baseChange_id
  · have m := galois (AbsGal.gFrob _)
    rw [residueGal_eq_frob,AbsGal.degree_gFrob,ofAdd_neg,map_inv,ZHat.frob_one] at m
    exact m.base _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
