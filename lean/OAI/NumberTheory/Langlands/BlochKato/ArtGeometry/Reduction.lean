module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Negative
public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Heights
public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Trait
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Residue
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.AIC
import Mathlib.RingTheory.Valuation.LocalSubring
import OAI.NumberTheory.Langlands.ResidueGalSurjective

/-!
# The alternating trace theorem via good reduction

Take a valuation ring in Fbar. For the closed fibre we can compute
over any algebraically closed extension of its residue field; use the
same residue field as for the local closure.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open AlgebraicGeometry.Langlands.EtaleTheory HTheory Var Landing IsLocalRing Filter

set_option autoImplicit false

namespace Strip

variable {F : Type} [Field F] [NumberField F] (v : FinPlace F)

def O : ValuationSubring (AlgClosure F) :=
  (integers (L v)).comap v.loc.bar

abbrev t := algebraMap (O v) (AlgClosure F)

abbrev Q := resField (L v)

def into : O v →+* integers (L v) :=
  (v.loc.bar.comp (t v)).codRestrict (integers (L v)) (fun x => x.property)

instance : IsLocalHom (into v) := by
  constructor
  intro x h
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
  have e : v.loc.bar (t v x) * b.val = 1 := congrArg Subtype.val hb
  have y : v.loc.bar ((t v x)⁻¹) = b.val := by rw [map_inv₀]; exact inv_eq_of_mul_eq_one_right e
  have mem : v.loc.bar ((t v x)⁻¹) ∈ integers (L v) := by rw [y]; exact b.property
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,mem⟩,Subtype.ext (v.loc.bar.injective ?_)⟩
  change v.loc.bar (t v x * _) = v.loc.bar 1
  rw [map_mul,y,e,map_one]

abbrev s : O v →+* Q v :=
  (residue _).comp (into v)


variable {v} {R : Stage F}

def start (d : Landing R v) : R →+* O v :=
  ((algebraMap F (AlgClosure F)).comp R.inc).codRestrict _ (by
    intro a
    have e := DFunLike.congr_fun d.inc_bar a
    change v.loc.bar _ = _ at e
    change v.loc.bar _ ∈ integers (L v)
    rw [e]
    exact (d.mid a).property)

lemma eventually_unit (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [NeZero ℓ] :
    ∀ᶠ v : FinPlace F in cofinite, IsUnit (ℓ : O v) := by
  let B : Stage F := Classical.ofNonempty
  have hb : (ℓ : B) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  obtain ⟨R,_,hu⟩ := Stage.invert hb
  refine (eventually_landing R).mono (fun _ d => ?_)
  simpa using hu.map (start d.some)

variable (v)

instance : StrictLocal (O v) :=
  StrictLocal.of_aic (AlgClosure F) (IsFractionRing.injective ..)
    (fun _ => IsIntegrallyClosed.algebraMap_eq_of_integral)

lemma arch [Concrete] [ProperBC] {ℓ : ℕ} [Fact ℓ.Prime]
    (hl : IsUnit (ℓ : O v)) (r : Roots (AlgClosure F) ℓ) :
    Nonempty (Arch (s v) (t v) r.wheel) := by
  obtain ⟨z,e⟩ := wheel_frac hl r
  exact ⟨⟨z,e,windows_local _,windows_frac,full_local _ hl⟩⟩


def spin (g : AbsGal v.Comp) : O v →+* O v :=
  ((v.loc.galMap g).toAlgHom.toRingHom.comp (t v)).codRestrict _ (by
    intro x
    change v.loc.bar (v.loc.galMap g (t v x)) ∈ integers (L v)
    rw [v.loc.bar_galMap]
    have h := (integers.gal _ _ g (into v x)).property
    rw [integers.coe_gal] at h
    exact h)

lemma spin_fixed (d : Landing R v) (g : AbsGal v.Comp) :
    (spin v g).comp (start d) = start d :=
  RingHom.ext (fun _ => Subtype.ext ((v.loc.galMap g).commutes _))

def little (g : AbsGal v.Comp) : Q v →+* Q v :=
  (residueGal _ _ g).toAlgHom.toRingHom

lemma spin_square (g : AbsGal v.Comp) :
    (little v g).comp (s v) = (s v).comp (spin v g) :=
  RingHom.ext (fun x => (residueGal_residue _ _ g (into v x)).trans
    (congrArg (residue _) (Subtype.ext ((integers.coe_gal ..).trans (v.loc.bar_galMap g (t v x)).symm))))

lemma inv_power_finite {k M : Type} [Field k] [Finite k] [Field M] [Algebra k M]
    [Algebra.IsAlgebraic k M] (n : ℕ) :
    IsPowerInverse (((finiteFrob k M)⁻¹ ^ n).toAlgHom.toRingHom) := by
  let := Fintype.ofFinite k
  obtain ⟨p,hp,m,h,e⟩ := FiniteField.card' k
  rw [← Nat.card_eq_fintype_card] at e
  refine ⟨p,m.val*n,h,CharP.of_ringHom_of_ne_zero (algebraMap k M) p h.ne_zero,fun x => ?_⟩
  change ((finiteFrob k M)⁻¹ ^ n) x ^ _ = _
  rw [pow_mul, ← e, ← finiteFrob_pow_apply, ← AlgEquiv.mul_apply, inv_pow, mul_inv_cancel]
  rfl

lemma inv_power (n : ℕ) : IsPowerInverse (little v (AbsGal.gFrob _ ^ n)) := by
  rw [little,map_pow,residueGal_eq_frob,AbsGal.degree_gFrob,ofAdd_neg,map_inv,ZHat.frob_one]
  exact inv_power_finite n

end Strip


attribute [local instance] etaleCohomology

open Strip

variable {F : Type} [Field F] [NumberField F]
  [Concrete] [FiniteDimensionality] [WheelNumbers] [AG.Grass.API]
  [ProperBC] [FilmAPI]

public theorem goodReduction (proj : ∀ (K : Type) [Field K], ProjectiveFacts K)
    {ℓ ℓ' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime]
    (z : Roots (AlgClosure F) ℓ) (z' : Roots (AlgClosure F) ℓ')
    {x y : Piece F} (w : Wire x y) (u : Wire y x) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ n : ℕ, ∃ q : ℚ,
      z.setting.alt w u (v.gFrob ^ n) = q ∧ z'.setting.alt w u (v.gFrob ^ n) = q := by
  obtain ⟨R,i,j,⟨f⟩,⟨l⟩⟩ := FilmAPI.produce w u
  filter_upwards [eventually_landing R,eventually_unit F ℓ,eventually_unit F ℓ'] with v hd h h'
  obtain ⟨d⟩ := hd
  intro n
  rw [FinPlace.gFrob,← map_pow]
  exact f.compare l (α := start d) rfl _ _ _ (spin_fixed v d _) (spin_square v _) rfl
    (inv_power v n) z z' (arch v h z) (arch v h' z')

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

attribute [local instance] etaleCohomology

variable [Concrete] [NumbersAPI] [RAdic.WheelLaws]
    (res : ∀ (K : Type) [Field K] [IsAlgClosed K], HasResolutions K)
include res

lemma wheelNumbers : WheelNumbers where
  numerical z := NumbersAPI.numerical (res _) _ (RAdic.WheelLaws.laws z)
  equal z z' := NumbersAPI.equal (res _) _ _
    (RAdic.WheelLaws.laws z) (RAdic.WheelLaws.laws z')

public theorem setup_facts
    {F : Type} [Field F] [NumberField F]
    [FiniteDimensionality] [Var.GeometricBC] [ProperBC]
    [FrontAPI] [FilmAPI] [AG.Grass.API]
    (proj : ∀ (K : Type) [Field K], ProjectiveFacts K)
    (hr : HRAPI)
    (ζ : Normalization F) :
    ζ.setup.Facts := by
  have := wheelNumbers res
  exact {
    numerical := fun _ _ => WheelNumbers.numerical _
    hr := fun ℓ _ _ => (ζ ℓ).hr hr
    action := fun ℓ _ => (ζ ℓ).galLaws (FrontAPI.closed _) (WheelNumbers.numerical _)
    alt := fun ℓ ℓ' _ _ _ _ w u => (goodReduction proj (ζ ℓ) (ζ ℓ') w u).mono
      fun _ h n _ => h n }

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
