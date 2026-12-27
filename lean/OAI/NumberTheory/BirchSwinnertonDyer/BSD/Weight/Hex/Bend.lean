module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.SpreadTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom.GalRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Weak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Algebra.MvPolynomial.Cardinal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ehresmann
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ardy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryRelative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields

/-!
# Spreading weak Lefschetz

Given a function and an affine embedding, choose an affine-linear
perturbation. After inverting a nonzero element this defines a regular
cut; eventually for tests we also get concentration.

To propagate concentration from one fiber, we use:
* shrinking for good compactifications;
* transport of diagram cohomology;
* arithmetic clopen lemma (Ardy) on the ℚ-base.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Function
open BSD.Plate
open BSD.Common hiding Test
open scoped Analytic

namespace BSD.Weight.Hex

open Spread Sing

variable {A : Type} [CommRing A]
  {ℓ : ℕ} [Fact ℓ.Prime]

variable {m : ℤ}

private lemma move_single {U V : DG} (f : U.Hom V) (hf : Bijective f)
    (h : U.Single m) : V.Single m :=
  fun y => by
    obtain ⟨x,rfl⟩ := hf.2 y
    exact f.deg₀ (h x)

private lemma invariant (D : Dia (QP A)) (hw : D.Woven)
    (L : Type) [CommRing L] [GalTag L] (m : ℤ) :
    Ardy.Invariant fun a => ((D.pt a).B L).Single m where
  path p := move_single _ (hw.universal.motionQ_bijective L (.mk p))
  gal r σ τ := move_single _ (D.gal_bijective r σ τ L)

private lemma rel_invariant {X Y : QP A} (u : X ⟶ Y)
    (hx : X.Woven) (hy : Y.Woven)
    (L : Type) [CommRing L] [GalTag L] (m : ℤ) :
    Ardy.Invariant fun a => (u.relB a L).Single m :=
  invariant (Dia.pair u) (Dia.Woven.pair hx hy u) L m

open scoped nonZeroDivisors

variable {X Y : QP A} {u : X ⟶ Y} [Ground A]

private lemma single_woven (hx : X.Woven) (hy : Y.Woven) {b : A →+* ℂ}
    (h : (u.relB b ℚ_[ℓ]).Single m) (a : A →+* ℂ) : (u.relB a ℚ_[ℓ]).Single m := by
  obtain ⟨R,_,_,_,i,hi⟩ := Ground.rat (A := A)
  let g := algebraMap A R
  have hc (c : A →+* ℂ) : ∃ d : R →+* ℂ, d.comp g = c :=
    ⟨IsLocalization.lift (Ground.unit_denoms c), RingHom.ext (IsLocalization.lift_eq _)⟩
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors (M := denoms A) R
    (fun x hx => mem_nonZeroDivisors_of_ne_zero fun e =>
      (Ground.unit_denoms b ⟨x,hx⟩).ne_zero (by simp [e]))
  obtain ⟨c,rfl⟩ := hc b
  obtain ⟨d,rfl⟩ := hc a
  exact (Ardy.mk i hi).everywhere (rel_invariant (u.bc g) (hx.bc _) (hy.bc _) ℚ_[ℓ] m)
    (x := c) h d

private lemma woven_away (X : QP A) :
    ∃ x : A, x ≠ 0 ∧ (X.bc (algebraMap A (Localization.Away x))).Woven := by
  obtain ⟨x,hx,Y,p,D,j,c⟩ := X.exists_snc_away_basic
  exact ⟨x,hx,c.woven p⟩

omit [Ground A] in
private lemma lift_gen {B : Type} [CommRing B] {x : A} {b : A →+* B} (h : IsUnit (b x)) :
    ∃ c : Localization.Away x →+* B, c.comp (algebraMap A _) = b :=
  ⟨IsLocalization.Away.lift x h, RingHom.ext (IsLocalization.Away.lift_eq x h)⟩

omit [Ground A] in
private lemma away_factor {x : A} {b : A →+* ℂ} (hb : Injective b) (hx : x ≠ 0) :
    ∃ c : Localization.Away x →+* ℂ, c.comp (algebraMap A _) = b :=
  have h := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff b hb).mpr hx)
  lift_gen h

omit [Ground A] in
private lemma woven_comp {B C : Type} [CommRing B] [CommRing C] {a : A →+* B} {b : A →+* C}
    (h : (X.bc a).Woven) (f : B →+* C) (e : f.comp a = b) :
    (X.bc b).Woven := by
  subst b
  exact h.bc f

omit [Ground A] in
private lemma woven_mul {x z : A} (h : (X.bc (algebraMap A (Localization.Away x))).Woven)
    (hd : x ∣ z) : (X.bc (algebraMap A (Localization.Away z))).Woven := by
  have hu := isUnit_of_dvd_unit (map_dvd (algebraMap A (Localization.Away z)) hd)
    (IsLocalization.Away.algebraMap_isUnit z)
  obtain ⟨f,e⟩ := lift_gen hu
  exact woven_comp h f e

lemma eventually_single {b : A →+* ℂ} (hb : Injective b)
    (h : (u.relB b ℚ_[ℓ]).Single m) :
    ∀ᶠ t in Test.generic A, (u.relB (cx.comp t.gen) ℚ_[ℓ]).Single m := by
  obtain ⟨x,hx,wx⟩ := woven_away X
  obtain ⟨y,hy,wy⟩ := woven_away Y
  have nz := mul_ne_zero hx hy
  obtain ⟨c,rfl⟩ := away_factor hb nz
  have := Ground.away nz
  apply (Test.generic_away (Localization.Away (x*y)) _ nz).mpr
  exact Eventually.of_forall fun t =>
    single_woven (woven_mul wx (dvd_mul_right x y)) (woven_mul wy (dvd_mul_left _ _))
      (u := u.bc _) (b := c) h (cx.comp t.gen)

variable (ℓ) {d : ℕ}

/-- A suitable cut. -/
structure Taut (X : QP A) (d : ℕ) (c : Cut X.space) : Prop where
  reg : c.Regular
  single : ∀ᶠ t in Test.generic A, ((X.zeroι c reg).relB (cx.comp t.gen) ℚ_[ℓ]).Single d

private abbrev holds (c : Cut X.space) (d : ℕ) (b : A →+* ℂ) : Prop :=
  (pull (c.ι.continuous_app b) ℚ_[ℓ]).Fiber.H.Single d

private lemma taut_of (c : Cut X.space)
    (reg : (c.bc (algebraMap A (FractionRing A))).Regular)
    {b : A →+* ℂ} (hb : Injective b) (h : holds ℓ c d b) :
    ∃ x : A, x ≠ 0 ∧ Taut ℓ (X.bc (algebraMap A (Localization.Away x))) d
      (c.bc (algebraMap A (Localization.Away x))) := by
  obtain ⟨⟨x,hx⟩,hr⟩ := (Plate.Spread.cross (RingNet.locBase (FractionRing A) A⁰)
    c.single (Cut.single_cross.mpr reg)).exists
  have nz := nonZeroDivisors.ne_zero hx
  have := Ground.away nz
  obtain ⟨a,rfl⟩ := away_factor hb nz
  have ia : Injective a := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers x)]
    exact fun _ _ => ⟨congrArg a, fun e => congrArg _ (hb e)⟩
  exact ⟨x,nz,Cut.single_cross.mp hr,eventually_single ia h⟩

open Cardinal in
private lemma emb : Nonempty (FractionRing A →+* ℂ) := by
  have hA : #A ≤ ℵ₀ := by
    obtain ⟨n,_,f,h⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp (Ground.ft (A := A))
    exact (mk_le_of_surjective h).trans
      (MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  obtain ⟨b,_⟩ := extend_emb (S := FractionRing A)
    ((mk_fractionRing A).le.trans (hA.trans aleph0_le_continuum))
    (Rat.castHom _) (Rat.castHom _) (RingHom.injective _) (RingHom.injective _)
  exact ⟨b⟩

lemma bend {I : Type} [Fintype I] (e : X ⟶ QP.affine A I)
    (he : IsClosedImmersion e.hom.scheme.left)
    (g : X ⟶ QP.ga A) (hd : X.Dim d) :
    ∃ x : A, x ≠ 0 ∧
      let i := algebraMap A (Localization.Away x)
      ∃ a, Taut ℓ (X.bc i) d
        (Cut.scalar (QP.perturb (e.bc i) (g.bc i) a).hom) := by
  let j := algebraMap A (FractionRing A)
  obtain ⟨b⟩ := emb (A := A)
  obtain ⟨a,h⟩ := QP.weak_exists_image b (e.bc j) (g.bc j) (hd.bc j)
    (Sch.prop_bc (@IsClosedImmersion) _ he j) j
  have hb : Injective (b.comp j) := b.injective.comp (IsFractionRing.injective A _)
  obtain ⟨x,hx,t⟩ := taut_of ℓ (Cut.scalar (QP.perturb e g a).hom)
    h.1 hb (h.2 ℚ_[ℓ])
  exact ⟨x,hx,(algebraMap A (Localization.Away x)) ∘ a,t⟩

end BSD.Weight.Hex

end OAI.NumberTheory.BirchSwinnertonDyer
