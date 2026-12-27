module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ExtractGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.ColourLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Normal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LiftPlus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Count

/-!
# Complex representations from adic boxes

We take each homogeneous piece and extend scalars along ℚp → ℂ.
For lisse boxes we give the lift comparison (via `PlusJet`):
for each lift there is a specialization jet intertwining the actions;
on a normal model the representations are unramified.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Plate BSDSpec.Trace CategoryTheory
open scoped TensorProduct BSDSpec.Abelian

section Slice

variable {p : Nat.Primes} [Algebra ℚ_[p] ℂ]
    {A : DG} [Module ℚ_[p] A] [A.Linear ℚ_[p]]
    {B : DG} [Module ℚ_[p] B] [B.Linear ℚ_[p]]
    {C : DG} [Module ℚ_[p] C] [C.Linear ℚ_[p]]
    {D : DG} [Module ℚ_[p] D] [D.Linear ℚ_[p]]
    {f : A →ₗ[ℚ_[p]] B} {g : B →ₗ[ℚ_[p]] C}
    {f' : A →ₗ[ℚ_[p]] D} {g' : D →ₗ[ℚ_[p]] C}
    (i : ℤ) (hf : A.Graded B f) (hg : B.Graded C g)

/-- Complexified slice. -/
abbrev runAt (hf : A.Graded B f) :
    ℂ ⊗[ℚ_[p]] A.slice i →ₗ[ℂ] ℂ ⊗[ℚ_[p]] B.slice i :=
  (hf.slice i).baseChange ℂ

theorem runAt_bijective (h : Function.Bijective f) :
    Function.Bijective (runAt i hf) :=
  (LinearEquiv.baseChange _ ℂ _ _
    (LinearEquiv.ofBijective _ (hf.slice_bijective i h))).bijective

theorem runAt_square (hf' : A.Graded D f') (hg' : D.Graded C g')
    (h : ∀ x, g (f x) = g' (f' x)) :
    runAt i hg ∘ₗ runAt i hf = runAt i hg' ∘ₗ runAt i hf' := by
  rw [runAt, runAt, runAt, runAt, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  exact congrArg (LinearMap.baseChange ℂ) (LinearMap.ext fun x => Subtype.ext (h x))

theorem runAt_congr {f' : A →ₗ[ℚ_[p]] B} (hf' : A.Graded B f') (h : f = f') :
    runAt i hf = runAt i hf' := by subst h; rfl

end Slice

variable {p : Nat.Primes} [Algebra ℚ_[p] ℂ]
    {k : Type} [Field k] [Countable k]
    (s t : Pin k) {A : Box (spec k)} (h : Adic p A) (i : ℤ)

/-- Extracted representation in degree `i`. -/
abbrev rho : Rho (Gabs k) :=
  have := (h.cofin s.pt).v_slice_finite i
  Rho.of ((vgalN p s A i).baseChange ℂ)

theorem rho_soft : Soft p (rho s h i) :=
  have := (h.cofin s.pt).v_slice_finite i
  soft_baseChange p _ (vgalN_probe p s A i (h.cofin _))

theorem rho_weak : Weak p (rho s h i).char := (rho_soft s h i).char

theorem rho_vanish (hv : (A.stalk s.pt).H.Vanishes i) :
    Subsingleton (rho s h i) := by
  have hv' := Vdg.vanishes p _ hv
  have : Subsingleton ((V p s.pt A).slice i) :=
    ⟨fun x y => Subtype.ext ((hv' x.prop).trans (hv' y.prop).symm)⟩
  change Subsingleton (ℂ ⊗[ℚ_[p]] _)
  infer_instance

theorem rho_eq (σ : Gabs k) :
    (rho s h i).ρ σ = runAt i (vgal_graded p s A σ) := rfl

theorem rho_pin : (rho s h i).Iso (rho t h i) := by
  have hb := runAt_bijective i (vfly_graded p (s.jet t 1) A) (vfly_pin_bijective ..)
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofBijective _ hb) fun σ => ?_⟩
  rw [rho_eq, rho_eq]
  exact runAt_square i _ (vfly_graded ..) (vfly_graded ..) _
    (fun x => (vgal_pin p s t A σ x).symm)

theorem rho_pull {L : Type} [Field L] [Countable L]
    (t : Pin L) (f : spec L ⟶ spec k)
    (j : AlgebraicClosure k →+* AlgebraicClosure L)
    (hj : j.comp (algebraMap _ _) = (algebraMap _ _).comp f.ring)
    (r : Gabs L →* Gabs k) (hr : ∀ σ x, σ (j x) = j (r σ x)) :
    (rho t (h.pull f) i).Iso ((rho s h i).pull r) := by
  refine BSDSpec.Trace.Rho.Iso.trans ?_ ((rho_pin (t.map f j hj) s h i).pull r)
  refine ⟨Representation.Equiv.mk (.refl ..) fun σ => ?_⟩
  change (rho t (h.pull f) i).ρ σ = (rho (t.map f j hj) h i).ρ (r σ)
  rw [rho_eq, rho_eq]
  exact runAt_congr i _ _ (vgal_pull p A f j hj t _ σ (hr σ))

section Normal

open AlgebraicGeometry Land BSDSpec.Moon IsLocalRing

variable {L : Type} [Field L] [Countable L]
    {X : Land} {η : spec k ⟶ X} {x : spec L ⟶ X}

/-- A specialization realizing chosen Galois actions. -/
private def Span (η : spec k ⟶ X) (x : spec L ⟶ X) (s : Pin k) (t : Pin L)
    (σ : Gabs k) (τ : Gabs L) : Prop :=
  ∃ J : Jet (x t.pt) (η s.pt), ∀ (A : Box X),
    (A.fly J).comp ((pull x A).gal t τ) = ((pull η A).gal s σ).comp (A.fly J)

private theorem span_of_lift (n : NormalGeneric η.scm)
    (t : Pin L) (σ : Gabs k) (τ : Gabs L) {q : ℕ}
    (hσ : Lift η.scm (x.scm (closedPoint L)) q σ)
    (hτ : ∀ a, τ a ^ q = a) :
    Span η x s t σ τ := by
  obtain ⟨R, _, _, _, _, _, _, f, hf, rfl, a, ha⟩ :=
    normal_local_chart n (x t.pt)
  have : IsOpenImmersion f.scm := hf
  obtain ⟨x', rfl⟩ : ∃ x', x' ≫ f = x := by
    have h : Set.range x.scm ⊆ Set.range f.scm := by
      rintro _ ⟨b, rfl⟩
      use a.top
      have : Subsingleton (spec L).scm := inferInstanceAs (Subsingleton (Spec (.of L)))
      rw [← apply_top, ha, apply_top, Subsingleton.elim b t.pt.top]
    refine ⟨arrow (IsOpenImmersion.lift _ _ h), arrow_ext ?_⟩
    rw [comp_scm, arrow_scm, IsOpenImmersion.lift_fac]
  rw [comp_scm, comp_scm, Scheme.Hom.comp_apply, ← lift_open f.scm rfl, germPt, specMap_scm,
    ← specMap_ring_scm x'] at hσ
  obtain ⟨u, hu, huσ⟩ := (lift_iff_plus_ac x'.ring q σ).mp hσ
  have he a : τ (u a) = u (Plus.act R σ a) := by
    obtain ⟨b, hb⟩ := τ.surjective (u (Plus.act R σ a))
    rw [← hb, show u a = b from by rw [← huσ, ← hb, hτ]]
  refine ⟨(plusJet s (.pin t x' u hu)).map f, fun A => ?_⟩
  rw [fly_map]
  exact DFunLike.ext _ _ ((pull f A).plus_compare s t x' u hu σ τ he)

theorem rho_transport (n : NormalGeneric η.scm) (t : Pin L)
    {B : Box X} (h : Adic p B) (l : Lisse B)
    {σ : Gabs k} {τ : Gabs L} {q : ℕ}
    (hσ : Lift η.scm (x.scm (closedPoint L)) q σ)
    (hτ : ∀ a, τ a ^ q = a) :
    ∃ (e : (rho t (h.pull x) i) ≃ₗ[ℂ] (rho s (h.pull η) i))
      (J : Jet (x t.pt) (η s.pt)),
      (∀ y, e ((rho t (h.pull x) i).ρ τ y) = (rho s (h.pull η) i).ρ σ (e y)) ∧
      e.toLinearMap = runAt i (vfly_graded p J B) := by
  obtain ⟨J, hJ⟩ := span_of_lift s n t σ τ hσ hτ
  have hb := runAt_bijective i (vfly_graded p J B) (l.vfly_bijective p J)
  have he : vfly p J B ∘ₗ vgal p t (pull x B) τ =
      vgal p s (pull η B) σ ∘ₗ vfly p J B := by
    have he := congrArg (fun f => Vdg.mh p (DG.Hom.H f)) (hJ B)
    simp only [DG.Hom.H_comp, Vdg.mh_comp] at he
    exact he
  refine ⟨LinearEquiv.ofBijective _ hb, J, fun y => ?_, rfl⟩
  exact DFunLike.congr_fun (runAt_square i (vgal_graded p t (pull x B) τ)
    (vfly_graded p J B) (vfly_graded p J B) (vgal_graded p s (pull η B) σ)
    (DFunLike.congr_fun he)) y

theorem rho_conjugate (n : NormalGeneric η.scm) (t : Pin L)
    {B : Box X} (h : Adic p B) (l : Lisse B)
    {σ : Gabs k} {τ : Gabs L} {q : ℕ}
    (hσ : Lift η.scm (x.scm (closedPoint L)) q σ)
    (hτ : ∀ a, τ a ^ q = a) :
    ∃ e : (rho s (h.pull η) i) ≃ₗ[ℂ] (rho t (h.pull x) i),
      ∀ y, e ((rho s (h.pull η) i).ρ σ y) = (rho t (h.pull x) i).ρ τ (e y) := by
  obtain ⟨e, _, he, -⟩ := rho_transport s i n t h l hσ hτ
  exact ⟨e.symm, fun y => e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])⟩

theorem rho_unram (n : NormalGeneric η.scm)
    {B : Box X} (h : Adic p B) (l : Lisse B) (y : X.scm) :
    Unram η.scm (rho s (h.pull η) i) y := by
  let x : spec (X.scm.residueField y) ⟶ X := arrow (X.scm.fromSpecResidueField y)
  have he : x.scm (closedPoint (X.scm.residueField y)) = y := by
    rw [show x.scm = _ from arrow_scm _]
    exact X.scm.fromSpecResidueField_apply y _
  intro σ hσ
  rw [← he] at hσ
  obtain ⟨e, he⟩ := rho_conjugate s i n (Pin.std _) h l hσ (τ := 1) (by simp)
  change _ = (1 : Module.End ℂ (rho s (h.pull η) i))
  exact DFunLike.ext _ _ fun z => e.injective (by rw [he, map_one]; rfl)

end Normal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
