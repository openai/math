module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExtractTwist

/-!
# Frobenius comparison for extracted representations

After fixing a normal model and a lisse adic object on it, lift
geometric Frobenius to the absolute Galois group of the generic point.
This compares eigenvalues and traces; importantly, also traces
against **all degree-zero endomorphisms**.
We also give compatibility of the extracted representation with Tate twists.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Common Plate BSDSpec.Moon BSDSpec.Trace CategoryTheory
open scoped TensorProduct BSDSpec.Abelian

section

variable (p : Nat.Primes) [Algebra ℚ_[p] ℂ]
    {X Y : Land} (x : X.Pt) (i : ℤ)
    {A B C : Box X} {f : A ⟶ B} {g : B ⟶ C}

/-- Extracted arrow in degree `i`. -/
abbrev rmap (hf : Deg 0 f) :
    ℂ ⊗[ℚ_[p]] (V p x A).slice i →ₗ[ℂ] ℂ ⊗[ℚ_[p]] (V p x B).slice i :=
  runAt i (hf.vm_graded p x)

theorem rmap_congr {f' : A ⟶ B} (hf : Deg 0 f) (hf' : Deg 0 f') (he : f = f') :
    rmap p x i hf = rmap p x i hf' := by subst he; rfl

theorem rmap_id (A : Box X) :
    rmap p x i (deg_id A) = LinearMap.id := by
  rw [rmap, runAt, ← LinearMap.baseChange_id]
  exact congrArg (LinearMap.baseChange ℂ) (LinearMap.ext fun y =>
    Subtype.ext (DFunLike.congr_fun (vm_id p x A) y.val))

theorem rmap_comp (hf : Deg 0 f) (hg : Deg 0 g) :
    rmap p x i (hf.comp hg) = rmap p x i hg ∘ₗ rmap p x i hf := by
  rw [rmap, rmap, rmap, runAt, runAt, runAt, ← LinearMap.baseChange_comp]
  exact congrArg (LinearMap.baseChange ℂ) (LinearMap.ext fun y =>
    Subtype.ext (vm_comp_apply p x f g y))

theorem rmap_bijective (hf : Deg 0 f) [IsIso f] :
    Function.Bijective (rmap p x i hf) := runAt_bijective _ _ (vm_bijective ..)

theorem rmap_pb (u : Y ⟶ X) (y : Y.Pt) (hf : Deg 0 f) :
    rmap p y i (hf.pb u) = rmap p (u y) i hf :=
  runAt_congr _ _ _ (vm_pb ..)

theorem rmap_naturality {x y : X.Pt} (J : Jet x y) (hf : Deg 0 f) :
    runAt i (vfly_graded p J B) ∘ₗ rmap p x i hf =
      rmap p y i hf ∘ₗ runAt i (vfly_graded p J A) :=
  runAt_square i _ _ _ _ (vfly_vm p J f)

end

variable {p : Nat.Primes} [Algebra ℚ_[p] ℂ]

section

variable {k : Type} [Field k] [Countable k]
    (s : Pin k) {A B : Box (spec k)} (h : Adic p A) (g : Adic p B) (i : ℤ)

theorem rho_rmap {f : A ⟶ B} (hf : Deg 0 f) (σ : Gabs k) :
    (rho s g i).ρ σ ∘ₗ rmap p s.pt i hf = rmap p s.pt i hf ∘ₗ (rho s h i).ρ σ := by
  rw [rho_eq, rho_eq]
  exact runAt_square i _ _ _ _ (vgal_vm p s σ f)

end

theorem rho_rmap_pb {k : Type} [Field k] [Countable k]
    {X : Land} (s : Pin k) (η : spec k ⟶ X)
    {A B : Box X} (h : Adic p A) (g : Adic p B) (i : ℤ)
    {f : A ⟶ B} (hf : Deg 0 f) (σ : Gabs k) :
    (rho s (g.pull η) i).ρ σ ∘ₗ rmap p (η s.pt) i hf =
      rmap p (η s.pt) i hf ∘ₗ (rho s (h.pull η) i).ρ σ := by
  rw [← rmap_pb]
  exact rho_rmap ..

section Finite

variable {F : Type} [Field F] [Finite F]
    (t : Pin F) {A : Box (spec F)} (h : Adic p A)

theorem rho_fr (i : ℤ) : (rho t h i).ρ (fr F) = (phiN p t.pt A i).baseChange ℂ := by
  rw [phiN_gal]; rfl

theorem rho_roots_fr (i : ℤ) : (rho t h i).roots (fr F) = roots p t.pt A i := by
  have := (h.cofin t.pt).v_slice_finite i
  rw [roots_eq p t.pt A (h.cofin _), Rho.roots, rho_fr]

theorem chi_rho_fr {f : A ⟶ A} (hf : Deg 0 f) :
    algebraMap ℚ_[p] ℂ (chi p f) =
      ∑ᶠ i : ℤ, (-1 : ℂ)^i *
        LinearMap.trace ℂ _ ((rho t h i).ρ (fr F) ∘ₗ rmap p t.pt i hf) := by
  have map (u : ℤ → ℚ_[p]) : algebraMap ℚ_[p] ℂ (∑ᶠ i, u i) =
      ∑ᶠ i, algebraMap ℚ_[p] ℂ (u i) :=
    (algebraMap ℚ_[p] ℂ).toAddMonoidHom.map_finsum_of_injective (algebraMap ℚ_[p] ℂ).injective u
  rw [chi_slice (h.cofin t.pt) hf, map]
  refine finsum_congr fun i => ?_
  have := (h.cofin t.pt).v_slice_finite i
  rw [rho_fr, rmap, runAt, ← LinearMap.baseChange_comp, LinearMap.trace_baseChange,
      map_tw, sign_complex]

end Finite

private theorem roots_of_conj {G H : Type} [Group G] [Group H]
    (R : Rho G) (S : Rho H) (σ τ) (e : R ≃ₗ[ℂ] S)
    (h : ∀ x, e (R.ρ σ x) = S.ρ τ (e x)) :
    R.roots σ = S.roots τ := by
  have he : e.conj (R.ρ σ) = S.ρ τ := LinearMap.ext fun y => by simp [h]
  rw [Rho.roots, Rho.roots, ← he, LinearEquiv.charpoly_conj]

section Normal

variable {k F : Type} [Field k] [Countable k] [Field F] [Finite F]
    (s : Pin k) {X : Land} {η : spec k ⟶ X}
    (n : NormalGeneric η.scm)
    {A : Box X} (h : Adic p A) (l : Lisse A)
    {x : spec F ⟶ X} {σ : Gabs k}
    (hσ : Lift η.scm (x.scm (IsLocalRing.closedPoint F)) (Nat.card F) σ)

include n l hσ

theorem roots_rho (t : (spec F).Pt) (i : ℤ) :
    roots p t (pull x A) i = (rho s (h.pull η) i).roots σ := by
  obtain ⟨t, rfl⟩ := Pin.pt_surj t
  rw [← rho_roots_fr t (h.pull x)]
  obtain ⟨e, _, he, -⟩ := rho_transport s i n t h l hσ (fr_apply_pow F)
  exact roots_of_conj _ _ _ _ e he

theorem chi_rho {f : A ⟶ A} (hf : Deg 0 f) :
    algebraMap ℚ_[p] ℂ (chi p (pb x f)) =
      ∑ᶠ i : ℤ, (-1 : ℂ)^i *
        LinearMap.trace ℂ _ ((rho s (h.pull η) i).ρ σ ∘ₗ rmap p (η s.pt) i hf) := by
  let t := Pin.std F
  rw [chi_rho_fr t (h.pull x) (hf.pb x)]
  refine finsum_congr fun i => congrArg _ ?_
  obtain ⟨e, J, he, hj⟩ := rho_transport s i n t h l hσ (fr_apply_pow F)
  apply DG.trace_inter e
  intro y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, he, rmap_pb]
  congr 1
  have d := rmap_naturality p i J hf
  rw [← hj] at d
  exact DFunLike.congr_fun d y

theorem chi_rho_single (m : (A.stalk (η s.pt)).H.Single 0)
    {f : A ⟶ A} (hf : Deg 0 f) :
    algebraMap ℚ_[p] ℂ (chi p (pb x f)) =
      LinearMap.trace ℂ _ ((rho s (h.pull η) 0).ρ σ ∘ₗ rmap p (η s.pt) 0 hf) := by
  rw [chi_rho s n h l hσ hf, finsum_eq_single _ 0, zpow_zero, one_mul]
  intro i hi
  have := rho_vanish s (h.pull η) i (m.vanishes hi)
  have hz : (rho s (h.pull η) i).ρ σ ∘ₗ rmap p (η s.pt) i hf = 0 :=
    LinearMap.ext fun _ => Subsingleton.elim ..
  rw [hz, map_zero, mul_zero]

theorem chi_rho_single_id (m : (A.stalk (η s.pt)).H.Single 0) :
    algebraMap ℚ_[p] ℂ (chi p (𝟙 (pull x A))) = (rho s (h.pull η) 0).char σ := by
  rw [← pb_id, chi_rho_single s n h l hσ m (deg_id _), rmap_id]
  rfl

end Normal

section Twist

variable {k : Type} [Field k] [Countable k]
    (s : Pin k) (v : (spec k).Inv p) (d : ℤ)
    {A : Box (spec k)} (h : Adic p A) (t : Adic p (twist v d A)) (i : ℤ)

theorem rho_twist :
    ∃ e : rho s h i ≃ₗ[ℂ] rho s t i,
      (∀ σ x, (rho s t i).ρ σ (e x) = cyclo k p σ ^ d • e ((rho s h i).ρ σ x)) ∧
      (∀ (f : A ⟶ A) (hf : Deg 0 f) x,
        rmap p s.pt i (hf.whiskerLeft p (Tate v d)) (e x) = e (rmap p s.pt i hf x)) := by
  have g := vtwist_graded v d (h.primary s.pt)
  refine ⟨LinearEquiv.ofBijective (runAt i g)
    (runAt_bijective _ _ (vtwist_bijective v d (h.primary s.pt))), ?_, ?_⟩
  · intro σ
    suffices (rho s t i).ρ σ ∘ₗ runAt i g = cyclo k p σ ^ d • (runAt i g ∘ₗ (rho s h i).ρ σ)
      from DFunLike.congr_fun this
    have he : cyclo k p σ ^ d = algebraMap ℚ_[p] ℂ (((cyc k p σ).val : ℚ_[p]) ^ d) := by
      rw [map_zpow₀]; rfl
    rw [rho_eq, rho_eq, runAt, runAt, runAt, ← LinearMap.baseChange_comp,
        ← LinearMap.baseChange_comp, he, algebraMap_smul, ← LinearMap.baseChange_smul]
    exact congrArg (LinearMap.baseChange ℂ) (LinearMap.ext fun x => Subtype.ext
      (vgal_vtwist v d s σ (h.primary s.pt) x))
  · intro f hf
    exact DFunLike.congr_fun (runAt_square i g
      ((hf.whiskerLeft p (Tate v d)).vm_graded p s.pt)
      (hf.vm_graded p s.pt) g (vm_vtwist v d (h.primary s.pt) (h.primary s.pt) f))

end Twist

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
