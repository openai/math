module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tracks

/-! # Thin functions with values in a module -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Topology Filter Common

section
variable (R : Type) [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

/-- Thin after each map to a finite module. -/
def ThinTest (f : G → M) : Prop :=
  ∀ ⦃N : Type⦄ [AddCommGroup N] [Module R N] [Finite N] (k : M →ₗ[R] N),
    SmallThin (k ∘ f)

/-- In some finitely generated stage, thin after each map to a finite module. -/
def Thin (f : G → M) : Prop :=
  ∃ (P : Submodule R M), P.FG ∧ ∃ x : G → P, ThinTest R x ∧ P.subtype ∘ x = f

end

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
variable {N : Type} [AddCommGroup N] [Module R N]
variable {S : Type} [CommRing S] {V : Type} [AddCommGroup V] [Module S V]
variable {f g : G → M}

namespace ThinTest

theorem mapₛₗ (h : ThinTest R f) {φ : R →+* S} (k : M →ₛₗ[φ] V) :
    ThinTest S (k ∘ f) := by
  intro N _ _ _ r
  let := Module.compHom N φ
  let l : M →ₗ[R] N := { r.comp k with map_smul' := (r.comp k).map_smul' }
  exact h l

theorem map (h : ThinTest R f) (k : M →ₗ[R] N) : ThinTest R (k ∘ f) :=
  h.mapₛₗ k

theorem add (h : ThinTest R f) (h' : ThinTest R g) : ThinTest R (f + g) := by
  intro N _ _ _ k
  simpa [Function.comp_def] using (h k).comp₂ (h' k) (· + ·)

theorem smul {a : G → R} (h : ThinTest R a) (h' : ThinTest R f) :
    ThinTest R (fun x => a x • f x) := by
  intro N _ _ _ k
  have : Finite (Module.End R N) := Finite.of_injective _ DFunLike.coe_injective
  have hh := h (Algebra.linearMap R (Module.End R N))
  simp only [Function.comp_def, map_smul]
  exact hh.comp₂ (h' k) fun m x => m x

theorem of_quot (h : ∀ (P : Submodule R M), Finite (M ⧸ P) → SmallThin (P.mkQ ∘ f)) :
    ThinTest R f := by
  intro N _ _ _ k
  have : Finite (M ⧸ (LinearMap.ker k)) := Finite.of_equiv _ k.quotKerEquivRange.symm.toEquiv
  exact (h (LinearMap.ker k) this).comp ((LinearMap.ker k).liftQ k le_rfl)

theorem restrict [Algebra R S] [Module S M] [IsScalarTower R S M]
    (hs : Function.Surjective (algebraMap R S)) (h : ThinTest S f) : ThinTest R f := by
  apply of_quot
  intro P hP
  let Q : Submodule S M := {
    P with
    smul_mem' := by
      intro c x hx
      obtain ⟨r,rfl⟩ := hs c
      rw [algebraMap_smul]
      exact P.smul_mem r hx
  }
  have : Finite (M ⧸ Q) := hP
  exact h Q.mkQ

theorem thin [Module.Finite R M] (h : ThinTest R f) : Thin R f :=
  ⟨⊤, Module.Finite.fg_top, _, h.map (LinearMap.id.codRestrict ⊤ fun _ => trivial), rfl⟩

end ThinTest

theorem SmallThin.test (h : SmallThin f) : ThinTest R f := fun _ _ _ _ k => h.comp k

theorem SmallThin.thin [Module.Finite R M] (h : SmallThin f) : Thin R f := h.test.thin

namespace Thin

theorem test (h : Thin R f) : ThinTest R f := by
  obtain ⟨_,_,_,hx,rfl⟩ := h
  exact hx.map _

theorem smallThin [Finite M] (h : Thin R f) : SmallThin f :=
  h.test LinearMap.id

theorem mapₛₗ (h : Thin R f) {φ : R →+* S} (k : M →ₛₗ[φ] V) : Thin S (k ∘ f) := by
  obtain ⟨P,⟨t,ht⟩,x,hx,rfl⟩ := h
  let Q := Submodule.span S (k '' (t : Set M))
  have hi : P ≤ Q.comap k := by
    rw [← ht]
    exact Submodule.span_le.mpr fun _ hm => Submodule.subset_span ⟨_,hm,rfl⟩
  exact ⟨Q, Submodule.fg_span (t.finite_toSet.image _), _,
    hx.mapₛₗ ((k.comp P.subtype).codRestrict Q fun m => hi m.prop), rfl⟩

theorem map (h : Thin R f) (k : M →ₗ[R] N) : Thin R (k ∘ f) :=
  h.mapₛₗ k

theorem map_ring {a : G → R} (h : Thin R a) (φ : R →+* S) : Thin S (φ ∘ a) :=
  h.mapₛₗ ({ φ.toAddMonoidHom with map_smul' := map_mul φ } : R →ₛₗ[φ] S)

theorem restrict [Algebra R S] [Module S M] [IsScalarTower R S M]
    (hs : Function.Surjective (algebraMap R S)) (h : Thin S f) : Thin R f := by
  obtain ⟨P,hP,x,hx,e⟩ := h
  have h₀ := hx.restrict hs
  exact ⟨P.restrictScalars R, hP.restrictScalars_of_surjective hs, x,
    h₀, e⟩

theorem compHom {φ : R →+* S} (hs : Function.Surjective φ) (x : G → V) :
    letI := Module.compHom V φ
    Thin R x ↔ Thin S x := by
  let := Module.compHom V φ
  constructor
  · intro h
    exact h.mapₛₗ (φ := φ) { AddMonoidHom.id V with map_smul' := fun _ _ => rfl }
  · let := φ.toAlgebra
    have : IsScalarTower R S V := ⟨fun _ _ _ => mul_smul _ _ _⟩
    exact restrict hs

theorem const (m : M) : Thin R (fun _ => m) :=
  ⟨Submodule.span R {m}, Submodule.fg_span (Set.finite_singleton _),
    fun _ => ⟨m, Submodule.subset_span rfl⟩, (SmallThin.const _).test, rfl⟩

theorem add (h : Thin R f) (h' : Thin R g) : Thin R (fun x => f x + g x) := by
  obtain ⟨P,hP,_,hx,rfl⟩ := h
  obtain ⟨Q,hQ,_,hy,rfl⟩ := h'
  exact ⟨P ⊔ Q, hP.sup hQ, _,
    (hx.map (Submodule.inclusion le_sup_left)).add (hy.map (Submodule.inclusion le_sup_right)), rfl⟩

theorem neg (h : Thin R f) : Thin R (fun x => - f x) :=
  h.map (-LinearMap.id)

theorem sub (h : Thin R f) (h' : Thin R g) : Thin R (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

theorem sum {ι : Type*} {s : Finset ι} {x : ι → G → M}
    (h : ∀ i ∈ s, Thin R (x i)) : Thin R (fun g => ∑ i ∈ s, x i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem smul {a : G → R} (h : Thin R a) (h' : Thin R f) :
    Thin R (fun x => a x • f x) := by
  obtain ⟨P,hP,_,hx,rfl⟩ := h'
  exact ⟨P,hP,_,h.test.smul hx,rfl⟩

theorem mul {a b : G → R} (h : Thin R a) (h' : Thin R b) :
    Thin R (fun x => a x * b x) := h.smul h'

theorem prodMk {v : G → N} (h : Thin R f) (h' : Thin R v) :
    Thin R (fun x => (f x, v x)) := by
  simpa [Function.comp_def] using
    (h.map (LinearMap.inl R M N)).add (h'.map (LinearMap.inr R M N))

theorem pi {ι : Type} [Finite ι] {x : ι → G → M}
    (h : ∀ i, Thin R (x i)) : Thin R (fun g i => x i g) := by
  classical
  let := Fintype.ofFinite ι
  have e : (fun g i => x i g) = fun g => ∑ i, Pi.single i (x i g) :=
    funext fun _ => (Finset.univ_sum_single _).symm
  rw [e]
  exact sum fun i _ => (h i).map (LinearMap.single R (fun _ => M) i)

theorem pi_iff {ι : Type} [Finite ι] {x : G → ι → M} :
    Thin R x ↔ ∀ i, Thin R (fun g => x g i) :=
  ⟨fun h i => h.map (LinearMap.proj i), pi⟩

/-- Find a common coefficient stage, including also any given finite set. -/
theorem stage {ι : Type*} [Finite ι] {x : ι → G → M}
    (h : ∀ i, Thin R (x i)) {Z : Set M} (hZ : Z.Finite) :
    ∃ P : Submodule R M, P.FG ∧ Z ⊆ P ∧
      ∃ y : ι → G → P, (∀ i, Thin R (y i)) ∧ ∀ i, P.subtype ∘ y i = x i := by
  choose Q hQ y hy he using h
  let P := Submodule.span R Z ⊔ ⨆ i, Q i
  have hP : P.FG := (Submodule.fg_span hZ).sup (Submodule.fg_iSup Q hQ)
  have : Module.Finite R P := Module.Finite.iff_fg.mpr hP
  have hi (i : ι) : Q i ≤ P := (le_iSup Q i).trans le_sup_right
  exact ⟨P,hP,Submodule.span_le.mp le_sup_left, _,
    fun i => ((hy i).map (Submodule.inclusion (hi i))).thin, he⟩

theorem pre (h : Thin R f) (u : ℕ → Γ → Γ) (hu : ∀ n, Continuous (u n)) :
    Thin R (fun x => f (fun n => u n (x n))) := by
  obtain ⟨P,hP,v,hv,rfl⟩ := h
  refine ⟨P,hP,fun x => v (fun n => u n (x n)), ?_,rfl⟩
  intro _ _ _ _ k
  exact (hv k).pre u hu

theorem pre_inv (h : Thin R f) : Thin R (fun x => f x⁻¹) :=
  h.pre (fun _ => Inv.inv) fun _ => continuous_inv

end Thin

theorem thin_iff_fg [Module.Finite R M] : Thin R f ↔ ThinTest R f :=
  ⟨Thin.test, ThinTest.thin⟩

theorem thin_iff_quot [Module.Finite R M] :
    Thin R f ↔ ∀ P : Submodule R M, Finite (M ⧸ P) → SmallThin (P.mkQ ∘ f) :=
  ⟨fun h P _ => h.test P.mkQ, fun h => (ThinTest.of_quot h).thin⟩

theorem thin_iff_ideal {a : G → R} :
    Thin R a ↔ ∀ I : Ideal R, Finite (R ⧸ I) → SmallThin (Ideal.Quotient.mk I ∘ a) :=
  thin_iff_quot

theorem thin_iff_smallThin [Finite M] : Thin R f ↔ SmallThin f :=
  ⟨Thin.smallThin, SmallThin.thin⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
