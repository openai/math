module

public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.SimpleModule.WedderburnArtin


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Module LinearMap

variable {k G R V : Type*}
  [Field k] [AddCommGroup R] [Module k R] [AddCommGroup V] [Module k V]

section commutant

variable {A : Type*} [Ring A] [Algebra k A]
  [Module A V] [IsScalarTower k A V] [IsSemisimpleModule A V]
  [Module.Finite k V]

local notation "D" => Module.End A V

/-- Splitting with equivariance, expressed without needing to install a
module structure over D on R. -/
private theorem post_retract [Module.Finite k R]
    (T : Submodule k (R →ₗ[k] V))
    (hSep : ∀ x, (∀ u ∈ T, u x = 0) → x = 0)
    (hLift : ∀ d : D, ∃ d' : End k R, ∀ u ∈ T, ∀ x, u (d' x) = d (u x)) :
    ∃ (n : ℕ) (v : Fin n → T) (P : Fin n → V →ₗ[k] R),
      (∀ x, ∑ i, P i ((v i).val x) = x) ∧
      ∀ (d : D) (d' : End k R), (∀ u ∈ T, ∀ x, u (d' x) = d (u x)) →
        ∀ i y, P i (d y) = d' (P i y) := by
  -- the embedding R → V^n
  let n := finrank k T
  let b : Basis (Fin n) k T := finBasis k T
  let F : R →ₗ[k] (Fin n → V) := .pi (fun i => (b i).val)
  have iF : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).2 ?_
    intro x hx
    apply hSep
    have van : applyₗ x ∘ₗ T.subtype = 0 := b.ext fun i => congrFun hx i
    exact fun u hu => DFunLike.congr_fun van ⟨u, hu⟩
  -- its image is stable
  let S : Submodule D (Fin n → V) :=
    { F.range with
      smul_mem' := by
        rintro d _ ⟨x, rfl⟩
        obtain ⟨d', h⟩ := hLift d
        exact ⟨d' x, funext fun i => h _ (b i).property x⟩ }
  -- project D-equivariantly onto it
  have : Module.Finite A V := .of_restrictScalars_finite k A V
  have : IsSemisimpleRing D := .moduleEnd A V
  obtain ⟨S', hS⟩ := exists_isCompl S
  let p := S.projection S' hS
  -- transfer to a retract P
  obtain ⟨q, hq⟩ := F.exists_leftInverse_of_injective (ker_eq_bot.mpr iF)
  let P := q ∘ₗ p.restrictScalars k
  have FP (y) : F (P y) = p y := by
    change F (q (p y)) = _
    obtain ⟨x, ex⟩ := show p y ∈ S from Submodule.projection_apply_mem hS y
    rw [← ex, show q (F x) = x from DFunLike.congr_fun hq x]
  have PF (x) : P (F x) = x := by
    apply iF
    rw [FP]
    exact Submodule.projection_apply_left hS ⟨F x, ⟨x, rfl⟩⟩
  -- coordinates
  refine ⟨n, b, fun i => P ∘ₗ single k (fun _ => V) i, ?_, ?_⟩
  · intro x
    change ∑ i, P (Pi.single i (F x i)) = x
    rw [← map_sum, Finset.univ_sum_single, PF]
  · intro d d' e i y
    change P (Pi.single i (d • y)) = d' (P (Pi.single i y))
    apply iF
    have eq (x) : F (d' x) = d • F x := funext fun j => e _ (b j).property x
    rw [FP, Pi.single_smul, map_smul, eq, FP]

variable (A) [Module.Finite k R] (T : Submodule k (R →ₗ[k] V))
    (hStable : ∀ (a : A) u, u ∈ T → Algebra.lsmul k k V a ∘ₗ u ∈ T)
    (hSep : ∀ x, (∀ u ∈ T, u x = 0) → x = 0)
include hStable hSep

omit [Module.Finite k V] in
private theorem post_full_alg
    (w : R →ₗ[k] V)
    (hLift : ∀ d : D, ∃ d' : End k R, (∀ u ∈ T, ∀ x, u (d' x) = d (u x)) ∧
      (∀ x, w (d' x) = d (w x))) : w ∈ T := by
  -- Regard all translations as a submodule of copies of V by choosing a basis on R
  let n := finrank k R
  let b : Basis (Fin n) k R := finBasis k R
  let F : (R →ₗ[k] V) →ₗ[k] (Fin n → V) := .pi (fun i => applyₗ (b i))
  let U : Submodule A (Fin n → V) :=
    { T.map F with
      smul_mem' := by
        rintro a _ ⟨u, hu, rfl⟩
        exact ⟨_, hStable a u hu, rfl⟩ }
  -- By semisimplicity it's enough to know: every V-valued row killing translations kills w
  suffices h : ∀ p : (Fin n → V) →ₗ[A] V, (∀ u ∈ T, p (F u) = 0) → p (F w) = 0 by
    obtain ⟨W, hW⟩ := exists_isCompl U
    have mem : F w ∈ U := by
      rw [← Submodule.ker_projection hW.symm]
      apply mem_ker.mpr
      funext i
      apply h (proj i ∘ₗ W.projection U hW.symm)
      intro u hu
      exact congrFun (Submodule.projection_apply_right hW.symm ⟨_, u, hu, rfl⟩) i
    obtain ⟨u, hu, e⟩ := mem
    exact (show u = w from b.ext fun i => congrFun e i) ▸ hu
  intro p hp
  -- Each row on D-compatible maps is evaluation at a point
  choose δ hδ hw using fun i => hLift (p ∘ₗ single A (fun _ => V) i)
  let x := ∑ i, δ i (b i)
  have eval (u : R →ₗ[k] V) (hu : ∀ i y, u (δ i y) = p (Pi.single i (u y))) :
      p (F u) = u x := by
    dsimp only [x]
    simp only [map_sum, hu]
    rw [← map_sum]
    exact congrArg p (Finset.univ_sum_single (F u)).symm
  have hx : x = 0 := hSep x fun u hu =>
    (eval u (fun i => hδ i u hu)).symm.trans (hp u hu)
  rw [eval w hw, hx, map_zero]

private theorem post_pair_alg
    (e : LinearMap.BilinForm k V) (b : R →ₗ[k] R →ₗ[k] k) (hne : e.Nondegenerate)
    (hLift : ∀ d : D, ∃ (d' : End k R) (δ : D) (δ' : End k R),
      (∀ u ∈ T, ∀ x, u (d' x) = d (u x)) ∧
      (∀ u ∈ T, ∀ x, u (δ' x) = δ (u x)) ∧
      (∀ x y, e (d x) y = e x (δ y)) ∧ (∀ x y, b (d' x) y = b x (δ' y))) :
    ∃ (n : ℕ) (u v : Fin n → T), ∀ x y, b x y = ∑ i, e ((u i).val x) ((v i).val y) := by
  obtain ⟨n, v, P, Pv, hP⟩ := post_retract (A := A) T hSep fun d => by
    obtain ⟨d', _, _, e, _⟩ := hLift d
    exact ⟨d', e⟩
  -- use P to define u solving e(u_i x, y) = b(x, P_i y)
  let u (i : Fin n) := (e.toDual hne).symm.toLinearMap ∘ₗ (P i).dualMap ∘ₗ b
  have hu (i : Fin n) (x y) : e (u i x) y = b x (P i y) :=
    LinearMap.BilinForm.apply_toDual_symm_apply (B := e) (hB := hne) ((P i).dualMap (b x)) y
  -- it has the requisite compatibility since P does, by adjunction
  have mem (i) : u i ∈ T := by
    apply post_full_alg A T hStable hSep
    intro d
    obtain ⟨d', δ, δ', hd, hδ, he, hb⟩ := hLift d
    refine ⟨d', hd, fun x => (e.toDual hne).injective (LinearMap.ext fun y => ?_)⟩
    rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def, he, hu, hu,
      hb, hP δ δ' hδ]
  -- sum against v
  refine ⟨n, fun i => ⟨u i, mem i⟩, v, fun x y => ?_⟩
  change b x y = ∑ i, e (u i x) ((v i).val y)
  simp only [hu, ← map_sum, Pv]

end commutant

-- Apply to the monoid algebra
open scoped MonoidAlgebra

variable [Monoid G] (ρ : Representation k G V)

private theorem post_stable
    (T : Submodule k (R →ₗ[k] V))
    (h : ∀ g u, u ∈ T → (ρ g).comp u ∈ T) (a : k[G]) (u) (hu : u ∈ T) :
    ρ.asAlgebraHom a ∘ₗ u ∈ T := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [ρ.asAlgebraHom_of]; exact h g u hu
  | add _ _ ih jh => rw [map_add, add_comp]; exact T.add_mem ih jh
  | smul _ _ ih => rw [map_smul, smul_comp]; exact T.smul_mem _ ih

private theorem post_entire (d : End k V) (hd : ∀ g x, d (ρ g x) = ρ g (d x))
    (a : k[G]) (x : V) :
    d (ρ.asAlgebraHom a x) = ρ.asAlgebraHom a (d x) := by
  induction a using MonoidAlgebra.induction_on with
  | of => rw [ρ.asAlgebraHom_of, hd]
  | add _ _ ih jh => rw [map_add, add_apply, add_apply, map_add, ih, jh]
  | smul _ _ ih => rw [map_smul, smul_apply, smul_apply, map_smul, ih]

private theorem post_gen (d : End k[G] ρ.asModule) :
    let d' : End k V := d.restrictScalars k
    ∀ g x, d' (ρ g x) = ρ g (d' x) := by
  intro _ g x
  rw [← ρ.asAlgebraHom_of]
  exact d.map_smul (MonoidAlgebra.of k G g) x

variable [Module.Finite k R] [Module.Finite k V]
    (T : Submodule k (R →ₗ[k] V))
    (hSemi : Representation.IsSemisimpleRepresentation ρ)
    (hStable : ∀ g u, u ∈ T → (ρ g).comp u ∈ T)
    (hSep : ∀ x, (∀ u ∈ T, u x = 0) → x = 0)
include hSemi hStable hSep

omit [Module.Finite k V] in
/-- Translations full subject to commutant compatibility. -/
public theorem post_full
    (w : R →ₗ[k] V)
    (hLift : ∀ d : End k V, (∀ g x, d (ρ g x) = ρ g (d x)) →
      ∃ d' : End k R, (∀ u ∈ T, ∀ x, u (d' x) = d (u x)) ∧
        ∀ x, w (d' x) = d (w x)) :
    w ∈ T := by
  have := (ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule).mp hSemi
  exact post_full_alg (V := ρ.asModule) k[G]
      (show Submodule k (R →ₗ[k] ρ.asModule) from T) (post_stable ρ T hStable) hSep w
    fun d => hLift (d.restrictScalars k) (post_gen ρ d)

/-- All adjunction-compatible bilinear forms built from the translations. -/
public theorem post_pair
    (e : V →ₗ[k] V →ₗ[k] k) (b : R →ₗ[k] R →ₗ[k] k) (hne : e.Nondegenerate)
    (hLift : ∀ d : End k V, (∀ g x, d (ρ g x) = ρ g (d x)) →
      ∃ (d' : End k R) (D : End k V) (D' : End k R),
        (∀ g x, D (ρ g x) = ρ g (D x)) ∧
        (∀ u ∈ T, ∀ x, u (d' x) = d (u x)) ∧
        (∀ u ∈ T, ∀ x, u (D' x) = D (u x)) ∧
        (∀ x y, e (d x) y = e x (D y)) ∧ (∀ x y, b (d' x) y = b x (D' y))) :
    ∃ (n : ℕ) (u v : Fin n → T), ∀ x y, b x y = ∑ i, e ((u i).val x) ((v i).val y) := by
  have := (ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule).mp hSemi
  refine post_pair_alg (V := ρ.asModule) k[G]
    (show Submodule k (R →ₗ[k] ρ.asModule) from T) (post_stable ρ T hStable) hSep e b hne ?_
  intro d
  obtain ⟨d', D, D', h, h'⟩ := hLift (d.restrictScalars k) (post_gen ρ d)
  exact ⟨d', { D with map_smul' := post_entire ρ D h }, D', h'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
