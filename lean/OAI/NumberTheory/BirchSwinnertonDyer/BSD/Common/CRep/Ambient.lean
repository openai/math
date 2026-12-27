module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Nonneg.Nonneg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex.CohomSimplex
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Right-homogeneous continuous cochains

These use tuples in an *ambient* group G with right multiplication via
ι : H → G. Coefficients are continuous representations of H; they need
not have an action of G.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory Simplex

variable {R G H : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H]

/-- Continuous, simultaneous right-equivariant cochains. -/
def ambModule (M : CRep R H) (ι : H →ₜ* G) (n : ℕ) :
    Submodule R C(Fin (n+1) → G, M) where
  carrier := {f | ∀ x h, f (fun i => x i * ι h) = M.ρ h⁻¹ (f x)}
  zero_mem' := by simp
  add_mem' hf hg x h := by
    rw [ContinuousMap.add_apply, hf x h, hg x h, ← map_add]; rfl
  smul_mem' r f hf := by
    intro x h
    rw [ContinuousMap.smul_apply, hf x h, ← map_smul]; rfl

abbrev Amb (M : CRep R H) (ι : H →ₜ* G) (n : ℕ) : Type := M.ambModule ι n

variable {M : CRep R H} {ι : H →ₜ* G} {n : ℕ}

lemma Amb.equivariance (f : M.Amb ι n) (x) (h) :
    f.1 (fun i => x i * ι h) = M.ρ h⁻¹ (f.1 x) :=
  f.2 x h

def ambD (M : CRep R H) (ι : H →ₜ* G) (n : ℕ) :
    M.Amb ι n →ₗ[R] M.Amb ι (n+1) where
  toFun f := ⟨⟨δ f.1, by unfold δ; fun_prop⟩, by
    intro x h
    change δ f.1 _ = M.ρ h⁻¹ (δ f.1 x)
    rw [← δ_map]
    exact congrArg (fun g => δ g x) (funext (fun y => f.equivariance y h))⟩
  map_add' f g := by
    ext x
    exact congrFun (δ_add f.1 g.1) x
  map_smul' r f := by
    ext x
    exact δ_map (r • LinearMap.id (R := R)) f.1 x

lemma ambD_apply (f : M.Amb ι n) (x) :
    (M.ambD ι n f).1 x = δ f.1 x := rfl

lemma ambD_sq (f : M.Amb ι n) :
    M.ambD ι (n+1) (M.ambD ι n f) = 0 := by
  ext x
  exact congrFun (δ_sq f.1) x

abbrev ambient (M : CRep R H) (ι : H →ₜ* G) : CochainComplex (ModuleCat R) ℤ :=
  Nonneg.complex (fun n => ModuleCat.of R (M.Amb ι n)) (fun n =>
    ModuleCat.ofHom (M.ambD ι n)) (by intro n; ext f : 2; exact ambD_sq f)

lemma ambient_d (n : ℕ) :
    (M.ambient ι).d n ↑(n+1) = ModuleCat.ofHom (M.ambD ι n) :=
  Nonneg.d ..

section Map
variable {H' G' : Type} [Group H'] [TopologicalSpace H'] [Group G'] [TopologicalSpace G']
    {N : CRep R H'} {ι' : H' →ₜ* G'}
    (φ : H' →ₜ* H) (u : M.res φ ⟶ N)
    (t : C(G', G)) (ht : ∀ x h, t (x * ι' h) = t x * ι (φ h))

include ht in
def ambMap (n : ℕ) : M.Amb ι n →ₗ[R] N.Amb ι' n where
  toFun f := ⟨⟨fun x => u (f.1 (t ∘ x)), by fun_prop⟩, by
    intro x h
    have et : t ∘ (fun i => x i * ι' h) = _ := funext (fun i => ht (x i) h)
    change u (f.1 _) = N.ρ h⁻¹ _
    rw [et, f.equivariance (fun i => t (x i)), ← map_inv]
    exact u.comm _ _⟩
  map_add' f g := by ext; exact u.hom.map_add _ _
  map_smul' r f := by ext; exact u.hom.map_smul _ _

lemma ambMap_apply (f : M.Amb ι n) (x) :
    (ambMap φ u t ht n f).1 x = u (f.1 (t ∘ x)) := rfl

lemma ambMap_comm (f : M.Amb ι n) :
    N.ambD ι' n (ambMap φ u t ht n f) =
      ambMap φ u t ht (n+1) (M.ambD ι n f) := by
  ext x
  exact δ_map u.hom (fun y => f.1 (t ∘ y)) x

def ambientMap : M.ambient ι ⟶ N.ambient ι' :=
  Nonneg.mkHom Nonneg.isZero_neg
    (fun n => ModuleCat.ofHom (ambMap φ u t ht n)) (by
      intro n; rw [ambient_d, ambient_d]; ext f : 2; exact ambMap_comm φ u t ht f)

lemma ambientMap_f (n : ℕ) :
    (ambientMap φ u t ht).f n = ModuleCat.ofHom (ambMap φ u t ht n) := rfl

end Map
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
