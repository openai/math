module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MackeyMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Shapiro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex.PiHomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pi

/-!
# Continuous cochains with product coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory

variable {R G X : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [Group X] [TopologicalSpace X] (ι : G →ₜ* X)
variable {I : Type} {M : CRep R G} {N : I → CRep R G} (e : M ≅ pi N)

def ambientPi :
    M.ambient ι ⟶ piComplex (fun i => (N i).ambient ι) :=
  piComplex.lift fun i => ambientMap (ContinuousMonoidHom.id _) (e.hom ≫ pi.π _ i)
    (.id _) (fun _ _ => rfl)

private theorem hom_inv (x : M) : e.inv (e.hom x) = x :=
  congrArg (·.hom x) e.hom_inv_id

private theorem inv_hom (x) : e.hom (e.inv x) = x :=
  congrArg (·.hom x) e.inv_hom_id

private def ambientPiInv (n : ℕ) (f : ∀ i, (N i).Amb ι n) : M.Amb ι n :=
  ⟨⟨fun x => e.inv (fun i => (f i).1 x),
    e.inv.cont.comp (continuous_pi fun i => (f i).1.continuous)⟩, by
    intro x g
    change e.inv _ = M.ρ _ (e.inv (fun i => (f i).1 x))
    rw [← e.inv.comm]
    exact congrArg e.inv (funext fun i => (f i).2 x g)⟩

private theorem piNeg {A : I → CochainComplex (ModuleCat R) ℤ} (n : ℤ)
    (h : ∀ i, Limits.IsZero ((A i).X n)) : Limits.IsZero ((piComplex A).X n) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
  exact ConcreteCategory.congr_hom ((h i).eq_of_src (𝟙 _) 0) (x i)

instance : IsIso (ambientPi ι e) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  rintro (n|n)
  · rw [ConcreteCategory.isIso_iff_bijective]
    refine Function.bijective_iff_has_inverse.mpr ⟨ambientPiInv ι e n, ?_, ?_⟩
    · intro f
      ext x
      exact hom_inv e ((f : M.Amb ι n).1 x)
    · intro f
      ext i x
      exact congrFun (inv_hom e (fun i => (f i).1 x)) i
  · exact Limits.IsZero.isIso (Nonneg.isZero_neg (by omega))
      (piNeg _ fun _ => Nonneg.isZero_neg (by omega)) _

variable [IsTopologicalGroup G]

def cochainsPi :
    M.cochains ⟶ piComplex (fun i => (N i).cochains) :=
  piComplex.lift fun i => (e.hom ≫ pi.π _ i).cochains

private def cochainsPiInv (n : ℕ) (f : ∀ i, (N i).Cochain n) : M.Cochain n :=
  ⟨fun x => e.inv (fun i => f i x), e.inv.cont.comp (continuous_pi fun i => (f i).continuous)⟩

instance : IsIso (cochainsPi e) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  rintro (n|n)
  · rw [ConcreteCategory.isIso_iff_bijective]
    refine Function.bijective_iff_has_inverse.mpr ⟨cochainsPiInv e n, ?_, ?_⟩
    · intro f
      ext x
      exact hom_inv e ((f : M.Cochain n) x)
    · intro f
      ext i x
      exact congrFun (inv_hom e (fun i => (f i : (N i).Cochain n) x)) i
  · exact Limits.IsZero.isIso (Nonneg.isZero_neg (by omega))
      (piNeg _ fun _ => Nonneg.isZero_neg (by omega)) _

end BSD.Common.CRep

/-!
# Mackey-Shapiro

Restrict a coinduction and evaluate at representatives of double cosets; comparison
lands in a product. We give both ordinary and right-homogeneous versions; in the latter
one can vary the tuple comparison for each component.
-/

namespace BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory Topology

variable {R H G D : Type} [CommRing R] [Group H] [Group G] [Group D]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace D]
    [IsTopologicalGroup G]
    (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) (M : CRep R H)
    (ψ : D →ₜ* G)
variable {X Y : Type} [Group X] [TopologicalSpace X]
    [Group Y] [TopologicalSpace Y] {ι : D →ₜ* X}

section Component

variable {E : Type} [Group E] [TopologicalSpace E]
    (l : E →ₜ* H) (r : E →ₜ* D) (t : G)
    (w : ∀ e, φ (l e) * t = t * ψ (r e))
    {j : E →ₜ* Y} (u : C(Y, X)) (hu : ∀ y e, u (y * j e) = u y * ι (r e))

/-- Single ambient component. -/
def ambientShapiroAt : ((M.coind φ hφ).res ψ).ambient ι ⟶ (M.res l).ambient j :=
  ambientMap r (coindEvalAt φ hφ M (ψ.comp r) l t w) u hu

theorem ambientShapiroAt_apply (n : ℕ) (f : ((M.coind φ hφ).res ψ).Amb ι n) (y) :
    (((ambientShapiroAt φ hφ M ψ l r t w u hu).f n f : (M.res l).Amb j n).1 y) =
      (f.1 (u ∘ y)).1 t := rfl

/-- Single ordinary component. -/
def shapiroAt [IsTopologicalGroup D] [IsTopologicalGroup E] :
    ((M.coind φ hφ).res ψ).cochains ⟶ (M.res l).cochains :=
  map r (coindEvalAt φ hφ M (ψ.comp r) l t w)

end Component

variable [IsTopologicalGroup D] {φ ψ}
    {I : Type} {E : I → Type} [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)]
    {l : ∀ i, E i →ₜ* H} {r : ∀ i, E i →ₜ* D} {t : I → G}
    (sq : IsCMackey φ ψ l r t)
    (hr : ∀ i, IsOpenEmbedding (r i))

include hr

theorem shapiroAt_quasiIso [∀ i, IsTopologicalGroup (E i)] :
    QuasiIso (piComplex.lift (fun i => shapiroAt φ hφ M ψ (l i) (r i) (t i) (sq.comm i))) := by
  let S i := shapiro (r i) (hr i) (M.res (l i))
  have eqn : piComplex.lift (fun i => shapiroAt φ hφ M ψ (l i) (r i) (t i) (sq.comm i)) =
      cochainsPi (sq.iso hφ hr M) ≫ piComplex.map S := by
    apply Nonneg.hom_ext Nonneg.isZero_neg
    intro n
    refine ConcreteCategory.hom_ext _ _ fun (f : ((M.coind φ hφ).res ψ).Cochain n) =>
      funext fun i => ContinuousMap.ext fun x => ?_
    change (f (r i ∘ x)).1 (t i) = (f (r i ∘ x)).1 (t i * ψ 1)
    rw [map_one, mul_one]
  rw [eqn]
  have : QuasiIso (piComplex.map S) := piComplex.map_quasiIso _ fun _ => shapiro_quasiIso ..
  infer_instance

variable [IsTopologicalGroup X] {j : ∀ i, E i →ₜ* Y}
    (u : I → C(Y, X)) (hu : ∀ i y e, u i (y * j i e) = u i y * ι (r i e))

theorem ambientShapiroAt_quasiIso
    (hv : ∀ i, ∃ v : C(X, Y), ∀ x e, v (x * ι (r i e)) = v x * j i e) :
    QuasiIso (piComplex.lift fun i => ambientShapiroAt φ hφ M ψ (l i) (r i)
      (t i) (sq.comm i) (u i) (hu i)) := by
  let S i := ambientShapiro (r i) (hr i) (M.res (l i)) (u i) (hu i)
  have eqn : (piComplex.lift fun i => ambientShapiroAt φ hφ M ψ (l i) (r i)
      (t i) (sq.comm i) (u i) (hu i)) =
      ambientPi ι (sq.iso hφ hr M) ≫ piComplex.map S := by
    apply Nonneg.hom_ext Nonneg.isZero_neg
    intro n
    refine ConcreteCategory.hom_ext _ _ fun (f : ((M.coind φ hφ).res ψ).Amb ι n) =>
      funext fun i => Subtype.ext (ContinuousMap.ext fun y => ?_)
    change (f.1 (u i ∘ y)).1 (t i) = (f.1 (u i ∘ y)).1 (t i * ψ 1)
    rw [map_one, mul_one]
  rw [eqn]
  have : QuasiIso (piComplex.map S) := piComplex.map_quasiIso _ fun i =>
    (hv i).elim fun v h => ambientShapiro_quasiIso _ _ _ _ _ v h
  infer_instance

end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
