module

public import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts
public import OAI.NumberTheory.Langlands.AG.SpaceBaseChange
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.Reduced
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Integral schemes over algebraically closed fields stay integral
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space TensorProduct

variable {k l : Type} [Field k] [Field l] [Algebra k l]
  {A : CommAlgCat.{0} k} {S : CommAlgCat.{0} l} {X : Space k}

namespace GeoInt

local notation "σ" => algebraMap k l
local notation "Y" => X.baseChange σ

variable (l) in
private abbrev alg (A : CommAlgCat.{0} k) := CommAlgCat.of l (l ⊗[k] A)

variable (l A) in
private def inc : A ⟶ restrictAlg σ (alg l A) := by
  let f : A →ₐ[k] (l ⊗[k] A) := Algebra.TensorProduct.includeRight
  exact @CommAlgCat.ofHom _ _ _ _ _ _ _ (restrictAlg σ (alg l A)).algebra
    { f.toRingHom with
      commutes' := fun r => (f.commutes r).trans (IsScalarTower.algebraMap_apply k l _ _) }

variable (l) in
private def up (x : X A) : Y (alg l A) := X.map (inc l A) x

private lemma extend (f : A ⟶ restrictAlg σ S) :
    ∃ g : alg l A ⟶ S, inc l A ≫ restrictMap σ g = f := by
  let : Algebra k S := (restrictAlg σ S).algebra
  let : IsScalarTower k l S := IsScalarTower.of_algebraMap_eq' rfl
  let φ : A →ₐ[k] S := f.hom
  let g := Algebra.TensorProduct.lift (Algebra.ofId l S) φ (fun _ _ => Commute.all ..)
  refine ⟨CommAlgCat.ofHom g, CommAlgCat.hom_ext (AlgHom.ext (fun x => ?_))⟩
  change g (Algebra.TensorProduct.includeRight x) = φ x
  simp [g]

private lemma cover [IsScheme X] (y : Y S) :
    ZLocal S fun f => ∃ (A : CommAlgCat.{0} k) (x : X A), IsChart x ∧
      ∃ g, (Y).map g (up l x) = (Y).map f y := by
  intro p
  obtain ⟨s, hs, h⟩ := zar_factors_chart (show X (restrictAlg σ S) from y) p
  refine ⟨s, hs, ?_⟩
  intro T f hf
  obtain ⟨A, x, hx, ψ, hψ⟩ := h (restrictMap σ f) hf
  obtain ⟨g, rfl⟩ := extend ψ
  exact ⟨A, x, hx, g, (X.map_comp ..).symm.trans hψ⟩

variable (l) in
private def eval (φ : A ⟶ CommAlgCat.of k k) :
    alg l A ⟶ CommAlgCat.of l l :=
  CommAlgCat.ofHom <| Algebra.TensorProduct.lift (Algebra.ofId l l)
    ((Algebra.ofId k l).comp φ.hom) (fun _ _ => Commute.all ..)

private lemma trigger (z : l ⊗[k] A) (hz : z ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ φ : A ⟶ .of k k, φ a ≠ 0 → eval l φ z ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis k l
  let c := equivFinsuppOfBasisLeft (N := A) b
  obtain ⟨i, hi⟩ : ∃ i, c z i ≠ 0 := by
    by_contra! h
    exact hz (c.injective (Finsupp.ext (by simp [h])))
  refine ⟨_, hi, ?_⟩
  intro φ hφ he
  let f : A →ₐ[k] k := φ.hom
  let g := Algebra.TensorProduct.lift (Algebra.ofId l l)
    ((Algebra.ofId k l).comp f) (fun _ _ => Commute.all ..)
  have h (x) : f (c x i) = b.repr (g x) i := by
    induction x with
    | add _ _ h g => simp only [map_add, Finsupp.add_apply, h, g]
    | tmul a d =>
      unfold c
      rw [equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul,
        show g (a ⊗ₜ d) = f d • a by simp [g, Algebra.smul_def, mul_comm],
        map_smul, Finsupp.smul_apply]
      exact mul_comm _ _
  apply hφ
  exact (h z).trans (by rw [show g z = 0 from he]; simp)

private def liftRat (l : Type) [Field l] [Algebra k l]
    (x : X (CommAlgCat.of k k)) : (X.baseChange (algebraMap k l)).Pt :=
  ratPt (X.map (fromBase (restrictAlg (algebraMap k l) (.of l l))) x)

private lemma lift_map (x : X A) (φ : A ⟶ .of k k) :
    liftRat l (X.map φ x) = point (up l x) (primeMap (eval l φ) ⊥) := by
  rw [← ratPt_map]
  unfold liftRat
  congr 1
  change _ = X.map (restrictMap σ _) (X.map (inc l A) x)
  rw [← X.map_comp, ← X.map_comp]
  congr 1
  ext a
  let f : A →ₐ[k] k := φ.hom
  let g := Algebra.TensorProduct.lift (Algebra.ofId l l)
    ((Algebra.ofId k l).comp f) (fun _ _ => Commute.all ..)
  change σ (f a) = g (Algebra.TensorProduct.includeRight a)
  simp [g]

private lemma point_chart [IsScheme X] (p : (Y).Pt) :
    ∃ (A : CommAlgCat.{0} k) (x : X A), IsChart x ∧
      ∃ q, point (up l x) q = p := by
  induction p with
  | point S y p =>
    obtain ⟨s, hs, A, x, hx, g, hg⟩ := Near.exists_away (cover y p)
    obtain ⟨q, hq⟩ := exists_primeMap_toAway hs
    exact ⟨A, x, hx, primeMap g q, by rw [← point_map, hg, point_map, hq]⟩

variable [IsAlgClosed k] (ht : LocallyFiniteType (toPt X)) (hr : Reduced X)

private lemma nonzero_eval [IsReduced A] [Algebra.FiniteType k A] {a : A} (ha : a ≠ 0) :
    ∃ φ : A ⟶ .of k k, φ a ≠ 0 := by
  by_contra! h
  exact ha (eq_of_rat (by simpa using h))

include ht hr

private lemma pull_open (V : Set (Y).Pt) (hv : IsOpen V) (hne : V.Nonempty) :
    ∃ U : Set X.Pt, IsOpen U ∧ U.Nonempty ∧
      ∀ x, ratPt x ∈ U → liftRat l x ∈ V := by
  have := ht.representable.scheme
  obtain ⟨p, hp⟩ := hne
  obtain ⟨A, x, hx, q, rfl⟩ := point_chart p
  obtain ⟨_, ⟨z, rfl⟩, hz, hz'⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show q ∈ point (up l x) ⁻¹' V from hp) (hv.preimage (continuous_point _))
  have hz0 : z ≠ 0 := fun h => hz (by rw [h]; exact q.asIdeal.zero_mem)
  have := ht.ft_chart_rat hx
  have := hx.isReduced hr
  obtain ⟨a, ha, ha'⟩ := trigger z hz0
  refine ⟨point x '' PrimeSpectrum.basicOpen a,
    hx.point_isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen _).2, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := nonzero_eval ha
    exact ⟨_, primeMap φ ⊥, hφ, rfl⟩
  · rintro y ⟨q', hq', e⟩
    obtain ⟨φ, rfl⟩ := hx.factor_rat y ⟨q', e⟩
    rw [lift_map]
    rw [ratPt_map] at e
    obtain rfl := hx.point_isOpenEmbedding.injective e
    exact hz' (ha' φ hq')

variable (l)
open Set

theorem reduced : Reduced (Y) := by
  have := ht.representable.scheme
  intro S y
  rw [mem_red]
  apply (cover y).fpqc.mono
  rintro T f ⟨A, x, hx, g, hg⟩
  refine ⟨alg l A, ⟨?_⟩, _, fun _ => trivial, g, hg⟩
  have := ht.ft_chart_rat hx
  have := hx.isReduced hr
  intro z hz
  by_contra h
  obtain ⟨a, ha, ha'⟩ := trigger z h
  obtain ⟨φ, hφ⟩ := nonzero_eval ha
  exact ha' φ hφ ((show IsNilpotent (R := l) _ from hz.map (eval l φ).hom).eq_zero)

theorem irreducible [IrreducibleSpace X.Pt] : IrreducibleSpace (Y).Pt where
  toNonempty := by
    obtain ⟨x, -⟩ := ht.exists_ratPt isOpen_univ.isLocallyClosed univ_nonempty
    exact ⟨liftRat l x⟩
  isPreirreducible_univ V W hv hw hV hW := by
    rw [univ_inter] at hV hW ⊢
    obtain ⟨V', hv', hV', h⟩ := pull_open ht hr V hv hV
    obtain ⟨W', hw', hW', g⟩ := pull_open ht hr W hw hW
    have ne : (V' ∩ W').Nonempty := by
      simpa using PreirreducibleSpace.isPreirreducible_univ _ _ hv' hw' (by simpa) (by simpa)
    obtain ⟨x, hx, gx⟩ := ht.exists_ratPt (hv'.inter hw').isLocallyClosed ne
    exact ⟨_, h _ hx, g _ gx⟩

end GeoInt

end OAI.NumberTheory.Langlands.AG
