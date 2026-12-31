module

public import OAI.NumberTheory.Langlands.BZ.WhCalc.WhResolve
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import OAI.NumberTheory.Langlands.SmRep.CoinvExact

/-!
# Measuring Whittaker forms with box probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.WhCalc

open MeasureTheory.Langlands Langlands

open Langlands.SmRep _root_.MeasureTheory Matrix Function
open scoped TensorProduct

variable {K : Type} [NontriviallyNormedField K] {a b n : ℕ} {I J : Type} {ψ : AddCharacter K}
variable {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}

/-- Values at a family of test vectors. -/
def values (ψ : AddCharacter K) (x : I → π) : wh ψ π →ₗ[ℂ] I → ℂ where
  toFun L i := L.val (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma values_id (ψ : AddCharacter K) : Injective (values ψ (id : π → π)) :=
  fun _ _ e => Subtype.ext (LinearMap.ext (congrFun e))

lemma exists_values (ψ : AddCharacter K) (π : SmRep (MGL a K))
    [FiniteDimensional ℂ (wh ψ π)] :
    ∃ x : Fin (Module.finrank ℂ (wh ψ π)) → π, Bijective (values ψ x) := by
  let X := wh ψ π
  let d : π →ₗ[ℂ] Module.Dual ℂ X := (wh ψ π).subtype.flip
  have sur : Surjective d := by
    apply LinearMap.dualMap_injective_iff.mp
    rw [← (Module.evalEquiv ℂ X).toEquiv.injective_comp]
    exact Subtype.val_injective
  let b := (Module.finBasis ℂ X).equivFun
  choose x hx using fun i => sur ((LinearMap.proj i).comp b.toLinearMap)
  refine ⟨x,?_⟩
  have he : (values ψ x : X → _) = b := funext fun l => funext fun i =>
    DFunLike.congr_fun (hx i) l
  exact he.symm ▸ b.bijective

variable {h : a+b=n} {x : I → π} {y : J → τ}
variable {q r : (π.V ⊗[ℂ] τ.V) →ₗ[ℂ] ℂ}

def Eligible.left (e : Eligible ψ q) (b : τ) : wh ψ π :=
  ⟨(TensorProduct.curry q).flip b, (mem_wh' _).mpr fun u a => by
    have p := DFunLike.congr_fun (e u 1) (a ⊗ₜ b)
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, map_one, mul_one] at p
    erw [τ.ρ_one] at p
    exact p⟩

def Eligible.right (e : Eligible ψ q) (a : π) : wh ψ τ :=
  ⟨TensorProduct.curry q a, (mem_wh' _).mpr fun u b => by
    have p := DFunLike.congr_fun (e 1 u) (a ⊗ₜ b)
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, map_one, one_mul] at p
    erw [π.ρ_one] at p
    exact p⟩

lemma Eligible.ext (hx : Injective (values ψ x)) (hy : Injective (values ψ y))
    (d : Eligible ψ q) (e : Eligible ψ r)
    (eq : ∀ i j, q (x i ⊗ₜ y j) = r (x i ⊗ₜ y j)) : q = r := by
  have h₁ i : d.right (x i) = e.right (x i) := hy (funext (eq i))
  have h₂ b : d.left b = e.left b := hx (funext fun i =>
    congrArg (fun L => L.val b) (h₁ i))
  ext a b
  exact congrArg (fun L => L.val a) (h₂ b)

variable [LocalFld K] [IsUltrametricDist K]

def probes (h : a+b=n) (ψ : AddCharacter K) (x : I → π) (y : J → τ) (ij : I × J) :=
  test h ψ (x ij.1 ⊗ₜ y ij.2)

lemma values_probes (hne : ψ ≠ 1)
    (hx : Injective (values ψ x)) (hy : Injective (values ψ y)) :
    Injective (values ψ (probes h ψ x y)) := by
  borelize K
  let m : Measure K := Measure.addHaar
  intro L N eq
  obtain ⟨q,d,f⟩ := exists_formula h ψ (matMeasure _ _ m) L
  obtain ⟨r,e,g⟩ := exists_formula h ψ (matMeasure _ _ m) N
  have key : q = r := Eligible.ext hx hy d e fun i j =>
    mul_left_cancel₀ (box_nonzero _) ((f.test _).symm.trans
      ((congrFun eq (i,j)).trans (g.test _)))
  subst r
  exact f.unique g hne

lemma bijective_probes [Fintype I] (hne : ψ ≠ 1)
    (hx : Bijective (values ψ x)) (hy : Bijective (values ψ y)) :
    Bijective (values ψ (probes h ψ x y)) := by
  classical
  borelize K
  let m : Measure K := Measure.addHaar
  refine ⟨values_probes hne hx.1 hy.1, fun z => ?_⟩
  let c : ℂ := (matMeasure (Fin a) (Fin b) m).real box
  choose L hl using fun i => hx.2 (fun j => if i = j then 1 else 0)
  choose R hr using fun i => hy.2 (fun j => z (i,j) / c)
  refine ⟨∑ i, inducedWh m h (L i) (R i), ?_⟩
  rw [map_sum]
  funext ⟨i,j⟩
  rw [Finset.sum_apply]
  have t (k) : values ψ (probes h ψ x y) (inducedWh m h (L k) (R k)) (i,j) =
      if k = i then z (k,j) else 0 := by
    apply (test_induced m hne (L k) (R k) (x i) (y j)).trans
    change c * (values ψ x (L k) i * values ψ y (R k) j) = _
    simp only [hl,hr]
    split
    · rw [one_mul,mul_div_cancel₀ _ (show c ≠ 0 from box_nonzero _)]
    · rw [zero_mul,mul_zero]
  simp [t]

lemma equiv (hne : ψ ≠ 1)
    [FiniteDimensional ℂ (wh ψ π)] [FiniteDimensional ℂ (wh ψ τ)] :
    Nonempty (wh ψ (prodAt h π τ) ≃ₗ[ℂ] (wh ψ π ⊗[ℂ] wh ψ τ)) := by
  obtain ⟨x,hx⟩ := exists_values ψ τ
  obtain ⟨y,hy⟩ := exists_values ψ π
  refine ⟨(LinearEquiv.ofBijective (values ψ (probes (flip h) ψ x y))
    (bijective_probes (h := flip h) hne hx hy)).trans (?_ : _ ≃ₗ[ℂ] _)⟩
  exact (((Module.finBasis ℂ (wh ψ τ)).tensorProduct
    (Module.finBasis ℂ (wh ψ π))).equivFun.symm).trans (TensorProduct.comm ..)

lemma nonzero (hne : ψ ≠ 1) :
    wh ψ (lowerProdAt h π τ) ≠ ⊥ ↔ wh ψ π ≠ ⊥ ∧ wh ψ τ ≠ ⊥ := by
  simp only [← Submodule.nontrivial_iff_ne_bot]
  constructor
  · rintro ⟨⟨L,N,d⟩⟩
    constructor
    · by_contra hn
      have := not_nontrivial_iff_subsingleton.mp hn
      have s := values_probes (h := h) (x := fun e : Empty => (e.elim : π))
        hne (injective_of_subsingleton _) (values_id (π := τ) _)
      exact d (s (funext fun i => i.1.elim))
    · by_contra hn
      have := not_nontrivial_iff_subsingleton.mp hn
      have s := values_probes (h := h) (y := fun e : Empty => (e.elim : τ))
        hne (values_id (π := π) _) (injective_of_subsingleton _)
      exact d (s (funext fun i => i.2.elim))
  · rintro ⟨_,_⟩
    borelize K
    obtain ⟨_,u⟩ := exists_ne (0 : wh ψ π)
    obtain ⟨_,v⟩ := exists_ne (0 : wh ψ τ)
    exact ⟨_,_,induced_ne_zero Measure.addHaar hne u v⟩

lemma exactWh {σ : SmRep (MGL a K)} (f : π.Hom σ) (hf : Injective f) :
    Surjective (whPull ψ f) := by
  let i := (MGL.unip a K).subtypeₜ
  let j : MGL a K →ₜ* MGL a K := 1
  let χ := whChar a ψ
  have hn : Normalizes i χ j := fun _ u => ⟨u, by simp [j], rfl⟩
  have sur : Surjective (f.coinv i χ j).toLinearMap.dualMap :=
    LinearMap.dualMap_surjective_iff.mpr
      (Hom.coinv_injective hn (fun S h => exhaust S h.isCompact) hf)
  intro L
  obtain ⟨l,hl⟩ := (π.coinv_isCoinv hn).factor L.val ((mem_wh' _).mp L.property)
  obtain ⟨r,rfl⟩ := sur l
  have w : r.comp (σ.coinvProj i χ j).toLinearMap ∈ wh ψ σ := by
    rw [mem_wh']
    intro u v
    change r ((σ.coinvProj i χ j).toLinearMap (σ.ρ (i u) v)) = _
    rw [(σ.coinv_isCoinv hn).apply_ρ,map_smul]
    rfl
  exact ⟨⟨_,w⟩,Subtype.ext (LinearMap.ext (fun v => hl v))⟩

end OAI.NumberTheory.Langlands.BZ.WhCalc
