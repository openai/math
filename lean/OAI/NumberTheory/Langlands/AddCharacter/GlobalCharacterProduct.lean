module

public import OAI.NumberTheory.Langlands.GlobalCharacter
import OAI.NumberTheory.Langlands.RestrictedProduct.Tprod

/-!
# Restricted product of additive characters
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace AddCharacter

variable (ψ : AddCharacter (Adele K))

theorem hasProd_loc (x : Adele K) :
    HasProd (fun v => ψ.loc v (x v)) (ψ x) := by
  classical
  refine (((ψ.continuous.tendsto x).comp (RestrictedProduct.tendsto_addCut x))).congr ?_
  intro S
  change ψ (RestrictedProduct.addCut (S : Set _) x) = ∏ v ∈ S, ψ.loc v (x v)
  induction S using Finset.induction with
  | empty => simp
  | @insert v S hv ih =>
    rw [Finset.coe_insert, RestrictedProduct.addCut_insert hv, Finset.prod_insert hv,
      ψ.map_add, ih]
    rfl

theorem tprod_loc (x : Adele K) : (∏' v, ψ.loc v (x v)) = ψ x :=
  (ψ.hasProd_loc x).tprod_eq

theorem ext_loc {χ ψ : AddCharacter (Adele K)}
    (h : ∀ v, χ.loc v = ψ.loc v) : χ = ψ :=
  ext fun x => by rw [← tprod_loc, ← ψ.tprod_loc]; simp_rw [h]

@[simp] theorem one_loc (v : Place K) : (1 : AddCharacter (Adele K)).loc v = 1 := rfl

theorem eventually_loc :
    ∀ᶠ v in cofinite, ∀ x ∈ v.ring, ψ.loc v x = 1 := by
  have harc : Circle.centeredArc (Real.pi / 2) ∈ 𝓝 1 := by
    simpa using Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial
  have : Tendsto ψ (𝓝 0) (𝓝 1) := by simpa using ψ.continuous.tendsto 0
  obtain ⟨V, -, h0, hV, sub⟩ := RestrictedProduct.exists_box Place.isOpen_ring (this harc)
  filter_upwards [hV] with v hv x hx
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro n _
  rw [← AddCharacter.map_nsmul, ← ψ.apply_single]
  refine sub (a := Adele.single _ _) fun w => ?_
  rcases eq_or_ne w v with rfl | h
  · simpa [hv] using w.ring.nsmul_mem hx n
  · simpa [h] using h0 w

theorem exists_loc (φ : ∀ v : Place K, AddCharacter v.Comp)
    (h : ∀ᶠ v in cofinite, ∀ x ∈ v.ring, φ v x = 1) :
    ∃ ψ : AddCharacter (Adele K), ∀ v, ψ.loc v = φ v := by
  have hm (x : Adele K) : Multipliable (fun v => φ v (x v)) :=
    RestrictedProduct.multipliable h x
  let F := fun x : Adele K => ∏' v, φ v (x v)
  have hmul x y : F (x + y) = F x * F y := by
    unfold F
    rw [← (hm x).tprod_mul (hm y)]
    simp
  refine ⟨mk F hmul (RestrictedProduct.continuous_tprod Place.isOpen_ring
    (fun v => (φ v).continuous) h), fun v => ext fun x => ?_⟩
  rw [← apply_single, mk_apply]
  unfold F
  rw [tprod_eq_mulSingle v]
  · simp
  · intro w hw
    simp [hw]

end AddCharacter
end OAI.NumberTheory.Langlands
