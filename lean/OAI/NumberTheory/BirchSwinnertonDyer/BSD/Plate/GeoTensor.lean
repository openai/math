module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Tensor

/-! # Tensor on geometric meshes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped TensorProduct
open ExtQ Mesh Function

namespace Hodge

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  (H : Hodge (ℂ ⊗[ℚ] V)) (K : Hodge (ℂ ⊗[ℚ] W))

/-- Tensor filtration on scalar extension of the rational tensor product. -/
def box : Hodge (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) :=
  (H.tensor K).comap (cross ℂ V W).symm.toLinearMap

variable (s : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (t : ℤ → Submodule ℂ (ℂ ⊗[ℚ] W))

abbrev boxFil (n : ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) :=
  (convolution s t n).comap (cross ℂ V W).symm.toLinearMap

theorem pair_boxFil (i j) : ∀ x ∈ s i, ∀ y ∈ t j, pair ℂ x y ∈ boxFil s t (i+j) := by
  intro x hx y hy
  rw [boxFil, Submodule.mem_comap, LinearEquiv.coe_coe, cross_symm_pair]
  exact Submodule.subset_span ⟨i,j,rfl,x,hx,y,hy,rfl⟩

theorem pair_box : H.Product K (H.box K) (pair ℂ) :=
  ⟨pair_boxFil _ _, pair_boxFil _ _, pair_boxFil _ _⟩

theorem boxFil_le {n} {p} (h : ∀ i j, i+j=n → ∀ x ∈ s i, ∀ y ∈ t j, pair ℂ x y ∈ p) :
    boxFil s t n ≤ p := by
  rw [boxFil, ← Submodule.map_equiv_eq_comap_symm,
    Submodule.map_le_iff_le_comap, convolution, Submodule.span_le]
  rintro _ ⟨i,j,rfl,x,hx,y,hy,rfl⟩
  simpa using h i j rfl x hx y hy

private theorem boxFil_bar
    {s' : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)}
    {t' : ℤ → Submodule ℂ (ℂ ⊗[ℚ] W)}
    (hs : ∀ i, ∀ ⦃x⦄, x ∈ s i → changeV (starRingEnd ℂ) x ∈ s' i)
    (ht : ∀ i, ∀ ⦃y⦄, y ∈ t i → changeV (starRingEnd ℂ) y ∈ t' i)
    (n) :
    boxFil s t n ≤ (boxFil s' t' n).comap (changeV (starRingEnd ℂ)) := by
  apply boxFil_le
  rintro i j rfl x hx y hy
  rw [Submodule.mem_comap, changeV_pair]
  exact pair_boxFil _ _ _ _ _ (hs i hx) _ (ht j hy)

variable {H K}

theorem Good.box (h : H.Good) (k : K.Good) : (H.box K).Good := by
  have ht : (H.tensor K).Good := h.tensor k
  exact ht.comap _ (cross ℂ V W).symm.bijective

theorem Into.bar_box (h : H.Into H.swap (changeV (starRingEnd ℂ)))
    (k : K.Into K.swap (changeV (starRingEnd ℂ))) :
    (H.box K).Into (H.box K).swap (changeV (starRingEnd ℂ)) where
  w n _ hx := boxFil_bar _ _ h.w k.w n hx
  f n _ hx := boxFil_bar _ _ h.f k.f n hx
  g n _ hx := boxFil_bar _ _ h.g k.g n hx

end Hodge

namespace Cord

section
variable {R V : Type} [CommRing R] {b : V → R →+* Qbar}
  {X Y Z : Cord (geo b)} {v w : V}

theorem MH.tensor {H K} (hx : X.MH v H) (hy : Y.MH v K) :
    (X.tensor Y).MH v (H.box K) where
  good := hx.good.box hy.good
  loop p := by
    refine pair_ext fun x y => ?_
    erw [LinearEquiv.coe_coe, tensor_fly, hx.loop_apply, hy.loop_apply]
    exact (H.pair_box K).pulse hx.good hy.good (hx.good.box hy.good) p x y

theorem Pair.product {f} (hf : X.Pair Y Z f) {H K L}
    (hx : X.MH v H) (hy : Y.MH v K) (hz : Z.MH v L) :
    H.Product K L (ext₂ ℂ (f v)) :=
  ((H.pair_box K).cup.post (hf.lift.filtered (hx.tensor hy) hz)).congr
    (fun _ _ => lift_pair ..)

theorem Flight.tensor {ℓ g a d} (hx : X.Flight v w ℓ g a) (hy : Y.Flight v w ℓ g d) :
    (X.tensor Y).Flight v w ℓ g (boxMap a d) where
  joins := hx.joins
  gal := by
    refine changeV_ext (padArch ℓ) fun z => ?_
    rw [changeL_changeV, LinearEquiv.coe_coe]
    change ℚ_[ℓ.val] ⊗[ℚ] (X v ⊗[ℚ] Y v) at z
    induction z using induction_pair with
    | add => simp [*]
    | pair x y =>
      erw [changeV_pair (padArch ℓ) x y, boxMap_pair a d x y,
        changeV_pair (padArch ℓ) (a x) (d y), tensor_fly X Y]
      rw [hx.change, hy.change]

end

private theorem cont₂ {k V W T : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [TopologicalSpace T]
    {x : T → V} {y : T → W}
    (hx : ∀ e : Module.Dual k V, Continuous (fun g => e (x g)))
    (hy : ∀ d : Module.Dual k W, Continuous (fun g => d (y g)))
    (p : V →ₗ[k] W →ₗ[k] k) :
    Continuous (fun g => p (x g) (y g)) := by
  let b := Module.finBasis k V
  have e (g) : p (x g) (y g) = ∑ i, b.coord i (x g) * p (b i) (y g) := by
    conv_lhs => rw [← b.sum_repr (x g)]
    rw [map_sum, LinearMap.sum_apply]; simp
  simp_rw [e]
  exact continuous_finsetSum _ fun i _ => (hx _).mul (hy _)

variable {X Y Z : Cord meshQ}

theorem Pair.productQ {f} (hf : X.PairQ Y Z f) (hx : X.Honest) (hy : Y.Honest)
    (hz : Z.Honest) :
    X.hodge.Product Y.hodge Z.hodge (ext₂ ℂ f) :=
  hf.product hx.mh hy.mh hz.mh

theorem Honest.tensor (hx : X.Honest) (hy : Y.Honest) : (X.tensor Y).Honest := by
  refine honest_mk (hx.mh.tensor hy.mh)
    (fun ℓ g => (hx.flight ℓ g).tensor (hy.flight ℓ g))
    (TensorProduct.map X.real Y.real)
    (hx.bar.bar_box hy.bar) ?_ ?_ ?_ ?_ ?_
  · intro ℓ
    exact pair_ext fun _ _ => by rw [boxMap_pair, hx.one, hy.one]; rfl
  · intro ℓ g h
    exact pair_ext fun _ _ => by
      rw [Module.End.mul_apply, boxMap_pair, boxMap_pair, boxMap_pair, hx.mul, hy.mul]
      rfl
  · intro ℓ z e
    change ℚ_[ℓ.val] ⊗[ℚ] (X.space ⊗[ℚ] Y.space) at z
    induction z using induction_pair with
    | add _ _ h k =>
      simp_rw [map_add]
      exact h.add k
    | pair x y =>
      refine (cont₂ (hx.cont ℓ x) (hy.cont ℓ y) ((pair _).compr₂ e)).congr fun _ => ?_
      erw [boxMap_pair]
      rfl
  · intro ℓ
    rw [← boxMap_bc, hx.real.gal, hy.real.gal]
  · intro n
    let c := (TensorProduct.map X.real Y.real).baseChange ℂ
    change Hodge.boxFil _ _ n ≤ ((X.hodge.box Y.hodge).F n).comap
      (c ∘ₛₗ changeV (starRingEnd ℂ))
    apply Hodge.boxFil_le
    rintro i j rfl x ix y jy
    rw [Submodule.mem_comap, LinearMap.comp_apply, changeV_pair]
    dsimp only [c]
    rw [map_pair]
    exact (X.hodge.pair_box Y.hodge).f i j
      _ (hx.real.filtration i ix) _ (hy.real.filtration j jy)

theorem Honest.iso (hx : X.Honest) {f} (hf : X.Over Y f) : Y.Honest :=
  hx.over (f := f ()) hf
theorem Honest.homObj (hx : X.Honest) (hy : Y.Honest) : (X.homObj Y).Honest :=
  (hx.dual.tensor hy).iso (over_dualTensorHom X Y)

end Cord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
