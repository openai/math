module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Detect
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor product

The sum condition Opp follows via spanning by pieces.
For separation we pair against the tensor product of duals;
this allows arbitrary dimension.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function
open scoped TensorProduct

namespace BSD.Plate.Hodge

variable {V X Y Z : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable {H : Hodge V} {K : Hodge X} {L : Hodge Y} {M : Hodge Z}

open Module TensorProduct
variable {s : ℤ → Submodule ℂ V} {t : ℤ → Submodule ℂ X}

theorem mem_convolution {i j} {x y} (hx : x ∈ s i) (hy : y ∈ t j) :
    x ⊗ₜ[ℂ] y ∈ convolution s t (i+j) :=
  Submodule.subset_span ⟨_,_,rfl,_,hx,_,hy,rfl⟩

theorem convolution_induction {n} {P : V ⊗[ℂ] X → Prop}
    (term : ∀ i j, i+j=n → ∀ x ∈ s i, ∀ y ∈ t j, P (x ⊗ₜ[ℂ] y))
    (add : ∀ x y, P x → P y → P (x+y)) : ∀ x ∈ convolution s t n, P x := by
  intro x hx
  refine span_induction_add ?_ ?_ ?_ add hx
  · exact ⟨n,0,by simp, 0,by simp, 0,by simp, by simp⟩
  · rintro _ ⟨i,j,e,x,hx,y,hy,rfl⟩ c
    exact ⟨i,j,e,x,hx,_, (t j).smul_mem c hy, by simp⟩
  · rintro _ ⟨i,j,e,x,hx,y,hy,rfl⟩
    exact term _ _ e _ hx _ hy

theorem convolution_le {n} {R : Submodule ℂ (V ⊗[ℂ] X)}
    (term : ∀ i j, i+j=n → ∀ x ∈ s i, ∀ y ∈ t j, x ⊗ₜ[ℂ] y ∈ R) :
    convolution s t n ≤ R :=
  convolution_induction term (fun _ _ hx hy => R.add_mem hx hy)

theorem convolution_monotone (h : Monotone s) : Monotone (convolution s t) := by
  intro m n l; apply convolution_le
  intro i j e x hx y hy
  simpa using mem_convolution (h (by omega : i ≤ n-j) hx) hy

theorem convolution_antitone (h : Antitone s) : Antitone (convolution s t) := by
  intro n m l; apply convolution_le
  intro i j e x hx y hy
  simpa using mem_convolution (h (by omega : n-j ≤ i) hx) hy

theorem convolution_top (hs : ∃ i, s i = ⊤) (ht : ∃ j, t j = ⊤) :
    ∃ n, convolution s t n = ⊤ := by
  obtain ⟨i,h⟩ := hs
  obtain ⟨j,k⟩ := ht
  refine ⟨i+j, top_le_iff.mp ?_⟩
  intro z hz; clear hz
  induction z with
  | tmul x y => exact mem_convolution (by simp [h]) (by simp [k])
  | add x y hx hy => exact Submodule.add_mem _ hx hy

private theorem convolution_bot {n} (h : ∀ i j, i+j=n → s i = ⊥ ∨ t j = ⊥) :
    convolution s t n = ⊥ := by
  apply le_bot_iff.mp; apply convolution_le
  intro i j e
  rcases h i j e with h|h <;> simp [h]

theorem convolution_bot_monotone (h : Monotone s) (k : Monotone t)
    (hs : ∃ i, s i = ⊥) (ht : ∃ j, t j = ⊥) :
    ∃ n, convolution s t n = ⊥ := by
  obtain ⟨i,hs⟩ := hs
  obtain ⟨j,ht⟩ := ht
  refine ⟨i+j, convolution_bot fun i' j' e => ?_⟩
  by_cases h' : i' ≤ i
  · exact .inl (le_bot_iff.mp ((h h').trans_eq hs))
  · exact .inr (le_bot_iff.mp ((k (by omega)).trans_eq ht))

theorem convolution_bot_antitone (h : Antitone s) (k : Antitone t)
    (hs : ∃ i, s i = ⊥) (ht : ∃ j, t j = ⊥) :
    ∃ n, convolution s t n = ⊥ := by
  obtain ⟨i,hs⟩ := hs
  obtain ⟨j,ht⟩ := ht
  refine ⟨i+j, convolution_bot fun i' j' e => ?_⟩
  by_cases h' : i' ≥ i
  · exact .inl (le_bot_iff.mp ((h h').trans_eq hs))
  · exact .inr (le_bot_iff.mp ((k (by omega)).trans_eq ht))

theorem Regular.tensor (h : H.Regular) (K : Hodge X) : (H.tensor K).Regular where
  w_mono := convolution_monotone h.w_mono
  f_anti := convolution_antitone h.f_anti
  g_anti := convolution_antitone h.g_anti

theorem Bounded.tensor (h : H.Bounded) (k : K.Bounded) : (H.tensor K).Bounded where
  toRegular := h.toRegular.tensor K
  w_bot := convolution_bot_monotone h.w_mono k.w_mono h.w_bot k.w_bot
  f_bot := convolution_bot_antitone h.f_anti k.f_anti h.f_bot k.f_bot
  g_bot := convolution_bot_antitone h.g_anti k.g_anti h.g_bot k.g_bot
  w_top := convolution_top h.w_top k.w_top
  f_top := convolution_top h.f_top k.f_top
  g_top := convolution_top h.g_top k.g_top

theorem product_tmul (H : Hodge V) (K : Hodge X) :
    H.Product K (H.tensor K) (TensorProduct.mk ..) where
  w _ _ _ hx _ hy := mem_convolution hx hy
  f _ _ _ hx _ hy := mem_convolution hx hy
  g _ _ _ hx _ hy := mem_convolution hx hy

theorem Product.lift {u} (h : H.Product K L u) :
    (H.tensor K).Filtered L (TensorProduct.lift u) where
  w n := by
    change convolution H.W K.W n ≤ (L.W n).comap (TensorProduct.lift u)
    refine convolution_le ?_
    rintro i j rfl x hx y hy
    simpa using h.w i j x hx y hy
  f n := by
    change convolution H.F K.F n ≤ (L.F n).comap (TensorProduct.lift u)
    refine convolution_le ?_
    rintro i j rfl x hx y hy
    simpa using h.f i j x hx y hy
  g n := by
    change convolution H.G K.G n ≤ (L.G n).comap (TensorProduct.lift u)
    refine convolution_le ?_
    rintro i j rfl x hx y hy
    simpa using h.g i j x hx y hy

theorem filtered_tensor_iff {f} :
    (H.tensor K).Filtered L f ↔ H.Product K L ((TensorProduct.mk ..).compr₂ f) := by
  refine ⟨(H.product_tmul K).compr₂, fun h ↦ ?_⟩
  have e : TensorProduct.lift ((TensorProduct.mk ..).compr₂ f) = f := by ext; simp
  exact e ▸ h.lift

theorem product_iff_lift {u} :
    H.Product K L u ↔ (H.tensor K).Filtered L (TensorProduct.lift u) := by
  rw [filtered_tensor_iff]
  have : (TensorProduct.mk ..).compr₂ (TensorProduct.lift u) = u := by ext; simp
  rw [this]

theorem Filtered.tensor {f g} (h : H.Filtered L f) (k : K.Filtered M g) :
    (H.tensor K).Filtered (L.tensor M) (TensorProduct.map f g) := by
  rw [filtered_tensor_iff]
  have : (TensorProduct.mk ..).compr₂ (TensorProduct.map f g) =
      (TensorProduct.mk ..).compl₁₂ f g := by ext; simp
  rw [this]
  exact (L.product_tmul M).compl₁₂ h k

private theorem residue (h : H.Regular) {m n} (l : m ≤ n) (p q) :
    H.I m p ≤ (H.W n ⊓ H.F q) ⊔ (H.W n ⊓ H.G (n+1-q)) ⊔ H.W (n-1) := by
  rcases l.lt_or_eq with lt | rfl
  · exact le_trans inf_le_left ((h.w_mono (by omega : m ≤ n-1)).trans le_sup_right)
  by_cases a : q ≤ p
  · exact (inf_le_inf_left _ (inf_le_left.trans (h.f_anti a))).trans
      (le_trans le_sup_left le_sup_left)
  refine le_trans inf_le_right (le_trans inf_le_right ((h.side_mod ..).trans ?_))
  exact sup_le le_sup_right ((inf_le_inf_left _ (h.g_anti
    (by omega : m+1-q ≤ m-p))).trans (le_trans le_sup_right le_sup_left))

theorem Half.tensor (h : H.Half) (k : K.Half) : (H.tensor K).Half where
  toBounded := h.toBounded.tensor k.toBounded
  opp n p := by
    refine convolution_le ?_; intro i j e
    refine h.induction_w ?_ ?_
    · intro m q l x hx
      refine k.induction_w ?_ ?_
      · intro m' q' l' y hy
        exact residue (h.toRegular.tensor K) (by omega : m+m' ≤ n) (q+q') p
          ((H.product_tmul K).pure hx hy)
      · intro x y hx hy; rw [tmul_add]; exact Submodule.add_mem _ hx hy
    · intro x y hx hy z hz; rw [add_tmul]; exact Submodule.add_mem _ (hx z hz) (hy z hz)

private theorem dual_sep (x x' : V ⊗[ℂ] X)
    (h : ∀ y, dualDistrib ℂ V X y x = dualDistrib ℂ V X y x') : x = x' := by
  let b := Module.Free.chooseBasis ℂ V
  let c := Module.Free.chooseBasis ℂ X
  apply (b.tensorProduct c).repr.injective
  apply Finsupp.ext; rintro ⟨i,j⟩
  have e : dualDistrib ℂ V X (b.coord i ⊗ₜ[ℂ] c.coord j) =
      (b.tensorProduct c).coord (i,j) := by
    ext
    simp [dualDistrib_apply, Basis.tensorProduct_repr_tmul_apply, mul_comm]
  simpa [e] using h (b.coord i ⊗ₜ[ℂ] c.coord j)

private theorem dual_zero {s' : ℤ → Submodule ℂ (Dual ℂ V)}
    {t' : ℤ → Submodule ℂ (Dual ℂ X)} {i j}
    (h : ∀ a b, a+b=i → ∀ c d, c+d=j →
      ((∀ x ∈ s a, ∀ y ∈ s' c, y x = 0) ∨ (∀ x ∈ t b, ∀ y ∈ t' d, y x = 0))) :
    ∀ x ∈ convolution s t i, ∀ y ∈ convolution s' t' j, dualDistrib ℂ V X y x = 0 := by
  refine convolution_induction ?_ ?_
  · intro a b e v hv w hw
    refine convolution_induction ?_ ?_
    · intro c d e' v' hv' w' hw'
      rw [dualDistrib_apply]
      exact mul_eq_zero.mpr ((h a b e c d e').imp (· v hv v' hv') (· w hw w' hw'))
    · intro x y hx hy
      rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  · intro x y hx hy z hz; rw [map_add, hx z hz, hy z hz, add_zero]

theorem Good.pairs_tensor (h : H.Good) (k : K.Good) :
    (H.tensor K).Pairs (H.dual.tensor K.dual) (dualDistrib ℂ V X).flip where
  left := h.toHalf.tensor k.toHalf
  right := h.dual.toHalf.tensor k.dual.toHalf
  sep := dual_sep
  w i j hij := by
    refine dual_zero ?_
    intro a b e c d e'
    by_cases lw : 0 > a+c
    · exact .inl (h.pairs_dual.w _ _ lw)
    · exact .inr (k.pairs_dual.w _ _ (by omega))
  f i j hij := by
    refine dual_zero ?_
    intro a b e c d e'
    by_cases lf : 0 < a+c
    · exact .inl (h.pairs_dual.f _ _ lf)
    · exact .inr (k.pairs_dual.f _ _ (by omega))
  g i j hij := by
    refine dual_zero ?_
    intro a b e c d e'
    by_cases lg : 0 < a+c
    · exact .inl (h.pairs_dual.g _ _ lg)
    · exact .inr (k.pairs_dual.g _ _ (by omega))

theorem Good.tensor (h : H.Good) (k : K.Good) : (H.tensor K).Good :=
  (h.pairs_tensor k).good

theorem Good.op_tensor (h : H.Good) (k : K.Good) {a : ℤ → ℤ → ℂ}
    (ha : ∀ n p m q, a (n+m) (p+q) = a n p * a m q) :
    (H.tensor K).op a = TensorProduct.map (H.op a) (K.op a) := by
  ext x y
  change (H.tensor K).op a (x ⊗ₜ[ℂ] y) = TensorProduct.map (H.op a) (K.op a) (x ⊗ₜ[ℂ] y)
  rw [map_tmul]
  exact (H.product_tmul K).op h k (h.tensor k) ha x y

private theorem lift_op (u : V →ₗ[ℂ] X →ₗ[ℂ] Y)
    (f : Module.End ℂ V) (g : Module.End ℂ X) (k : Module.End ℂ Y) :
    (∀ z, k (TensorProduct.lift u z) =
      TensorProduct.lift u (TensorProduct.map f g z)) ↔
    ∀ x y, k (u x y) = u (f x) (g y) := by
  refine ⟨fun h x y ↦ by simpa using h (x ⊗ₜ[ℂ] y), ?_⟩
  intro h z
  induction z with
  | tmul x y => simpa using h x y
  | add x y hx hy => simp [hx, hy]

theorem swap_tensor (H : Hodge V) (K : Hodge X) :
    (H.tensor K).swap = H.swap.tensor K.swap := rfl

theorem product_iff_op {a : ℤ → ℤ → ℂ} (hH : H.Good) (hK : K.Good) (hL : L.Good)
    (hi : Injective (uncurry a)) (ha : ∀ n p m q, a (n+m) (p+q) = a n p * a m q)
    {u : V →ₗ[ℂ] X →ₗ[ℂ] Y} :
    H.Product K L u ↔
    (∀ x y, L.op a (u x y) = u (H.op a x) (K.op a y)) ∧
    (∀ x y, L.swap.op a (u x y) = u (H.swap.op a x) (K.swap.op a y)) := by
  rw [product_iff_lift, filtered_iff_op (hH.tensor hK) hL hi, swap_tensor,
    hH.op_tensor hK ha, hH.swap.op_tensor hK.swap ha, lift_op, lift_op]

theorem product_iff_signal (hH : H.Good) (hK : K.Good) (hL : L.Good)
    {u : V →ₗ[ℂ] X →ₗ[ℂ] Y} :
    H.Product K L u ↔
    (∀ x y, L.op signal (u x y) = u (H.op signal x) (K.op signal y)) ∧
    (∀ x y, L.swap.op signal (u x y) = u (H.swap.op signal x) (K.swap.op signal y)) :=
  product_iff_op hH hK hL signal_injective signal_add

end BSD.Plate.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
