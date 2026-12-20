module

public import OAI.Analysis.Nonarchimedean.Tensor.Pushout

/-!
# Isometries and pushouts over fields

Over a normed field `K`, for two ultrametric algebras:
* In their Banach-ring pushout, the norm of a pure tensor is multiplicative
  (`IsPushout.norm_tmul`).
* In particular, the inclusions are isometries provided the opposite factors
  have `‖1‖ = 1` (`IsPushout.isometry_left`, `IsPushout.isometry_right`).
* Applying isometric embeddings of the factors induces an isometry on pushouts
  (`IsPushout.isometry_map`).

There is no completeness or nontrivial-norm assumption on `K`.
-/

public section

namespace OAI.Analysis.Nonarchimedean.Tensor

open scoped Tensor TensorProduct

variable {K P : Type*} [NormedField K]
  [NormedCommRing P] [IsUltrametricDist P] [CompleteSpace P]

section

variable {S T : Type*} [SeminormedCommRing S] [SeminormedCommRing T]
  [IsUltrametricDist S] [IsUltrametricDist T]
  {f : K →+*₁ S} {g : K →+*₁ T} {i : S →+*₁ P} {j : T →+*₁ P}

namespace IsPushout

theorem norm_tmul [NormOneLeOne S] [NormOneLeOne T] (h : IsPushout f g i j)
    (s : S) (t : T) : ‖i s * j t‖ = ‖s‖ * ‖t‖ := by
  let := f.toNormedAlgebra
  let := g.toNormedAlgebra
  obtain ⟨v, hi, -, hv⟩ := h.exists_dense_isometry rfl rfl
  rw [← hv, (AddMonoidHomClass.isometry_iff_norm v).mp hi, Tensor.norm_tmul]

theorem norm_left [NormOneLeOne S] [NormOneClass T] (h : IsPushout f g i j)
    (s : S) : ‖i s‖ = ‖s‖ := by
  simpa using h.norm_tmul s 1

theorem norm_right [NormOneClass S] [NormOneLeOne T] (h : IsPushout f g i j)
    (t : T) : ‖j t‖ = ‖t‖ :=
  h.flip.norm_left t

theorem isometry_left [NormOneLeOne S] [NormOneClass T] (h : IsPushout f g i j) :
    Isometry i :=
  (AddMonoidHomClass.isometry_iff_norm i).mpr h.norm_left

theorem isometry_right [NormOneClass S] [NormOneLeOne T] (h : IsPushout f g i j) :
    Isometry j :=
  h.flip.isometry_left

theorem normOneClass [NormOneClass S] [NormOneClass T] (h : IsPushout f g i j) :
    NormOneClass P :=
  ⟨by simpa using h.norm_left 1⟩

end IsPushout

namespace Pushout

variable (f g)

instance [NormOneClass S] [NormOneClass T] : NormOneClass (Pushout f g) :=
  (isPushout f g).normOneClass

theorem isometry_inl [NormOneLeOne S] [NormOneClass T] : Isometry (inl f g) :=
  (isPushout f g).isometry_left

theorem isometry_inr [NormOneClass S] [NormOneLeOne T] : Isometry (inr f g) :=
  (isPushout f g).isometry_right

end Pushout

end

namespace IsPushout

variable {S T S' T' P' : Type*}
  [NormedCommRing S] [NormedCommRing T]
  [SeminormedCommRing S'] [IsUltrametricDist S']
  [SeminormedCommRing T'] [IsUltrametricDist T']
  [NormedCommRing P'] [IsUltrametricDist P'] [CompleteSpace P']
  [NormOneLeOne S] [NormOneLeOne T] [NormOneLeOne S'] [NormOneLeOne T']
  {f : K →+*₁ S} {g : K →+*₁ T} {i : S →+*₁ P} {j : T →+*₁ P}
  {f' : K →+*₁ S'} {g' : K →+*₁ T'} {i' : S' →+*₁ P'} {j' : T' →+*₁ P'}

/-- An induced map on pushouts is an isometry if both factor maps are.
Here the first pushout's factors are normed (not just seminormed). -/
theorem isometry_map (h : IsPushout f g i j) (h' : IsPushout f' g' i' j')
    (a : S →+*₁ S') (b : T →+*₁ T') (l : P →+*₁ P')
    (hf : a.comp f = f') (hg : b.comp g = g')
    (hi : l.comp i = i'.comp a) (hj : l.comp j = j'.comp b)
    (ha : Isometry a) (hb : Isometry b) : Isometry l := by
  subst f'
  subst g'
  let := f.toNormedAlgebra
  let := g.toNormedAlgebra
  let := (a.comp f).toNormedAlgebra
  let := (b.comp g).toNormedAlgebra
  obtain ⟨v, hv, hd, he⟩ := h.exists_dense_isometry rfl rfl
  obtain ⟨v', hv', -, he'⟩ := h'.exists_dense_isometry rfl rfl
  let A : S →ₗ[K] S' := AlgHom.toLinearMap { a.toRingHom with commutes' := fun _ => rfl }
  let B : T →ₗ[K] T' := AlgHom.toLinearMap { b.toRingHom with commutes' := fun _ => rfl }
  have sq (x : S ⊗[K] T) : l (v x) = v' (TensorProduct.map A B x) := by
    induction x with
    | tmul s t =>
      rw [he, TensorProduct.map_tmul, he', map_mul]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun hi s) (DFunLike.congr_fun hj t)
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  refine (AddMonoidHomClass.isometry_iff_norm l).mpr fun z => ?_
  induction z using hd.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [sq, (AddMonoidHomClass.isometry_iff_norm v).mp hv,
        (AddMonoidHomClass.isometry_iff_norm v').mp hv']
    exact Tensor.norm_map A B ha.injective hb.injective
      ((AddMonoidHomClass.isometry_iff_norm a).mp ha)
      ((AddMonoidHomClass.isometry_iff_norm b).mp hb) x

end IsPushout
end OAI.Analysis.Nonarchimedean.Tensor
