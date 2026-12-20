module

public import OAI.Analysis.Nonarchimedean.Tensor.Seminorm
public import OAI.Analysis.Nonarchimedean.ContractiveHom.Metric
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Pushouts of Banach rings

Pushouts among ultrametric complete normed commutative rings with contractive
homomorphisms, implemented via the ultrametric projective tensor seminorm
(`OAI.Analysis.Nonarchimedean.Tensor`). We allow inputs which are only seminormed; we assume
`‖1‖ ≤ 1` in both target rings of the span.

* `IsPushout f g i j`: the universal property. See `IsPushout.lift`,
  `IsPushout.exists_lift`, `IsPushout.hom_ext`.
* `IsPushout.flip`, `IsPushout.paste_horiz`, `IsPushout.of_left`, `IsPushout.equiv`.
* `IsPushout.induction`, `IsPushout.exists_approximation_of_norm_lt`: closure-induction,
  approximation by finite sums of pure tensors with norm control.
* `IsPushout.dist_eq`: metric aspect of the universal property.
* `IsPushout.exists_dense_isometry`: isometric dense map from the algebraic tensor product.
* `Pushout f g : BanachRing`: a chosen pushout. `Pushout.inl`, `Pushout.inr`,
  `Pushout.isPushout`.

This API parallels `RingHom.IsPushout` for commutative rings.
-/

public section
noncomputable section

universe u v

namespace OAI.Analysis.Nonarchimedean.Tensor

open scoped Tensor TensorProduct
open UniformSpace

variable {R : Type*} {S : Type u} {T : Type v} {P : Type*}
  [SeminormedCommRing R] [SeminormedCommRing S] [SeminormedCommRing T]
  [NormedCommRing P]

/-- Pushout with respect to complete ultrametric targets.
See `IsPushout.exists_lift` and `IsPushout.hom_ext` for universe-polymorphic statements. -/
structure IsPushout [NormOneLeOne S] [NormOneLeOne T] [CompleteSpace P] [IsUltrametricDist P]
    (f : R →+*₁ S) (g : R →+*₁ T) (i : S →+*₁ P) (j : T →+*₁ P) : Prop where
  comm : i.comp f = j.comp g
  exists_lift_small {X : Type (max u v)}
      [NormedCommRing X] [CompleteSpace X] [IsUltrametricDist X] [NormOneLeOne X]
      (a : S →+*₁ X) (b : T →+*₁ X) (w : a.comp f = b.comp g) :
      ∃ l : P →+*₁ X, l.comp i = a ∧ l.comp j = b
  hom_ext_self {l l' : P →+*₁ P}
      (hi : l.comp i = l'.comp i) (hj : l.comp j = l'.comp j) : l = l'

variable {X : Type*} [NormedCommRing X]
  {f : R →+*₁ S} {g : R →+*₁ T} {i : S →+*₁ P} {j : T →+*₁ P}

namespace IsPushout

section Tensor
open Algebra.TensorProduct
variable [Algebra R S] [Algebra R T]

/-- Any cocone induces a map from the seminormed tensor product. -/
private theorem exists_tensorLift [IsUltrametricDist X]
    (hf : f.toRingHom = algebraMap R S) (hg : g.toRingHom = algebraMap R T)
    (a : S →+*₁ X) (b : T →+*₁ X) (w : a.comp f = b.comp g) :
    ∃ l : S ⊗[R] T →+*₁ X, ∀ s t, l (s ⊗ₜ[R] t) = a s * b t := by
  let := (a.comp f).toRingHom.toAlgebra
  let a' : S →ₐ[R] X :=
    { a.toRingHom with commutes' := by intro; rw [← hf]; rfl }
  let b' : T →ₐ[R] X :=
    { b.toRingHom with commutes' := by intro; rw [← hg]; exact DFunLike.congr_fun w.symm _ }
  let l := Algebra.TensorProduct.lift a' b' (fun _ _ => mul_comm ..)
  have hl (s t) : l (s ⊗ₜ[R] t) = a s * b t := lift_tmul a' b' (fun _ _ => mul_comm ..) s t
  refine ⟨⟨l.toRingHom, ?_⟩, hl⟩
  refine Tensor.norm_le_of_tmul l (fun s t => ?_)
  rw [hl]
  exact (norm_mul_le ..).trans (mul_le_mul (a.norm_le s) (b.norm_le t)
    (norm_nonneg _) (norm_nonneg _))

private theorem exists_of_tensor [CompleteSpace X] [IsUltrametricDist X]
    (hf : f.toRingHom = algebraMap R S) (hg : g.toRingHom = algebraMap R T)
    (l : S ⊗[R] T →+*₁ P) (hi : Isometry l) (hd : DenseRange l)
    (hl : ∀ s t, l (s ⊗ₜ[R] t) = i s * j t)
    (a : S →+*₁ X) (b : T →+*₁ X) (w : a.comp f = b.comp g) :
    ∃ k : P →+*₁ X, k.comp i = a ∧ k.comp j = b := by
  obtain ⟨v, hv⟩ := exists_tensorLift hf hg a b w
  refine ⟨v.extendOfDense l hi hd, ContractiveHom.ext (fun s => ?_), ContractiveHom.ext (fun t => ?_)⟩
  · rw [ContractiveHom.comp_apply,
        ← show l (s ⊗ₜ[R] 1) = i s from by simp [hl],
        ContractiveHom.extendOfDense_apply, hv, map_one, mul_one]
  · rw [ContractiveHom.comp_apply,
        ← show l (1 ⊗ₜ[R] t) = j t from by simp [hl],
        ContractiveHom.extendOfDense_apply, hv, map_one, one_mul]

private theorem ext_of_tensor
    (l : S ⊗[R] T →+*₁ P) (hd : DenseRange l)
    (hl : ∀ s t, l (s ⊗ₜ[R] t) = i s * j t)
    {k k' : P →+*₁ X}
    (hi : k.comp i = k'.comp i) (hj : k.comp j = k'.comp j) : k = k' := by
  refine ContractiveHom.ext_of_denseRange l hd fun z => ?_
  induction z with
  | tmul s t =>
    rw [hl, map_mul, map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hi s) (DFunLike.congr_fun hj t)
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

variable [NormOneLeOne S] [NormOneLeOne T] [CompleteSpace P] [IsUltrametricDist P]

/-- Recognize a pushout from an isometric dense map from the tensor product. -/
theorem of_tensor
    (hf : f.toRingHom = algebraMap R S) (hg : g.toRingHom = algebraMap R T)
    (w : i.comp f = j.comp g)
    (l : S ⊗[R] T →+*₁ P) (hi : Isometry l) (hd : DenseRange l)
    (hl : ∀ s t, l (s ⊗ₜ[R] t) = i s * j t) :
    IsPushout f g i j where
  comm := w
  exists_lift_small := exists_of_tensor hf hg l hi hd hl
  hom_ext_self := ext_of_tensor l hd hl

private theorem completeCocone
    (hf : f.toRingHom = algebraMap R S) (hg : g.toRingHom = algebraMap R T) :
    ∃ (a : S →+*₁ Completion (S ⊗[R] T)) (b : T →+*₁ Completion (S ⊗[R] T)),
      a.comp f = b.comp g ∧ ∀ s t, (s ⊗ₜ[R] t : S ⊗[R] T) = (a s * b t : Completion _) := by
  let a : S →+*₁ (S ⊗[R] T) :=
    ⟨(includeLeft : S →ₐ[R] _).toRingHom, fun s =>
      (Tensor.norm_tmul_le R s (1 : T)).trans
        (mul_le_of_le_one_right (norm_nonneg _) norm_one_le)⟩
  let b : T →+*₁ (S ⊗[R] T) :=
    ⟨includeRight.toRingHom, fun t =>
      (Tensor.norm_tmul_le R (1 : S) t).trans
        (mul_le_of_le_one_left (norm_nonneg _) norm_one_le)⟩
  have w : a.comp f = b.comp g := ContractiveHom.ext fun r => by
    change (includeLeft : S →ₐ[R] S ⊗[R] T) (f.toRingHom r) = includeRight (g.toRingHom r)
    rw [hf, hg, AlgHom.commutes, AlgHom.commutes]
  refine ⟨(ContractiveHom.toCompletion _).comp a, (ContractiveHom.toCompletion _).comp b,
    by rw [ContractiveHom.comp_assoc, ContractiveHom.comp_assoc, w], fun s t => ?_⟩
  simp only [ContractiveHom.comp_apply, ContractiveHom.toCompletion_apply, ← Completion.coe_mul]
  congr 1
  change _ = (s ⊗ₜ[R] (1 : T)) * ((1 : S) ⊗ₜ[R] t)
  simp

/-- The map from the algebraic tensor product to a pushout is an isometry
with dense image. It sends pure tensors to products of the two images. -/
theorem exists_dense_isometry (h : IsPushout f g i j)
    (hf : f.toRingHom = algebraMap R S) (hg : g.toRingHom = algebraMap R T) :
    ∃ l : S ⊗[R] T →+*₁ P, Isometry l ∧ DenseRange l ∧
      ∀ s t, l (s ⊗ₜ[R] t) = i s * j t := by
  obtain ⟨a, b, w, hab⟩ := completeCocone hf hg
  obtain ⟨v, va, vb⟩ := h.exists_lift_small a b w
  obtain ⟨l, hl⟩ := exists_tensorLift hf hg i j h.comm
  -- `v` is one-sided inverse to the extension of `l`, by tensor extensionality.
  have e (z : S ⊗[R] T) : v (l z) = z := by
    induction z with
    | tmul s t =>
      rw [hl, map_mul, hab]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun va s) (DFunLike.congr_fun vb t)
    | add x y hx hy => rw [map_add, map_add, hx, hy, Completion.coe_add]
  refine ⟨l, Isometry.of_dist_eq (fun x y => ?_), ?_, hl⟩
  · exact (l.dist_le x y).antisymm (by simpa [e, Completion.dist_eq] using v.dist_le (l x) (l y))
  · -- It is inverse on the other side by `hom_ext_self`, giving density.
    have el (s t) : l.extension (v (i s * j t)) = i s * j t := by
      rw [← hl, e, l.extension_coe]
    have eq : l.extension.comp v = .id P :=
      h.hom_ext_self
        (ContractiveHom.ext fun s => by simpa using el s 1)
        (ContractiveHom.ext fun t => by simpa using el 1 t)
    have surj : Function.Surjective l.extension := fun x => ⟨_, DFunLike.congr_fun eq x⟩
    have eq' : ⇑l = l.extension ∘ (↑) := funext fun z => (l.extension_coe z).symm
    rw [eq']
    exact surj.denseRange.comp Completion.denseRange_coe l.extension.continuous

end Tensor

variable [NormOneLeOne S] [NormOneLeOne T] [CompleteSpace P] [IsUltrametricDist P]

/-- The completion of the projective tensor product realizes the pushout
of a pair of contractive homomorphisms. -/
theorem exists_pushout (f : R →+*₁ S) (g : R →+*₁ T) :
    ∃ (P : BanachRing.{max u v}) (i : S →+*₁ P) (j : T →+*₁ P), IsPushout f g i j := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨a, b, w, hab⟩ := completeCocone (f := f) (g := g) rfl rfl
  exact ⟨BanachRing.of (Completion (S ⊗[R] T)), a, b, of_tensor rfl rfl w (ContractiveHom.toCompletion _)
    ContractiveHom.isometry_toCompletion ContractiveHom.denseRange_toCompletion hab⟩

theorem comm_apply (h : IsPushout f g i j) (r : R) : i (f r) = j (g r) :=
  DFunLike.congr_fun h.comm r

theorem hom_ext (h : IsPushout f g i j) {l l' : P →+*₁ X}
    (hi : l.comp i = l'.comp i) (hj : l.comp j = l'.comp j) : l = l' := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨v, -, hd, hv⟩ := h.exists_dense_isometry rfl rfl
  exact ext_of_tensor v hd hv hi hj

section Lift

variable [CompleteSpace X] [IsUltrametricDist X]
  (h : IsPushout f g i j) (a : S →+*₁ X) (b : T →+*₁ X) (w : a.comp f = b.comp g)

include h w in
theorem exists_lift :
    ∃ l : P →+*₁ X, l.comp i = a ∧ l.comp j = b := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨v, hi, hd, hv⟩ := h.exists_dense_isometry rfl rfl
  exact exists_of_tensor rfl rfl v hi hd hv a b w

/-- The homomorphism out of the pushout associated to a compatible pair of maps. -/
def lift : P →+*₁ X :=
  (h.exists_lift a b w).choose

@[simp] theorem lift_comp_left : (h.lift a b w).comp i = a :=
  (h.exists_lift a b w).choose_spec.1

@[simp] theorem lift_comp_right : (h.lift a b w).comp j = b :=
  (h.exists_lift a b w).choose_spec.2

@[simp] theorem lift_left (s : S) : h.lift a b w (i s) = a s :=
  DFunLike.congr_fun (h.lift_comp_left ..) _

@[simp] theorem lift_right (t : T) : h.lift a b w (j t) = b t :=
  DFunLike.congr_fun (h.lift_comp_right ..) _

@[simp] theorem lift_self : h.lift i j h.comm = .id P :=
  h.hom_ext (by simp) (by simp)

theorem lift_unique {l : P →+*₁ X} (hi : l.comp i = a) (hj : l.comp j = b) :
    h.lift a b w = l :=
  h.hom_ext (by simp [hi]) (by simp [hj])

end Lift

theorem flip (h : IsPushout f g i j) : IsPushout g f j i where
  comm := h.comm.symm
  exists_lift_small b a w := (h.exists_lift a b w.symm).imp fun _ => And.symm
  hom_ext_self hj hi := h.hom_ext hi hj

theorem id_left [NormOneLeOne R] [NormOneLeOne P] (g : R →+*₁ P) :
    IsPushout (.id R) g g (.id P) where
  comm := rfl
  exists_lift_small _ b w := ⟨b, w.symm, rfl⟩
  hom_ext_self _ hj := hj

theorem id_right [NormOneLeOne R] [NormOneLeOne P] (f : R →+*₁ P) :
    IsPushout f (.id R) (.id P) f :=
  (id_left f).flip

-- Pasting squares of contractive homomorphisms.
section Paste

open ContractiveHom

variable [NormOneLeOne P]
  {S' P' : Type*} [SeminormedCommRing S'] [NormOneLeOne S'] [NormedCommRing P']
  [CompleteSpace P'] [IsUltrametricDist P']
  {f' : S →+*₁ S'} {i' : S' →+*₁ P'} {j' : P →+*₁ P'}

/--
Paste two squares horizontally.
```
R → S → S'
↓   ↓   ↓
T → P → P'
```
-/
theorem paste_horiz (h : IsPushout f g i j) (h' : IsPushout f' i i' j') :
    IsPushout (f'.comp f) g i' (j'.comp j) where
  comm := by rw [← comp_assoc, h'.comm, comp_assoc, h.comm, comp_assoc]
  exists_lift_small a b w := by
    obtain ⟨l, li, lj⟩ := h.exists_lift (a.comp f') b w
    obtain ⟨l', li', lj'⟩ := h'.exists_lift a l li.symm
    exact ⟨l', li', by rw [← comp_assoc, lj', lj]⟩
  hom_ext_self hi hj := h'.hom_ext hi (h.hom_ext
    (by rw [comp_assoc, comp_assoc, ← h'.comm, ← comp_assoc, hi, comp_assoc]) hj)

theorem of_left (H : IsPushout (f'.comp f) g i' (j'.comp j))
    (w : i'.comp f' = j'.comp i) (h : IsPushout f g i j) : IsPushout f' i i' j' where
  comm := w
  exists_lift_small a b w' := by
    obtain ⟨l, li, lj⟩ := H.exists_lift a (b.comp j)
      (by rw [← comp_assoc, w', comp_assoc, h.comm, comp_assoc])
    exact ⟨l, li, h.hom_ext (by rw [comp_assoc, ← w, ← comp_assoc, li, w']) lj⟩
  hom_ext_self hi hj := H.hom_ext hi (by rw [← comp_assoc, hj, comp_assoc])

end Paste

section Equiv

open ContractiveHom
variable [CompleteSpace X] [IsUltrametricDist X]
  {a : S →+*₁ X} {b : T →+*₁ X}

section
variable (h : IsPushout f g i j) (h' : IsPushout f g a b)

theorem lift_comp_lift :
    (h'.lift i j h.comm).comp (h.lift a b h'.comm) = .id P :=
  h.hom_ext (by simp [comp_assoc]) (by simp [comp_assoc])

/-- Canonical comparison between two pushouts. -/
@[expose] def equiv : P ≃+*₁ X :=
  .ofHomInv _ _ (h.lift_comp_lift h') (h'.lift_comp_lift h)

theorem equiv_hom : (h.equiv h').hom = h.lift a b h'.comm := rfl

@[simp] theorem equiv_symm : (h.equiv h').symm = h'.equiv h := rfl

@[simp] theorem equiv_comp_left : (h.equiv h').hom.comp i = a := h.lift_comp_left a b h'.comm

@[simp] theorem equiv_comp_right : (h.equiv h').hom.comp j = b := h.lift_comp_right a b h'.comm

@[simp] theorem equiv_left (s : S) : h.equiv h' (i s) = a s := h.lift_left ..

@[simp] theorem equiv_right (t : T) : h.equiv h' (j t) = b t := h.lift_right ..

end

theorem of_equiv (h : IsPushout f g i j) (e : P ≃+*₁ X) :
    IsPushout f g (e.hom.comp i) (e.hom.comp j) where
  comm := by rw [comp_assoc, h.comm, comp_assoc]
  exists_lift_small a b w :=
    ⟨(h.lift a b w).comp e.symm.hom,
      by rw [comp_assoc, ← comp_assoc _ e.hom, e.symm_comp_self, id_comp, lift_comp_left],
      by rw [comp_assoc, ← comp_assoc _ e.hom, e.symm_comp_self, id_comp, lift_comp_right]⟩
  hom_ext_self := by
    intro l l' hi hj
    have hl : l.comp e.hom = l'.comp e.hom := h.hom_ext hi hj
    rw [← comp_id l, ← e.self_comp_symm, ← comp_assoc, hl, comp_assoc, e.self_comp_symm, comp_id]

theorem iff_isometry_surjective (h : IsPushout f g i j) (l : P →+*₁ X)
    (hi : l.comp i = a) (hj : l.comp j = b) :
    IsPushout f g a b ↔ Isometry l ∧ Function.Surjective l := by
  constructor
  · intro h'
    have : (h.equiv h').hom = l := h.hom_ext (by simp [hi]) (by simp [hj])
    rw [← this]
    exact ⟨(h.equiv h').isometry, (h.equiv h').surjective⟩
  · rintro ⟨hl, hs⟩
    rw [← hi, ← hj]
    exact h.of_equiv (.ofBijective l ⟨hl.injective, hs⟩ hl)

end Equiv

/-- Induction via pure tensors, addition, closure. -/
@[elab_as_elim]
theorem induction (h : IsPushout f g i j) {motive : P → Prop} (z : P)
    (pure : ∀ s t, motive (i s * j t))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (closed : IsClosed {x | motive x}) :
    motive z := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨v, -, hd, hv⟩ := h.exists_dense_isometry rfl rfl
  refine hd.induction_on z closed (fun x => ?_)
  induction x with
  | tmul s t => rw [hv]; exact pure s t
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

/-- Approximation by finite sums of pure tensors, with cost arbitrarily close
to the norm. -/
theorem exists_approximation_of_norm_lt (h : IsPushout f g i j) (z : P) {r : ℝ} (hz : ‖z‖ < r)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (s : Fin n → S) (t : Fin n → T),
      ‖z - ∑ k, i (s k) * j (t k)‖ < ε ∧ ∀ k, ‖s k‖ * ‖t k‖ < r := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨v, hi, hd, hv⟩ := h.exists_dense_isometry rfl rfl
  have hopen : IsOpen ({x : P | ‖x‖ < r} ∩ {x | ‖z - x‖ < ε}) :=
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨x, hx⟩ := hd.exists_mem_open hopen ⟨z, by simp [hz, he]⟩
  change ‖v x‖ < r ∧ ‖z - v x‖ < ε at hx
  rw [(AddMonoidHomClass.isometry_iff_norm v).mp hi x] at hx
  obtain ⟨n, s, t, rfl, hst⟩ := Tensor.exists_sum_tmul_of_norm_lt x hx.1
  exact ⟨n, s, t, by simpa only [map_sum, hv] using hx.2, hst⟩

/-- A bound on pure tensors suffices. -/
theorem bound_of_pure (h : IsPushout f g i j) (F : P → ℝ)
    (c : Continuous F) (add : ∀ x y, F (x + y) ≤ max (F x) (F y))
    {C : ℝ} (hC : 0 ≤ C) (pure : ∀ s t, F (i s * j t) ≤ C * (‖s‖ * ‖t‖))
    (z : P) : F z ≤ C * ‖z‖ := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  obtain ⟨v, hi, hd, hv⟩ := h.exists_dense_isometry rfl rfl
  refine hd.induction_on z (isClosed_le c (by fun_prop)) (fun x => ?_)
  rw [(AddMonoidHomClass.isometry_iff_norm v).mp hi x]
  exact Tensor.bound_of_tmul (fun y => F (v y)) (fun _ _ => by rw [map_add]; apply add) hC
    (fun _ _ => by rw [hv]; apply pure) x

open IsUltrametricDist

/-- Metric aspect of the universal property. -/
theorem dist_eq (h : IsPushout f g i j)
    {Y : Type*} [SeminormedRing Y] [IsUltrametricDist Y] (l l' : P →+*₁ Y) :
    dist l l' = max (dist (l.comp i) (l'.comp i)) (dist (l.comp j) (l'.comp j)) := by
  apply le_antisymm _ (max_le (i.dist_precomp_le ..) (j.dist_precomp_le ..))
  set C : ℝ := max (dist (l.comp i) (l'.comp i)) (dist (l.comp j) (l'.comp j))
  have hc : 0 ≤ C := by unfold C; positivity
  have hi := (ContractiveHom.dist_le_iff hc).mp (le_max_left ..)
  have hj := (ContractiveHom.dist_le_iff hc).mp (le_max_right ..)
  refine (ContractiveHom.dist_le_iff hc).mpr
    (h.bound_of_pure (fun x => ‖l x - l' x‖) (by fun_prop) (fun x y => ?_) hc (fun s t => ?_))
  · rw [map_add, map_add, add_sub_add_comm]; exact norm_add_le_max ..
  · rw [map_mul, map_mul, ← sub_add_sub_cancel _ (l' (i s) * l (j t)),
        ← sub_mul, ← mul_sub]
    refine (norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · rw [← mul_assoc]
      exact mul_le_mul (hi s) ((l.comp j).norm_le t) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))
    · rw [mul_left_comm C]
      exact mul_le_mul ((l'.comp i).norm_le s) (hj t) (norm_nonneg _) (norm_nonneg _)

theorem dist_lift (h : IsPushout f g i j)
    [CompleteSpace X] [IsUltrametricDist X]
    (a a' : S →+*₁ X) (b b' : T →+*₁ X)
    (w : a.comp f = b.comp g) (w' : a'.comp f = b'.comp g) :
    dist (h.lift a b w) (h.lift a' b' w') = max (dist a a') (dist b b') := by
  rw [h.dist_eq]
  simp

end IsPushout

variable [NormOneLeOne S] [NormOneLeOne T]

/-- Chosen pushout, i.e., completed projective tensor product. -/
def Pushout (f : R →+*₁ S) (g : R →+*₁ T) : BanachRing.{max u v} :=
  (IsPushout.exists_pushout f g).choose

namespace Pushout

/-- Left inclusion. -/
def inl (f : R →+*₁ S) (g : R →+*₁ T) : S →+*₁ Pushout f g :=
  (IsPushout.exists_pushout f g).choose_spec.choose

/-- Right inclusion. -/
def inr (f : R →+*₁ S) (g : R →+*₁ T) : T →+*₁ Pushout f g :=
  (IsPushout.exists_pushout f g).choose_spec.choose_spec.choose

theorem isPushout (f : R →+*₁ S) (g : R →+*₁ T) : IsPushout f g (inl f g) (inr f g) :=
  (IsPushout.exists_pushout f g).choose_spec.choose_spec.choose_spec

theorem comm (f : R →+*₁ S) (g : R →+*₁ T) :
    (inl f g).comp f = (inr f g).comp g :=
  (isPushout f g).comm

theorem comm_apply (f : R →+*₁ S) (g : R →+*₁ T) (r : R) :
    inl f g (f r) = inr f g (g r) :=
  (isPushout f g).comm_apply r

theorem hom_ext {l l' : Pushout f g →+*₁ X}
    (hi : l.comp (inl f g) = l'.comp (inl f g))
    (hj : l.comp (inr f g) = l'.comp (inr f g)) : l = l' :=
  (isPushout f g).hom_ext hi hj

variable [CompleteSpace X] [IsUltrametricDist X]
  (a : S →+*₁ X) (b : T →+*₁ X) (w : a.comp f = b.comp g)

/-- The homomorphism out of the pushout. -/
abbrev lift : Pushout f g →+*₁ X :=
  (isPushout f g).lift a b w

end Pushout

end OAI.Analysis.Nonarchimedean.Tensor
