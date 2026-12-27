module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tensor
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! More on ring pushouts, including compatibility with finite products. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

open CategoryTheory CommRingCat
open scoped TensorProduct

namespace BSD.Common.RingPushout

variable {R A B C X Y : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [CommRing X] [CommRing Y]
variable {f : R →+* A} {g : R →+* B} {i : A →+* C} {j : B →+* C}

lemma mk (w : i.comp f = j.comp g)
    (hex : ∀ {X : Type} [CommRing X] (a : A →+* X) (b : B →+* X),
      a.comp f = b.comp g → ∃! u : C →+* X, u.comp i = a ∧ u.comp j = b) :
    RingPushout f g i j := by
  refine ⟨⟨congrArg ofHom w⟩, ⟨Limits.PushoutCocone.isColimitAux' _ ?_⟩⟩
  intro s
  have h := hex s.inl.hom s.inr.hom (congrArg Hom.hom s.condition)
  exact ⟨ofHom h.choose, congrArg ofHom h.choose_spec.1.1, congrArg ofHom h.choose_spec.1.2,
    fun ha hb => congrArg ofHom
      (h.choose_spec.2 _ ⟨congrArg Hom.hom ha, congrArg Hom.hom hb⟩)⟩

variable (h : RingPushout f g i j) {a : A →+* X} {b : B →+* X} (h' : RingPushout f g a b)

def equiv : C ≃+* X where
  __ := h.desc a b h'.comm
  invFun := h'.desc i j h.comm
  left_inv x := by
    have hh : (h'.desc i j h.comm).comp (h.desc a b h'.comm) = .id _ := by
      apply h.ext <;> simp [RingHom.comp_assoc]
    exact DFunLike.congr_fun hh x
  right_inv x := by
    have hh : (h.desc a b h'.comm).comp (h'.desc i j h.comm) = .id _ := by
      apply h'.ext <;> simp [RingHom.comp_assoc]
    exact DFunLike.congr_fun hh x

@[simp] lemma equiv_toRingHom :
    (h.equiv h').toRingHom = h.desc a b h'.comm := rfl

variable {ι : Type} [Finite ι]

lemma pi {S T : ι → Type} [∀ k, CommRing (S k)] [∀ k, CommRing (T k)]
    {g : ∀ k, R →+* S k} {i : ∀ k, A →+* T k} {j : ∀ k, S k →+* T k}
    (hp : ∀ k, RingPushout f (g k) (i k) (j k)) :
    RingPushout f (.pi g) (.pi i) (.pi fun k => (j k).comp (Pi.evalRingHom S k)) := by
  classical
  let := Fintype.ofFinite ι
  let := f.toAlgebra
  let : ∀ k, Algebra R (S k) := fun k => (g k).toAlgebra
  let h k := tensorProduct R A (S k)
  refine (tensorProduct R A (∀ k, S k)).ofEquiv
    ((Algebra.TensorProduct.piRight R R A S).toRingEquiv.trans
      (.piCongrRight fun k => (h k).equiv (hp k))) ?_ ?_
  · apply RingHom.ext
    intro x
    funext k
    exact DFunLike.congr_fun ((h k).desc_left (w := (hp k).comm)) x
  · apply RingHom.ext
    intro x
    funext k
    exact DFunLike.congr_fun ((h k).desc_right (w := (hp k).comm)) (x k)

/-- Extend scalars further in a finite product decomposition of a tensor product. -/
lemma pi_bc {S T : ι → Type} [∀ k, CommRing (S k)] [∀ k, CommRing (T k)]
    {i : ∀ k, A →+* S k} {j : ∀ k, B →+* S k}
    (hp : RingPushout f g (.pi i) (.pi j))
    {u : B →+* X} {v : ∀ k, S k →+* T k} {w : ∀ k, X →+* T k}
    (hk : ∀ k, RingPushout (j k) u (v k) (w k)) :
    RingPushout f (u.comp g) (.pi fun k => (v k).comp (i k)) (.pi w) :=
  (hp.flip.paste (pi (fun k => (hk k).flip))).flip

end BSD.Common.RingPushout

end

/-!
# Tensor product decomposition of fields via embeddings
-/

noncomputable section

open Function
open scoped TensorProduct

namespace BSD.Common.RingPushout

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
variable [FiniteDimensional K L]
variable {ι : Type} [Finite ι]

lemma surjective_pi_algHom {R : Type} [CommRing R] [Algebra Ω R]
    (p : ι → R →ₐ[Ω] Ω) (hp : Injective p) : Surjective (AlgHom.pi p) := by
  classical
  let := Fintype.ofFinite ι
  have hsep (i j : ι) : ∃ x, p i x = 1 ∧ (i ≠ j → p j x = 0) := by
    by_cases h : i = j
    · exact ⟨1, by simp [h]⟩
    obtain ⟨x, hx⟩ : ∃ x, p i x ≠ p j x := by
      by_contra! h'
      exact h (hp (AlgHom.ext h'))
    refine ⟨(p i x - p j x)⁻¹ • (x - algebraMap Ω R (p j x)), ?_, ?_⟩
    · simp [sub_ne_zero.mpr hx]
    · simp
  have hsingle (i : ι) : ∃ x, ∀ j, p j x = if j = i then 1 else 0 := by
    choose x h₁ h₂ using hsep i
    refine ⟨∏ j, x j, fun j => ?_⟩
    rw [map_prod]
    split_ifs with h
    · simp [h, h₁]
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (h₂ j (Ne.symm h))
  choose x hx using hsingle
  intro y
  refine ⟨∑ i, y i • x i, ?_⟩
  funext j
  change p j _ = _
  simp [hx]

/-- Splitting from any full family of embeddings. -/
lemma of_embeddings (e : ι → L →ₐ[K] Ω) (he : Injective e)
    (hcard : Nat.card ι = Module.finrank K L) :
    RingPushout (algebraMap K L) (algebraMap K Ω)
      (.pi fun i => (e i).toRingHom) (.pi fun _ => .id Ω) := by
  let := Fintype.ofFinite ι
  let p : ι → Ω ⊗[K] L →ₐ[Ω] Ω :=
    fun i => Algebra.TensorProduct.lift (.id _ _) (e i) (fun _ _ => Commute.all _ _)
  have hp (i : ι) (x : L) : p i (1 ⊗ₜ x) = e i x := by simp [p]
  have hinj : Injective p := by
    intro i j h
    apply he
    ext x
    rw [← hp, ← hp, h]
  let g := AlgHom.pi p
  have hs : Surjective g := surjective_pi_algHom p hinj
  have hi : Injective g.toLinearMap := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card,
      ← hcard, Nat.card_eq_fintype_card]
  refine ((tensorProduct K Ω L).ofEquiv
    (AlgEquiv.ofBijective g ⟨hi, hs⟩).toRingEquiv ?_ ?_).flip
  · exact g.comp_algebraMap
  · ext x i
    exact hp i x

lemma embeddings (K L Ω : Type) [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsAlgClosed Ω] :
    RingPushout (algebraMap K L) (algebraMap K Ω)
      (.pi fun i : L →ₐ[K] Ω => i.toRingHom) (.pi fun _ => .id Ω) :=
  of_embeddings (fun i : L →ₐ[K] Ω => i) injective_id (by rw [Nat.card_eq_fintype_card, AlgHom.card])

lemma embeddings_normal [Algebra.IsSeparable K L] [h : Normal K Ω] (e : L →ₐ[K] Ω) :
    RingPushout (algebraMap K L) (algebraMap K Ω)
      (.pi fun i : L →ₐ[K] Ω => i.toRingHom) (.pi fun _ => .id Ω) :=
  of_embeddings (fun i => i) injective_id (AlgHom.natCard_of_splits K L Ω (fun x => by
    rw [← minpoly.algHom_eq e e.injective]
    exact h.splits (e x)))

lemma galois (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    RingPushout (algebraMap K L) (algebraMap K L)
      (.pi fun i : Gal(L/K) => i.toAlgHom.toRingHom) (.pi fun _ => .id L) :=
  of_embeddings _ AlgEquiv.coe_toAlgHom_injective (IsGalois.card_aut_eq_finrank K L)

end BSD.Common.RingPushout

end
end OAI.NumberTheory.BirchSwinnertonDyer
