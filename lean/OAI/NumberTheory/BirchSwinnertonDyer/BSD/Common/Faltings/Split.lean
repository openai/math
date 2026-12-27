module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TateCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite

/-!
# Trace and double centralizers

A general linear algebra lemma: if an algebra acting on V has nondegenerate
trace pairing, then the commutant acts semisimply and the double commutant
is the image of the algebra. Direct argument via trace-orthogonal projection.

We apply it both to the residual and to the characteristic-zero endomorphism action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Module Function
open scoped TensorProduct

namespace BSD.Common.Faltings

/-- Double centralizer equality and semisimplicity for the action of the
commutant, both expressed through the original family. -/
structure Split {k V E : Type*} [Field k] [AddCommGroup V] [Module k V]
    (t : E → End k V) : Prop where
  projector (H : Submodule k V)
    (h : ∀ s : End k V, (∀ i, Commute s (t i)) → ∀ x ∈ H, s x ∈ H) :
      ∃ i, (∀ x, t i x ∈ H) ∧ ∀ x ∈ H, t i x = x
  double (g : End k V) (h : ∀ s : End k V, (∀ i, Commute s (t i)) → Commute g s) :
      ∃ i, t i = g

section
variable {k V E : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  [Ring E] [Algebra k E]

def watch (α : E →ₐ[k] End k V) : End k V →ₗ[k] Dual k E :=
  (((LinearMap.mul k _).flip.compr₂ (LinearMap.trace k V)).compl₁₂ LinearMap.id α.toLinearMap)

def gram (α : E →ₐ[k] End k V) : LinearMap.BilinForm k E :=
  watch α ∘ₗ α.toLinearMap

lemma gram_apply (α : E →ₐ[k] End k V) (x y : E) :
    gram α x y = LinearMap.trace k V (α y * α x) := rfl

end

section
variable {k V E : Type*} [Field k] [AddCommGroup V] [Module k V] [Ring E] [Algebra k E]
variable {α : E →ₐ[k] End k V} (h : (gram α).Nondegenerate)
include h

variable [Module.Finite k E]

lemma gram_injective : Injective α :=
  fun _ _ e => ((gram α).toDual h).injective (congrArg (watch α) e)

variable [Module.Finite k V]

lemma split : Split (α : E → End k V) := by
  let d := (gram α).toDual h
  let r := d.symm.toLinearMap ∘ₗ watch α
  let p : End k (End k V) := α.toLinearMap ∘ₗ r
  have tr (y f) : LinearMap.trace k V (α y * p f) = LinearMap.trace k V (α y * f) :=
    DFunLike.congr_fun (d.apply_symm_apply (watch α f)) y
  have one : p 1 = 1 := by
    rw [← map_one α]
    exact congrArg α (d.symm_apply_apply 1)
  have mul (x f) : p (α x * f) = α x * p f := by
    change α (r _) = _ * α _
    rw [← map_mul]
    apply congrArg
    apply d.injective
    refine LinearMap.ext fun y => ?_
    change LinearMap.trace k V (α y * p _) = LinearMap.trace k V (α y * α _)
    rw [tr, map_mul α, ← mul_assoc, ← mul_assoc, ← map_mul]
    exact (tr ..).symm
  have adj (f g) : LinearMap.trace k V (p f * g) = LinearMap.trace k V (f * p g) := by
    have h₁ : LinearMap.trace k V (p f * p g) = LinearMap.trace k V (p f * g) := tr (r f) g
    rw [LinearMap.trace_mul_comm _ f, ← h₁, LinearMap.trace_mul_comm]
    exact tr (r g) f
  have col (s : End k V) (φ : Dual k V) (x : V) :
      s * φ.smulRight x = φ.smulRight (s x) :=
    LinearMap.ext fun y => map_smul s (φ y) x
  -- The coefficient operators belong to the commutant.
  let c (φ : Dual k V) (v : V) : End k V :=
    LinearMap.applyₗ v ∘ₗ p ∘ₗ LinearMap.smulRightₗ φ
  have hc φ v x : Commute (c φ v) (α x) := by
    refine LinearMap.ext fun y => ?_
    change p (φ.smulRight (α x y)) v = α x (p (φ.smulRight y) v)
    rw [← col, mul]; rfl
  let b := Module.finBasis k V
  have formula (s : End k V) (v : V) :
      p s v = ∑ i, c (b.coord i) v (s (b i)) := by
    have e : s = ∑ i, (b.coord i).smulRight (s (b i)) := by
      ext x
      simpa [-Module.Basis.sum_repr] using congrArg s (b.sum_repr x).symm
    conv_lhs => rw [e, map_sum, LinearMap.sum_apply]
    rfl
  constructor
  · intro H hH
    obtain ⟨j, hj⟩ := H.subtype.exists_leftInverse_of_injective (by simp)
    let s : End k V := H.subtype ∘ₗ j
    have hs (x) (hx : x ∈ H) : s x = x := by
      have := DFunLike.congr_fun hj ⟨x, hx⟩
      exact congrArg Subtype.val this
    refine ⟨r s, fun v => ?_, fun v hv => ?_⟩
    · change p s v ∈ H
      rw [formula]
      exact H.sum_mem fun i _ => hH _ (hc (b.coord i) v) _ (j _).prop
    · change p s v = v
      rw [← sub_eq_zero, ← End.one_apply (R := k) v]
      -- p(s-1) vanishes on H, by tracing against rank-one maps
      change p s v - (1 : End k V) v = 0
      rw [← one, ← LinearMap.sub_apply, ← map_sub, ← Module.forall_dual_apply_eq_zero_iff k]
      intro φ
      have e : (s-1)*p (φ.smulRight v) = 0 :=
        LinearMap.ext fun x => sub_eq_zero.mpr (hs _ (hH _ (hc φ x) _ hv))
      rw [← LinearMap.trace_smulRight, ← col, adj, e, map_zero]
  · intro g hg
    refine ⟨r g, LinearMap.ext fun v => ?_⟩
    change p g v = g v
    have hv := formula 1 v
    rw [one, End.one_apply] at hv
    conv_rhs => rw [hv, map_sum]
    rw [formula]
    exact Finset.sum_congr rfl fun i _ =>
      DFunLike.congr_fun (hg _ (hc (b.coord i) v)).symm.eq (b i)

end

section
variable {K : Type} [Field K] (A : GS K) [A.IsAV]

lemma finiteEnd : Module.Finite ℤ (CategoryTheory.End A) := A.hom_finite _

lemma freeEnd : Module.Free ℤ (CategoryTheory.End A) := by
  have := finiteEnd A
  have : IsAddTorsionFree (CategoryTheory.End A) := A.hom_isAddTorsionFree _
  infer_instance

attribute [local instance] finiteEnd freeEnd

private lemma criterion [Algebra K ℂ] :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V],
      (d : k) ≠ 0 →
      ∀ α : (k ⊗[ℤ] CategoryTheory.End A) →ₐ[k] End k V,
      (∀ x, LinearMap.trace k V (α (1 ⊗ₜ x)) = (LinearMap.trace ℤ _ (bettiEnd A x) : k)) →
        Injective α ∧ Split (α : _ → End k V) := by
  let b := Module.finBasis ℤ (CategoryTheory.End A)
  let a : CategoryTheory.End A →ₐ[ℤ] End ℤ A.betti :=
    { bettiEnd A with commutes' := fun x =>
        DFunLike.congr_fun (Subsingleton.elim ((bettiEnd A).comp (algebraMap ℤ _)) (algebraMap _ _)) x }
  have ha : (gram a).Nondegenerate := by
    constructor
    · intro x h
      exact trace_separates A x (fun y => by
        rw [map_mul, LinearMap.trace_mul_comm]; exact h y)
    · intro y h
      exact trace_separates A y (fun x => by rw [map_mul]; exact h x)
  refine ⟨_, (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp ha, ?_⟩
  intro k V _ _ _ _ hd α tr
  suffices hn : (gram α).Nondegenerate from ⟨gram_injective hn, split hn⟩
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Algebra.TensorProduct.basis k b)]
  change Int.castRingHom k _ ≠ 0 at hd
  rw [RingHom.map_det] at hd
  refine ne_of_eq_of_ne (congrArg Matrix.det ?_) hd
  ext i j
  change _ = ((_ : ℤ) : k)
  rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
    gram_apply, gram_apply, Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply,
    ← map_mul α, Algebra.TensorProduct.tmul_mul_tmul, mul_one, tr, map_mul]
  rfl

lemma split_C (emb : K →+* ℂ) [CharZero K] (p : Nat.Primes) [Algebra ℚ_[p] ℂ] :
    Injective (A.actVpC p) ∧ Split (A.actVpC p : _ → End ℂ (A.VpC p)) := by
  let := emb.toAlgebra
  obtain ⟨d, hd, h⟩ := criterion A
  refine h (by exact_mod_cast hd) _ (fun x => ?_)
  rw [GS.actVpC_tmul, one_smul, ← GS.trace_onVpC, trace_betti, map_intCast]

private lemma reindex {k V E D : Type*} [Field k] [AddCommGroup V] [Module k V]
    {t : E → End k V} (ht : Split t) {u : D → End k V} (j : D → E)
    (hj : Surjective j) (e : ∀ x, t (j x) = u x) : Split u := by
  constructor
  · intro H h
    obtain ⟨i, hi⟩ := ht.projector H
      (fun s hs => h s (fun x => by rw [← e]; exact hs _))
    obtain ⟨x, rfl⟩ := hj i
    exact ⟨x, e x ▸ hi⟩
  · intro g h
    obtain ⟨i, hi⟩ := ht.double g
      (fun s hs => h s (fun x => by rw [← e]; exact hs _))
    obtain ⟨x, rfl⟩ := hj i
    exact ⟨x, e x ▸ hi⟩

private lemma pure_tensor (p : ℕ) [NeZero p] (E : Type*) [AddCommGroup E] :
    Surjective (fun x : E => (1 : ZMod p) ⊗ₜ[ℤ] x) := by
  intro z
  induction z using _root_.TensorProduct.inductionOn with
  | add _ _ h g =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨y, rfl⟩ := g
    exact ⟨x+y, TensorProduct.tmul_add ..⟩
  | tmul a x =>
    refine ⟨(a.val : ℤ) • x, ?_⟩
    beta_reduce
    rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

lemma split_p (emb : K →+* ℂ) [CharZero K] :
    ∀ᶠ p : Nat.Primes in cofinite, Split (fun f : CategoryTheory.End A => f.short p) := by
  let := emb.toAlgebra
  obtain ⟨d, hd, h⟩ := criterion A
  have big : ∀ᶠ p : Nat.Primes in cofinite, d.natAbs < p.val :=
    Subtype.val_injective.tendsto_cofinite.eventually
      (Nat.cofinite_eq_atTop.symm ▸ eventually_gt_atTop d.natAbs)
  filter_upwards [big] with p hp
  have nd : (d : ZMod p) ≠ 0 := by
    intro e
    have he := Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff _ p _).mp e)
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) he)
  let r : CoeffRealization (ZMod p) (fun X : GS K => X.Short p) :=
    { map := GS.shortHom p
      map_id _ := rfl
      map_comp _ _ := rfl }
  have e (f : CategoryTheory.End A) : r.endAct (1 ⊗ₜ f) = f.short p := by
    rw [r.endAct_tmul, one_smul]; rfl
  refine reindex (h nd (V := A.Short p) r.endAct (fun f => ?_)).2 _ (pure_tensor p _) e
  rw [e, ← GS.trace_short, trace_betti, map_intCast]

end

end BSD.Common.Faltings

end OAI.NumberTheory.BirchSwinnertonDyer
