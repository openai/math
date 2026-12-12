module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Diff.Euler
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Slicing differential operators

Bound finite order parts of any F-subalgebra (noncentral scalars),
and bound spaces of values. Uses the Euler identity.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.Op
open Module

namespace OperatorSystem

variable {F R : Type*} [Field F] [CharZero F] [Ring R]
    [Module F R] [IsScalarTower F R R] (p : OperatorSystem F R)
    {n : ℕ} {T : R}

variable {V : Submodule F R}

structure Stamp (V : Submodule F R) : Prop where
  one : 1 ∈ V
  mul {S T : R} : S ∈ V → T ∈ V → S*T ∈ V

omit [CharZero F] [IsScalarTower F R R] in
theorem Stamp.top : Stamp (⊤ : Submodule F R) where
  one := Submodule.mem_top
  mul _ _ := Submodule.mem_top

omit [CharZero F] in
theorem Stamp.closed (v : Stamp V) (b : F) (hv : T ∈ V) : cut b T ∈ V := by
  rw [cut_def]
  exact sub_mem (v.mul hv (V.smul_mem _ v.one)) (V.smul_mem _ hv)

private def slice (V : Submodule F R) (b : F) := V ⊓ LinearMap.ker (cut b)

omit [CharZero F] in
private theorem Stamp.slice' (v : Stamp V) (b : F) : Stamp (slice V b) where
  one := ⟨v.one, cut_one b⟩
  mul hs ht := ⟨v.mul hs.1 ht.1, LinearMap.mem_ker.mpr <| by
    rw [cut_mul, LinearMap.mem_ker.mp hs.2, LinearMap.mem_ker.mp ht.2, zero_mul,
      mul_zero, add_zero]⟩

def tangent (V : Submodule F R) := V.comap p.X

private theorem slice_le (b : F) : p.tangent (slice V b) ≤ p.tangent V :=
  fun _ h => h.1

variable [Nontrivial R]

private theorem slice_lt {b : F} {D} (d : D ∈ p.tangent V) (hb : D b ≠ 0) :
    p.tangent (slice V b) < p.tangent V := by
  refine lt_of_le_not_ge (p.slice_le b) fun h => ?_
  have e := LinearMap.mem_ker.mp (h d).2
  rw [p.scalar] at e
  exact smul_ne_zero hb one_ne_zero e

variable [FiniteDimensional F (Dir F)]

omit [Nontrivial R] in
private theorem dot (v : Stamp V) (h : p.tangent V = ⊥) (n : ℕ) :
    V ⊓ p.orderSpan n ≤ p.orderSpan 0 := by
  induction n with
  | zero => exact inf_le_right
  | succ n ih =>
    rintro T ⟨hv,ht⟩
    obtain ⟨D,hd⟩ := p.first ht fun b => ih ⟨v.closed b hv, p.cut_mem ht b⟩
    obtain ⟨a,ha⟩ := p.mem_zero.mp hd
    have dx : D ∈ p.tangent V := by
      show p.X D ∈ V
      simpa only [ha, sub_sub_cancel] using sub_mem hv (V.smul_mem a v.one)
    rw [h, Submodule.mem_bot] at dx
    rwa [dx, map_zero, sub_zero] at hd

private lemma size {i j : ℕ} (n : ℕ) (h : i < j) :
    (n+1)^j + (n+2)^i ≤ (n+2)^j := by
  cases j with
  | zero => omega
  | succ k =>
    rw [pow_succ', pow_succ' _ k, show n+2 = n+1+1 from rfl]
    conv => rhs; rw [Nat.add_one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ <| Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_right (by omega) (by omega))

/-- Dimensions grow like a power of order, with exponent given by
the dimension of the tangent (those letters already in V). -/
theorem weight (v : Stamp V) (n : ℕ) :
    FiniteDimensional F ↥(V ⊓ p.orderSpan n) ∧
    finrank F ↥(V ⊓ p.orderSpan n) ≤ (n+1) ^ finrank F (p.tangent V) := by
  induction n generalizing V with
  | zero =>
    have : FiniteDimensional F (p.orderSpan 0) := by rw [orderSpan]; infer_instance
    refine ⟨Submodule.finiteDimensional_of_le inf_le_right,
      (Submodule.finrank_mono inf_le_right).trans ?_⟩
    rw [orderSpan, finrank_span_singleton one_ne_zero, zero_add, one_pow]
  | succ n ih =>
    induction V using (InvImage.wf p.tangent wellFounded_lt).induction with
    | _ V ih' =>
      by_cases ht : p.tangent V = ⊥
      · have : FiniteDimensional F (p.orderSpan 0) := by rw [orderSpan]; infer_instance
        refine ⟨Submodule.finiteDimensional_of_le (p.dot v ht _),
          (Submodule.finrank_mono (p.dot v ht _)).trans ?_⟩
        rw [orderSpan, finrank_span_singleton one_ne_zero]
        exact Nat.one_le_pow _ _ (by omega)
      obtain ⟨D,d,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
      obtain ⟨b,hb⟩ := DFunLike.ne_iff.mp ne
      have lt := p.slice_lt d hb
      obtain ⟨instU,u⟩ := ih v
      obtain ⟨instW,w⟩ := ih' _ lt (v.slice' b)
      let U := V ⊓ p.orderSpan n
      let U' := V ⊓ p.orderSpan (n+1)
      let W := slice V b ⊓ p.orderSpan (n+1)
      obtain ⟨proj,hproj⟩ := W.subtype.exists_leftInverse_of_injective (by simp)
      let c : U' →ₗ[F] U := LinearMap.restrict (cut b) <| fun _ ht =>
        ⟨v.closed b ht.1, p.cut_mem ht.2 b⟩
      let f := c.prod (proj.comp U'.subtype)
      have inj : Function.Injective f := by
        refine (injective_iff_map_eq_zero f).mpr fun T h => ?_
        have hc : c T = 0 := congrArg Prod.fst h
        let t : W := ⟨T, ⟨T.property.1,congrArg Subtype.val hc⟩, T.property.2⟩
        have e : t = 0 := (LinearMap.congr_fun hproj t).symm.trans (congrArg Prod.snd h)
        exact Subtype.ext (congrArg (Subtype.val (p := fun x => x ∈ W)) e)
      refine ⟨FiniteDimensional.of_injective f inj,
        (LinearMap.finrank_le_finrank_of_injective inj).trans ?_⟩
      rw [finrank_prod]
      exact (Nat.add_le_add u w).trans (size n <| Submodule.finrank_lt_finrank_of_lt lt)

theorem finite (n : ℕ) : FiniteDimensional F (p.orderSpan n) := by
  rw [← top_inf_eq (p.orderSpan n)]
  exact (p.weight Stamp.top n).1

omit [Nontrivial R] [FiniteDimensional F (Dir F)] in
private theorem no_eigen {b : F} {D : Dir F} (hb : D b = 1)
    (ht : T ∈ p.orderSpan n) (k : ℕ) (h : cut b (T * p.X D) + (k : F) • T = 0) :
    T = 0 := by
  induction n using Nat.strong_induction_on generalizing T k with
  | _ n ih =>
    rw [cut_mul, p.scalar, hb, one_smul, mul_one, add_assoc,
      show T + (k : F) • T = (k.succ : F) • T by
        rw [Nat.cast_succ, add_smul, one_smul, add_comm]] at h
    have hc : cut b T = 0 := by
      cases n with
      | zero => exact p.cut_zero ht b
      | succ n =>
        refine ih n (Nat.lt_succ_self n) (p.cut_mem ht b) k.succ ?_
        rw [← map_smul, ← map_add, h, map_zero]
    rw [hc, zero_mul, zero_add, smul_eq_zero] at h
    exact h.resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

variable {Z : Type*} [AddCommGroup Z] [Module F Z] (e : R →ₗ[F] Z)

private theorem slice_same (v : Stamp V) {b : F} {D} (d : D ∈ p.tangent V)
    (hb : D b = 1) (he : ∀ S, e (S * p.X D) = 0) (n : ℕ) :
    (V ⊓ p.orderSpan n).map e = (slice V b ⊓ p.orderSpan n).map e := by
  refine le_antisymm ?_ (Submodule.map_mono (inf_le_inf_right _ inf_le_left))
  rintro _ ⟨T, ⟨hv,ht⟩,rfl⟩
  cases n with
  | zero => exact ⟨_, ⟨⟨hv,p.cut_zero ht _⟩,ht⟩,rfl⟩
  | succ n =>
    let U := V ⊓ p.orderSpan n
    have := (p.weight v n).1
    let f : End F U :=
      ((cut b).comp (LinearMap.mulRight F (p.X D))).restrict <| fun S hs =>
        ⟨v.closed b (v.mul hs.1 d), p.cut_mem (p.right hs.2 D) b⟩
    have sur : Function.Surjective f := by
      rw [← LinearMap.injective_iff_surjective, injective_iff_map_eq_zero]
      intro S hs
      apply Subtype.ext
      refine p.no_eigen hb S.property.2 0 ?_
      rw [Nat.cast_zero, zero_smul, add_zero]
      exact congrArg Subtype.val hs
    obtain ⟨S,hs⟩ := sur ⟨cut b T, v.closed b hv, p.cut_mem ht b⟩
    have h : cut b (S.val * p.X D) = cut b T := congrArg Subtype.val hs
    refine ⟨T - S.val * p.X D,
      ⟨⟨sub_mem hv (v.mul S.property.1 d), ?_⟩, sub_mem ht (p.right S.property.2 D)⟩, ?_⟩
    · apply LinearMap.mem_ker.mpr
      rw [map_sub, h, sub_self]
    · rw [map_sub, he, sub_zero]

/-- If an evaluation e kills all operators ending in letters from ker σ,
the corresponding exponent governing dimension growth is only the
rank of σ on the tangent. -/
theorem payload (v : Stamp V) {A : Type*} [AddCommGroup A] [Module F A]
    (σ : Dir F →ₗ[F] A)
    (he : ∀ D, σ D = 0 → ∀ S, e (S * p.X D) = 0) (n : ℕ) :
    finrank F ((V ⊓ p.orderSpan n).map e) ≤ (n+1) ^ finrank F ((p.tangent V).map σ) := by
  induction V using (InvImage.wf p.tangent wellFounded_lt).induction with
  | _ V ih =>
    by_cases hi : ∀ D ∈ p.tangent V, σ D = 0 → D = 0
    · obtain ⟨inst,h⟩ := p.weight v n
      refine (Submodule.finrank_map_le _ _).trans (h.trans (Nat.pow_le_pow_right
        (Nat.succ_pos _) ?_))
      let f : p.tangent V →ₗ[F] (p.tangent V).map σ :=
        σ.restrict fun D hd => ⟨D,hd,rfl⟩
      exact LinearMap.finrank_le_finrank_of_injective <| (injective_iff_map_eq_zero f).mpr
        fun D d => Subtype.ext (hi _ D.property (congrArg Subtype.val d))
    · push Not at hi
      obtain ⟨D,d,k,ne⟩ := hi
      obtain ⟨b,hb⟩ := DFunLike.ne_iff.mp ne
      change D b ≠ 0 at hb
      let E := (D b)⁻¹ • D
      have hE : E ∈ p.tangent V := Submodule.smul_mem _ _ d
      have eb : E b = 1 := inv_mul_cancel₀ hb
      have ek : σ E = 0 := by simp [E, k]
      rw [p.slice_same e v hE eb (he E ek)]
      exact (ih _ (p.slice_lt d hb) (v.slice' b)).trans <|
        Nat.pow_le_pow_right (Nat.succ_pos _) <|
          Submodule.finrank_mono <| Submodule.map_mono (p.slice_le b)

end OperatorSystem
end OAI.AlgebraicGeometry.ZilberPink.Jet.Op
