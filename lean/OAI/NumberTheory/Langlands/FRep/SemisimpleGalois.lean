module

public import OAI.NumberTheory.Langlands.FRep.ScalarOp
public import OAI.NumberTheory.Langlands.FRep.ScalarExact
public import OAI.NumberTheory.Langlands.FRep.FRepSimple
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Semisimplicity over a Galois extension

The largest semisimple subrepresentation is Galois stable. For an original
simple representation, we conclude it is everything. We only need a weak
form of descent here: a nonzero stable subspace contains a nonzero rational
vector.

We also prove descent of semisimplicity along arbitrary field extensions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Function
open scoped TensorProduct

variable {k l : Type} {G : Type*} [Field k] [Field l] [Group G]
  {X Y : FRep k G}

/-! ### Descent of semisimplicity -/

theorem Hom.exists_leftInverse_of_baseChange [Algebra k l] (f : X.Hom Y)
    (r : (Y.baseChange l).Hom (X.baseChange l)) (hr : LeftInverse r (f.baseChange l)) :
    ∃ r' : Y.Hom X, LeftInverse r' f := by
  obtain ⟨t, ht⟩ := (Algebra.linearMap k l).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k l).injective)
  have ht1 : t 1 = 1 := by simpa using DFunLike.congr_fun ht 1
  let p := (TensorProduct.lid k X).toLinearMap ∘ₗ t.rTensor X
  have hp (c : l) (x : X) : p (c ⊗ₜ[k] x) = t c • x := by simp [p]
  have hc (g : G) (z : l ⊗[k] X) :
      p ((X.baseChange l).ρ g z) = X.ρ g (p z) := by
    induction z with
    | tmul => rw [ρ_baseChange_tmul, hp, hp, map_smul]
    | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  let u : l ⊗[k] Y →ₗ[l] l ⊗[k] X := r.toLinearMap
  refine ⟨Hom.mk' _ _ (p ∘ₗ u.restrictScalars k ∘ₗ TensorProduct.mk k l Y 1)
    (fun g y => ?_), fun x => ?_⟩
  · change p (r (Y.toBaseChange l (Y.ρ g y))) = X.ρ g (p (r (Y.toBaseChange l y)))
    rw [← ρ_toBaseChange, r.comm, hc]
  · change p (r (Y.toBaseChange l (f x))) = _
    rw [← Hom.baseChange_toBaseChange, hr _]
    exact (hp 1 x).trans (by rw [ht1, one_smul])

theorem Semisimple.of_baseChange [Algebra k l] (h : (X.baseChange l).Semisimple) :
    X.Semisimple := by
  apply X.semisimple_iff_retract.mpr
  intro S
  obtain ⟨r, hr⟩ := h.exists_leftInverse _ ((Hom.injective_baseChange_iff l _).mpr
    (X.subtype_injective S))
  exact Hom.exists_leftInverse_of_baseChange _ r hr

theorem Semisimple.of_map {σ : k →+* l} (h : (X.map σ).Semisimple) : X.Semisimple :=
  letI := σ.toAlgebra
  Semisimple.of_baseChange (l := l) h

theorem Semisimple.map_equiv (e : k ≃+* l) (h : X.Semisimple) :
    (X.map e.toRingHom).Semisimple := by
  apply Semisimple.of_map (σ := e.symm.toRingHom)
  apply (map_map ..).semisimple.mpr
  rw [show e.symm.toRingHom.comp e.toRingHom = RingHom.id k from
    RingHom.ext (fun _ => e.symm_apply_apply _)]
  exact X.map_id.semisimple.mpr h

/-! ### Descent of a nonzero vector -/

section

variable [Algebra k l] [IsGalois k l]

private theorem exists_rational {ι : Type} [Fintype ι] (W : Submodule l (ι → l))
    (stab : ∀ (σ : Gal(l/k)) c, c ∈ W → σ ∘ c ∈ W) (hn : ∃ c ∈ W, c ≠ 0) :
    ∃ c : ι → k, algebraMap k l ∘ c ∈ W ∧ algebraMap k l ∘ c ≠ 0 := by
  classical
  suffices h : ∀ s : Finset ι, ∃ c ∈ W, c ≠ 0 ∧ ∀ i ∈ s, ∀ σ : Gal(l/k), σ (c i) = c i by
    obtain ⟨c, hc, hne, hf⟩ := h Finset.univ
    choose d hd using show ∀ i, ∃ a, algebraMap k l a = c i from
      fun i => (InfiniteGalois.mem_bot_iff_fixed _).mpr (hf i (Finset.mem_univ i))
    exact ⟨d, (show algebraMap k l ∘ d = c from funext hd).symm ▸ And.intro hc hne⟩
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hn
  | @insert i s _ ih =>
    obtain ⟨c, hc, hne, hf⟩ := ih
    by_cases hi : ∀ σ : Gal(l/k), σ (c i) = c i
    · exact ⟨c, hc, hne, (Finset.forall_mem_insert ..).mpr ⟨hi, hf⟩⟩
    push Not at hi
    obtain ⟨σ, hi⟩ := hi
    let d := σ ∘ c - c
    have di : d i ≠ 0 := sub_ne_zero.mpr hi
    have dj j (hj : j ∈ s) : d j = 0 := sub_eq_zero.mpr (hf j hj σ)
    let e := (d i)⁻¹ • d
    have ei : e i = 1 := inv_mul_cancel₀ di
    refine ⟨e, W.smul_mem _ (W.sub_mem (stab _ _ hc) hc), fun he => ?_, ?_⟩
    · exact zero_ne_one (((congrFun he i).symm).trans ei)
    · refine (Finset.forall_mem_insert ..).mpr ⟨fun τ => by rw [ei, map_one], ?_⟩
      intro j hj τ
      rw [show e j = 0 from by simp [e, dj j hj], map_zero]

/-- Auxiliary lemma for a stable nonzero subspace of the base change. -/
private theorem exists_rational_baseChange (W : (X.baseChange l).Subrep)
    (stab : ∀ (e : l ≃+* l) (u : (X.baseChange l) →ₛₗ[e.toRingHom] X.baseChange l),
      (∀ g y, u ((X.baseChange l).ρ g y) = (X.baseChange l).ρ g (u y)) →
      ∀ y ∈ W, u y ∈ W)
    (hn : ∃ y ∈ W, y ≠ 0) :
    ∃ x, X.toBaseChange l x ∈ W ∧ x ≠ 0 := by
  let Y := X.baseChange l
  let j := X.toBaseChange l
  let b : Module.Basis (Fin X.dim) k X := Module.finBasis k X
  let t : (Fin X.dim → l) ≃ₗ[l] Y := (b.baseChange l).equivFun.symm
  have ht c : t c = ∑ i, c i • j (b i) := by
    change (b.baseChange l).equivFun.symm c = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [Module.Basis.baseChange_apply]
    rfl
  have hs (σ : Gal(l/k)) (c : Fin X.dim → l) (hc : t c ∈ W) : t (σ ∘ c) ∈ W := by
    let e := σ.toRingEquiv
    have : RingHomCompTriple (algebraMap k l) e.toRingHom (algebraMap k l) :=
      ⟨RingHom.ext σ.commutes⟩
    obtain ⟨u, hu⟩ := (X.isBC_toBaseChange l).exists_liftₛₗ e.toRingHom j
    change ∀ x, u (j x) = j x at hu
    have hu' : u (t c) = t (σ ∘ c) := by
      rw [ht, ht, map_sum]
      simp only [u.map_smulₛₗ, hu]
      rfl
    rw [← hu']
    refine stab _ u (fun g => DFunLike.congr_fun (show u.comp (Y.ρ g) = (Y.ρ g).comp u from
      (X.isBC_toBaseChange l).ext (fun x => ?_))) _ hc
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hu x, ρ_toBaseChange]
    exact hu _
  obtain ⟨c, hc, hc'⟩ := exists_rational (W.toSubmodule.comap t.toLinearMap) hs (by
    obtain ⟨y, hy, hy'⟩ := hn
    obtain ⟨c, rfl⟩ := t.surjective y
    exact ⟨c, hy, fun h => hy' (by rw [h, map_zero])⟩)
  let x := ∑ i, c i • b i
  have hx : j x = t (algebraMap k l ∘ c) := by
    rw [ht]
    simp only [x, map_sum, j.map_smulₛₗ, comp_apply]
  exact ⟨x, hx.symm ▸ hc, fun h => hc' (t.injective (by rw [← hx, h, map_zero, map_zero]))⟩

end

private theorem exists_socle (X : FRep k G) (h : 0 < X.dim) :
    ∃ W : X.Subrep, (X.sub W).Semisimple ∧ (∃ x ∈ W, x ≠ 0) ∧
      ∀ (e : k ≃+* k) (u : X →ₛₗ[e.toRingHom] X),
        (∀ g x, u (X.ρ g x) = X.ρ g (u x)) → ∀ x ∈ W, u x ∈ W := by
  let W := sSup {W | (X.sub W).Semisimple}
  have hw : (X.sub W).Semisimple := .sSup fun _ => id
  have le {S} (hS : (X.sub S).Semisimple) : S ≤ W := le_sSup hS
  refine ⟨W, hw, ?_, ?_⟩
  · obtain ⟨S, hS⟩ := X.exists_simple_sub h
    have := hS.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : X.sub S)
    exact ⟨x.val, le hS.semisimple x.property, fun h => hx (Subtype.ext h)⟩
  · intro e u hu x hx
    let f := liftMap (X := X.sub W) (u.comp (X.subtype W).toLinearMap) (fun g y => hu g y.val)
    apply le ((hw.map_equiv e).range f)
    exact ⟨(X.sub W).toMap _ ⟨x, hx⟩, liftMap_toMap ..⟩

variable (l) [Algebra k l]

theorem Semisimple.baseChange_of_simple (h : X.Semisimple)
    (hs : ∀ X : FRep k G, X.Simple → (X.baseChange l).Semisimple) :
    (X.baseChange l).Semisimple :=
  h.induction (P := fun X => (X.baseChange l).Semisimple)
    (fun _ _ e => (e.baseChange l).semisimple.mp)
    (semisimple_of_dim_zero (by simp))
    (fun X _ hx _ ih => (baseChange_prod ..).semisimple.mpr ((hs X hx).prod ih))

theorem Semisimple.baseChange_galois [IsGalois k l] (h : X.Semisimple) :
    (X.baseChange l).Semisimple := by
  apply h.baseChange_of_simple l
  intro X hx
  obtain ⟨W, hw, hn, hs⟩ := exists_socle (X.baseChange l) (by simpa using hx.dim_pos)
  obtain ⟨x, hxw, hx'⟩ := exists_rational_baseChange W hs hn
  let S : X.Subrep :=
    ⟨W.toSubmodule.comap (X.toBaseChange l), fun g x hx => by
      rw [Submodule.mem_comap, ← ρ_toBaseChange]
      exact W.apply_mem_toSubmodule g hx⟩
  change x ∈ S at hxw
  have ht := (hx.eq_bot_or_top S).resolve_left (by intro h; rw [h] at hxw; exact hx' hxw)
  have top : W = ⊤ := by
    apply top_unique
    intro y _
    change y ∈ W.toSubmodule
    exact (X.isBC_toBaseChange l).inductionOn y (fun x => show x ∈ S by rw [ht]; trivial)
      (fun _ _ => W.toSubmodule.add_mem)
      (fun _ _ => W.toSubmodule.smul_mem _)
  rw [top] at hw
  exact (sub_top ..).semisimple.mp hw

end OAI.NumberTheory.Langlands.FRep
