module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts

/-!
Frobenius-fixed points are precisely rational points.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common

variable {k L : Type} [Field k] [Finite k] [Field L]

open Polynomial


lemma qfrob_fixed_mem_range (f : k →+* L) (x : L) (hx : qfrob f x = x) : x ∈ f.range := by
  let := Fintype.ofFinite k
  have pos : 1 < Fintype.card k := Fintype.one_lt_card
  rw [qfrob_apply, Nat.card_eq_fintype_card] at hx
  have split : (X ^ Fintype.card k - X : k[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq _ pos]
    simp
  have mem : x ∈ ((X ^ Fintype.card k - X : k[X]).map f).roots := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X]
    rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero L pos)]
    simpa [IsRoot, sub_eq_zero] using hx
  rw [split.roots_map, Multiset.mem_map] at mem
  obtain ⟨y,-,rfl⟩ := mem
  exact ⟨y,rfl⟩

lemma Sch.frob_fixed_iff (Y : Sch k) (f : k →+* L) (x : Y.pt f) :
    Y.frob.app f x = x ↔ ∃ y : Y.pts k, Y.map f rfl y = x := by
  rw [Y.frob_app]
  constructor
  · intro hx
    obtain ⟨c,hc⟩ := Y.exists_affChart_contains x
    obtain ⟨i,hi,rfl⟩ := c.exists_lift hc
    rw [Y.map_map] at hx
    have h (a : c.S) : i a ∈ f.range :=
      qfrob_fixed_mem_range f (i a) (DFunLike.congr_fun (c.map_inj hx) a)

    let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun f.injective)
    let j := e.symm.toRingHom.comp (i.codRestrict _ h)
    have hj (a) : f (j a) = i a :=
      congrArg Subtype.val (e.apply_symm_apply (i.codRestrict _ h a))
    have w : j.comp c.a = algebraMap k k := by
      ext a
      apply f.injective
      exact (hj _).trans (DFunLike.congr_fun hi a)
    refine ⟨Y.map j w c.pt, ?_⟩
    rw [Y.map_map]
    exact Y.map_congr (RingHom.ext hj) _
  · rintro ⟨y,rfl⟩
    rw [Y.map_map]
    exact Y.map_congr (qfrob_comp f) _

lemma GS.frob_fixed_iff (G : GS k) (f : k →+* L) (x : G.pt f) :
    G.frob.app f x = x ↔ ∃ y : G.pts k, G.map f rfl y = x :=
  G.space.frob_fixed_iff f x

lemma GS.ker_lang [Algebra k L] (G : GS k) :
    ((G.frob - (𝟙 G : G ⟶ G)).onPts L).ker = (G.extend k L).range := by
  ext x
  change G.frob.onPts L x - x = 0 ↔ ∃ y, G.extend k L y = x
  rw [sub_eq_zero]
  exact G.frob_fixed_iff _ _

variable (k)

/-- If q-power Frobenius is trivial on a finite-dimensional algebra, its
dimension is the number of rational points. -/
lemma card_algHom_of_qpow (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A]
    (h : ∀ a : A, a ^ Nat.card k = a) :
    Nat.card (A →ₐ[k] k) = Module.finrank k A := by
  refine le_antisymm (card_algHom_le_finrank k A k) ?_
  let ev : A →ₗ[k] ((A →ₐ[k] k) → k) := LinearMap.pi fun f => f.toLinearMap
  suffices Function.Injective ev by
    simpa using LinearMap.finrank_le_finrank_of_injective this
  rw [injective_iff_map_eq_zero]
  intro x hx
  have all (f : A →ₐ[k] k) : f x = 0 := congrFun hx f
  by_contra hn
  obtain ⟨n,he⟩ : ∃ n, Nat.card k = n + 1 + 1 :=
    ⟨Nat.card k - 2, (Nat.sub_add_cancel (Finite.one_lt_card (α := k))).symm⟩
  let b := 1 - x ^ (n + 1)
  have annih : b*x = 0 := by
    unfold b
    rw [sub_mul, one_mul, ← pow_succ, ← he, h, sub_self]
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal (Ideal.span {b})
    (fun he => hn ((Ideal.span_singleton_eq_top.mp he).mul_right_eq_zero.mp annih))
  let := Ideal.Quotient.field I
  let f := Ideal.Quotient.mkₐ k I
  have hfb : f b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (Ideal.subset_span rfl))

  have surj : Function.Surjective (algebraMap k (A ⧸ I)) := by
    intro y
    obtain ⟨a, rfl : f a = y⟩ := Ideal.Quotient.mkₐ_surjective k I y
    apply qfrob_fixed_mem_range
    rw [qfrob_apply, ← map_pow, h]
  let e := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ I)) ⟨(algebraMap k (A ⧸ I)).injective, surj⟩
  have hx0 : f x = 0 := e.symm.injective <| (all (e.symm.toAlgHom.comp f)).trans (map_zero _).symm
  simp [b, hx0] at hfb

variable {k}

lemma Sch.frob_pullFun (X : Sch k) (v : X.Func) :
    X.frob.pullFun v = v ^ Nat.card k := by
  apply Sch.func_ext
  intros
  rw [Sch.eval_pullFun, Sch.frob_app, X.eval_map_apply, qfrob_apply, map_pow]

lemma GS.frob_pullFun (G : GS k) (v : G.Func) :
    G.frob.pullFun v = v ^ Nat.card k :=
  G.space.frob_pullFun v

lemma Sch.card_of_frob_id (X : Sch k) [X.Aff] [Module.Finite k X.Func] (h : X.frob = 𝟙 X) :
    Module.finrank k X.Func = Nat.card (X.pts k) := by
  rw [Nat.card_congr (X.ptsEquiv k)]
  symm
  apply card_algHom_of_qpow
  intro a
  rw [← X.frob_pullFun, h, X.pullFun_id]

namespace GS

variable (G : GS k)

/-- The map F−1. -/
def lang : G ⟶ G := G.frob - 𝟙 G

lemma lang_naturality {G H : GS k} (u : G ⟶ H) :
    G.lang ≫ u = u ≫ H.lang := by
  simp [lang, frob_naturality, Preadditive.sub_comp, Preadditive.comp_sub]

lemma frob_ker_lang : (ker G.lang).frob = 𝟙 _ := by
  apply sub_eq_zero.mp
  change (ker G.lang).lang = 0
  rw [← cancel_mono (kerι G.lang), lang_naturality, kerι_comp]
  simp

lemma frob_base_fixed (x : G.pts k) :
    G.frob.onPts k x = x :=
  (G.frob_fixed_iff _ x).mpr ⟨x, G.map_id x⟩

lemma finrank_ker_lang [(ker G.lang).Aff] [Module.Finite k (ker G.lang).Func] :
    Module.finrank k (ker G.lang).Func = Nat.card (G.pts k) := by
  let e : G.pts k ≃ (ker G.lang).pts k :=
    { toFun := fun x => ⟨x, sub_eq_zero.mpr (G.frob_base_fixed x)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  apply (ker G.lang).space.card_of_frob_id
  exact congrArg NatHom.space G.frob_ker_lang

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
