module
public import Mathlib.LinearAlgebra.Transvection.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine.Mean
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count
open BSDSpec.P8.Law Function Finset
open Module (finrank)
open scoped BigOperators

namespace Engine
variable (q : ℕ) [Fact q.Prime]

/-! ### Surjections -/

variable (V : Type*) [AddCommGroup V] [Module (ZMod q) V]

private theorem rows [Finite V] (W : Type*) [AddCommGroup W] [Module (ZMod q) W] [Finite W]
    (d : ℕ) (hd : finrank (ZMod q) W = d) :
    ∃ e : (Fin d → Module.Dual (ZMod q) V) ≃ (V →ₗ[ZMod q] W),
      ∀ v, LinearIndependent (ZMod q) v ↔ Surjective (e v) := by
  let P := Fin d →₀ ZMod q
  let l : Module.Dual (ZMod q) P ≃ₗ[ZMod q] W := .ofFinrankEq _ _ (by
    rw [Subspace.dual_finrank_eq, hd]
    simp [P, Module.finrank_finsupp])
  let rows := Finsupp.llift (Module.Dual (ZMod q) V) (ZMod q) (ZMod q) (Fin d)
  let flip : (P →ₗ[ZMod q] Module.Dual (ZMod q) V) ≃ (V →ₗ[ZMod q] Module.Dual (ZMod q) P) :=
    ⟨LinearMap.flip, LinearMap.flip, fun _ => rfl, fun _ => rfl⟩
  let post : (V →ₗ[ZMod q] Module.Dual (ZMod q) P) ≃ₗ[ZMod q] (V →ₗ[ZMod q] W) :=
    (LinearEquiv.refl _ _).arrowCongr l
  refine ⟨rows.toEquiv.trans (flip.trans post.toEquiv), fun v => ?_⟩
  change Injective (rows v) ↔ Surjective (l ∘ (rows v).flip)
  refine LinearMap.flip_surjective_iff₂.symm.trans ?_
  exact ⟨l.surjective.comp, fun h t =>
    let ⟨x,hx⟩ := h (l t)
    ⟨x, l.injective hx⟩⟩

private theorem independent [Finite V] (d : ℕ) :
    (Nat.card {v : Fin d → V // LinearIndependent (ZMod q) v} : ℝ) /
      Nat.card (Fin d → V) =
      ∏ j ∈ range d, (1 - (q : ℝ)^((j : ℤ) - finrank (ZMod q) V)) := by
  by_cases hd : d ≤ finrank (ZMod q) V
  · have c (x : ℝ) : x ^ d = ∏ _ : Fin d, x := by simp
    rw [card_linearIndependent hd, ZMod.card, Nat.cast_prod,
      Nat.card_fun, Nat.card_fin, Nat.cast_pow, spaceCard q, ← Fin.prod_univ_eq_prod_range,
      c, ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h := Nat.pow_le_pow_right (Fact.out : q.Prime).pos (i.isLt.le.trans hd)
    rw [Nat.cast_sub h, Nat.cast_pow, Nat.cast_pow, sub_div,
      div_self (pow_ne_zero _ (qnz q)), zpow_sub₀ (qnz q), zpow_natCast, zpow_natCast]
  · have : IsEmpty {v : Fin d → V // LinearIndependent (ZMod q) v} :=
      ⟨fun v => hd (by simpa using v.prop.fintype_card_le_finrank)⟩
    rw [prod_eq_zero (mem_range.mpr (not_le.mp hd)) (by simp)]
    simp

theorem surjective [Finite V] (W : Type*) [AddCommGroup W] [Module (ZMod q) W] [Finite W] :
    (Nat.card {f : V →ₗ[ZMod q] W // Surjective f} : ℝ) / Nat.card (V →ₗ[ZMod q] W) =
      ∏ j ∈ range (Module.finrank (ZMod q) W),
        (1 - (q : ℝ)^((j : ℤ) - Module.finrank (ZMod q) V)) := by
  obtain ⟨e,he⟩ := rows q V W _ rfl
  rw [← Nat.card_congr (e.subtypeEquiv he), ← Nat.card_congr e, independent,
    Subspace.dual_finrank_eq]

/-! ### Action of the symplectic group -/

variable {q V} {e : V →ₗ[ZMod q] V →ₗ[ZMod q] ZMod q}

def unit (e : V →ₗ[ZMod q] V →ₗ[ZMod q] ZMod q) : Sp e := ⟨.refl _ _, fun _ _ => rfl⟩

def times (f g : Sp e) : Sp e :=
  ⟨g.val.trans f.val, fun _ _ => (f.prop _ _).trans (g.prop _ _)⟩

def back (f : Sp e) : Sp e :=
  ⟨f.val.symm, fun x y => (f.prop _ _).symm.trans (by simp)⟩

def leftMul (f : Sp e) : Sp e ≃ Sp e where
  toFun := times f
  invFun := times (back f)
  left_inv g := Subtype.ext (LinearEquiv.ext fun x => f.val.symm_apply_apply (g.val x))
  right_inv g := Subtype.ext (LinearEquiv.ext fun x => f.val.apply_symm_apply (g.val x))

scoped instance : Nonempty (Sp e) := ⟨unit e⟩

scoped instance [Finite V] : Finite (Sp e) := by
  have : Finite (V ≃ₗ[ZMod q] V) := Finite.of_injective _ DFunLike.coe_injective
  infer_instance

variable (alt : e.IsAlt) (nd : e.Nondegenerate)

include nd in
lemma partner {x : V} (hx : x ≠ 0) : ∃ y, e x y = 1 :=
  LinearMap.surjective (fun h => hx (nd.1 x (by rw [h]; exact fun _ => rfl))) _

include alt

lemma shears (v : V) (c : ZMod q) :
    ∃ f : Sp e, ∀ x, f.val x = x + (c * e v x) • v := by
  let f := LinearEquiv.transvection (show (c • e v) v = 0 by simp [alt v])
  have fx (x) : f x = x + (c * e v x) • v := rfl
  refine ⟨⟨f,?_⟩, fx⟩
  intro x y
  simp [fx, alt v, ← alt.neg v x]
  ring

lemma one_jump {x y : V} (h : e y x ≠ 0) : ∃ f : Sp e, f.val x = y := by
  obtain ⟨f,hf⟩ := shears alt (y-x) (e y x)⁻¹
  exact ⟨f, by simp [hf, alt x, h]⟩

include nd

theorem transitive {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f : Sp e, f.val x = y := by
  have : ∃ z, e x z ≠ 0 ∧ e y z ≠ 0 := by
    obtain ⟨u,hu⟩ := partner nd hx
    obtain ⟨v,hv⟩ := partner nd hy
    by_cases h : e y u = 0
    · by_cases k : e x v = 0
      · exact ⟨u+v, by simp [hu,hv,h,k]⟩
      exact ⟨v,k, by simp [hv]⟩
    exact ⟨u, by simp [hu], h⟩
  obtain ⟨z,h,k⟩ := this
  obtain ⟨f,hf⟩ := one_jump alt (mt alt.eq_iff.mp h)
  obtain ⟨g,hg⟩ := one_jump alt k
  exact ⟨times g f, (congrArg g.val hf).trans hg⟩

theorem centralizer (a : V →ₗ[ZMod q] V)
    (ha : ∀ (f : Sp e) x, a (f.val x) = f.val (a x)) :
    ∃ c : ZMod q, ∀ x, a x = c • x := by
  rcases subsingleton_or_nontrivial V with _|_
  · exact ⟨0, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨x,hx⟩ := partner nd hv
  obtain ⟨f,hf⟩ := shears alt v 1
  have h : a v = e v (a x) • v := by simpa [hf,hx] using ha f x
  refine ⟨e v (a x), fun y => ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨g,rfl⟩ := transitive alt nd hv hy
  rw [ha, h, map_smul]

omit alt nd

/-! ### Distribution of fixed-space dimension; incidence bias -/

def fixed (m : Sp e) := LinearMap.ker (m.val.toLinearMap - LinearMap.id)

lemma mem_fixed (m : Sp e) (x : V) : x ∈ fixed m ↔ m.val x = x :=
  sub_eq_zero

def nullity (m : Sp e) := finrank (ZMod q) (fixed m)

def law (e : V →ₗ[ZMod q] V →ₗ[ZMod q] ZMod q) (f : ℕ → ℝ) :=
  av fun m : Sp e => f (nullity m)

section Conjugate

variable {W : Type*} [AddCommGroup W] [Module (ZMod q) W]
    {d : W →ₗ[ZMod q] W →ₗ[ZMod q] ZMod q}
    (L : V ≃ₗ[ZMod q] W)

lemma conjugation (h : ∀ x y, d (L x) (L y) = e x y) :
    ∃ c : Sp e ≃ Sp d, ∀ m x, (c m).val (L x) = L (m.val x) := by
  have k (x y) : e (L.symm x) (L.symm y) = d x y := by rw [← h]; simp
  let send (m : Sp e) : Sp d :=
    ⟨(L.symm.trans m.val).trans L, fun x y => (h _ _).trans ((m.prop _ _).trans (k x y))⟩
  let recv (m : Sp d) : Sp e :=
    ⟨(L.trans m.val).trans L.symm, fun x y => (k _ _).trans ((m.prop _ _).trans (h x y))⟩
  refine ⟨⟨send, recv, ?_, ?_⟩, ?_⟩
  · intro m; ext; simp [send, recv]
  · intro m; ext; simp [send, recv]
  · intro m x
    change (send m).val _ = _
    simp [send]

lemma nullity_match (m : Sp e) (n : Sp d) (h : ∀ x, n.val (L x) = L (m.val x)) :
    nullity m = nullity n := by
  have k : fixed m = (fixed n).comap L.toLinearMap := by
    ext x
    change _ ↔ L x ∈ fixed n
    rw [mem_fixed, mem_fixed, h, L.injective.eq_iff]
  rw [nullity, k]
  exact (L.ofSubmodule' _).finrank_eq

lemma law_match [Finite V] [Finite W] (h : ∀ x y, d (L x) (L y) = e x y) (f) :
    law e f = law d f := by
  obtain ⟨c,hc⟩ := conjugation L h
  exact av_equiv c (fun m => congrArg f (nullity_match L _ _ (hc m)))

end Conjugate

abbrev keeper (e : V →ₗ[ZMod q] V →ₗ[ZMod q] ZMod q) (x : V) :=
  {m : Sp e // m.val x = x}

variable [Finite V]

private lemma card_nonzero (A : Type*) [Finite A] [Zero A] :
    (Nat.card {x : A // x ≠ 0} : ℝ) = (Nat.card A : ℝ) - 1 := by
  classical
  have : Nonempty A := ⟨0⟩
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp [Nat.cast_sub (show 1 ≤ Fintype.card A from Fintype.card_pos)]

private lemma fixed_mass (m : Sp e) :
    av (fun x : {x : V // x ≠ 0} => yes (m.val x = x)) =
      ((q : ℝ)^nullity m - 1) / Nat.card {x : V // x ≠ 0} := by
  let E : {x : {x : V // x ≠ 0} // m.val x = x} ≃ {x : fixed m // x ≠ 0} := {
    toFun := fun ⟨⟨x,h⟩,k⟩ => ⟨⟨x,(mem_fixed _ _).mpr k⟩,
      fun p => h (congrArg Subtype.val p)⟩
    invFun := fun ⟨⟨x,h⟩,k⟩ => ⟨⟨x,fun p => k (Subtype.ext p)⟩, (mem_fixed _ _).mp h⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [av_yes, Nat.card_congr E, card_nonzero, spaceCard q, nullity]

include alt nd

/-- Expectation biased by number of nonzero fixed vectors equals
expectation on stabilizer of any nonzero vector. -/
lemma incidence {x : V} (hx : x ≠ 0) (f : ℕ → ℝ) :
    law e (bias q f) = av (fun m : keeper e x => f (nullity m.val)) := by
  let X := {x : V // x ≠ 0}
  let N : ℝ := Nat.card X
  have : Nonempty X := ⟨⟨x,hx⟩⟩
  have hn : N ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'

  let orbit (m : Sp e) : X := ⟨m.val x, (map_ne_zero_iff _ m.val.injective).mpr hx⟩
  have bal : Balanced orbit := by
    intro y z
    obtain ⟨g,hg⟩ := transitive alt nd y.prop z.prop
    refine ⟨leftMul g, fun m => ?_⟩
    rw [Subtype.ext_iff, Subtype.ext_iff, ← hg]
    exact g.val.injective.eq_iff.symm
  have size : (Nat.card (keeper e x) : ℝ) / Nat.card (Sp e) = N⁻¹ := by
    rw [← av_yes]
    refine Eq.trans ?_ (bal.hit ⟨x,hx⟩)
    refine av_congr fun m => ?_
    rw [Subtype.ext_iff]

  let F (y : V) (m : Sp e) := yes (m.val y = y) * f (nullity m) * N
  have same (y : X) : av (F x) = av (F y.val) := by
    obtain ⟨g,hg⟩ := transitive alt nd hx y.prop
    obtain ⟨c,hc⟩ := conjugation g.val g.prop
    refine av_equiv c fun m => ?_
    unfold F
    rw [← hg, hc, g.val.injective.eq_iff, nullity_match _ _ _ (hc m)]

  calc
    _ = av (fun m => av (fun y : X => F y.val m)) := by
      refine av_congr fun m => ?_
      unfold F bias
      rw [av_mul, av_mul, fixed_mass]
      change _ = _ / N * _ * N
      field_simp
    _ = av (F x) := by
      rw [av_comm]
      exact (av_congr fun y => (same y).symm).trans (av_const (A := X) _)
    _ = _ := by
      unfold F
      rw [av_mul, av_restrict, size]
      field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine
