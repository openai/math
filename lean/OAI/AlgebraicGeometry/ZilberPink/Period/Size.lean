module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Cost
public import OAI.AlgebraicGeometry.ZilberPink.Period.DualPoints
import OAI.AlgebraicGeometry.ZilberPink.Period.PairPlace
import OAI.AlgebraicGeometry.ZilberPink.Period.FormPair

/-!
# Size parameter on instruments

Concentrate the simple resources of an instrument into one natural number.
Used in nonstandard analysis, in particular with derivations of the
external valued field of internal complex numbers.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open scoped DualNumber

/-- Simple cost bound for a polynomial; used with limited `m`. -/
structure PSize (m : ℕ) {i : Type} (p : MvPolynomial i ℂ) : Prop where
  degree : p.totalDegree ≤ m
  cost : ∀ d, ReturnEstimates.Cost m m (p.coeff d)

lemma PSize.mono {m l} {i : Type} {p : MvPolynomial i ℂ} (h : PSize m p) (le : m ≤ l) :
    PSize l p :=
  ⟨h.degree.trans le, fun d => (h.cost d).mono (by exact_mod_cast le) (by exact_mod_cast le)⟩

open Filter

private theorem eventually_cost {z : ℂ} (hz : z ∈ qbar) :
    ∀ᶠ m : ℕ in atTop, ReturnEstimates.Cost m m z := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Arith.height z)
  filter_upwards [eventually_ge_atTop (minpoly ℚ z).natDegree, eventually_ge_atTop n]
    with m hm hn'
  exact ⟨hz, by exact_mod_cast hm, hn.le.trans (by exact_mod_cast hn')⟩

theorem eventually_psize {i : Type} {p : MvPolynomial i ℂ}
    (h : ∀ d, p.coeff d ∈ qbar) : ∀ᶠ m in atTop, PSize m p := by
  have hc : ∀ᶠ m : ℕ in atTop, ∀ d ∈ p.support, ReturnEstimates.Cost m m (p.coeff d) :=
    (eventually_all_finite p.support.finite_toSet).mpr (fun d _ => eventually_cost (h d))
  filter_upwards [eventually_ge_atTop p.totalDegree, eventually_cost qbar.zero_mem, hc]
    with m hm hz hc'
  refine ⟨hm, fun d => ?_⟩
  rcases eq_or_ne (p.coeff d) 0 with e | e
  · rwa [e]
  · exact hc' d (MvPolynomial.mem_support_iff.mpr e)

lemma PSize.zero {m : ℕ} {i : Type} (hz : ReturnEstimates.Cost m m 0) : PSize m (0 : MvPolynomial i ℂ) :=
  ⟨by simp, fun d => by simpa using hz⟩

lemma PSize.rename {m} {i k : Type} {p : MvPolynomial i ℂ} (h : PSize m p)
    (hz : ReturnEstimates.Cost m m 0) {f : i → k} (hf : Function.Injective f) :
    PSize m (MvPolynomial.rename f p) := by
  refine ⟨(MvPolynomial.totalDegree_rename_le ..).trans h.degree, fun d => ?_⟩
  rcases eq_or_ne ((MvPolynomial.rename f p).coeff d) 0 with e | e
  · rwa [e]
  obtain ⟨a,rfl,_⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ e
  rw [MvPolynomial.coeff_rename_mapDomain _ hf]
  exact h.cost _

namespace AffineSystem

variable {i j k : FI}

@[expose] def Test (X : AffineSystem i) (m : ℕ) (p : MvPolynomial i ℂ) : Prop :=
  PSize m p ∧ ∀ s, p.eval (X.place s) = 0

structure Size (X : AffineSystem i) (m : ℕ) : Prop where
  index : Fintype.card i ≤ m
  rank : Fintype.card X.n ≤ m
  bud : X.bud ≤ m
  finrank : Module.finrank ℚ X.H.E ≤ m
  zero : ReturnEstimates.Cost m m 0
  form : ∀ a r c, PSize m (X.ω a r c)
  tip (y : i → ℂ[ε]) : (∀ p, X.Test m p → MvPolynomial.aeval y p = 0) → X.HasTip y

variable {X : AffineSystem i} {Y : AffineSystem j} {m n : ℕ}

lemma Good.exists_size (h : X.Good) : ∃ m, X.Size m := by
  obtain ⟨S,hS,he,hp,ht⟩ := h.tip_test
  have alg : X.H.E ≤ qbar := le_algebraicClosure ..
  have hev : ∀ᶠ m in atTop, ∀ p ∈ S, PSize m p :=
    (eventually_all_finite hS).mpr fun p hm => eventually_psize (fun _ => alg (he p hm _))
  have hev' : ∀ᶠ m in atTop, ∀ a r c, PSize m (X.ω a r c) := by
    simp only [eventually_all]
    exact fun a r c => eventually_psize (fun _ => alg (h.coeff ..))
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop (Fintype.card i), eventually_ge_atTop (Fintype.card X.n),
    eventually_ge_atTop X.bud, eventually_ge_atTop (Module.finrank ℚ X.H.E),
    eventually_cost qbar.zero_mem, hev', hev] with m hi hr hb hf hz hω hm
  exact ⟨hi,hr,hb,hf,hz,hω, fun y hy => ht y (fun p hp' => hy p ⟨hm p hp',hp p hp'⟩)⟩

lemma Size.base_of_test (h : X.Size m) (x : i → ℂ)
    (hx : ∀ p, X.Test m p → p.eval x = 0) : x ∈ X.base := by
  have hxy : X.HasTip (algebraMap ℂ ℂ[ε] ∘ x) := by
    apply h.tip
    intro p hp
    rw [MvPolynomial.aeval_algebraMap_apply, MvPolynomial.aeval_eq_eval, hx p hp,
      _root_.map_zero]
  obtain ⟨z,hz⟩ := hxy
  let w : X.H.Pt :=
    ⟨(DualNumber.red ℂ).comp z.toRingHom,
      fun a => congrArg (DualNumber.red ℂ) (z.commutes a)⟩
  exact ⟨w, funext (fun j => congrArg (DualNumber.red ℂ) (congrFun hz j))⟩

lemma Size.mono (h : X.Size m) (le : m ≤ n) : X.Size n :=
  ⟨h.index.trans le, h.rank.trans le, h.bud.trans le, h.finrank.trans le,
    h.zero.mono (by exact_mod_cast le) (by exact_mod_cast le),
    fun _ _ _ => (h.form ..).mono le,
    fun y hy => h.tip y (fun p hp => hy p ⟨hp.1.mono le,hp.2⟩)⟩

lemma Size.pair (h : X.Size m) (t : Y.Size n) (e : k ≃ (i ⊕ j)) :
    (X.pair Y e).Size (m+n+m*n) := by
  let l := m+n+m*n
  have a := h.mono (n := l) (by unfold l; omega)
  have b := t.mono (n := l) (by unfold l; omega)
  have hl := e.symm.injective.comp Sum.inl_injective
  have hr := e.symm.injective.comp Sum.inr_injective
  refine ⟨?_, ?_, max_le a.bud b.bud, ?_, a.zero, ?_, ?_⟩
  · rw [Fintype.card_congr e, Fintype.card_sum]
    exact (Nat.add_le_add h.index t.index).trans (by omega)
  · change Fintype.card (X.n ⊕ Y.n) ≤ _
    rw [Fintype.card_sum]
    exact (Nat.add_le_add h.rank t.rank).trans (by omega)
  · exact (X.pair_finrank ..).trans ((Nat.mul_le_mul h.finrank t.finrank).trans (by omega))
  · intro u
    change ∀ r c : X.n ⊕ Y.n, PSize l ((X.ω.pair Y.ω e) u r c)
    unfold Form.pair
    rcases e u with v|v <;> rintro (r|r) (c|c) <;> try exact PSize.zero a.zero
    · exact (a.form v r c).rename a.zero hl
    · exact (b.form v r c).rename a.zero hr
  · intro y hy
    apply pair_tip
    · apply a.tip
      intro p hp
      rw [← MvPolynomial.aeval_rename]
      refine hy _ ⟨hp.1.rename a.zero hl, fun s => ?_⟩
      rw [MvPolynomial.eval_rename]
      change p.eval (cutL e _) = 0
      rw [pair_place_left]
      exact hp.2 _
    · apply b.tip
      intro p hp
      rw [← MvPolynomial.aeval_rename]
      refine hy _ ⟨hp.1.rename a.zero hr, fun s => ?_⟩
      rw [MvPolynomial.eval_rename]
      change p.eval (cutR e _) = 0
      rw [pair_place_right]
      exact hp.2 _

end AffineSystem
end OAI.AlgebraicGeometry.ZilberPink.Period
