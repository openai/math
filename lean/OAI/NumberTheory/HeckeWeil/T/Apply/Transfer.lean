module
public import OAI.NumberTheory.HeckeWeil.T.Apply.Prob

/-!
# Coefficient sparse transfer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable {X : Type} [Finite X]

variable {H : ExactPrice E K} {v : Place K} {k : Coeff v} {t : ℝ} {ht : 0 < t}
variable {P : Price E (k.tariff ht)} {V : View E X}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Tariff.mass_pad {F : Type} [Field F] (C : Tariff F)
    (hv : V.Separates) (T : X → F) :
    C.mass (V.expand T) ≤ C.mass T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite V.Space
  rw [C.mass_eq, C.mass_eq]
  refine soft_inj C.c_nonneg (fun i x => V.encode x = i) ?_ (fun _ _ _ h j => h.symm.trans j)
  intro i hi
  obtain ⟨x, rfl, _⟩ := V.expand_apply_ne_zero (mt C.scalar_eq_bot.mpr hi)
  exact ⟨x, rfl, by rw [hv.expand_encode]⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma pad_emb (V : View E X) (k : Coeff v) (T : X → K) :
    V.expand (k.emb ∘ T) = k.emb ∘ V.expand T := by
  let := Fintype.ofFinite X
  ext i
  simp [View.expand, View.push_apply, apply_ite k.emb]

omit [Finite X] in
lemma mask_emb (k : Coeff v) (T : X → K) {n : ℕ} (B : Set (Fin n → X)) :
    B.indicator (tpow (k.emb ∘ T) n) = k.emb ∘ B.indicator (tpow T n) := by
  ext; simp [tpow, Set.indicator, apply_ite k.emb]

namespace Compatible
variable (p : Compatible H k ht P)
include p
local notation "C" => k.tariff ht

lemma sparse (hv : V.Separates) (T : X → K) :
    P.book.vval V (k.emb ∘ T) ≤ H.book.vval V T + (C).mass (k.emb ∘ T) := by
  unfold Book.vval
  rw [pad_emb]
  refine (p.upper _ _).trans (add_le_add le_rfl ?_)
  rw [← pad_emb, ← Tariff.mass]
  exact (C).mass_pad hv _

lemma lift_score (hv : V.Separates) (s : X → ℝ) (T : X → K) :
    P.score V s (k.emb ∘ T) ≤ H.score V s T + (C).mass (k.emb ∘ T) := by
  refine P.sc_le (fun n hn B hB b hm => ?_)
  rw [mask_emb] at hm ⊢
  refine (add_le_add (p.sparse (hv.pow n) _) le_rfl).trans ?_
  rw [add_right_comm, nsmul_add, ← (C).mass_pow]
  refine add_le_add (H.sector hn hB (fun x hx => hm x (by simpa using hx))) ?_
  rw [← mask_emb]
  exact (C).mass_project ..

end Compatible

lemma Coeff.mass_fin (k : Coeff v) (hv : ¬ v.IsInf) (ht : 0 < t)
    (T : X → K) (h : ∀ x, v.abv (T x) ≤ 1) :
    (k.tariff ht).mass (k.emb ∘ T) ≤ 0 := by
  let := Fintype.ofFinite X
  rw [Tariff.mass_eq, (k.tariff ht).c_nonarch hv, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
  refine Finset.sup_le (fun x _ => ?_)
  exact (k.tariff ht).scalar_nonpos.mpr ((k.isom (T x)).le.trans (h x))

namespace Thermal

variable (τ : Thermal H big ht)

/-- Law from the thermal measure. -/
def localLaw (v : Place K) : Law E (localTariff v ht) := Law.prob (τ.μ v)

lemma stationary_score (v : Place K) (hv : V.Separates) {s} (hs : V.Score s)
    (T : X → Kv v) (e : E) :
    (τ.localLaw v).score (V.map (· + e)) s T = (τ.localLaw v).score V s T := by
  obtain ⟨f, hf, eq, pull⟩ := τ.stationary v e
  rw [Law.score, Law.score, localLaw, ← Law.prob_inv (τ.μ v) hf eq
    (Price.continuous_scReal _ hv hs T)]
  congr 1
  funext Q
  exact congrArg (fun x : WithBot ℝ => x.unbotD 0)
    (Q.sc_pull (f Q) (fun L U => (pull Q L U).symm) hs T)

lemma upper_score_fin (v : Place K) (hv : ¬ v.IsInf) (hV : V.Separates)
    (s : X → ℝ) (T : X → K) (hi : ∀ x, v.abv (T x) ≤ 1) :
    ∀ Q ∈ (τ.localLaw v).support, Q.score V s (emb v ∘ T) ≤ H.score V s T :=
  fun Q hQ => ((τ.compatible v Q hQ).lift_score hV s T).trans
    (add_le_of_nonpos_right ((big v).mass_fin hv ht T hi))

end Thermal

end OAI.NumberTheory.HeckeWeil.T
