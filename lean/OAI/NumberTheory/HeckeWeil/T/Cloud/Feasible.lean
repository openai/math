module
public import OAI.NumberTheory.HeckeWeil.T.Cloud.Contract
public import OAI.NumberTheory.HeckeWeil.T.Extract.Package
public import OAI.NumberTheory.HeckeWeil.T.Exact.Anchor

/-!
# Arithmetic feasibility for a single target
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

section
variable {v : Place K} {t : ℝ} (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t)
local notation "C" => k.tariff ht

lemma candidate_for (hd : v.IsInf → DenseRange k.emb) {X : Type} [Finite X]
    (L : Layout E X) (T : X → K) :
    ∃ q : Candidates H k ht,
      ∀ A B : ℝ, q.val.val L (k.emb ∘ T) < ↑(A + B) →
        ∀ᶠ n : ℕ in atTop, ∃ Z,
          H.val (L.pow n) Z ≤ ↑(n * A) ∧
          (C).mass (k.emb ∘ (tpow T n - Z)) ≤ ↑(n * B) := by
  let s := insert (0 : E) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have nn := (H.fold hs).nonneg
  obtain ⟨w, hw⟩ := exists_gt ((Tariff.cold K).pad s + ((C).c + (C).c))
  have cw := lt_of_le_of_lt (le_add_of_nonneg_left nn) hw
  have cn := (C).c_nonneg
  have wn := lt_of_le_of_lt (add_nonneg cn cn) cw
  obtain ⟨q, hq, h⟩ := (Pan.shape H k ht wn cw.le).exists_minor L (k.emb ∘ T)
  have hf := (Pan.fair H k ht ((le_add_of_nonneg_right cn).trans cw.le)).minor hq
  have hc : Candidate H k ht q := candidate (hf.rules hd wn.le hq) hf (by
    intro u _
    have f : Fold q u w := ⟨wn.le, fun _ _ => hq.soft _ _⟩
    exact ⟨_, f.crude⟩)
  refine ⟨⟨q, hc⟩, fun A B g => ?_⟩
  obtain ⟨b, gb, ble⟩ := exists_between g
  lift b to ℝ using (bot_le.trans_lt gb).ne'
  filter_upwards [eventually_gt_atTop 0, h _ gb] with n hn e
  have hsupp : (L.pow n).supp ⊆ s := by
    intro x hx
    exact Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr (L.supp_pow n hx))
  refine Pan.package H k ht hd hs hw.le hsupp _ (B := n * (b - A)) ?_
    (mul_lt_mul_of_pos_left (by have := WithBot.coe_lt_coe.mp ble; linarith) (by positivity))
  rw [show k.emb ∘ tpow T n = tpow (k.emb ∘ T) n by ext; simp [tpow],
    ← mul_add, add_sub_cancel]
  rwa [← WithBot.coe_nsmul, nsmul_eq_mul] at e

end

variable {t : ℝ} (H : ExactPrice E K) (k : ∀ v : Place K, Coeff v) (ht : 0 < t)

/-- Joint space of individual candidates. -/
abbrev Cloud := ∀ v, Candidates H (k v) ht

variable {H k ht} {X : Type} [Finite X]

/-- Product-formula surplus contribution, including weight. -/
def surplus (L : Layout E X) (T : X → K) (q : Cloud H k ht) (v : Place K) :=
  v.weight * ((q v).val.real L ((k v).emb ∘ T) - H.real L T)

lemma feasible (h : Anchor H) (hd : ∀ v : Place K, v.IsInf → DenseRange (k v).emb)
    (L : Layout E X) {T : X → K} (nz : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (Place K)) (hs : ∀ σ, Place.inf σ ∈ s) :
    ∃ q : Cloud H k ht, 0 ≤ ∑ v ∈ s, surplus L T q v := by
  choose q hq using fun v => candidate_for H (k v) ht (hd v) L T
  let b (ε : ℝ) (v : Place K) :=
    (q v).val.real L ((k v).emb ∘ T) - H.real L T + ε
  let f (ε : ℝ) := ∑ v ∈ s, v.weight * b ε v
  suffices hf : 0 ≤ f 0 by
    exact ⟨q, by simpa [f, b, surplus] using hf⟩
  have c : Continuous f := by unfold f b; fun_prop
  apply ge_of_tendsto ((c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  apply h.height k ht L nz hi s hs (b ε) (half_pos hε)
  apply Eventually.frequently
  refine (eventually_all_finset s).mpr fun v _ => hq v _ _ ?_
  have g (z : WithBot ℝ) : z ≤ ↑(z.unbotD 0) := by cases z <;> simp
  apply lt_of_le_of_lt (g _)
  rw [WithBot.coe_lt_coe]
  unfold b Book.real
  linarith

end OAI.NumberTheory.HeckeWeil.T
