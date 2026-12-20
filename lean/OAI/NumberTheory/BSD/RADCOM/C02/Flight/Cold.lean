module
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Service
import OAI.NumberTheory.HeckeWeil.T.Score.Margin

/-!
# Cold scored transfer

Convergence on unscored prices implies convergence on all scored prices,
also if we change fields. At a fixed block length we compare every marginal
cut (unscored), and use uniform marginal approximation.
-/

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K K' : Type} [Field K] [Field K'] {C : Tariff K}
  {X : Type} [Finite X] {V : View E X} {s : X → ℝ}
  {u : Finset E} {n : ℕ}

lemma foldNA (P : Price E C) (hu : u.Nonempty) (ha : ¬ C.arch) :
    Fold P.book u (width u) := by
  simpa [Tariff.pad, Tariff.c, ha] using P.fold hu

lemma liftMargin {C' : Tariff K'} (P : Price E C) (Q : Price E C')
    (hu : u.Nonempty) (ha : ¬ C.arch) (hv : V.supp ⊆ u) (hs : V.Score s)
    (hn : 0 < n) {ε : ℝ}
    (l : Light (Marginal V n) (width u) ε)
    (T : X → K) (U : X → K')
    (h : ∀ m : Marginal V n,
      P.book.vval (V.pow n) (m.cut T) ≤ Q.book.vval (V.pow n) (m.cut U) + ↑ε) :
    n • P.score V s T ≤ n • Q.score V s U + ↑ε + ↑ε := by
  have hf := foldNA P hu ha
  apply (P.cut_soft hf hv hn hs T).trans
  refine l.bound hf.nonneg fun m => ?_
  apply (add_le_add_left (h m) _).trans
  rw [add_right_comm]
  exact add_le_add_left (Q.cut_le hn hs m U) _

lemma closeBoth (a b : WithBot ℝ) (hn : 0 < n) {ε : ℝ} (he : 0 < ε)
    (h : n • a ≤ n • b + ↑(n * (ε/3)) + ↑(n * (ε/3)))
    (g : n • b ≤ n • a + ↑(n * (ε/3)) + ↑(n * (ε/3))) :
    dist (a.unbotD 0) (b.unbotD 0) < ε := by
  have hb : n • (⊥ : WithBot ℝ) = ⊥ := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [succ_nsmul]
  induction a <;> induction b
  · simpa
  · rw [hb, WithBot.bot_add, WithBot.bot_add, ← WithBot.coe_nsmul] at g
    exact (WithBot.bot_lt_coe _).not_ge g |>.elim
  · rw [hb, WithBot.bot_add, WithBot.bot_add, ← WithBot.coe_nsmul] at h
    exact (WithBot.bot_lt_coe _).not_ge h |>.elim
  simp only [← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe, nsmul_eq_mul] at h g
  simp only [WithBot.unbotD_coe, Real.dist_eq, abs_lt]
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  constructor <;> apply lt_of_mul_lt_mul_left _ hnr.le <;> linarith [mul_pos hnr he]

lemma toClose {a b : WithBot ℝ} {ε : ℝ} (hab : a = ⊥ ↔ b = ⊥)
    (h : dist (a.unbotD 0) (b.unbotD 0) < ε) :
    a ≤ b + ↑ε ∧ b ≤ a + ↑ε := by
  induction a <;> induction b <;> simp_all [← WithBot.coe_add, Real.dist_eq, abs_lt]
  constructor <;> linarith

variable {I : Type*} {f : Filter I} {c : I → Tariff K}
  (P : Price E (Tariff.cold ℚ)) (Q : ∀ i, Price E (c i)) [CharZero K]
  (conv : ∀ {X : Type} [Finite X] (L : Layout E X) (T : X → ℚ),
    Tendsto (fun i => (Q i).real L (fun x => (T x : K))) f (𝓝 (P.real L T)))

include conv

lemma cutClose (m : Marginal V n) (T : X → ℚ) {ε : ℝ} (he : 0 < ε) :
    let W := V.pow n
    let a i := (Q i).book.vval W (m.cut (fun x => (T x : K)))
    let b := P.book.vval W (m.cut T)
    ∀ᶠ i in f, a i ≤ b + ↑ε ∧ b ≤ a i + ↑ε := by
  intro W
  let U := W.expand (m.cut T)
  have e : W.expand (m.cut (fun x => (T x : K))) = fun x => (U x : K) := by
    classical
    let := Fintype.ofFinite X
    funext x
    simp only [U, View.expand, View.push, finsum_eq_sum_of_fintype, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Marginal.cut, Set.indicator, tpow, tpi, apply_ite ((↑) : ℚ → K)]
  simp only [Book.vval, e]
  filter_upwards [Metric.tendsto_nhds.mp (conv W.layout U) ε he] with i h
  apply toClose _ h
  rw [(Q i).val_eq_bot, P.val_eq_bot]
  simp [U, funext_iff]

lemma scoredConv (na : ∀ i, ¬ (c i).arch) (hs : V.Score s) (T : X → ℚ) :
    Tendsto (fun i => ((Q i).score V s (fun x => (T x : K))).unbotD 0) f
      (𝓝 ((P.score V s T).unbotD 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨u, hu, hv⟩ := finite_cover V.fin
  obtain ⟨n, hn, l⟩ := ((eventually_gt_atTop 0).and (marginal_light V
    (foldNA P hu id).nonneg (show 0 < ε/3 by positivity))).exists
  filter_upwards [eventually_all.mpr fun m : Marginal V n =>
    cutClose P Q conv m T (show 0 < n * (ε/3) by positivity)] with i hi
  apply closeBoth _ _ hn he
  · exact liftMargin _ _ hu (na i) hv hs hn l _ _ fun m => (hi m).1
  · exact liftMargin _ _ hu id hv hs hn l _ _ fun m => (hi m).2

end OAI.NumberTheory.HeckeWeil.T

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

open OAI.NumberTheory.HeckeWeil.T

public theorem coldTransfer : ColdTransfer where
  common {K _ _ I S _} D P s h L g := by
    have hs : (((D.view L).prod g.view).map (cloud 1)).Score (g.s ∘ Prod.snd) :=
      (g.hs.comap (W := (D.view L).prod g.view) Prod.snd (fun _ _ _ h => h.2)).map _
    exact scoredConv P (fun q : S.Pair => q.2) h (fun _ => S.na _) hs g.tensor

end OAI.NumberTheory.BSD.RADCOM.Stamp
