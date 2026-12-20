module
public import OAI.NumberTheory.HeckeWeil.T.Score.Reindex

/-!
# Scored product law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter
open scoped Classical

/-- Upper estimate with given error budget. -/
structure Band (x y : WithBot ℝ) (c : ℝ) : Prop where
  le : x ≤ y
  ge : y ≤ x + ↑c

lemma Band.add {x y x' y' : WithBot ℝ} {c c' : ℝ} (h : Band x y c) (h' : Band x' y' c') :
    Band (x + x') (y + y') (c + c') :=
  ⟨add_le_add h.le h'.le, by rw [WithBot.coe_add, add_add_add_comm]; exact add_le_add h.ge h'.ge⟩

lemma eq_of_band {x y : WithBot ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ z, Band (n • x) z (n * ε) ∧ Band (n • y) z (n * ε)) : x = y :=
  le_antisymm (le_of_thin fun ε he => (h ε he).mono fun _ ⟨_, p, q⟩ => p.le.trans q.ge)
    (le_of_thin fun ε he => (h ε he).mono fun _ ⟨_, p, q⟩ => q.le.trans p.ge)

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X Y I : Type} [Finite X] [Finite Y] [Fintype I]
variable {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}
variable {T : X → K} {n : ℕ}

variable {u : Finset E} {w c : ℝ}

/-- Marginal sector bid in a tensor power, not normalized. -/
noncomputable def bid (T : X → K) (s : X → ℝ) (m : Marginal V n) :=
  P.book.vval (V.pow n) (m.cut T) + ↑(m.mark s)

lemma bid_band (h : Fold P.book u w) (hv : V.supp ⊆ u) (hn : 0 < n)
    (hs : V.Score s) (T : X → K) (l : Light (Marginal V n) w c) :
    Band (n • P.score V s T) (soft w (P.bid (V := V) (n := n) T s)) c :=
  ⟨P.cut_soft h hv hn hs T, l.bound h.nonneg fun m => P.cut_le hn hs m T⟩

lemma partition_band (h : Fold P.book u w) (hv : V.supp ⊆ u) (hn : 0 < n)
    (l : Light I w c) (f : (Fin n → X) → I)
    (box : ∀ i, Box (V.pow n) {x | f x = i}) (b : I → ℝ)
    (mono : ∀ i, Mono (tsumScore s n) ({x | f x = i}.indicator (tpow T n)) (b i)) :
    Band (n • P.score V s T) (soft w (fun i =>
      P.book.vval (V.pow n) ({x | f x = i}.indicator (tpow T n)) + ↑(b i))) c := by
  refine ⟨(P.sc_nsmul_le V s T hn).trans ?_, l.bound h.nonneg
    fun i => P.sector hn (box i) (mono i)⟩
  nth_rw 1 [← sum_bucket f (tpow T n)]
  exact P.sc_cover h ((V.supp_pow n).trans hv) _ b mono

lemma sc_prod (hs : V.Score s) (ht : W.Score t) (T : X → K) (U : Y → K) :
    P.score (V.prod W) (fun i => s i.1 + t i.2) (tmul T U) =
      P.score V s T + P.score W t U := by
  obtain ⟨u, hu, hv⟩ := finite_cover (V.fin.union W.fin)
  have h := P.fold hu
  apply eq_of_band
  intro ε he
  filter_upwards [eventually_gt_atTop 0, marginal_light V h.nonneg (half_pos he),
    marginal_light W h.nonneg (half_pos he)] with n hn l k
  rw [show n * ε = n * (ε / 2) + n * (ε / 2) by ring, nsmul_add]
  refine ⟨_, ?_, (P.bid_band h (Set.subset_union_left.trans hv) hn hs T l).add
    (P.bid_band h (Set.subset_union_right.trans hv) hn ht U k)⟩
  let x (z : Fin n → X × Y) i := (z i).1
  let y (z : Fin n → X × Y) i := (z i).2
  let f (z) := (marginal V (x z), marginal W (y z))
  let b (i : Marginal V n × Marginal W n) := i.1.mark s + i.2.mark t
  have box (i) : Box ((V.prod W).pow n) {z | f z = i} := by
    intro z hz
    apply Prod.ext
    · apply i.1.box (x z)
      intro a; obtain ⟨v, e, r⟩ := hz a
      exact ⟨_, congrArg Prod.fst (show f v = i from e), fun j => (r j).1⟩
    · apply i.2.box (y z)
      intro a; obtain ⟨v, e, r⟩ := hz a
      exact ⟨_, congrArg Prod.snd (show f v = i from e), fun j => (r j).2⟩
  have mono (i) : Mono (tsumScore (fun j : X × Y => s j.1 + t j.2) n)
      ({z | f z = i}.indicator (tpow (tmul T U) n)) (b i) := by
    refine mono_indicator.mpr ?_
    rintro z (e : f z = i) _
    rw [tsumScore, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·)
      (Marginal.on hs (show x z ∈ i.1.cell from congrArg Prod.fst e))
      (Marginal.on ht (show y z ∈ i.2.cell from congrArg Prod.snd e))
  convert! P.partition_band h ((V.supp_prod W).trans hv) hn (l.prod k h.nonneg) f box b mono using 1
  rw [soft_prod, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine soft_congr fun p => ?_
  rw [← soft_const_add]
  refine soft_congr fun q => ?_
  simp only [bid, b, WithBot.coe_add]
  rw [add_add_add_comm, ← P.rules.vval_tmul]
  congr 1
  symm
  refine P.rules.vval_iso (Equiv.arrowProdEquivProdArrow ..) ?_ ?_
  · exact fun _ _ _ => forall_and
  · intro z
    simp [Marginal.cut, Set.indicator, f, x, y, Marginal.cell, Finset.prod_mul_distrib, ite_and]
    split_ifs <;> rfl

lemma sc_pi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    {V : ∀ i, View E (A i)} {s : ∀ i, A i → ℝ} (hs : ∀ i, (V i).Score (s i)) (T) :
    P.score (View.pi V) (fun x => ∑ i, s i (x i)) (tpi T) = ∑ i, P.score (V i) (s i) (T i) := by
  rcases isEmpty_or_nonempty I with hem | ⟨⟨i⟩⟩
  · simp only [Fintype.sum_empty, P.sc_const, P.rules.vval_subsingleton]
    simp
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => P.score (V i) (s i) (T i)) i,
    ← sc_pi (fun j : {j // j ≠ i} => hs j) (fun j => T j),
    ← P.sc_prod (hs i) (OAI.NumberTheory.ExtendedRiemannHypothesis.View.Score.pi (fun _ => hs _))]
  refine P.sc_iso (Equiv.piSplitAt i A) ?_
    (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ _)
    (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ _)
  refine fun a x y => ⟨fun r => ⟨r i, fun j => r j⟩, fun r j => ?_⟩
  by_cases e : j = i
  · subst j; exact r.1
  · exact r.2 ⟨j, e⟩
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma sc_power (hs : V.Score s) (T : X → K) (n : ℕ) :
    P.score (V.pow n) (tsumScore s n) (tpow T n) = n • P.score V s T := by
  simpa [View.pow, tpow] using! P.sc_pi (fun _ : Fin n => hs) (fun _ => T)

lemma sc_smul (hs : V.Score s) (a : K) (T : X → K) :
    P.score V s (a • T) = C.scalar a + P.score V s T := by
  let W : View E Unit := ⊥
  have p : P.score W 0 (fun _ => a) = C.scalar a := by
    simpa [P.rules.vval_subsingleton] using! P.sc_const W 0 (fun _ => a)
  rw [← p, ← P.sc_prod .zero hs]
  symm
  exact P.sc_iso (Equiv.uniqueProd _ _) (by simp [W]) (by simp) (fun _ => rfl)

end Price

end OAI.NumberTheory.HeckeWeil.T
