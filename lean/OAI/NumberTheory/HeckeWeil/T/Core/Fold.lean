module
public import OAI.NumberTheory.HeckeWeil.T.Core.Tag

/-!
# Sum assertions

In particular how direct sum rule gives ordinary sum bound by erasing tags.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View IsBlock soft)
open scoped Classical

variable {E K X I : Type} [Field K] {p : Book E K}
variable [Finite X] [Fintype I]

/-- Soft sum upper bound at width w. -/
structure Fold (p : Book E K) (s : Finset E) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  bound {X I : Type} [Finite X] [Fintype I] {L : Layout E X}
      (hL : L.supp ⊆ s) (T : I → X → K) :
    p.val L (∑ i, T i) ≤ soft w (fun i => p.val L (T i))

/-- Cheaper-to-check version with a maximum and log-cardinality penalty. -/
structure Crude (p : Book E K) (s : Finset E) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  bound {X I : Type} [Finite X] [Fintype I] {L : Layout E X}
      (hL : L.supp ⊆ s) (T : I → X → K) {c} (hb : ∀ i, p.val L (T i) ≤ c) :
    p.val L (∑ i, T i) ≤ c + ↑(w * Real.log (Nat.card I))

/-- Equality for disjoint sums. -/
structure Split (p : Book E K) (s : Finset E) (w : ℝ) : Prop where
  direct {X I : Type} [Finite X] [Fintype I] {L : Layout E X}
      (hL : L.supp ⊆ s) {T : I → X → K} (hd : IsBlock s L T) :
    p.val L (∑ i, T i) = soft w (fun i => p.val L (T i))

variable {s : Finset E} {w : ℝ} {V : View E X}

lemma Fold.crude (h : Fold p s w) : Crude p s w :=
  ⟨h.nonneg, fun hl T _ hb => (h.bound hl _).trans (by
    rw [Nat.card_eq_fintype_card]
    exact OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card h.nonneg hb)⟩

lemma Fold.mono (h : Fold p s w) {w' : ℝ} (hw : w ≤ w') : Fold p s w' :=
  ⟨h.nonneg.trans hw, fun hL T => (h.bound hL T).trans (soft_mono_width h.nonneg hw _)⟩

lemma Fold.vbound (h : Fold p s w) (hv : V.supp ⊆ s) (T : I → X → K) :
    p.vval V (∑ i, T i) ≤ soft w (fun i => p.vval V (T i)) := by
  rw [Book.vval, View.expand_sum]
  exact h.bound (V.supp_layout.subset.trans hv) _

lemma Crude.vbound (h : Crude p s w) (hv : V.supp ⊆ s) (T : I → X → K) {c}
    (hb : ∀ i, p.vval V (T i) ≤ c) :
    p.vval V (∑ i, T i) ≤ c + ↑(w * Real.log (Nat.card I)) := by
  rw [Book.vval, View.expand_sum]
  exact h.bound (V.supp_layout.subset.trans hv) _ hb

lemma Split.vdirect (h : Split p s w) (hv : V.supp ⊆ s)
    {T : I → X → K} (hd : DisjointFamily s V T) :
    p.vval V (∑ i, T i) = soft w (fun i => p.vval V (T i)) := by
  rw [Book.vval, View.expand_sum]
  refine h.direct (V.supp_layout.subset.trans hv) ?_
  intro a ha i j x y r hx hy
  obtain ⟨u, rfl, hu⟩ := V.expand_apply_ne_zero hx
  obtain ⟨v, rfl, hv'⟩ := V.expand_apply_ne_zero hy
  exact hd a ha i j _ _ ((V.rel_layout_encode ..).mp r) hu hv'

omit [Finite X] in
lemma sum_bucket (f : X → I) (T : X → K) :
    ∑ i, ({x | f x = i}.indicator T) = T := by
  ext x
  rw [Finset.sum_apply, Fintype.sum_eq_single (f x)]
  · exact Set.indicator_of_mem (by simp) _
  · exact fun i hi => Set.indicator_of_notMem (by simpa using Ne.symm hi) T

lemma Split.fiber (h : Split p s w) (hv : V.supp ⊆ s) {f : X → I}
    (hf : ∀ a ∈ s, V.Has a f) (T : X → K) :
    p.vval V T = soft w (fun i => p.vval V ({x | f x = i}.indicator T)) := by
  have hd : DisjointFamily s V (fun i => ({x | f x = i}.indicator T)) := by
    intro a ha i j x y r hx hy
    have hi : f x = i := by
      simpa only [Set.mem_ofPred_eq] using Set.mem_of_indicator_ne_zero hx
    have hj : f y = j := by
      simpa only [Set.mem_ofPred_eq] using Set.mem_of_indicator_ne_zero hy
    rw [← hi, ← hj]
    exact hf a ha r
  rw [← h.vdirect hv hd, sum_bucket]

variable [NormedAddCommGroup E] {C : Tariff K}

lemma Split.ghz (h : Split p s w) (r : Rules C p) (T : I → K) :
    p.vval (ghzView s I) T = soft w (fun i => C.scalar (T i)) := by
  rw [h.fiber (View.supp_copies s id) (f := id) (fun _ ha => View.has_copies ha _)]
  refine soft_congr fun i => ?_
  rw [← r.vval_single (ghzView s I) i (T i)]
  congr 1; ext x; by_cases e : x = i <;> simp [e]

lemma Split.rate (h : Split p s w) (r : Rules C p) : p.rate s = w := by
  simp [Book.rate, Book.ghz, h.ghz r, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const,
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

lemma Split.tag (h : Split p s w) (r : Rules C p) (hv : V.supp ⊆ s) (T : I → X → K) :
    p.tag s V T = soft w (fun i => p.vval V (T i)) := by
  rw [Book.tag, h.fiber
    (((ghzView s I).supp_prod V).trans (Set.union_subset (View.supp_copies s id) hv))
    (f := Prod.fst) (fun _ ha _ _ e => e.1 ha)]
  refine soft_congr fun i => ?_
  symm
  apply r.vval_embed (Prod.mk i) (fun _ _ e => congrArg Prod.snd e)
  · simp
  · simp
  · rintro ⟨j, x⟩ ne
    have e : j = i := by
      simpa only [Set.mem_ofPred_eq] using Set.mem_of_indicator_ne_zero ne
    exact ⟨x, by rw [e]⟩

lemma Split.crude (h : Split p s w) (r : Rules C p) (hs : s.Nonempty) :
    Crude p s (w + s.card * C.c) := by
  have hw := (h.rate r) ▸ r.rate_nonneg hs
  refine ⟨add_nonneg hw (mul_nonneg (by positivity) C.c_nonneg), ?_⟩
  intro X J _ _ L hL T c hb
  have ht := r.vval_tag_le s L.view T
  rw [h.tag (V := L.view) r hL] at ht
  simp only [r.vval_view] at ht
  apply ht.trans
  rw [Nat.card_eq_fintype_card, add_mul, WithBot.coe_add, ← add_assoc]
  exact add_le_add (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card hw hb) le_rfl

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma Direct.split (h : Direct C p) (hs : s.Nonempty) :
    Split p s (width s + C.c) :=
  ⟨fun hL _ hd => h.rule hs hL hd⟩

end OAI.NumberTheory.HeckeWeil.T
