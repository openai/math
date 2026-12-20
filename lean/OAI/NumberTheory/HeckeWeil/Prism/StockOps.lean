module
public import OAI.NumberTheory.HeckeWeil.Prism.Stock

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

/-! Packet stock closure rules. -/
open T
open scoped Classical

namespace Feature

variable {K A B R S : Type} [Field K] {T : Tariff K}
variable {F : Packet K R} {G : Packet K S}
variable {I : Type} [Fintype I] {R' : I → Type} {F' : ∀ i, Packet K (R' i)}

lemma Integral.bound (h : F.Integral T) : ∃ c, ∀ x i, T.abv (F.val x i) ≤ c := ⟨1, h⟩

lemma Rapid.map [Zero A] [Zero B] {F : Feat A} (h : F.Rapid)
    (f : A → B) (hf : f 0 = 0) : (F.map f).Rapid := by
  intro t ht
  refine .of_nonneg_of_le (fun x => by split <;> positivity) ?_ (h t ht)
  intro x
  split
  · split <;> positivity
  · rename_i hn
    rw [ite_eq_right (show F.val x ≠ 0 from fun e => hn (by change f _ = _; rw [e, hf]))]

lemma Rapid.left [Fintype R] (h : F.Rapid) (M : Matrix S R K) :
    (F.left M).Rapid := h.map _ (Matrix.mulVec_zero _)

lemma Rapid.rows (h : F.Rapid) (f : S → R) : (F.rows f).Rapid := h.map _ rfl

lemma Rapid.rescore [Zero A] {F : Feat A} (h : F.Rapid) {s} (hs : F.v.Score s)
    (c : ℝ) (hc : ∀ x, F.val x ≠ 0 → s x ≤ F.s x + c) :
    (F.rescore s hs).Rapid := by
  intro t ht
  refine .of_nonneg_of_le (fun x => by split <;> positivity) ?_
    ((h t ht).mul_right (Real.exp (t * c)))
  intro x
  split
  · rw [zero_mul]
  · rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hc x ‹_›) ht.le)

lemma Rapid.shift [Zero A] {F : Feat A} (h : F.Rapid) (c : ℝ) :
    (F.shift c).Rapid := h.rescore _ c (fun _ _ => le_rfl)

lemma Rapid.mux [Zero A] {F G : Feat A} (h : F.Rapid) (k : G.Rapid) (s) :
    (F.mux G s).Rapid := by
  intro t ht
  exact .sum _ (h t ht) (k t ht)

lemma Rapid.tensor (h : F.Rapid) (k : G.Rapid) : (F.tensor G).Rapid := by
  intro t ht
  have z₁ : ∀ x, 0 ≤ if F.val x = 0 then 0 else Real.exp (t * F.s x) := by
    intro; split <;> positivity
  have z₂ : ∀ x, 0 ≤ if G.val x = 0 then 0 else Real.exp (t * G.s x) := by
    intro; split <;> positivity
  refine .of_nonneg_of_le (fun x => by split <;> positivity) ?_
    ((h t ht).mul_of_nonneg (k t ht) z₁ z₂)
  intro x
  split
  · exact mul_nonneg (z₁ _) (z₂ _)
  rename_i hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  change F.val x.1 i.1 * G.val x.2 i.2 ≠ 0 at hi
  rw [ite_eq_right (show F.val x.1 ≠ 0 from fun e => hi (by rw [e, Pi.zero_apply, zero_mul])),
      ite_eq_right (show G.val x.2 ≠ 0 from fun e => hi (by rw [e, Pi.zero_apply, mul_zero])),
      ← Real.exp_add, ← mul_add]

lemma Rapid.tenPi (h : ∀ i, (F' i).Rapid) : (tenPi F').Rapid := by
  intro t ht
  let f i x := if (F' i).val x = 0 then 0 else Real.exp (t * (F' i).s x)
  have z i x : 0 ≤ f i x := by dsimp [f]; split <;> positivity
  apply summable_of_sum_le (c := ∏ i, ∑' x, f i x) (fun x => by split <;> positivity)
  intro u
  let v i := u.image fun x => x i
  apply le_trans (b := ∏ i, ∑ x ∈ v i, f i x)
  · rw [Finset.prod_univ_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg (s := u) _ _ |>.trans'
    · apply Finset.sum_le_sum
      intro x _
      split
      · exact Finset.prod_nonneg (fun _ _ => z _ _)
      rename_i hn
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
      change ∏ j, (F' j).val (x j) (i j) ≠ 0 at hi
      change Real.exp (t * ∑ _, _) ≤ _
      rw [Finset.mul_sum, Real.exp_sum]
      exact le_of_eq <| Finset.prod_congr rfl fun j hj =>
        (ite_eq_right (fun e => Finset.prod_ne_zero_iff.mp hi _ hj (congrFun e _))).symm
    · exact fun _ hx => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx
    · exact fun _ _ _ => Finset.prod_nonneg fun _ _ => z _ _
  · exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => z _ _)
      fun i _ => (h i t ht).sum_le_tsum _ fun _ _ => z _ _

variable (I) in
lemma Rapid.stretch (h : F.Rapid) : (F.stretch I).Rapid := Rapid.tenPi fun _ => h

lemma Spans.shift (h : F.Spans) (c : ℝ) : (F.shift c).Spans := h
lemma Spans.rescore (h : F.Spans) {s} (hs : F.v.Score s) :
    (F.rescore s hs).Spans := h

lemma Spans.map (h : F.Spans) (g : (R → K) →ₗ[K] S → K)
    (hg : Function.Surjective g) : (F.map g).Spans := by
  change Submodule.span K (Set.range (g ∘ F.val)) = ⊤
  unfold Spans at h
  rw [Set.range_comp, ← Submodule.map_span, h, ← LinearMap.range_eq_map]
  exact LinearMap.range_eq_top.mpr hg

lemma Spans.left [Fintype R] (h : F.Spans) {M : Matrix S R K}
    (hM : Function.Surjective M.mulVec) : (F.left M).Spans :=
  h.map (Matrix.mulVecLin M) hM

lemma Spans.rows (h : F.Spans) {f : S → R} (hf : Function.Injective f) :
    (F.rows f).Spans :=
  h.map (LinearMap.pi fun i => .proj (f i)) (fun y =>
    ⟨Function.extend f y 0, funext fun i => hf.extend_apply y 0 i⟩)

lemma Spans.mux (h : F.Spans) (G : Packet K R) (s) :
    (F.mux G s).Spans :=
  top_unique (h.ge.trans (Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨.inl x, rfl⟩)))

lemma Spans.delta [DecidableEq R] (h : F.Spans) (i : R) :
    ∃ (s : Finset F.X) (c : F.X → K),
      ∀ j, (∑ x ∈ s, c x * F.val x j) = if i = j then 1 else 0 := by
  unfold Spans at h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show (fun j => if i = j then 1 else 0) ∈ Submodule.span K (Set.range F.val)
      from h.symm ▸ trivial)
  exact ⟨_, c, fun j => by simpa [Finsupp.sum, Finset.sum_apply] using congrFun hc j⟩

lemma Spans.of_delta [Finite R] [DecidableEq R] (h : ∀ i, ∃ (s : Finset F.X) (c : F.X → K),
    ∀ j, (∑ x ∈ s, c x * F.val x j) = if i = j then 1 else 0) : F.Spans := by
  cases nonempty_fintype R
  choose s c hc using h
  refine top_unique fun v _ => ?_
  have : ∑ i, v i • (∑ x ∈ s i, c i x • F.val x) = v := by
    ext; simp [Finset.sum_apply, hc]
  rw [← this]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ <| Submodule.subset_span ⟨x, rfl⟩

lemma Spans.tensor [Finite R] [Finite S] (h : F.Spans) (k : G.Spans) :
    (F.tensor G).Spans := by
  refine of_delta fun i => ?_
  obtain ⟨s, c, hc⟩ := h.delta i.1
  obtain ⟨t, d, hd⟩ := k.delta i.2
  refine ⟨s ×ˢ t, fun x => c x.1 * d x.2, fun j => ?_⟩
  rw [show (if i = j then 1 else (0 : K)) =
    (if i.1 = j.1 then 1 else 0) * (if i.2 = j.2 then 1 else 0)
    by by_cases h' : i.1 = j.1 <;> simp [Prod.ext_iff, h']]
  rw [← hc, ← hd, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

lemma Spans.tenPi [∀ i, Finite (R' i)] (h : ∀ i, (F' i).Spans) :
    (tenPi F').Spans := by
  refine of_delta fun i => ?_
  choose s c hc using fun a => (h a).delta (i a)
  refine ⟨Fintype.piFinset s, fun x => ∏ a, c a (x a), fun j => ?_⟩
  change ∑ x ∈ Fintype.piFinset s, _ * ∏ a, (F' a).val (x a) (j a) = _
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum s (fun a y => c a y * (F' a).val y (j a))]
  simp_rw [hc]
  split
  · subst j; simp
  · rename_i hn
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

variable (I) in
lemma Spans.stretch [Finite R] (h : F.Spans) : (F.stretch I).Spans := Spans.tenPi fun _ => h

lemma Stock.rows (h : F.Stock T) {f : S → R} (hf : Function.Injective f) :
    (F.rows f).Stock T := by
  obtain ⟨c, hc⟩ := h.bound
  exact ⟨h.rapid.rows _, h.spans.rows hf, c, fun x i => hc x _⟩

lemma Stock.left [Fintype R] [Finite S] (h : F.Stock T) {M : Matrix S R K}
    (hM : Function.Surjective M.mulVec) : (F.left M).Stock T := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨b, hb⟩ := (Set.finite_range fun i => ∑ j, T.abv (M i j) * c).bddAbove
  refine ⟨h.rapid.left _, h.spans.left hM, b, fun x i => le_trans ?_ (hb ⟨i, rfl⟩)⟩
  change T.abv (∑ j, M i j * F.val x j) ≤ _
  refine (T.abv.sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (hc ..) (T.abv.nonneg _)

lemma Stock.shift (h : F.Stock T) (c : ℝ) : (F.shift c).Stock T :=
  ⟨h.rapid.shift _, h.spans.shift _, h.bound⟩

lemma Stock.rescore (h : F.Stock T) {s} (hs : F.v.Score s)
    (c : ℝ) (hc : ∀ x, F.val x ≠ 0 → s x ≤ F.s x + c) : (F.rescore s hs).Stock T :=
  ⟨h.rapid.rescore hs c hc, h.spans.rescore _, h.bound⟩

lemma Stock.tensor [Finite R] [Finite S] (h : F.Stock T) (k : G.Stock T) :
    (F.tensor G).Stock T := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨d, hd⟩ := k.bound
  refine ⟨h.rapid.tensor k.rapid, h.spans.tensor k.spans, c * d, fun x i => ?_⟩
  change T.abv (_ * _) ≤ _
  rw [map_mul]
  exact mul_le_mul (hc ..) (hd ..) (T.abv.nonneg _) ((T.abv.nonneg _).trans (hc x.1 i.1))

lemma Stock.tenPi [∀ i, Finite (R' i)] (h : ∀ i, (F' i).Stock T) :
    (tenPi F').Stock T := by
  choose c hc using fun i => (h i).bound
  refine ⟨Rapid.tenPi fun i => (h i).rapid, Spans.tenPi fun i => (h i).spans, ∏ i, c i,
    fun x i => ?_⟩
  change T.abv (∏ _, _) ≤ _
  rw [map_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => T.abv.nonneg _) fun _ _ => hc ..

variable (I) in
lemma Stock.stretch [Finite R] (h : F.Stock T) : (F.stretch I).Stock T :=
  Stock.tenPi fun _ => h

lemma Stock.mux {G : Packet K R} (h : F.Stock T) (k : G.Stock T) (s) :
    (F.mux G s).Stock T := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨d, hd⟩ := k.bound
  refine ⟨h.rapid.mux k.rapid _, h.spans.mux _ _, max c d, ?_⟩
  rintro (x | x) i
  · exact le_max_of_le_left (hc x i)
  · exact le_max_of_le_right (hd x i)

variable {w : R → ℝ} {v : S → ℝ}

lemma Ink.tensor (h : F.Ink w) (k : G.Ink v) :
    (F.tensor G).Ink (fun i => w i.1 + v i.2) := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, c, d⟩ := k
  refine ⟨_, (a.comap Prod.fst le_sup_left).add (c.comap Prod.snd le_sup_right), fun x i h => ?_⟩
  obtain ⟨l, r⟩ := mul_ne_zero_iff.mp h
  exact congrArg₂ _ (b _ _ l) (d _ _ r)

lemma Ink.const (c : ℝ) : F.Ink (fun _ => c) :=
  ⟨_, .const c, fun _ _ _ => rfl⟩

lemma Ink.add {v} (h : F.Ink w) (k : F.Ink v) : F.Ink (w + v) := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, c, d⟩ := k
  exact ⟨_, a.add c, fun _ _ h => congrArg₂ _ (b _ _ h) (d _ _ h)⟩

lemma Ink.shift (h : F.Ink w) (c : ℝ) : (F.shift c).Ink w := h

lemma Ink.left [Fintype R] (h : F.Ink w) {M : Matrix S R K}
    (hM : ∀ i j, M i j ≠ 0 → v i = w j) :
    (F.left M).Ink v := by
  obtain ⟨_, a, b⟩ := h
  refine ⟨_, a, fun x i h => ?_⟩
  change ∑ j, M i j * F.val x j ≠ 0 at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (b x j (right_ne_zero_of_mul hj)).trans (hM _ _ (left_ne_zero_of_mul hj)).symm

end Feature
end OAI.NumberTheory.HeckeWeil.Prism
