module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Station

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.FiniteImpl

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Finite-band API: restriction and test costs
-/

open CAT Labels RS EquivLike

namespace World.Sky

variable {S : World} {I : Span}

/-! ## Restriction -/

section

variable {α β : Type} [Finite α] [Finite β] {b c d : α → Band}

lemma restrict_head : ∀ (h : Split b c d) (x : S.Sky (Labels b)),
    x.restrict c = x.head h.equiv := by
  exact restrict_head_impl

lemma restrict_tail : ∀ (h : Split b c d) (x : S.Sky (Labels b)),
    x.restrict d = x.tail h.equiv := by
  exact restrict_tail_impl

@[simp] lemma restrict_self : ∀ (x : S.Sky (Labels b)), x.restrict b = x := by
  exact restrict_self_impl

lemma restrict_expand : c ≤ b → b ≤ d → ∀ (I : Span) (x : S.Sky (Labels b)),
    (x.expand I d).restrict c = x.restrict c := by
  exact restrict_expand_impl

lemma lipschitz_restrict : c ≤ b → LipschitzWith 1 (restrict (S:=S) (b:=b) c) := by
  exact lipschitz_restrict_impl

lemma dist_restrict_le : c ≤ b → ∀ (x y : S.Sky (Labels b)),
    dist (x.restrict c) (y.restrict c) ≤ dist x y := by
  exact dist_restrict_le_impl

lemma caps_restrict : c ≤ b → ∀ {l u : ℝ} {x : S.Sky (Labels b)}, x.Caps l u →
    (x.restrict c).Caps l u := by
  exact caps_restrict_impl

lemma restrict_pairBand : ∀ {b c : α ⊕ β → Band}, c ≤ b →
    ∀ (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr))),
    (pairBand b x y).restrict c = pairBand c (x.restrict _) (y.restrict _) := by
  exact restrict_pairBand_impl

lemma restrict_relabel : c ≤ b → ∀ (e : β ≃ α) (x : S.Sky (Labels (b ∘ e))),
    (x.perm (toEquiv (relabel e b))).restrict c =
      (x.restrict (c ∘ e)).perm (toEquiv (relabel e c)) := by
  exact restrict_relabel_impl

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R]
  [CompactSpace R] [ConnectedSpace R] {ι : Type} [Finite ι] [Nonempty ι]

lemma j_restrict : c ≤ b → ∀ (H : Config R ι) (x : ι → S.Sky (Labels b)),
    W.j H (fun i => (x i).restrict c) ≤ W.j H x := by
  exact j_restrict_impl

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {b b' c c' : α → Band}
  {g : Matrix α α ℝ}

lemma restrict_fit : c ≤ b → c' ≤ b' →
    ∀ (h : FitsBands g b b') (h' : FitsBands g c c')
      {x : S.Sky (Labels b)}, x.Capped →
    (x.perm (toEquiv h.map)).restrict c' = (x.restrict c).perm (toEquiv h'.map) := by
  exact restrict_fit_impl

end

/-! ## Transport of tests -/

variable {α β : Type} [Finite α] [Finite β] {l u K h : ℝ}

lemma caps_pairBand : ∀ (b : α ⊕ β → Band)
    {x : S.Sky (Labels (b ∘ Sum.inl))} {y : S.Sky (Labels (b ∘ Sum.inr))},
    x.Caps l u → y.Caps l u → (pairBand b x y).Caps l u := by
  exact caps_pairBand_impl

lemma coolCost_pairBand : ∀ (b : α ⊕ β → Band)
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr)))
    (t : ℝ) (j : ℤ) m,
    (pairBand b x y).coolCost t j m ^ 2 =
      x.coolCost t j (m ∘ Sum.inl)^2 + y.coolCost t j (m ∘ Sum.inr)^2 := by
  exact coolCost_pairBand_impl

lemma coolCost_relabel : ∀ (e : β ≃ α) (b : α → Band)
    (x : S.Sky (Labels (b ∘ e))) (t : ℝ) (j : ℤ) m,
    (x.perm (toEquiv (relabel e b))).coolCost t j m = x.coolCost t j (m ∘ e) := by
  exact coolCost_relabel_impl

lemma Cool.pairBand : ∀ (b : α ⊕ β → Band)
    {x : S.Sky (Labels (b ∘ Sum.inl))} {y : S.Sky (Labels (b ∘ Sum.inr))} {t : ℝ},
    x.Cool t K h → y.Cool t K h → (pairBand b x y).Cool t K h := by
  exact Cool.pairBand_impl

lemma Cool.relabel : ∀ (e : β ≃ α) (b : α → Band)
    {x : S.Sky (Labels (b ∘ e))} {t : ℝ},
    x.Cool t K h → (x.perm (toEquiv (Labels.relabel e b))).Cool t K h := by
  exact Cool.relabel_impl

lemma coolCost_bound : ∀ {b : α → Band} {x : S.Sky (Labels b)}, x.BoundedBy I →
    ∀ (j : ℤ) m, x.coolCost I.lo j m ≤ 2 * √(Nat.card α) := by
  exact coolCost_bound_impl

lemma warmCost_pairBand : ∀ (b : α ⊕ β → Band)
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr)))
    (t : ℝ) (j : ℤ) m,
    (pairBand b x y).warmCost t j m ^ 2 =
      x.warmCost t j (m ∘ Sum.inl)^2 + y.warmCost t j (m ∘ Sum.inr)^2 := by
  exact warmCost_pairBand_impl

lemma warmCost_relabel : ∀ (e : β ≃ α) (b : α → Band)
    (x : S.Sky (Labels (b ∘ e))) (t : ℝ) (j : ℤ) m,
    (x.perm (toEquiv (relabel e b))).warmCost t j m = x.warmCost t j (m ∘ e) := by
  exact warmCost_relabel_impl

lemma Warm.pairBand : ∀ (b : α ⊕ β → Band)
    {x : S.Sky (Labels (b ∘ Sum.inl))} {y : S.Sky (Labels (b ∘ Sum.inr))} {t : ℝ},
    x.Warm t K h → y.Warm t K h → (pairBand b x y).Warm t K h := by
  exact Warm.pairBand_impl

lemma Warm.relabel : ∀ (e : β ≃ α) (b : α → Band)
    {x : S.Sky (Labels (b ∘ e))} {t : ℝ},
    x.Warm t K h → (x.perm (toEquiv (Labels.relabel e b))).Warm t K h := by
  exact Warm.relabel_impl

lemma warmCost_bound : ∀ {b : α → Band} {x : S.Sky (Labels b)}, x.BoundedBy I →
    ∀ (j : ℤ) m, x.warmCost I.hi j m ≤ 2 * √(Nat.card α) := by
  exact warmCost_bound_impl

variable {b c : α → Band} {x : S.Sky (Labels b)}

lemma disp_translate_restrict : c ≤ b → x.Capped →
    ∀ {X : Type} [Finite X] [AddCommGroup X]
      (t : ℝ) (f : X → α → ℝ), (∀ a, f a ∈ dyPi (lo c)) →
    (S.beacon X t).disp (fun a => encode c (f a)) (x.restrict c) ≤
      (S.beacon X t).disp (fun a => encode b (f a)) x := by
  exact disp_translate_restrict_impl

lemma coolCost_restrict : c ≤ b → x.Capped → ∀ (t : ℝ) (j : ℤ) m,
    (x.restrict c).coolCost t j m ≤ x.coolCost t j (trim c j m) := by
  exact coolCost_restrict_impl

lemma warmCost_restrict : c ≤ b → ∀ (x : S.Sky (Labels b)) (t : ℝ) (j : ℤ) m,
    (x.restrict c).warmCost t j m ≤ x.warmCost t j (trim c j m) := by
  exact warmCost_restrict_impl

lemma Cool.restrict : x.Cool l K h → c ≤ b → x.Capped →
    (x.restrict c).Cool l K h := by
  exact Cool.restrict_impl

lemma Warm.restrict : x.Warm u K h → c ≤ b → (x.restrict c).Warm u K h := by
  exact Warm.restrict_impl

lemma caps_relabel : ∀ (e : β ≃ α) (b : α → Band)
    {x : S.Sky (Labels (b ∘ e))}, x.Caps l u →
    (x.perm (toEquiv (relabel e b))).Caps l u := by
  exact caps_relabel_impl

lemma stable_boundedBy : ∀ (I : Span),
    W.Stable {x : S.Sky (Labels b) | x.BoundedBy I} := by
  exact stable_boundedBy_impl

end World.Sky

/-! ## Grading two wire bundles -/

namespace World.Sky

variable {S : World} {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ]
  {b c : α ⊕ β → Band}

lemma dist_gradeBand : ∀ (x y : S.Sky (Labels b)),
    dist x.fstBand y.fstBand ^ 2 + dist x.sndBand y.sndBand ^ 2 ≤ dist x y ^ 2 := by
  exact dist_gradeBand_impl

lemma netLen_gradeBand : ∀ (x : S.Sky (Labels b)) (I : Span),
    x.fstBand.netLen I + x.sndBand.netLen I = x.netLen I := by
  exact netLen_gradeBand_impl

lemma gradeBand_expand : b ≤ c → ∀ (I : Span) (x : S.Sky (Labels b)),
    (x.expand I c).fstBand = x.fstBand.expand I _ ∧
    (x.expand I c).sndBand = x.sndBand.expand I _ := by
  exact gradeBand_expand_impl

lemma caps_gradeBand : ∀ {x : S.Sky (Labels b)} {l u : ℝ}, x.Caps l u →
    x.fstBand.Caps l u ∧ x.sndBand.Caps l u := by
  exact caps_gradeBand_impl

lemma gradeBand_pairBand : ∀ (b : α ⊕ β → Band)
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr))),
    (pairBand b x y).fstBand = x ∧ (pairBand b x y).sndBand = y := by
  exact gradeBand_pairBand_impl

lemma gradeBand_sumCongr : ∀ (b : γ ⊕ δ → Band) (e : α ≃ γ) (f : β ≃ δ)
    (x : S.Sky (Labels (b ∘ e.sumCongr f))),
    let z := x.perm (toEquiv (relabel (e.sumCongr f) b))
    z.fstBand = x.fstBand.perm (toEquiv (relabel e (b ∘ Sum.inl))) ∧
    z.sndBand = x.sndBand.perm (toEquiv (relabel f (b ∘ Sum.inr))) := by
  exact gradeBand_sumCongr_impl

lemma gradeBand_shuffle : ∀ (b : (α ⊕ γ) ⊕ (β ⊕ δ) → Band),
    let e := Equiv.sumSumSumComm α β γ δ
    let a := b ∘ e
    ∀ (x : S.Sky (Labels (a ∘ Sum.inl))) (y : S.Sky (Labels (a ∘ Sum.inr))),
    let z := (pairBand a x y).perm (toEquiv (relabel e b))
    z.fstBand = pairBand (b ∘ Sum.inl) x.fstBand y.fstBand ∧
    z.sndBand = pairBand (b ∘ Sum.inr) x.sndBand y.sndBand := by
  exact gradeBand_shuffle_impl

lemma gradeBand_rate : ∀ (α β : Type) [Finite α] [Finite β] (K : ℝ),
    ∃ K', ∀ {S : World} {b : α ⊕ β → Band} {x : S.Sky (Labels b)} {t h : ℝ},
      (x.Cool t K h → x.fstBand.Cool t K' h ∧ x.sndBand.Cool t K' h) ∧
      (x.Warm t K h → x.fstBand.Warm t K' h ∧ x.sndBand.Warm t K' h) := by
  exact gradeBand_rate_impl

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R]
  [CompactSpace R] [ConnectedSpace R] {ι : Type} [Finite ι] [Nonempty ι]

lemma j_gradeBand : ∀ (H : Config R ι) (x : ι → S.Sky (Labels b)),
    W.j H (fun i => (x i).fstBand) + W.j H (fun i => (x i).sndBand) ≤ W.j H x := by
  exact j_gradeBand_impl

end World.Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
