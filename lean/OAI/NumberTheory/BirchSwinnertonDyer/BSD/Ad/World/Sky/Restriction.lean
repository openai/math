module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.W
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Finite restriction and wire grading

Restriction is by two gradings: throw away low then high digits.
No transitivity asserted; restriction ignores stacking on either side outside
the source band (even more low/high digits). It also commutes with any matrix
fitting the two pairs of bands, by the cap-based equivariance for flags.
-/

open CAT Labels RS EquivLike

namespace World.Sky

variable {S : World} {I : Span}

/-! ## Restriction -/

section

variable {α β : Type} [Finite α] [Finite β] {b c d : α → Band}

lemma grade_stack (h : Split b c d) (x : S.Sky (Labels c)) (y : S.Sky (Labels d)) :
    (stack h x y).head h.equiv = x ∧ (stack h x y).tail h.equiv = y :=
  grade_of _ _ (perm_perm_symm ..)

private lemma tail_nil (x : S.Sky (Labels b)) : x.tail (split_nil b).equiv = x := by
  have h := (grade_stack (split_nil b) (S.beacon _ 0) x).2
  rwa [stack_left_nil] at h

private lemma head_nil (x : S.Sky (Labels b)) : x.head (split_nil' b).equiv = x := by
  have h := (grade_stack (split_nil' b) x (S.beacon _ 0)).1
  rwa [stack_right_nil] at h

lemma restrict_head_impl : ∀ (h : Split b c d) (x : S.Sky (Labels b)),
    x.restrict c = x.head h.equiv := by
  intro h x
  rw [restrict_eq (split_nil _) h, tail_nil]

lemma restrict_tail_impl : ∀ (h : Split b c d) (x : S.Sky (Labels b)),
    x.restrict d = x.tail h.equiv := by
  intro h x
  rw [restrict_eq h (split_nil' _), head_nil]

lemma restrict_self_impl : ∀ (x : S.Sky (Labels b)), x.restrict b = x := by
  intro x
  rw [restrict_tail_impl (split_nil _), tail_nil]

lemma restrict_stack_low (h : Split b c d) {a} (ha : a ≤ d)
    (x : S.Sky (Labels c)) (y : S.Sky (Labels d)) :
    (stack h x y).restrict a = y.restrict a := by
  obtain ⟨_,_,_,k,l⟩ := split_inner ha
  obtain ⟨_,g,n⟩ := h.assoc' k
  have e := (grade_with_head y k.equiv x (v:=stack h x y) (d:=g.equiv)
    (a:=n.equiv.symm) (b:=.refl _) (by
      unfold stack; dance
      intro u v
      obtain ⟨⟨_,_⟩,rfl⟩ := k.equiv.symm.surjective v
      rw [← g.equiv_assoc n h k, g.equiv.apply_symm_apply, k.equiv.apply_symm_apply]
      rfl)).2
  rw [restrict_eq g l, e, perm_refl, restrict_eq k l]

lemma grade_stack_high {a e f}
    (h : Split b c d) (g : Split c a e) (h' : Split b a f) (g' : Split f e d)
    (x : S.Sky (Labels c)) (y : S.Sky (Labels d)) :
    (stack h x y).head h'.equiv = x.head g.equiv ∧
    (stack h x y).tail h'.equiv = stack g' (x.tail g.equiv) y := by
  have w := grade_with_tail x g.equiv y (v:=stack h x y) (d:=h'.equiv)
    (a:=.refl _) (b:=g'.equiv.symm) (by
      unfold stack; dance
      intro u v
      obtain ⟨⟨_,_⟩,rfl⟩ := g.equiv.symm.surjective u
      rw [h.equiv_assoc g h' g', h'.equiv.apply_symm_apply, g.equiv.apply_symm_apply]
      rfl)
  rw [perm_refl] at w
  exact w

lemma restrict_stack_high (h : Split b c d) {a} (ha : a ≤ c)
    (x : S.Sky (Labels c)) (y : S.Sky (Labels d)) :
    (stack h x y).restrict a = x.restrict a := by
  obtain ⟨_,_,_,k,l⟩ := split_inner ha
  obtain ⟨_,g,n⟩ := h.assoc k
  obtain ⟨_,g',n'⟩ := n.assoc l
  rw [restrict_eq g g', (grade_stack_high h k g n ..).2,
    (grade_stack_high n l g' n' ..).1, restrict_eq k l]

lemma restrict_expand_impl : c ≤ b → b ≤ d → ∀ (I : Span) (x : S.Sky (Labels b)),
    (x.expand I d).restrict c = x.restrict c := by
  intro hc hb I x
  obtain ⟨_,_,_,g,h⟩ := split_inner hb
  rw [expand_eq I g h, restrict_stack_low g (hc.trans h.left), restrict_stack_high h hc]

lemma lipschitz_restrict_impl : c ≤ b → LipschitzWith 1 (restrict (S:=S) (b:=b) c) := by
  intro h
  obtain ⟨_,_,_,g,k⟩ := split_inner h
  rw [funext (restrict_eq (S:=S) g k)]
  simpa [Function.comp_def] using (lipschitz_head k.equiv).comp (lipschitz_tail (S:=S) g.equiv)

lemma dist_restrict_le_impl : c ≤ b → ∀ (x y : S.Sky (Labels b)),
    dist (x.restrict c) (y.restrict c) ≤ dist x y := by
  intro h x y
  simpa using (lipschitz_restrict_impl h).dist_le_mul x y

lemma caps_restrict_impl : c ≤ b → ∀ {l u : ℝ} {x : S.Sky (Labels b)}, x.Caps l u →
    (x.restrict c).Caps l u := by
  intro h _ _ x hx
  obtain ⟨_,_,_,g,k⟩ := split_inner h
  rw [restrict_eq g k]
  exact (hx.tail g.flag).head k.flag

lemma grade_pairBand {b c d : α ⊕ β → Band} (h : Split b c d)
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr))) :
    (pairBand b x y).head h.equiv =
      pairBand c (x.head (h.comp Sum.inl).equiv) (y.head (h.comp Sum.inr).equiv) ∧
    (pairBand b x y).tail h.equiv =
      pairBand d (x.tail (h.comp Sum.inl).equiv) (y.tail (h.comp Sum.inr).equiv) := by
  unfold pairBand
  apply grade_ten_of
  dance
  exact h.equiv_bundle

lemma grade_relabel (h : Split b c d)
    (e : β ≃ α) (x : S.Sky (Labels (b ∘ e))) :
    (x.perm (toEquiv (relabel e b))).head h.equiv =
      (x.head (h.comp e).equiv).perm (toEquiv (relabel e c)) ∧
    (x.perm (toEquiv (relabel e b))).tail h.equiv =
      (x.tail (h.comp e).equiv).perm (toEquiv (relabel e d)) := by
  apply grade_congr
  dance
  exact h.equiv_relabel e

lemma restrict_pairBand_impl : ∀ {b c : α ⊕ β → Band}, c ≤ b →
    ∀ (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr))),
    (pairBand b x y).restrict c = pairBand c (x.restrict _) (y.restrict _) := by
  intro b c h x y
  obtain ⟨_,_,_,g,k⟩ := split_inner h
  rw [restrict_eq g k, restrict_eq (g.comp Sum.inl) (k.comp Sum.inl),
    restrict_eq (g.comp Sum.inr) (k.comp Sum.inr), (grade_pairBand g ..).2, (grade_pairBand k ..).1]

lemma restrict_relabel_impl : c ≤ b → ∀ (e : β ≃ α) (x : S.Sky (Labels (b ∘ e))),
    (x.perm (toEquiv (relabel e b))).restrict c =
      (x.restrict (c ∘ e)).perm (toEquiv (relabel e c)) := by
  intro h e x
  obtain ⟨_,_,_,g,k⟩ := split_inner h
  rw [restrict_eq g k, restrict_eq (g.comp e) (k.comp e), (grade_relabel g ..).2,
    (grade_relabel k ..).1]

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R]
  [CompactSpace R] [ConnectedSpace R] {ι : Type} [Finite ι] [Nonempty ι]

lemma j_restrict_impl : c ≤ b → ∀ (H : Config R ι) (x : ι → S.Sky (Labels b)),
    W.j H (fun i => (x i).restrict c) ≤ W.j H x := by
  intro h H x
  obtain ⟨_,_,_,g,k⟩ := split_inner h
  simp_rw [restrict_eq g k]
  exact (le_add_of_nonneg_right (W.j_nonneg ..)).trans
    ((j_grade_le H _ k.equiv).trans
      ((le_add_of_nonneg_left (W.j_nonneg ..)).trans (j_grade_le H x g.equiv)))

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {b b' c c' : α → Band}
  {g : Matrix α α ℝ}

lemma restrict_fit_impl : c ≤ b → c' ≤ b' →
    ∀ (h : FitsBands g b b') (h' : FitsBands g c c')
      {x : S.Sky (Labels b)}, x.Capped →
    (x.perm (toEquiv h.map)).restrict c' = (x.restrict c).perm (toEquiv h'.map) := by
  rintro h h' bFit cFit x ⟨l,u,hx⟩
  obtain ⟨_,_,_,p,q⟩ := split_inner h
  obtain ⟨_,_,_,p',q'⟩ := split_inner h'
  have k := fits_inner p q p' q' bFit cFit
  have aFit := p.fits_left p' bFit k
  have dFit := q.fits_right q' k cFit
  have w := (hx.grade_perm (e:=toEquiv bFit.map) (q:=toEquiv aFit.map) (k:=toEquiv k.map)
    (p.fits_respects p' bFit aFit k)).2
  rw [p.flag_e, p'.flag_e] at w
  rw [restrict_eq p q, restrict_eq p' q', w]
  exact ((hx.tail p.flag).grade_perm (e:=toEquiv k.map) (q:=toEquiv cFit.map) (k:=toEquiv dFit.map)
    (q.fits_respects q' k cFit dFit)).1

end

variable {α β : Type} [Finite α] [Finite β] {l u : ℝ}

lemma caps_pairBand_impl : ∀ (b : α ⊕ β → Band)
    {x : S.Sky (Labels (b ∘ Sum.inl))} {y : S.Sky (Labels (b ∘ Sum.inr))},
    x.Caps l u → y.Caps l u → (pairBand b x y).Caps l u := by
  intro b _ _ hx hy
  exact (hx.ten hy).perm (bundle b)

variable {b : α → Band}

lemma caps_relabel_impl : ∀ (e : β ≃ α) (b : α → Band)
    {x : S.Sky (Labels (b ∘ e))}, x.Caps l u →
    (x.perm (toEquiv (relabel e b))).Caps l u := by
  intro e b _ hx
  exact hx.perm (relabel e b)

lemma stable_boundedBy_impl : ∀ (I : Span),
    W.Stable {x : S.Sky (Labels b) | x.BoundedBy I} := by
  intro I
  exact stable_caps ..

end World.Sky

/-! ## Grading two wire bundles -/

namespace World.Sky

variable {S : World} {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ]
  {b c : α ⊕ β → Band}

lemma gradeBand_stack {d : α ⊕ β → Band} (h : Split b c d)
    (x : S.Sky (Labels c)) (y : S.Sky (Labels d)) :
    (stack h x y).fstBand = stack (h.comp Sum.inl) x.fstBand y.fstBand ∧
    (stack h x y).sndBand = stack (h.comp Sum.inr) x.sndBand y.sndBand := by
  unfold fstBand sndBand stack
  apply grade_ten_of
  dance
  intro u v
  rfl

lemma gradeBand_beacon (t : ℝ) :
    (S.beacon (Labels b) t).fstBand = S.beacon _ t ∧
    (S.beacon (Labels b) t).sndBand = S.beacon _ t := grade_beacon ..

lemma dist_gradeBand_impl : ∀ (x y : S.Sky (Labels b)),
    dist x.fstBand y.fstBand ^ 2 + dist x.sndBand y.sndBand ^ 2 ≤ dist x y ^ 2 := by
  exact fun x y => dist_grade x y _

lemma netLen_gradeBand_impl : ∀ (x : S.Sky (Labels b)) (I : Span),
    x.fstBand.netLen I + x.sndBand.netLen I = x.netLen I := by
  intro x I
  rw [netLen, netLen, netLen, I.baseLen_sum b, sub_add_sub_comm]
  unfold fstBand sndBand
  rw [len_grade]

lemma gradeBand_expand_impl : b ≤ c → ∀ (I : Span) (x : S.Sky (Labels b)),
    (x.expand I c).fstBand = x.fstBand.expand I _ ∧
    (x.expand I c).sndBand = x.sndBand.expand I _ := by
  intro bc I x
  obtain ⟨_,_,_,g,h⟩ := split_inner bc
  rw [expand_eq I g h, expand_eq I (g.comp Sum.inl) (h.comp Sum.inl),
    expand_eq I (g.comp Sum.inr) (h.comp Sum.inr), (gradeBand_stack g ..).1,
    (gradeBand_stack g ..).2, (gradeBand_stack h ..).1, (gradeBand_stack h ..).2]
  rw [(gradeBand_beacon _).1, (gradeBand_beacon _).1,
    (gradeBand_beacon _).2, (gradeBand_beacon _).2]
  exact ⟨rfl,rfl⟩

lemma caps_gradeBand_impl : ∀ {x : S.Sky (Labels b)} {l u : ℝ}, x.Caps l u →
    x.fstBand.Caps l u ∧ x.sndBand.Caps l u := by
  exact fun hx => hx.grade (bundleFlag b)

lemma gradeBand_pairBand_impl : ∀ (b : α ⊕ β → Band)
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr))),
    (pairBand b x y).fstBand = x ∧ (pairBand b x y).sndBand = y := by
  intro b x y
  exact grade_of _ _ (perm_symm_perm ..)

lemma gradeBand_sumCongr_impl : ∀ (b : γ ⊕ δ → Band) (e : α ≃ γ) (f : β ≃ δ)
    (x : S.Sky (Labels (b ∘ e.sumCongr f))),
    let z := x.perm (toEquiv (relabel (e.sumCongr f) b))
    z.fstBand = x.fstBand.perm (toEquiv (relabel e (b ∘ Sum.inl))) ∧
    z.sndBand = x.sndBand.perm (toEquiv (relabel f (b ∘ Sum.inr))) := by
  intro b e f x
  dsimp only
  unfold fstBand sndBand
  apply grade_congr
  dance
  intro u
  obtain ⟨w,rfl⟩ := (toEquiv (relabel (e.sumCongr f) b)).symm.surjective u
  rw [Equiv.apply_symm_apply]
  rw [← Equiv.symm_apply_eq]
  rfl

lemma gradeBand_shuffle_impl : ∀ (b : (α ⊕ γ) ⊕ (β ⊕ δ) → Band),
    let e := Equiv.sumSumSumComm α β γ δ
    let a := b ∘ e
    ∀ (x : S.Sky (Labels (a ∘ Sum.inl))) (y : S.Sky (Labels (a ∘ Sum.inr))),
    let z := (pairBand a x y).perm (toEquiv (relabel e b))
    z.fstBand = pairBand (b ∘ Sum.inl) x.fstBand y.fstBand ∧
    z.sndBand = pairBand (b ∘ Sum.inr) x.sndBand y.sndBand := by
  intro b e a x y
  dsimp only
  unfold fstBand sndBand pairBand
  apply grade_ten_of
  dance
  intro u v
  rw [Equiv.symm_apply_eq, ← Equiv.eq_symm_apply]
  funext i
  rcases i with ((_ | _) | (_ | _)) <;> rfl

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R]
  [CompactSpace R] [ConnectedSpace R] {ι : Type} [Finite ι] [Nonempty ι]

lemma j_gradeBand_impl : ∀ (H : Config R ι) (x : ι → S.Sky (Labels b)),
    W.j H (fun i => (x i).fstBand) + W.j H (fun i => (x i).sndBand) ≤ W.j H x := by
  exact fun H x => j_grade_le H x _

end World.Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
