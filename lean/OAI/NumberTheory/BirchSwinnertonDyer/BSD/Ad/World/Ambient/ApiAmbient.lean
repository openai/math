module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.ApiFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.EnergyBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Views, grades and temperature bounds in the ambient
-/

open CAT Labels RS _root_.Filter Filter Topology Set EquivLike

namespace World.Ambient

variable {S : World} {I : Span} {α β : Type} [Finite α] [Finite β]

section

variable {b c : α → Band}

private lemma view_spec (b : α → Band) :
    LipschitzWith 1 (view (S:=S) (I:=I) b) ∧
    ∀ {c}, b ≤ c → ∀ (y : S.Sky (Labels c)), (insertBand I y).view b = y.restrict b := by
  obtain ⟨p,hp,he⟩ := (S.tower I α).lift b (fun _ => Sky.restrict b)
    (fun _ le => Sky.lipschitz_restrict le)
    (fun h g => Sky.restrict_expand h g I)
  exact Classical.epsilon_spec (p := fun f : S.Ambient I α → S.Sky (Labels b) =>
    LipschitzWith 1 f ∧ ∀ {c}, b ≤ c → ∀ y : S.Sky (Labels c), f (insertBand I y) = y.restrict b)
    ⟨p,hp,fun {_} => he _⟩

lemma lipschitz_view (b : α → Band) : LipschitzWith 1 (view (S:=S) (I:=I) b) :=
  (view_spec b).1

lemma view_insertBand (le : b ≤ c) (I : Span) (x : S.Sky (Labels c)) :
    (insertBand I x).view b = x.restrict b :=
  (view_spec b).2 le x

@[fun_prop] lemma continuous_view (b : α → Band) :
    Continuous (view (S:=S) (I:=I) b) :=
  (lipschitz_view b).continuous

lemma dist_view_le (b : α → Band) (x y : S.Ambient I α) :
    dist (x.view b) (y.view b) ≤ dist x y := by
  simpa using (lipschitz_view b).dist_le_mul x y

@[simp] lemma view_insertBand_self (I : Span) (x : S.Sky (Labels b)) :
    (insertBand I x).view b = x := by
  rw [view_insertBand le_rfl, Sky.restrict_self]

lemma view_step (I : Span) (k : ℤ) (le : nil (fun _ => k) ≤ b) :
    (S.step I α k).view b = S.stepBand I b k := by
  rw [← insertBand_stepBand I k le, view_insertBand_self]

lemma tendsto_view (x : S.Ambient I α) :
    Tendsto (fun b => insertBand I (x.view b)) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨_,⟨b,y,rfl⟩,hy⟩ := dense.exists_dist_lt x (half_pos hε)
  filter_upwards [eventually_ge_atTop b] with c le
  rw [← insertBand_expand le] at hy
  have h := dist_view_le c x (insertBand I (y.expand I c))
  rw [view_insertBand_self] at h
  refine (dist_triangle _ (insertBand I (y.expand I c)) _).trans_lt ?_
  rw [dist_insertBand, dist_comm _ x]
  exact (add_lt_add (h.trans_lt hy) hy).trans_eq (add_halves ε)

lemma view_ext {x y : S.Ambient I α} (h : ∀ b, x.view b = y.view b) : x = y := by
  have t := tendsto_view x
  simp only [h] at t
  exact tendsto_nhds_unique t (tendsto_view y)

end

lemma view_conv (x : S.Ambient I α) {b : ℕ → α → Band} (h : Tendsto b atTop atTop) :
    x.Conv (fun n => x.view (b n)) :=
  ⟨h,(tendsto_view x).comp h⟩

lemma window_conv (x : S.Ambient I α) : x.Conv (fun n => x.view (window α n)) :=
  x.view_conv (tendsto_window _)

lemma Conv.restrict_lim {x : S.Ambient I α}
    {b : ℕ → α → Band} {X : ∀ n, S.Sky (Labels (b n))} (hx : x.Conv X) (c : α → Band) :
    Tendsto (fun n => (X n).restrict c) atTop (𝓝 (x.view c)) := by
  refine (((continuous_view c).tendsto x).comp hx.tends).congr' ?_
  filter_upwards [hx.wide.eventually (eventually_ge_atTop c)] with n hn using
    view_insertBand hn I _

lemma view_perm (e : α ≃ β) (b : β → Band) (x : S.Ambient I α) :
    (x.perm e).view b = (x.view (b ∘ e)).perm (toEquiv (relabel e b)) := by
  obtain ⟨X,hx⟩ := x.window_exists
  apply tendsto_nhds_unique ((hx.perm e (window β)).restrict_lim b)
  refine (((Sky.isometry_perm _).continuous.tendsto _).comp (hx.restrict_lim _)).congr' ?_
  filter_upwards [(tendsto_window β).eventually (eventually_ge_atTop b)] with n hn using
    (Sky.restrict_relabel hn e _).symm

lemma view_ten (b : α ⊕ β → Band) (x : S.Ambient I α) (y : S.Ambient I β) :
    (x.ten y).view b =
      Sky.pairBand b (x.view (b ∘ Sum.inl)) (y.view (b ∘ Sum.inr)) := by
  obtain ⟨X,hx⟩ := x.window_exists
  obtain ⟨Y,hy⟩ := y.window_exists
  apply tendsto_nhds_unique ((hx.ten (window _) hy).restrict_lim b)
  refine ((Sky.pairBand_tensor b).tendsto (hx.restrict_lim _) (hy.restrict_lim _)).congr' ?_
  filter_upwards [(tendsto_window _).eventually (eventually_ge_atTop b)] with n hn using
    (Sky.restrict_pairBand hn _ _).symm

/-! ## Grade by wire bundles -/

section

variable {b : α ⊕ β → Band}

private lemma all_lift {γ : Type} [Finite γ]
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    (g : ∀ b : γ → Band, S.Sky (Labels b) → Z)
    (hl : ∀ b, LipschitzWith 1 (g b))
    (h : ∀ {b c}, b ≤ c → ∀ x, g c (x.expand I c) = g b x) :
    ∃ f, LipschitzWith 1 f ∧ ∀ {b} x, f (insertBand I x) = g b x := by
  obtain ⟨f,hf,he⟩ := (S.tower I γ).lift (window γ 0) g (fun b _ => hl b)
    (fun _ => h)
  refine ⟨f,hf,?_⟩
  intro b x
  obtain ⟨c,hc,le⟩ := exists_ge_ge (window γ 0) b
  rw [← insertBand_expand le, ← h le]
  exact he c hc _

private lemma head_spec : LipschitzWith 1 (head (S:=S) (I:=I) (α:=α) (β:=β)) ∧
    ∀ {b : α ⊕ β → Band} (x : S.Sky (Labels b)), (insertBand I x).head = insertBand I x.fstBand := by
  refine Classical.epsilon_spec (all_lift (γ:=α ⊕ β)
    (fun _ x => insertBand I x.fstBand) ?_ ?_)
  · intro b
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_insertBand, NNReal.coe_one, one_mul]
    nlinarith [Sky.dist_gradeBand x y, dist_nonneg (x:=x) (y:=y)]
  · intro b c le x
    rw [(Sky.gradeBand_expand le I x).1]
    exact insertBand_expand (fun _ => le _) _ _

lemma lipschitz_head : LipschitzWith 1 (head (S:=S) (I:=I) (α:=α) (β:=β)) :=
  head_spec.1

lemma head_insertBand (I : Span) (x : S.Sky (Labels b)) :
    (insertBand I x).head = insertBand I x.fstBand :=
  head_spec.2 x

lemma Conv.head {x : S.Ambient I (α ⊕ β)}
    {b : ℕ → α ⊕ β → Band} {X : ∀ n, S.Sky (Labels (b n))}
    (hx : x.Conv X) : x.head.Conv (fun n => (X n).fstBand) := by
  refine ⟨tendsto_comp hx.wide _, ?_⟩
  simp only [← head_insertBand]
  exact (lipschitz_head.continuous.tendsto x).comp hx.tends

private lemma tail_spec : LipschitzWith 1 (tail (S:=S) (I:=I) (α:=α) (β:=β)) ∧
    ∀ {b : α ⊕ β → Band} (x : S.Sky (Labels b)), (insertBand I x).tail = insertBand I x.sndBand := by
  refine Classical.epsilon_spec (all_lift (γ:=α ⊕ β)
    (fun _ x => insertBand I x.sndBand) ?_ ?_)
  · intro b
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_insertBand, NNReal.coe_one, one_mul]
    nlinarith [Sky.dist_gradeBand x y, dist_nonneg (x:=x) (y:=y)]
  · intro b c le x
    rw [(Sky.gradeBand_expand le I x).2]
    exact insertBand_expand (fun _ => le _) _ _

lemma lipschitz_tail : LipschitzWith 1 (tail (S:=S) (I:=I) (α:=α) (β:=β)) :=
  tail_spec.1

lemma tail_insertBand (I : Span) (x : S.Sky (Labels b)) :
    (insertBand I x).tail = insertBand I x.sndBand :=
  tail_spec.2 x

lemma Conv.tail {x : S.Ambient I (α ⊕ β)}
    {b : ℕ → α ⊕ β → Band} {X : ∀ n, S.Sky (Labels (b n))}
    (hx : x.Conv X) : x.tail.Conv (fun n => (X n).sndBand) := by
  refine ⟨tendsto_comp hx.wide _, ?_⟩
  simp only [← tail_insertBand]
  exact (lipschitz_tail.continuous.tendsto x).comp hx.tends


end

lemma dist_grade (x y : S.Ambient I (α ⊕ β)) :
    dist x.head y.head ^ 2 + dist x.tail y.tail ^ 2 ≤ dist x y ^ 2 := by
  obtain ⟨X,hx⟩ := x.window_exists
  obtain ⟨Y,hy⟩ := y.window_exists
  exact le_of_tendsto_of_tendsto' (((hx.head.dist_lim hy.head).pow 2).add
    ((hx.tail.dist_lim hy.tail).pow 2)) ((hx.dist_lim hy).pow 2)
    (fun _ => Sky.dist_gradeBand ..)

@[simp] lemma head_ten (x : S.Ambient I α) (y : S.Ambient I β) :
    (x.ten y).head = x :=
  (x.window_conv.ten (window _) y.window_conv).head.eq x.window_conv
    (fun n => (Sky.gradeBand_pairBand (window _ n) _ _).1)

@[simp] lemma tail_ten (x : S.Ambient I α) (y : S.Ambient I β) :
    (x.ten y).tail = y :=
  (x.window_conv.ten (window _) y.window_conv).tail.eq y.window_conv
    (fun n => (Sky.gradeBand_pairBand (window _ n) _ _).2)

section

variable {γ δ : Type} [Finite γ] [Finite δ]

lemma head_sumCongr (e : α ≃ γ) (f : β ≃ δ) (x : S.Ambient I (α ⊕ β)) :
    (x.perm (e.sumCongr f)).head = x.head.perm e :=
  (x.window_conv.perm _ (window _)).head.eq (x.window_conv.head.perm _ (window _))
    (fun n => (Sky.gradeBand_sumCongr (window _ n) e f _).1)

lemma head_shuffle (x : S.Ambient I (α ⊕ β)) (y : S.Ambient I (γ ⊕ δ)) :
    ((x.ten y).perm (Equiv.sumSumSumComm ..)).head = x.head.ten y.head :=
  ((x.window_conv.ten (window _) y.window_conv).perm _ (window _)).head.eq
    (x.window_conv.head.ten (window (α ⊕ γ)) y.window_conv.head)
    (fun n => (Sky.gradeBand_shuffle (window _ n) _ _).1)

lemma tail_sumCongr (e : α ≃ γ) (f : β ≃ δ) (x : S.Ambient I (α ⊕ β)) :
    (x.perm (e.sumCongr f)).tail = x.tail.perm f :=
  (x.window_conv.perm _ (window _)).tail.eq (x.window_conv.tail.perm _ (window _))
    (fun n => (Sky.gradeBand_sumCongr (window _ n) e f _).2)

lemma tail_shuffle (x : S.Ambient I (α ⊕ β)) (y : S.Ambient I (γ ⊕ δ)) :
    ((x.ten y).perm (Equiv.sumSumSumComm ..)).tail = x.tail.ten y.tail :=
  ((x.window_conv.ten (window _) y.window_conv).perm _ (window _)).tail.eq
    (x.window_conv.tail.ten (window (β ⊕ δ)) y.window_conv.tail)
    (fun n => (Sky.gradeBand_shuffle (window _ n) _ _).2)

end

/-- Tensor-square invariant under swapping the β registers. -/
lemma split (x : S.Ambient I (α ⊕ β))
    (h : (x.ten x).perm
      (((Equiv.sumSumSumComm ..).trans
        ((Equiv.refl _).sumCongr (Equiv.sumComm ..))).trans
        (Equiv.sumSumSumComm ..)) = x.ten x) :
    x = x.head.ten x.tail := by
  let y := x.perm (Equiv.sumComm ..)
  have e : ((x.ten y).perm (Equiv.sumSumSumComm ..)) = x.ten y := by
    unfold y
    refine Eq.trans ?_ ((congrArg (perm ((Equiv.refl _).sumCongr (Equiv.sumComm ..))) h).trans ?_)
    · dance
      all_goals rintro (_|_) <;> rfl
    · rw [perm_sumCongr, perm_refl]
  have hx : x = x.head.ten y.head := by
    have := head_shuffle x y
    rw [e,head_ten] at this
    exact this
  have : x.tail = y.head := by
    nth_rw 1 [hx]
    rw [tail_ten]
  exact this ▸ hx

/-! ## Caps and rates -/

section

variable {K h : ℝ} {x : S.Ambient I α} {y : S.Ambient I β}

lemma Indoor.perm (e : α ≃ β) (hx : x.Indoor) : (x.perm e).Indoor := by
  intro b
  rw [view_perm]
  exact Sky.caps_relabel e b (hx _)

lemma Indoor.ten (hx : x.Indoor) (hy : y.Indoor) : (x.ten y).Indoor := by
  intro b
  rw [view_ten]
  exact Sky.caps_pairBand _ (hx _) (hy _)

lemma Cool.perm (e : α ≃ β) (hx : x.Cool K h) : (x.perm e).Cool K h := by
  intro b
  rw [view_perm]
  exact (hx _).relabel e b

lemma Cool.ten (hx : x.Cool K h) (hy : y.Cool K h) : (x.ten y).Cool K h := by
  intro b
  rw [view_ten]
  exact (hx _).pairBand _ (hy _)

lemma Warm.perm (e : α ≃ β) (hx : x.Warm K h) : (x.perm e).Warm K h := by
  intro b
  rw [view_perm]
  exact (hx _).relabel e b

lemma Warm.ten (hx : x.Warm K h) (hy : y.Warm K h) : (x.ten y).Warm K h := by
  intro b
  rw [view_ten]
  exact (hx _).pairBand _ (hy _)

namespace Conv

variable {b : ℕ → α → Band} {X : ∀ n, S.Sky (Labels (b n))}

lemma indoor (hx : x.Conv X) (hc : ∀ᶠ n in atTop, (X n).BoundedBy I) : x.Indoor := by
  intro c
  apply (Sky.stable_boundedBy I).closed.mem_of_tendsto (hx.restrict_lim c)
  filter_upwards [hx.wide.eventually (eventually_ge_atTop c),hc] with n le hn using
    Sky.caps_restrict le hn

lemma cool (hx : x.Conv X) (hc : ∀ᶠ n in atTop, (X n).BoundedBy I)
    (hr : ∀ᶠ n in atTop, (X n).Cool I.lo K h) : x.Cool K h := by
  intro c
  apply (Sky.cool_stable ..).closed.mem_of_tendsto (hx.restrict_lim c)
  filter_upwards [hx.wide.eventually (eventually_ge_atTop c),hc,hr] with n le hn rn using
    rn.restrict le ⟨_,_,hn⟩

lemma warm (hx : x.Conv X)
    (hr : ∀ᶠ n in atTop, (X n).Warm I.hi K h) : x.Warm K h := by
  intro c
  apply (Sky.warm_stable ..).closed.mem_of_tendsto (hx.restrict_lim c)
  filter_upwards [hx.wide.eventually (eventually_ge_atTop c),hr] with n le rn using rn.restrict le

end Conv
end

lemma Indoor.head {x : S.Ambient I (α ⊕ β)} (h : x.Indoor) : x.head.Indoor :=
  x.window_conv.head.indoor (.of_forall fun _ => (Sky.caps_gradeBand (h _)).1)

lemma Indoor.tail {x : S.Ambient I (α ⊕ β)} (h : x.Indoor) : x.tail.Indoor :=
  x.window_conv.tail.indoor (.of_forall fun _ => (Sky.caps_gradeBand (h _)).2)

/-- Uniform change of rate for grading. -/
lemma grade_rate (α β : Type) [Finite α] [Finite β] (K : ℝ) :
    ∃ K', ∀ {S : World} {I : Span} {x : S.Ambient I (α ⊕ β)} {h}, x.Indoor →
      (x.Cool K h → x.head.Cool K' h ∧ x.tail.Cool K' h) ∧
      (x.Warm K h → x.head.Warm K' h ∧ x.tail.Warm K' h) := by
  obtain ⟨K',g⟩ := Sky.gradeBand_rate α β K
  refine ⟨K',?_⟩
  intro S I x h hx
  have a := x.window_conv.head
  have b := x.window_conv.tail
  constructor
  · intro h
    refine ⟨a.cool (.of_forall fun _ => (Sky.caps_gradeBand (hx _)).1) ?_,
      b.cool (.of_forall fun _ => (Sky.caps_gradeBand (hx _)).2) ?_⟩
    · exact .of_forall fun _ => (g.1 (h _)).1
    · exact .of_forall fun _ => (g.1 (h _)).2
  · intro h
    exact ⟨a.warm (.of_forall fun _ => (g.2 (h _)).1),
      b.warm (.of_forall fun _ => (g.2 (h _)).2)⟩

private lemma stable_views (p : ∀ b : α → Band, Set (S.Sky (Labels b)))
    (hp : ∀ b, W.Stable (p b))
    (h : ∀ {x : S.Ambient I α} {X : ∀ n, S.Sky (Labels (window α n))},
      x.Conv X → (∀ n, X n ∈ p _) → ∀ b, x.view b ∈ p b) :
    W.Stable {x : S.Ambient I α | ∀ b, x.view b ∈ p b} := by
  apply W.Stable.of_solve
  · rw [_root_.Set.ofPred_forall]
    exact isClosed_iInter fun b => (hp b).closed.preimage (continuous_view b)
  · constructor
    intro t ht x y hx hy
    exact h (x.window_conv.mix y.window_conv t)
      (fun _ => (hp _).mix.mix_mem ht (hx _) (hy _))
  · intro _ _ _ _ _ _ _ _ _ H x hx z
    exact h (Conv.solve H (fun i => (x i).window_conv) z)
      (fun _ => (hp _).solve_mem H (fun i => hx i _) z)

lemma indoor_stable : W.Stable {x : S.Ambient I α | x.Indoor} :=
  stable_views _ (fun _ => Sky.stable_boundedBy I) (fun hx hX => hx.indoor (.of_forall hX))

lemma indoor_cool_stable (K h : ℝ) :
    W.Stable {x : S.Ambient I α | x.Indoor ∧ x.Cool K h} := by
  simp only [Indoor,Cool,← forall_and]
  exact stable_views _ (fun _ => (Sky.stable_boundedBy I).inter (Sky.cool_stable ..))
    fun hx hX b =>
      ⟨hx.indoor (.of_forall fun n => (hX n).1) b,
       hx.cool (.of_forall fun n => (hX n).1) (.of_forall fun n => (hX n).2) b⟩

lemma warm_stable (K h : ℝ) : W.Stable {x : S.Ambient I α | x.Warm K h} :=
  stable_views _ (fun _ => Sky.warm_stable ..) (fun hx hX => hx.warm (.of_forall hX))

/-! ## Discrete j -/

section

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R]
  [CompactSpace R] [ConnectedSpace R] {ι : Type} [Finite ι] [Nonempty ι] (H : Config R ι)

lemma j_insertBand (I : Span) {b : α → Band} (x : ι → S.Sky (Labels b)) :
    W.j H (fun i => insertBand I (x i)) = W.j H x :=
  (preserves_insertBand I).j_eq (isometry_insertBand I) H x

lemma Conv.j_lim {x : ι → S.Ambient I α} {b : ℕ → α → Band}
    {X : ι → ∀ n, S.Sky (Labels (b n))} (h : ∀ i, (x i).Conv (X i)) :
    Tendsto (fun n => W.j H (fun i => X i n)) atTop (𝓝 (W.j H x)) := by
  simp only [← j_insertBand H I]
  exact ((W.j_continuous H).tendsto _).comp (tendsto_pi_nhds.mpr fun i => (h i).tends)

lemma j_view (b : α → Band) (x : ι → S.Ambient I α) :
    W.j H (fun i => (x i).view b) ≤ W.j H x := by
  choose X hx using fun i => (x i).window_exists
  have l : Tendsto (fun n => W.j H (fun i => (X i n).restrict b)) atTop
      (𝓝 (W.j H (fun i => (x i).view b))) :=
    ((W.j_continuous H).tendsto _).comp (tendsto_pi_nhds.mpr fun i => (hx i).restrict_lim b)
  refine le_of_tendsto_of_tendsto l (Conv.j_lim H hx) ?_
  filter_upwards [(tendsto_window α).eventually (eventually_ge_atTop b)] with n hn using
    Sky.j_restrict hn H _

lemma j_grade (x : ι → S.Ambient I (α ⊕ β)) :
    W.j H (fun i => (x i).head) + W.j H (fun i => (x i).tail) ≤ W.j H x := by
  choose X hx using fun i => (x i).window_exists
  exact le_of_tendsto_of_tendsto'
    ((Conv.j_lim H (fun i => (hx i).head)).add (Conv.j_lim H (fun i => (hx i).tail)))
    (Conv.j_lim H hx) (fun n => Sky.j_gradeBand H _)

end

variable [IsEmpty α]

lemma indoor_empty (x : S.Ambient I α) : x.Indoor := by
  intro b
  refine ⟨I.le, ?_, ?_⟩
  · rw [Subsingleton.elim (x.view b) (S.beacon _ I.lo)]
    intro _ _ _ _
    rw [ten_beacon,perm_beacon]
  · rw [Subsingleton.elim (x.view b) (S.beacon _ I.hi)]
    intro _ _ _ _
    unfold Sky.Push
    rw [ten_beacon,perm_beacon]

lemma cool_empty (x : S.Ambient I α) (K h : ℝ) : x.Cool K h := by
  intro b j m
  exact (Sky.coolCost_bound (indoor_empty x b) j m).trans (by simp)

lemma warm_empty (x : S.Ambient I α) (K h : ℝ) : x.Warm K h := by
  intro b j m
  exact (Sky.warmCost_bound (indoor_empty x b) j m).trans (by simp)

end World.Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
