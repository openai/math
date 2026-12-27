module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ApiGL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.EnergyBase

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Pad comparator

Consistent with finite computation; controls both tails.
-/

open _root_.Matrix Matrix CAT _root_.Filter Filter Topology Labels EquivLike

section
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma Labels.run_negative_one (b : α → Band) (x : Labels b) :
    run b b (-1) x = -x := by
  rw [run,neg_mulVec,one_mulVec]
  have h := encode_add b (-decode b x) (low b x)
  rw [neg_add_cancel,encode_zero,encode_decode] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma FitsBands.diff_upper (b : α → Band) :
    FitsBands (upperMatrix (-1)) (Sum.elim b b) (Sum.elim b b) :=
  FitsBands.upper (PassBands.one b).neg

end

namespace World

variable {S : World} {I : Span}

namespace Sky

section

variable {α : Type} [Fintype α] [DecidableEq α]

private abbrev preDiff {b : α → Band} (x y : S.Sky (Labels b)) :
    S.Sky (Labels (Sum.elim b b)) :=
  (pairBand (Sum.elim b b) x y).perm (toEquiv (FitsBands.diff_upper b).map)

variable {b : α → Band} (x y : S.Sky (Labels b))

private lemma unbundle_preDiff :
    (x.preDiff y).perm (toEquiv (bundle _)).symm = (x.ten y).perm (Flag.diff _).e := by
  unfold preDiff pairBand
  dance
  intro X Y
  rw [Equiv.symm_apply_eq]
  change run (Sum.elim b b) (Sum.elim b b) (upperMatrix (-1)) (bundle (Sum.elim b b) (X,Y)) =
    bundle (Sum.elim b b) ((Flag.diff (Labels b)).e (X,Y))
  rw [run_upper, Flag.diff_e]
  change bundle (Sum.elim b b) (X + run b b (-1) Y,Y) = _
  rw [run_negative_one, sub_eq_add_neg]

private lemma fst_preDiff : (x.preDiff y).fstBand = x.low y := by
  unfold fstBand head
  rw [unbundle_preDiff]
  rfl

private lemma snd_preDiff : (x.preDiff y).sndBand = x.high y := by
  unfold sndBand tail
  rw [unbundle_preDiff]
  rfl

end

lemma compare_rate (α : Type) [Finite α] (K : ℝ) :
    ∃ K', ∀ {S : World} {I : Span} {b : α → Band}
      {x y : S.Sky (Labels b)}, x.BoundedBy I → y.BoundedBy I →
      ∀ {t : ℝ},
      (x.Cool I.lo K t → y.Cool I.lo K t →
        (x.low y).Cool I.lo K' t ∧ (x.high y).Cool I.lo K' t) ∧
      (x.Warm I.hi K t → y.Warm I.hi K t →
        (x.low y).Warm I.hi K' t ∧ (x.high y).Warm I.hi K' t) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨B,g,g'⟩ := EntryBound.both (upperMatrix (-1 : Matrix α α ℝ))
  obtain ⟨K₁,f⟩ := fit_rate (α ⊕ α) B K
  obtain ⟨K₂,h⟩ := gradeBand_rate α α K₁
  refine ⟨K₂, ?_⟩
  intro S I b x y hx hy t
  rw [← fst_preDiff, ← snd_preDiff]
  have c := f (FitsBands.diff_upper b) g g' (caps_pairBand (Sum.elim b b) hx hy)
    (t := t)
  constructor
  · intro cx cy
    exact h.1 (c.1 (cx.pairBand (Sum.elim b b) cy))
  · intro wx wy
    exact h.2 (c.2 (wx.pairBand (Sum.elim b b) wy))

end Sky

namespace Pad

section
variable {α : Type} [Finite α]
  {b : ℕ → α → Band} {X Y : ∀ n, S.Sky (Labels (b n))}
  {x y : S.Pad I α}

lemma Approx.comparePair (hx : x.Approx X) (hy : y.Approx Y) :
    (x.low y).Approx (fun n => (X n).low (Y n)) ∧
    (x.high y).Approx (fun n => (X n).high (Y n)) := by
  classical
  let := Fintype.ofFinite α
  let c n := Sum.elim (b n) (b n)
  have hz : ((x.ten y).act (upperMatrix (-1))).Approx
      (fun n => (X n).preDiff (Y n)) := by
    have h := hx.ten c hy
    exact h.act (fun n => FitsBands.diff_upper (b n)) h.wide
  rw [low_eq, high_eq]
  exact ⟨hz.head.congr (Eventually.of_forall fun _ => Sky.fst_preDiff ..),
    hz.tail.congr (Eventually.of_forall fun _ => Sky.snd_preDiff ..)⟩

lemma Approx.low (hx : x.Approx X) (hy : y.Approx Y) :
    (x.low y).Approx (fun n => (X n).low (Y n)) :=
  (hx.comparePair hy).1

lemma Approx.high (hx : x.Approx X) (hy : y.Approx Y) :
    (x.high y).Approx (fun n => (X n).high (Y n)) :=
  (hx.comparePair hy).2

lemma Rated.comparePair (hx : x.Rated X) (hy : y.Rated Y) :
    (x.low y).Rated (fun n => (X n).low (Y n)) ∧
    (x.high y).Rated (fun n => (X n).high (Y n)) := by
  classical
  let := Fintype.ofFinite α
  let c n := Sum.elim (b n) (b n)
  have hz : ((x.ten y).act (upperMatrix (-1))).Rated
      (fun n => (X n).preDiff (Y n)) := by
    have h := hx.ten c hy
    exact h.act (fun n => FitsBands.diff_upper (b n)) h.wide
  rw [low_eq, high_eq]
  exact ⟨hz.head.congr (Eventually.of_forall fun _ => Sky.fst_preDiff ..),
    hz.tail.congr (Eventually.of_forall fun _ => Sky.snd_preDiff ..)⟩

lemma Rated.low (hx : x.Rated X) (hy : y.Rated Y) :
    (x.low y).Rated (fun n => (X n).low (Y n)) :=
  (hx.comparePair hy).1

lemma Rated.high (hx : x.Rated X) (hy : y.Rated Y) :
    (x.high y).Rated (fun n => (X n).high (Y n)) :=
  (hx.comparePair hy).2

lemma Local.low (hx : x.Local) (hy : y.Local) : (x.low y).Local :=
  (hx.rated_window.low hy.rated_window).loc

lemma Local.high (hx : x.Local) (hy : y.Local) : (x.high y).Local :=
  (hx.rated_window.high hy.rated_window).loc

lemma len_compare (hx : x.Local) (hy : y.Local) :
    (x.low y).len + (x.high y).len = x.len + y.len := by
  classical
  let := Fintype.ofFinite α
  rw [low_eq, high_eq, len_grade ((hx.ten hy).act _), len_act (hx.ten hy), len_ten hx hy]
  simp

lemma dist_compare (x y x' y' : S.Pad I α) :
    dist (x.low y) (x'.low y') ^ 2 + dist (x.high y) (x'.high y') ^ 2 ≤
    dist x x' ^ 2 + dist y y' ^ 2 := by
  classical
  let := Fintype.ofFinite α
  rw [low_eq,low_eq,high_eq,high_eq]
  refine (dist_grade _ _).trans_eq ?_
  rw [dist_act, dist_sq_ten]

lemma continuous_low :
    Continuous (fun p : S.Pad I α × S.Pad I α => p.1.low p.2) := by
  classical
  let := Fintype.ofFinite α
  simp only [low_eq]
  exact lipschitz_head.continuous.comp
    ((isometry_act _).continuous.comp isTensor.continuous)

lemma continuous_high :
    Continuous (fun p : S.Pad I α × S.Pad I α => p.1.high p.2) := by
  classical
  let := Fintype.ofFinite α
  simp only [high_eq]
  exact lipschitz_tail.continuous.comp
    ((isometry_act _).continuous.comp isTensor.continuous)

open RS in
lemma j_compare {R : Type} [MetricSpace R] [Surface R] [GoodMetric R]
    [CompactSpace R] [ConnectedSpace R] {ι : Type} [Finite ι] [Nonempty ι]
    (H : Config R ι) (x y : ι → S.Pad I α) :
    W.j H (fun i => (x i).low (y i)) + W.j H (fun i => (x i).high (y i)) ≤
    W.j H x + W.j H y := by
  classical
  let := Fintype.ofFinite α
  simp only [low_eq, high_eq]
  let g := upperMatrix (-1 : Matrix α α ℝ)
  exact (j_grade H _).trans_eq (((preserves_act g).j_eq (isometry_act g) H
    (fun i => (x i).ten (y i))).trans
    (preserves_ten.j_eq (fun _ _ _ _ => dist_sq_ten ..) H x y))

variable {K t : ℝ}

lemma Cool.low_left (hx : x.Cool K t) (y : S.Pad I α) :
    (x.low y).Cool K t := by
  apply (x.approx_window.low y.approx_window).cool
  exact Eventually.of_forall fun _ => Sky.cool_low_left
    ⟨_,_,x.caps_view _⟩ ⟨_,_,y.caps_view _⟩ (hx _)

lemma Cool.low_right (hy : y.Cool K t) (x : S.Pad I α) :
    (x.low y).Cool K t := by
  apply (x.approx_window.low y.approx_window).cool
  exact Eventually.of_forall fun _ => Sky.cool_low_right
    ⟨_,_,x.caps_view _⟩ ⟨_,_,y.caps_view _⟩ (hy _)

lemma Warm.high_left (hx : x.Warm K t) (y : S.Pad I α) :
    (x.high y).Warm K t := by
  apply (x.approx_window.high y.approx_window).warm
  exact Eventually.of_forall fun _ => Sky.warm_high_left
    ⟨_,_,x.caps_view _⟩ ⟨_,_,y.caps_view _⟩ (hx _)

lemma Warm.high_right (hy : y.Warm K t) (x : S.Pad I α) :
    (x.high y).Warm K t := by
  apply (x.approx_window.high y.approx_window).warm
  exact Eventually.of_forall fun _ => Sky.warm_high_right
    ⟨_,_,x.caps_view _⟩ ⟨_,_,y.caps_view _⟩ (hy _)

end

lemma compare_rate (α : Type) [Finite α] (K : ℝ) :
    ∃ K', ∀ {S : World} {I : Span} {x y : S.Pad I α} {t},
    (x.Cool K t → y.Cool K t → (x.high y).Cool K' t) ∧
    (x.Warm K t → y.Warm K t → (x.low y).Warm K' t) := by
  obtain ⟨K',e⟩ := Sky.compare_rate α K
  refine ⟨K', ?_⟩
  intro S I x y t
  constructor
  · intro hx hy
    apply (x.approx_window.high y.approx_window).cool
    exact Eventually.of_forall fun n =>
      ((e (x.caps_view _) (y.caps_view _)).1 (hx _) (hy _)).2
  · intro hx hy
    apply (x.approx_window.low y.approx_window).warm
    exact Eventually.of_forall fun n =>
      ((e (x.caps_view _) (y.caps_view _)).2 (hx _) (hy _)).1

section
variable {α : Type} [Fintype α] [DecidableEq α]

private lemma act_compare_aux (x y : S.Pad I α) {g : Matrix α α ℝ} (hg : g.det ≠ 0) :
    ((x.act g).ten (y.act g)).diffGate =
    (x.ten y).diffGate.act (blockSum g g) := by
  have eq : upperMatrix (-1) * blockSum g g = blockSum g g * upperMatrix (-1) := by
    simp [upperMatrix, blockSum, fromBlocks_multiply]
  rw [← act_blockSum hg hg, diffGate_eq, diffGate_eq,
    ← act_mul (by simp) (by simp [hg]), ← act_mul (by simp [hg]) (by simp), eq]

lemma act_low (g : Matrix α α ℝ) (x y : S.Pad I α) :
    (x.low y).act g = (x.act g).low (y.act g) := by
  by_cases hg : g.det = 0
  · simp [act_singular hg]
  rw [low, low, act_compare_aux _ _ hg, head_act_blockSum hg hg]

lemma act_high (g : Matrix α α ℝ) (x y : S.Pad I α) :
    (x.high y).act g = (x.act g).high (y.act g) := by
  by_cases hg : g.det = 0
  · simp [act_singular hg]
  rw [high, high, act_compare_aux _ _ hg, tail_act_blockSum hg hg]

end

variable {α β : Type} [Finite α] [Finite β]

private lemma perm_compare_aux (x y : S.Pad I α) (e : α ≃ β) :
    ((x.perm e).ten (y.perm e)).diffGate =
    ((x.ten y).diffGate).perm (e.sumCongr e) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have eq : reindex e e (-1 : Matrix α α ℝ) = -1 := by
    rw [show reindex e e (-1 : Matrix α α ℝ) = -reindex e e 1 from rfl, mat_reindex_one]
  rw [diffGate_eq, diffGate_eq, ← act_reindex, reindex_upperMatrix, eq, perm_sumCongr]

lemma perm_low (e : α ≃ β) (x y : S.Pad I α) :
    (x.low y).perm e = (x.perm e).low (y.perm e) := by
  rw [low, low, perm_compare_aux, head_sumCongr]

lemma perm_high (e : α ≃ β) (x y : S.Pad I α) :
    (x.high y).perm e = (x.perm e).high (y.perm e) := by
  rw [high, high, perm_compare_aux, tail_sumCongr]

variable (x y : S.Pad I α) (u v : S.Pad I β)

private lemma ten_compare_aux :
    ((x.ten u).ten (y.ten v)).diffGate =
    ((x.ten y).diffGate.ten (u.ten v).diffGate).perm (Equiv.sumSumSumComm ..) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have e : ((x.ten y).ten (u.ten v)).perm (Equiv.sumSumSumComm ..) =
      (x.ten u).ten (y.ten v) := by
    dance <;> intro <;> rfl
  rw [diffGate_eq, diffGate_eq, diffGate_eq,
    ← act_blockSum (by simp) (by simp), ← act_reindex,
    upperMatrix_shuffle, ← neg_blockSum, blockSum_one, e]

lemma low_ten : (x.ten u).low (y.ten v) = (x.low y).ten (u.low v) := by
  rw [low, ten_compare_aux, head_shuffle]
  rfl

lemma high_ten : (x.ten u).high (y.ten v) = (x.high y).ten (u.high v) := by
  rw [high, ten_compare_aux, tail_shuffle]
  rfl

end Pad
end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
