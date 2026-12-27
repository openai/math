module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Levels

/-!
# Rectangle tests and the clipped marginal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open SharedCat Finset Filter Topology

abbrev Line (a : ℚ) := Set.Icc 0 a

/-- Rectangular tests of product cost. Second parameter normalized by tilt weight:
a requested depth of βt written as t, with β absorbed in the rate.
The first parameter is the right-hand endpoint, through which the depth is requested.
The join of two tests is the test on the intersection rectangle. -/
structure Table (X : Type*) [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    (a : ℚ) (c r : ℝ) where
  test : Line a → ℝ → X
  nonneg : 0 ≤ c
  anti {x y s t} : x ≤ y → s ≤ t → t ≤ c → test y t ≤ test x s
  split {x y s t} : x ≤ y → s ≤ t → t ≤ c → test x s ≤ test x t ⊔ test y s
  cost (x) {t} : t ≤ c → size (⊤ : X) - size (test x t) = r * x.val * t⁺

namespace Table

variable {X Y : Type*} [CompleteLattice X] [CompleteLattice Y]
  [MetricSpace X] [MetricSpace Y] [LengthLattice X] [LengthLattice Y]
  {a : ℚ} {c r s t : ℝ} (T : Table X a c r)

lemma top (x) (h : t ≤ 0) : T.test x t = ⊤ := by
  refine le_top.eq_or_lt.resolve_right fun lt ↦ ?_
  exact (sub_pos.mpr (size_strictMono lt)).ne' (by
    rw [T.cost x (h.trans T.nonneg),posPart_eq_zero.mpr h,mul_zero])

lemma le_closed {x u} (ht : t ≤ c) (h : ∀ s < t, u ≤ T.test x s) :
    u ≤ T.test x t := by
  rw [← sup_eq_right]
  symm
  refine le_sup_right.eq_or_lt.resolve_right fun lt ↦ ?_
  have cont : Continuous (fun s : ℝ ↦ r * x.val * s⁺) := by unfold posPart; fun_prop
  refine (size_strictMono lt).not_ge (sub_le_sub_iff_left (size (⊤ : X)) |>.mp ?_)
  rw [T.cost x ht]
  apply le_of_tendsto (cont.continuousWithinAt (s := Set.Iio t) (x := t))
  filter_upwards [self_mem_nhdsWithin] with s hs
  change _ * _ * s⁺ ≤ _
  rw [← T.cost x (hs.le.trans ht)]
  exact sub_le_sub_left (size_mono (sup_le (h s hs) (T.anti le_rfl hs.le ht))) _

private lemma sub (ht : t ≤ c) (x : Line a) : t - x.val ≤ c :=
  (sub_le_self _ (Rat.cast_nonneg.mpr x.property.1)).trans ht

/-- Diagonal staircase. -/
def region (t : ℝ) :=
  if t ≤ c then ⨅ x, T.test x (t-x.val) else ⊥

lemma zero : T.region 0 = ⊤ := by
  simp only [region, _root_.ite_eq_left T.nonneg]
  exact iInf_eq_top.mpr fun x ↦ T.top x (sub_nonpos.mpr (Rat.cast_nonneg.mpr x.property.1))

lemma region_le (t : ℝ) (x) : T.region t ≤ T.test x (t-x.val) := by
  unfold region; split
  · exact iInf_le (fun x ↦ T.test x (t-x.val)) x
  · exact bot_le

/-- Marginal clipped score in breadth units. -/
def score : Score X where
  level := T.region
  left t := by
    by_cases ht : t ≤ c
    · apply le_antisymm
      · refine le_iInf₂ fun s hs ↦ ?_
        conv_rhs => rw [region, _root_.ite_eq_left (hs.le.trans ht)]
        exact le_iInf fun x ↦ (T.region_le t x).trans
          (T.anti le_rfl (sub_le_sub_right hs.le _) (sub ht x))
      · rw [region, _root_.ite_eq_left ht]
        refine le_iInf fun x ↦ T.le_closed (sub ht x) (fun s hs ↦ ?_)
        exact iInf₂_le_of_le (s+x.val) (by linarith) (by simpa using T.region_le (s+x.val) x)
    obtain ⟨y,hy,hyt⟩ := exists_between (not_le.mp ht)
    rw [region, _root_.ite_eq_right ht]
    exact (bot_unique (iInf₂_le_of_le y hyt (by simp [region,hy.not_ge]))).symm
  exhaustive := top_unique (le_iSup_of_le 0 T.zero.ge)
  separates := by
    obtain ⟨y,hy⟩ := exists_gt c
    exact bot_unique (iInf_le_of_le y (by simp [region,hy.not_ge]))

lemma level (ht : t ≤ c) :
    T.score.level t = ⨅ x, T.test x (t-x.val) :=
  _root_.ite_eq_left ht

lemma bot (ht : c < t) : T.score.level t = ⊥ := _root_.ite_eq_right ht.not_ge

lemma bounds : Score.const 0 ≤ T.score ∧ T.score ≤ Score.const c :=
  ⟨(Score.const_le_iff _).mpr T.zero,
   (Score.le_const_iff _).mpr (bot_unique (iSup₂_le fun _ h ↦ (T.bot h).le))⟩

lemma bounded : T.score.Bounded := ⟨_,_,T.bounds⟩

private def endpoint (s : Finset (Line a)) : ℝ :=
  if h : s.Nonempty then (s.max' h).val else 0

private def stair (t) (s : Finset (Line a)) :=
  s.inf (fun x ↦ T.test x (t-x.val))

/-- Charge each new horizontal interval at the requested depth. -/
private lemma step {s : Finset (Line a)} {y} (hs : ∀ x ∈ s, x < y)
    (ht : t ≤ c) :
    size (T.stair t (insert y s)) =
      size (T.stair t s) - r * (y.val - endpoint s) * (t-y.val)⁺ := by
  rw [stair,inf_insert,← stair]
  obtain rfl|h := s.eq_empty_or_nonempty
  · simp [endpoint,stair]
    linarith [T.cost y (sub ht y)]
  let x := s.max' h
  rw [endpoint,_root_.dite_eq_left h]
  have hx : x ≤ y := (hs _ (s.max'_mem h)).le
  have eq : T.test y (t-y.val) ⊔ T.stair t s = T.test x (t-y.val) := by
    refine le_antisymm (sup_le (T.anti hx le_rfl (sub ht y)) ?_) ?_
    · exact (inf_le (s.max'_mem h)).trans (T.anti le_rfl
        (sub_le_sub_left (Rat.cast_le.mpr hx) _) (sub ht x))
    rw [sup_comm]
    exact (T.split hx (sub ht y) le_rfl).trans
      (sup_le_sup_right (Finset.le_inf fun z hz ↦ T.anti (s.le_max' z hz) (sub ht z) le_rfl) _)
  have e := size_inf_add_size_sup (T.test y (t-y.val)) (T.stair t s)
  rw [eq] at e
  linarith [T.cost x (sub ht y), T.cost y (sub ht y)]

variable [CompleteSpace X]

private lemma limit (ht : t ≤ c) :
    Tendsto (fun s ↦ size (T.stair t s)) atTop (𝓝 (size (T.score.level t))) := by
  rw [T.level ht]
  exact (continuous_size.tendsto _).comp (tendsto_finset_inf _)

theorem match_law [CompleteSpace Y] (S : Table Y a c s) {d : ℝ}
    (tot : d * size (⊤ : X) = size (⊤ : Y)) (h : d*r = s) (t) :
    d * size (T.score.level t) = size (S.score.level t) := by
  rcases le_or_gt t c with ht|ht
  · refine tendsto_nhds_unique ((T.limit ht).const_mul d)
      ((S.limit ht).congr (fun u ↦ ?_))
    induction u using Finset.induction_on_max with
    | empty => simpa [stair] using tot.symm
    | insert y u hy ih => rw [T.step hy ht, S.step hy ht, ih, ← h]; ring
  · simp [T.bot ht,S.bot ht]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Table
