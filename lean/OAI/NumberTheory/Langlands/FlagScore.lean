module

public import OAI.NumberTheory.Langlands.FlagChain
public import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Finite scores on chains

Coordinates are weakly decreasing in cut order (successive subquotients).
Defined even with arbitrary coordinates, then actually scores running
max from the right.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace FlagChain

open Set Filter Topology

variable {n : ℕ}

open Classical in
/-- Last step satisfying a predicate (its right endpoint), or zero. -/
def index (p : Fin n → Prop) : Fin (n + 1) := (Finset.univ.filter p).sup Fin.succ

theorem index_le {p : Fin n → Prop} {k : Fin (n + 1)} :
    index p ≤ k ↔ ∀ i, p i → i.succ ≤ k := by
  simp [index]

theorem succ_le_index {p : Fin n → Prop} {i} (h : p i) : i.succ ≤ index p :=
  index_le.mp le_rfl i h

theorem succ_le_index_iff {p : Fin n → Prop} (hp : Antitone p) (i : Fin n) :
    i.succ ≤ index p ↔ p i := by
  refine ⟨fun h => ?_, succ_le_index⟩
  by_contra hn
  have : index p ≤ i.castSucc := index_le.mpr fun j hj =>
    show j < i from lt_of_not_ge fun hij => hn (hp hij hj)
  exact (Nat.not_succ_le_self i.val) (h.trans this)

theorem index_spec {p : Fin n → Prop} {i : Fin n} (h : index p = i.succ) : p i := by
  by_contra hn
  have : index p ≤ i.castSucc := index_le.mpr fun j hj => by
    change j < i
    have hji : j.succ ≤ i.succ := (succ_le_index hj).trans h.le
    exact lt_of_le_of_ne (Fin.succ_le_succ_iff.mp hji) (by rintro rfl; exact hn hj)
  exact (Nat.not_succ_le_self i.val) (h.ge.trans this)

theorem index_mono : Monotone (index (n := n)) :=
  fun _ _ h => index_le.mpr fun i h' => succ_le_index (h i h')

theorem index_false {p : Fin n → Prop} (h : ∀ i, ¬p i) : index p = 0 :=
  le_antisymm (index_le.mpr fun i hp => (h i hp).elim) (Fin.zero_le _)

theorem index_eq {p : Fin n → Prop} {k : Fin (n + 1)} (h : ∀ i, p i ↔ i.succ ≤ k) :
    index p = k := by
  refine le_antisymm (index_le.mpr fun i => (h i).mp) ?_
  cases k using Fin.cases with
  | zero => exact Fin.zero_le _
  | succ k => exact succ_le_index ((h k).mpr le_rfl)

theorem index_last {p : Fin n → Prop} (h : ∀ i, p i) : index p = Fin.last n :=
  index_eq fun i => iff_of_true (h i) (Fin.le_last _)

variable {L : Type*} [CompleteLattice L] (C : FlagChain L n) (s : Fin n → ℝ)

theorem cut_index (p : Fin n → Prop) :
    C.cut (index p) = ⨆ i, ⨆ (_ : p i), C.hi i := by
  refine le_antisymm ?_ (iSup₂_le fun i h => C.mono (succ_le_index h))
  generalize he : index p = k
  cases k using Fin.cases with
  | zero => rw [cut_zero]; exact bot_le
  | succ i => exact le_iSup₂_of_le i (index_spec he) le_rfl

def score : Score L where
  ge t := C.cut (index fun i => t ≤ s i)
  ge_eq t := by
    refine le_antisymm (le_iInf₂ fun _ h => C.mono (index_mono (fun _ => h.le.trans))) ?_
    have he : ∀ᶠ u in 𝓝[<] t, ∀ i, u ≤ s i → t ≤ s i := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : t ≤ s i
      · exact Eventually.of_forall fun _ _ => hi
      · exact ((eventually_gt_nhds (not_le.mp hi)).filter_mono nhdsWithin_le_nhds).mono
          fun _ h h' => (h.not_ge h').elim
    obtain ⟨u,hut,hu⟩ := ((eventually_mem_nhdsWithin (a := t) (s := Iio t)).and he).exists
    exact iInf₂_le_of_le u hut (C.mono (index_mono hu))
  iSup_ge_eq_top := by
    obtain ⟨t, ht⟩ := (finite_range s).bddBelow
    exact top_unique (le_iSup_of_le t <| by rw [index_last fun i => ht (mem_range_self i), cut_last])
  iInf_ge_eq_bot := by
    obtain ⟨u, hu⟩ := (finite_range s).bddAbove
    obtain ⟨t, ht⟩ := exists_gt u
    apply bot_unique
    exact iInf_le_of_le t (by
      rw [index_false fun i => (lt_of_le_of_lt (hu (mem_range_self i)) ht).not_ge, cut_zero])

theorem step_score : (score C s).FiniteStep :=
  (finite_range C.cut).subset (range_subset_iff.mpr fun _ => mem_range_self _)

variable [Ranked L] [CutOK L]

/-- Finite-step point with scores `s`. -/
def point : Score2 L := ⟨score C s, (step_score C s).bounded.l2⟩

theorem ge_point (t : ℝ) : (C.point s).ge t = C.cut (index fun i => t ≤ s i) := rfl

theorem gt_point (t : ℝ) : (C.point s).gt t = C.cut (index fun i => t < s i) := by
  refine le_antisymm (iSup₂_le fun u h => ?_) ?_
  · rw [ge_point]
    exact C.mono (index_mono fun _ => h.trans_le)
  · rw [cut_index]
    refine iSup₂_le fun i h => le_iSup₂_of_le (s i) h ?_
    rw [ge_point]
    exact C.mono (succ_le_index le_rfl)

theorem range_ge_point_subset : range (C.point s).ge ⊆ range C.cut :=
  range_subset_iff.mpr fun t => ⟨_, (ge_point C s t).symm⟩

theorem finiteStep_point : (C.point s).FiniteStep := step_score C s

theorem map_point (f : ℝ → ℝ) (hf : Monotone f) :
    (C.point s).map f hf = (C.point (f ∘ s)).toScore := by
  refine Score.ext_gt fun t => ?_
  rw [Score.gt_map, gt_point]
  refine le_antisymm (iSup₂_le fun u h => ?_) ?_
  · rw [ge_point]
    exact C.mono (index_mono fun _ h' => h.trans_le (hf h'))
  · rw [cut_index]
    refine iSup₂_le fun i h => le_iSup₂_of_le (s i) h ?_
    rw [ge_point]
    exact C.mono (succ_le_index le_rfl)

theorem point_const (r : ℝ) : (C.point (fun _ => r)).toScore = Score.constant r := by
  refine Score.ext (funext fun t => ?_)
  rw [ge_point, Score.ge_constant]
  split
  · rw [index_last (fun _ => by assumption), cut_last]
  · rw [index_false (fun _ => by assumption), cut_zero]

theorem point_mono : Monotone (fun s => (C.point s).toScore) := by
  intro a b h t
  rw [ge_point, ge_point]
  exact C.mono (index_mono fun i h' => h'.trans (h i))

variable {s}

theorem point_inRange {a b : ℝ} (ha : ∀ i, a ≤ s i) (hb : ∀ i, s i ≤ b) :
    (C.point s).InRange a b := by
  rw [Score.InRange, ← point_const C, ← point_const C]
  exact ⟨C.point_mono ha, C.point_mono hb⟩

theorem ge_point_hi (hs : StrictAnti s) (i : Fin n) : (C.point s).ge (s i) = C.hi i := by
  rw [ge_point, index_eq (k := i.succ) (fun j => hs.le_iff_ge.trans Fin.succ_le_succ_iff.symm)]
  rfl

theorem gt_point_lo (hs : StrictAnti s) (i : Fin n) : (C.point s).gt (s i) = C.lo i := by
  rw [gt_point, index_eq (k := i.castSucc) (fun j => hs.lt_iff_gt)]
  rfl

theorem range_ge_point (hs : StrictAnti s) : range (C.point s).ge = range C.cut := by
  refine Subset.antisymm (range_ge_point_subset C s) (range_subset_iff.mpr fun k => ?_)
  cases k using Fin.cases with
  | zero =>
    obtain ⟨u,hu⟩ := (finite_range s).bddAbove
    obtain ⟨t,ht⟩ := exists_gt u
    refine ⟨t, ?_⟩
    rw [ge_point, index_false (fun i => ((hu (mem_range_self i)).trans_lt ht).not_ge)]
  | succ i => exact ⟨_, C.ge_point_hi hs i⟩

theorem slice_point (hs : Antitone s) (i : Fin n) :
    (C.point s).slice (C.le i) = Score.constant (s i) := by
  refine Score.ext (funext fun t => ?_)
  rw [Score.ge_slice, Score.ge_constant, ge_point]
  let k := index fun j => t ≤ s j
  have h : i.succ ≤ k ↔ t ≤ s i := succ_le_index_iff (fun _ _ h h' => h'.trans (hs h)) i
  split
  next ht =>
    apply RankIcc.val_injective
    have hc : C.hi i ≤ C.cut k := C.mono (h.mpr ht)
    rw [RankIcc.val_cut, inf_eq_right.mpr hc, sup_eq_left.mpr (C.le i), RankIcc.val_top]
  next ht =>
    apply RankIcc.val_injective
    have hk : k ≤ i.castSucc := Nat.le_of_lt_succ (not_le.mp (mt h.mp ht))
    have hc : C.cut k ⊓ C.hi i ≤ C.lo i := inf_le_of_left_le (C.mono hk)
    rw [RankIcc.val_cut, sup_eq_right.mpr hc, RankIcc.val_bot]

end FlagChain

open Set

/-- Enumerate an arbitrary finite chain containing the endpoints. -/
theorem FlagChain.exists_range {L : Type*} [PartialOrder L] [BoundedOrder L]
    {s : Set L} (hf : s.Finite) (hc : IsChain (· ≤ ·) s) (hb : ⊥ ∈ s) (ht : ⊤ ∈ s) :
    ∃ (n : ℕ) (C : FlagChain L n), StrictMono C.cut ∧ range C.cut = s := by
  classical
  let := hc.lt_of_le.linearOrder
  let := hf.fintype
  have : Nonempty s := ⟨⊥,hb⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := s)).ne'
  let e := Fintype.orderIsoFinOfCardEq s hn
  let f (k : Fin (n+1)) : L := e k
  have hm : StrictMono f := fun _ _ h => e.strictMono h
  have hr : range f = s := by
    change range (Subtype.val ∘ e) = s
    rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_val]
  obtain ⟨i,hi⟩ := hr.symm.subset hb
  obtain ⟨j,hj⟩ := hr.symm.subset ht
  exact ⟨n, ⟨f, hm.monotone,
    bot_unique ((hm.monotone (Fin.zero_le i)).trans hi.le),
    top_unique (hj.ge.trans (hm.monotone (Fin.le_last j)))⟩, hm, hr⟩

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {F : Score L}

omit [Ranked L] [CutOK L] in
theorem Score.Bounded.exists_threshold (hb : F.Bounded) {x : L} (hx : ⊥ < x) :
    ∃ r : ℝ, ∀ t, x ≤ F.ge t ↔ t ≤ r := by
  obtain ⟨a,b,ha,hb⟩ := hb
  rw [← Score.ge_eq_top] at ha
  rw [← Score.gt_eq_bot] at hb
  let s := {t : ℝ | x ≤ F.ge t}
  have hn : s.Nonempty := ⟨a, show x ≤ F.ge a by rw [ha]; exact le_top⟩
  have hu : BddAbove s := by
    refine ⟨b, fun t (ht : x ≤ F.ge t) => le_of_not_gt fun h => hx.not_ge ?_⟩
    exact ht.trans ((F.ge_le_gt h).trans hb.le)
  refine ⟨sSup s, fun t => ⟨le_csSup hu, fun ht => ?_⟩⟩
  rw [F.ge_eq t]
  refine le_iInf₂ fun v hv => ?_
  obtain ⟨u,(hu : x ≤ F.ge u),hvu⟩ := exists_lt_of_lt_csSup hn (hv.trans_le ht)
  exact hu.trans (F.ge_antitone hvu.le)

theorem FlagChain.exists_point {n : ℕ} (C : FlagChain L n) (hc : StrictMono C.cut)
    (h : range F.ge ⊆ range C.cut) :
    ∃ s, Antitone s ∧ (C.point s).toScore = F ∧ (range C.cut ⊆ range F.ge → StrictAnti s) := by
  have hf : F.FiniteStep := (finite_range _).subset h
  have hpos (i : Fin n) : ⊥ < C.hi i := by
    rw [← C.cut_zero]
    exact hc (Fin.succ_pos i)
  choose s hs using fun i => hf.bounded.exists_threshold (hpos i)
  refine ⟨s, fun i j hij => (hs i _).mp ((C.hi_mono hij).trans ((hs j _).mpr le_rfl)),
    Score.ext (funext fun t => ?_), fun h' i j hij => ?_⟩
  · obtain ⟨k,hk⟩ := h (mem_range_self t)
    rw [C.ge_point, ← hk, index_eq (k := k)]
    intro i
    exact (hs i t).symm.trans (by rw [← hk]; exact hc.le_iff_le)
  · obtain ⟨t,ht⟩ := h' (mem_range_self i.succ)
    have hcij : C.hi i < C.hi j := hc (Fin.succ_lt_succ_iff.mpr hij)
    have : s j < t := lt_of_not_ge fun h => hcij.not_ge (((hs j t).mpr h).trans ht.le)
    exact this.trans_le ((hs i t).mp ht.ge)

theorem Score.FiniteStep.exists_point (h : F.FiniteStep) :
    ∃ (n : ℕ) (C : FlagChain L n) (s : Fin n → ℝ),
      StrictMono C.cut ∧ StrictAnti s ∧ (C.point s).toScore = F ∧ range C.cut = range F.ge := by
  obtain ⟨a,b,ha,hb⟩ := h.bounded
  rw [← Score.ge_eq_top] at ha
  rw [← Score.gt_eq_bot] at hb
  obtain ⟨t,ht⟩ := exists_gt b
  obtain ⟨n,C,hc,hr⟩ := FlagChain.exists_range h F.ge_antitone.isChain_range
    ⟨t,bot_unique ((F.ge_le_gt ht).trans hb.le)⟩ ⟨a,ha⟩
  obtain ⟨s,_,hs,hm⟩ := C.exists_point hc hr.symm.subset
  exact ⟨n,C,s,hc,hm hr.subset,hs,hr⟩

end OAI.NumberTheory.Langlands
