module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Sane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Continuous

/-!
# Playing a depth matrix

Sum crossing rectangles in rank, then use tape assembly.
-/

public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite BSD.Depth BSD.SharedCat
namespace BSD.SharedCat.ERankMetric

scoped instance {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] :
    IsTopCat C where
  isAdd _ _ := inferInstance
  t2 _ _ := inferInstance
  continuous_pre f := (lipschitzWith_pre f).continuous
  continuous_post f := (lipschitzWith_post f).continuous

end BSD.SharedCat.ERankMetric

namespace BSD.P4.Sound

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LengthInf C]

open Filter Topology
open scoped ERankMetric ENNReal

variable {X Y Z : DSeq C}

/-- Small total entry rank on a crossing rectangle. -/
@[expose] def Soft (F : Mat X Y) (k l : ℤ) (ε : ℝ≥0∞) : Prop :=
  ∀ s : Finset (Y.ι × X.ι),
    (∀ p ∈ s, k ≤ X.d p.2 ∧ Y.d p.1 < l) →
    (∑ p ∈ s, erk (F p.1 p.2)) ≤ ε

structure Quiet (F : Mat X Y) : Prop where
  low (k : ℤ) (ε : ℝ≥0∞) : 0 < ε → ∃ l, Soft F k l ε
  high (l : ℤ) (ε : ℝ≥0∞) : 0 < ε → ∃ k, Soft F k l ε

lemma soft_zero {F : Mat X Y} {k l : ℤ} (ε : ℝ≥0∞)
    (h : ∀ i j, k ≤ X.d j → Y.d i < l → F i j = 0) : Soft F k l ε := by
  intro s hs
  rw [Finset.sum_eq_zero (fun p hp => by rw [h _ _ (hs p hp).1 (hs p hp).2, erk_zero])]
  exact bot_le

variable [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]

structure Plays (F : Mat X Y) (f : tape X ⟶ tape Y) : Prop where
  sane : Sane f
  entry (i j) : inPin X j ≫ f ≫ outPin Y i = F i j

attribute [reassoc] Plays.entry

section
variable [AB5OfSize.{0,0} C]
variable {F F' : Mat X Y} {f f' : tape X ⟶ tape Y}

lemma Plays.unique (p : Plays F f) (q : Plays F f') : f = f' :=
  p.sane.ext q.sane fun _ _ => by rw [p.entry, q.entry]

lemma Plays.id (X : DSeq C) : Plays (Mat.id X) (𝟙 (tape X)) where
  sane := .id X
  entry i j := by
    rw [Category.id_comp]
    by_cases h : i = j
    · subst i; simp
    · rw [pin_pin_ne _ (Ne.symm h), Mat.id_ne h]

lemma Plays.add (p : Plays F f) (q : Plays F' f') : Plays (F+F') (f+f') where
  sane := p.sane.add q.sane
  entry i j := by rw [Preadditive.add_comp, Preadditive.comp_add, p.entry, q.entry]; rfl

lemma Plays.comp {G : Mat Y Z} {H : Mat X Z} {g : tape Y ⟶ tape Z}
    (p : Plays F f) (q : Plays G g) (h : F.HasComp G H) : Plays H (f ≫ g) where
  sane := p.sane.comp q.sane
  entry i j := by
    rw [Category.assoc]
    refine p.sane.entry_of_hasSum q.sane j i _ ?_
    simpa only [p.entry, q.entry] using h i j

end

private def note (F : Mat X Y) (k l : ℤ) (p : Y.ι × X.ι) : tape X ⟶ tape Y :=
  above X k ≫ outPin X p.2 ≫ F p.1 p.2 ≫ inPin Y p.1 ≫ below Y l

variable [AB5OfSize.{0,0} C]
variable {F : Mat X Y} {a b k l : ℤ} {ε : ℝ≥0∞}

omit [LengthInf C] in
private lemma note_out (p : Y.ι × X.ι) (h : ¬ (k ≤ X.d p.2 ∧ Y.d p.1 < l)) :
    note F k l p = 0 := by
  rw [note]
  by_cases e : k ≤ X.d p.2
  · have : l ≤ Y.d p.1 := not_lt.mp fun g => h ⟨e,g⟩
    rw [pin_below, _root_.ite_eq_left this]
    simp
  · rw [above_pin_assoc, _root_.ite_eq_right e, zero_comp]

private lemma Soft.notes (h : Soft F a b ε)
    (s : Finset (Y.ι × X.ι)) (hs : ∀ p ∈ s, k ≤ X.d p.2 → Y.d p.1 < l →
      a ≤ X.d p.2 ∧ Y.d p.1 < b) :
    erk (∑ p ∈ s, note F k l p) ≤ ε := by
  let t := s.filter fun p => k ≤ X.d p.2 ∧ Y.d p.1 < l
  rw [← Finset.sum_subset (s₁ := t) (Finset.filter_subset ..) (fun p hp ht =>
    note_out p (fun e => ht (Finset.mem_filter.mpr ⟨hp,e⟩)))]
  refine (erk_sum_le ..).trans (le_trans ?_ (h t ?_))
  · apply Finset.sum_le_sum
    intro p _
    unfold note
    exact (erk_comp_le_right ..).trans ((erk_comp_le_right ..).trans (erk_comp_le_left ..))
  · intro p hp
    obtain ⟨e,g,r⟩ := Finset.mem_filter.mp hp
    exact hs p e g r

variable [SubobjectComplete C] [LengthInf.Continuous C]

private lemma Quiet.sums (q : Quiet F) (k l : ℤ) : Summable (note F k l) := by
  rw [summable_iff_vanishing]
  intro U hU
  obtain ⟨ε,hε,hU⟩ := EMetric.mem_nhds_iff.mp hU
  obtain ⟨δ,hδ,hδε⟩ := exists_between hε
  obtain ⟨b,hb⟩ := q.low k _ (ENNReal.half_pos hδ.ne')
  obtain ⟨a,ha⟩ := q.high l _ (ENNReal.half_pos hδ.ne')
  refine ⟨(window Y.toShape b l) ×ˢ (window X.toShape k a), fun s hs => hU ?_⟩
  rw [Metric.mem_eball, edist_zero_eq_erk, ← Finset.sum_filter_add_sum_filter_not s
    (fun p => a ≤ X.d p.2)]
  refine lt_of_le_of_lt ((erk_add_le ..).trans
    ((add_le_add (ha.notes _ ?_) (hb.notes _ ?_)).trans_eq (ENNReal.add_halves _))) hδε
  · intro p hp _ e
    exact ⟨(Finset.mem_filter.mp hp).2,e⟩
  · intro p hp e g
    obtain ⟨hp,n⟩ := Finset.mem_filter.mp hp
    exact ⟨e, not_le.mp (fun u => Finset.disjoint_left.mp hs hp
      (Finset.mem_product.mpr ⟨(mem_window ..).mpr ⟨u,g⟩,
        (mem_window ..).mpr ⟨e,not_le.mp n⟩⟩))⟩

private lemma Quiet.glues (q : Quiet F) :
    ∃ f : tape X ⟶ tape Y,
      ∀ k l, HasSum (note F k l) (above X k ≫ f ≫ below Y l) := by
  obtain ⟨f,h⟩ := rectangle_glue X Y (fun k l => ∑' p, note F k l p)
    (fun {k k'} e l => by
      rw [BSD.comp_tsum _ (q.sums _ _)]
      exact tsum_congr fun _ => by rw [note, above_above_assoc, sup_eq_left.mpr e, note])
    (fun {l' l} e k => by
      rw [BSD.tsum_comp (q.sums _ _)]
      exact tsum_congr fun _ => by
        simp only [note, Category.assoc, below_below, inf_eq_right.mpr e])
  exact ⟨f, fun k l => by rw [h]; exact (q.sums _ _).hasSum⟩

private lemma Quiet.player (q : Quiet F) :
    ∃ f, Plays F f ∧ ∀ k l ε, Soft F k l ε → leak f k l ≤ ε := by
  obtain ⟨f,r⟩ := q.glues
  have leak' (k l : ℤ) (ε : ℝ≥0∞) (h : Soft F k l ε) : leak f k l ≤ ε :=
    le_of_tendsto' ((continuous_erk.tendsto _).comp (r k l))
      (fun _ => h.notes _ (fun _ _ a b => ⟨a,b⟩))
  refine ⟨f,⟨⟨fun k ε e => ?_, fun l ε e => ?_⟩,?_⟩,leak'⟩
  · obtain ⟨l,h⟩ := q.low k ε e
    exact ⟨l,leak' k l ε h⟩
  · obtain ⟨k,h⟩ := q.high l ε e
    exact ⟨k,leak' k l ε h⟩
  intro i j
  have t := ((r (X.d j) (Y.d i + 1)).post (outPin Y i)).pre (inPin X j)
  simp only [note, Category.assoc, pin_above_assoc, _root_.ite_eq_left le_rfl, below_pin,
    _root_.ite_eq_right (show ¬ Y.d i + 1 ≤ Y.d i from by omega)] at t
  rw [← t.tsum_eq, tsum_eq_single (i,j)]
  · simp
  · rintro ⟨i',j'⟩ e
    by_cases h : i' = i
    · subst i'
      have : j ≠ j' := fun h => e (by rw [h])
      simp [pin_pin_ne_assoc X this]
    · simp [pin_pin_ne Y h]

lemma Quiet.exists_plays (q : Quiet F) : ∃ f, Plays F f :=
  let ⟨_,h,_⟩ := q.player; ⟨_,h⟩

lemma Plays.leak_le {f : tape X ⟶ tape Y} (p : Plays F f) (q : Quiet F)
    (h : Soft F k l ε) : leak f k l ≤ ε := by
  obtain ⟨g,r,u⟩ := q.player
  rw [p.unique r]
  exact u k l ε h

def play (F : Mat X Y) (q : Quiet F) : tape X ⟶ tape Y :=
  q.exists_plays.choose

lemma plays_play (F : Mat X Y) (q : Quiet F) : Plays F (play F q) :=
  q.exists_plays.choose_spec

lemma play_play {G : Mat Y Z} {H : Mat X Z} (q : Quiet F) (r : Quiet G)
    (s : Quiet H) (h : F.HasComp G H) :
    play F q ≫ play G r = play H s :=
  ((plays_play _ q).comp (plays_play _ r) h).unique (plays_play _ s)

end BSD.P4.Sound

end OAI.NumberTheory.BirchSwinnertonDyer
