module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.LawBase.LawBase

/-!
# Events on a pair grid

Finite staircase calculus, extended by length continuity and almost-everywhere
convergence. This relates events built from upper tests on two scores (no complements)
to points of the length lattice, preserving length and lattice operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
open SharedCat MeasureTheory Set Filter Topology

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {f g : Score L}

namespace Stair

variable (f g)

def corner (a : ℝ × ℝ) := f.level a.1 ⊓ g.level a.2
def cut (e : Finset (ℝ × ℝ)) := e.sup (corner f g)
def zone (e : Finset (ℝ × ℝ)) := ⋃ a ∈ e, Ici a

omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma corner_anti : Antitone (corner f g) :=
  fun _ _ h => inf_le_inf (f.antitone h.1) (g.antitone h.2)

lemma corner_measure (a) : (f.pair g).real (Ici a) = size (corner f g a) :=
  LawBase.pair_rect f g a.1 a.2

lemma measurable_zone (e) : MeasurableSet (zone e) :=
  MeasurableSet.biUnion (Finset.countable_toSet e) (fun _ _ => measurableSet_Ici)

/-- Insert from left to right: a new corner cuts the existing staircase just
as it cuts one old corner of minimal second coordinate. -/
lemma corner_cut (a) (e) (h : ∀ c ∈ e, c.1 ≤ a.1) :
    (f.pair g).real (Ici a ∩ zone e) = size (corner f g a ⊓ cut f g e) := by
  rcases e.eq_empty_or_nonempty with rfl|he
  · simp [zone,cut]
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image e Prod.snd he
  have hI : Ici a ∩ zone e = Ici (a ⊔ b) := by
    ext x
    rw [mem_inter_iff,mem_Ici,zone,mem_iUnion₂,mem_Ici,sup_le_iff]
    constructor
    · rintro ⟨ha,c,hc,hx⟩
      exact ⟨ha,(h b hb).trans ha.1, (hmin c hc).trans hx.2⟩
    · exact fun ⟨ha,hx⟩ => ⟨ha,b,hb,hx⟩
  have hlow : cut f g e ≤ g.level b.2 :=
    Finset.sup_le fun c hc => le_trans inf_le_right (g.antitone (hmin c hc))
  rw [hI,corner_measure]
  congr 1

  apply le_antisymm
  · exact le_inf (corner_anti f g le_sup_left) ((corner_anti f g le_sup_right).trans
      (Finset.le_sup hb))
  · change _ ≤ f.level (a.1 ⊔ b.1) ⊓ g.level (a.2 ⊔ b.2)
    rw [sup_eq_left.mpr (h b hb)]
    refine le_inf (le_trans inf_le_left inf_le_left) ?_
    rcases le_total b.2 a.2 with hab|hab
    · rw [sup_eq_left.mpr hab]
      exact le_trans inf_le_left inf_le_right
    · rw [sup_eq_right.mpr hab]
      exact le_trans inf_le_right hlow

lemma measure (e) : (f.pair g).real (zone e) = size (cut f g e) := by
  induction e using Finset.induction_on_max_value (Prod.fst : ℝ × ℝ → ℝ) with
  | empty => simp [zone,cut]
  | insert a e _ h ih =>
    have hμ := measureReal_union_add_inter (μ := f.pair g) (s := Ici a) (measurable_zone e)
    rw [corner_cut f g _ _ h,corner_measure,ih] at hμ
    rw [show zone (insert a e) = Ici a ∪ zone e by simp [zone],cut,Finset.sup_insert]
    change _ = size (corner f g a ⊔ cut f g e)
    linarith [size_inf_add_size_sup (corner f g a) (cut f g e)]

lemma zone_union (e d) : zone (e ∪ d) = zone e ∪ zone d := by
  ext; simp [zone,or_and_right,exists_or]

omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma cut_union (e d) : cut f g (e ∪ d) = cut f g e ⊔ cut f g d := Finset.sup_union

lemma inter_measure (e d) :
    (f.pair g).real (zone e ∩ zone d) = size (cut f g e ⊓ cut f g d) := by
  have h := measureReal_union_add_inter (μ := f.pair g) (s := zone e) (measurable_zone d)
  rw [← zone_union,measure,measure,measure,cut_union] at h
  linarith [size_inf_add_size_sup (cut f g e) (cut f g d)]

lemma zone_meet (e d) :
    zone (Finset.image₂ (· ⊔ ·) e d) = zone e ∩ zone d := by
  ext x
  simp only [zone,mem_iUnion,Finset.mem_image₂,mem_inter_iff,mem_Ici]
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,h⟩
    exact ⟨⟨a,ha,le_trans le_sup_left h⟩,⟨b,hb,le_trans le_sup_right h⟩⟩
  · rintro ⟨⟨a,ha,h⟩,⟨b,hb,h'⟩⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,sup_le h h'⟩

lemma cut_meet (e d) :
    cut f g (Finset.image₂ (· ⊔ ·) e d) = cut f g e ⊓ cut f g d := by
  apply eq_of_le_of_size_eq
  · apply Finset.sup_le
    intro c hc
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hc
    exact le_inf ((corner_anti f g le_sup_left).trans (Finset.le_sup ha))
      ((corner_anti f g le_sup_right).trans (Finset.le_sup hb))
  · rw [← measure,zone_meet,inter_measure]

end Stair

/-- Score grid event: the upper-set `σ`-lattice generated in `L`, with its representation
(modulo the pair law) on `ℝ²`. -/
inductive Event (f g : Score L) : L → Set (ℝ × ℝ) → Prop
  | stair (e) : Event f g (Stair.cut f g e) (Stair.zone e)
  | congr {x} {s t : Set (ℝ × ℝ)} : Event f g x s → s =ᵐ[f.pair g] t → Event f g x t
  | inc {x : ℕ → L} {s} : Monotone x → Monotone s → (∀ i, Event f g (x i) (s i)) →
      Event f g (⨆ i, x i) (⋃ i, s i)
  | dec {x : ℕ → L} {s} : Antitone x → Antitone s → (∀ i, Event f g (x i) (s i)) →
      Event f g (⨅ i, x i) (⋂ i, s i)

namespace Event

variable {x y : L} {s t : Set (ℝ × ℝ)}

omit [CompleteSpace L] in
lemma nullMeasurableSet (h : Event f g x s) : NullMeasurableSet s (f.pair g) := by
  induction h with
  | stair e => exact (Stair.measurable_zone _).nullMeasurableSet
  | congr _ h ih => exact ih.congr h
  | inc _ _ _ ih => exact NullMeasurableSet.iUnion ih
  | dec _ _ _ ih => exact NullMeasurableSet.iInter ih

lemma measure (h : Event f g x s) : (f.pair g).real s = size x := by
  induction h with
  | stair e => exact Stair.measure ..
  | congr _ h ih => exact (measureReal_congr h).symm.trans ih
  | inc hx hs _ ih =>
    exact tendsto_nhds_unique_of_frequently_eq
      ((ENNReal.tendsto_toReal (measure_ne_top (f.pair g) _)).comp
        (tendsto_measure_iUnion_atTop hs))
      ((continuous_size.tendsto _).comp (tendsto_atTop_iSup hx))
      (Eventually.of_forall ih).frequently
  | dec hx hs h ih =>
    exact tendsto_nhds_unique_of_frequently_eq
      ((ENNReal.tendsto_toReal (measure_ne_top (f.pair g) _)).comp
        (tendsto_measure_iInter_atTop (fun i => (h i).nullMeasurableSet) hs
          ⟨0, measure_ne_top _ _⟩))
      ((continuous_size.tendsto _).comp (tendsto_atTop_iInf hx))
      (Eventually.of_forall ih).frequently

private lemma union_aux
    (h : ∀ e, Event f g (x ⊔ Stair.cut f g e) (s ∪ Stair.zone e))
    (hy : Event f g y t) : Event f g (x ⊔ y) (s ∪ t) := by
  induction hy with
  | stair e => exact h _
  | congr _ h ih => exact ih.congr (EventuallyEqSet.rfl.union h)
  | inc hy ht _ ih =>
    rw [sup_iSup,union_iUnion]
    exact .inc (monotone_const.sup hy) (monotone_const.sup ht) ih
  | dec hy ht _ ih =>
    rw [LengthLattice.sup_iInf _ hy.directed_ge,union_iInter]
    exact .dec (antitone_const.sup hy) (antitone_const.sup ht) ih

private lemma inter_aux
    (h : ∀ e, Event f g (x ⊓ Stair.cut f g e) (s ∩ Stair.zone e))
    (hy : Event f g y t) : Event f g (x ⊓ y) (s ∩ t) := by
  induction hy with
  | stair e => exact h _
  | congr _ h ih => exact ih.congr (EventuallyEqSet.rfl.inter h)
  | inc hy ht _ ih =>
    rw [LengthLattice.inf_iSup _ hy.directed_le,inter_iUnion]
    exact .inc (monotone_const.inf hy) (monotone_const.inf ht) ih
  | dec hy ht _ ih =>
    rw [inf_iInf,inter_iInter]
    exact .dec (antitone_const.inf hy) (antitone_const.inf ht) ih

lemma union (hx : Event f g x s) (hy : Event f g y t) :
    Event f g (x ⊔ y) (s ∪ t) := by
  refine union_aux (fun e => ?_) hy
  rw [sup_comm, union_comm]
  refine union_aux (fun d => ?_) hx
  rw [← Stair.cut_union, ← Stair.zone_union]
  exact .stair _

lemma inter (hx : Event f g x s) (hy : Event f g y t) :
    Event f g (x ⊓ y) (s ∩ t) := by
  refine inter_aux (fun e => ?_) hy
  rw [inf_comm, inter_comm]
  refine inter_aux (fun d => ?_) hx
  rw [← Stair.cut_meet, ← Stair.zone_meet]
  exact .stair _

lemma measure_sdiff (hx : Event f g x s) (hy : Event f g y t) :
    (f.pair g).real (s \ t) = dirDist x y := by
  rw [dirDist_eq_size_sup_sub, ← (hx.union hy).measure, ← hy.measure]
  simp only [Measure.real]
  rw [show s \ t = (s ∪ t) \ t by ext; simp,
    MeasureTheory.measure_sdiff subset_union_right hy.nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono subset_union_right) (measure_ne_top _ _)]

lemma le_iff (hx : Event f g x s) (hy : Event f g y t) :
    x ≤ y ↔ s ≤ᵐ[f.pair g] t := by
  rw [ae_le_set, ← measureReal_eq_zero_iff, hx.measure_sdiff hy, dirDist_eq_zero]

lemma eq_iff (hx : Event f g x s) (hy : Event f g y t) :
    x = y ↔ s =ᵐ[f.pair g] t := by
  rw [le_antisymm_iff, hx.le_iff hy, hy.le_iff hx]
  exact ⟨fun h => h.1.antisymm h.2, fun h => ⟨h.le,h.ge⟩⟩

private lemma countable_aux {A B : Type*} [CompleteLattice A] [CompleteLattice B]
    (R : A → B → Prop) (hbot : R ⊥ ⊥)
    (hop : ∀ {x y s t}, R x s → R y t → R (x ⊔ y) (s ⊔ t))
    (hlim : ∀ {x : ℕ → A} {s : ℕ → B}, Monotone x → Monotone s →
      (∀ i, R (x i) (s i)) → R (⨆ i, x i) (⨆ i, s i))
    {ι : Sort*} [Countable ι] {x : ι → A} {s : ι → B} (h : ∀ i, R (x i) (s i)) :
    R (⨆ i, x i) (⨆ i, s i) := by
  cases isEmpty_or_nonempty ι with
  | inl hempty => rw [iSup_of_empty, iSup_of_empty]; exact hbot
  | inr =>
    obtain ⟨e,he⟩ := exists_surjective_nat ι
    rw [← he.iSup_comp x, ← he.iSup_comp s, ← iSup_partialSups_eq,
      ← iSup_partialSups_eq (fun n => s (e n))]
    refine hlim (partialSups_monotone _) (partialSups_monotone _) (fun n => ?_)
    induction n with
    | zero => rw [partialSups_zero,partialSups_zero]; exact h _
    | succ n ih =>
      rw [← Order.succ_eq_add_one,partialSups_succ,partialSups_succ]
      exact hop ih (h _)

omit [CompleteSpace L] in
lemma empty : Event f g ⊥ ∅ := by
  simpa [Stair.cut,Stair.zone] using Event.stair (f := f) (g := g) ∅

lemma iUnion {ι : Sort*} [Countable ι] {x : ι → L} {s : ι → Set (ℝ × ℝ)}
    (h : ∀ i, Event f g (x i) (s i)) :
    Event f g (⨆ i, x i) (⋃ i, s i) :=
  countable_aux (Event f g) empty union inc h

omit [CompleteSpace L] in
lemma corner (a b : ℝ) : Event f g (f.level a ⊓ g.level b) (Ici (a,b)) := by
  simpa [Stair.cut,Stair.zone,Stair.corner] using Event.stair (f := f) (g := g) {(a,b)}

omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
private lemma exhaust (f : Score L) : ⨆ r : ℚ, f.level r = ⊤ := by
  apply top_unique
  rw [← f.exhaustive]
  refine iSup_le (fun a => ?_)
  obtain ⟨r,hr⟩ := exists_rat_lt a
  exact le_iSup_of_le r (f.antitone hr.le)

omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
private lemma directed_exhaust (f : Score L) :
    Directed (· ≤ ·) (fun r : ℚ => f.level r) := by
  intro r s
  refine ⟨min r s,f.antitone ?_,f.antitone ?_⟩ <;> exact_mod_cast (by simp)

lemma fst (a) : Event f g (f.level a) {z | a ≤ z.1} := by
  have h := iUnion (fun r : ℚ => corner (f := f) (g := g) a r)
  rw [← LengthLattice.inf_iSup _ (directed_exhaust g),exhaust,inf_eq_left.mpr le_top] at h
  convert h using 1
  ext z
  obtain ⟨r,hr⟩ := exists_rat_lt z.2
  rw [_root_.Set.mem_ofPred,mem_iUnion]
  exact ⟨fun h => ⟨r,h,hr.le⟩, fun ⟨_,h⟩ => h.1⟩

lemma snd (b) : Event f g (g.level b) {z | b ≤ z.2} := by
  have h := iUnion (fun r : ℚ => corner (f := f) (g := g) r b)
  simp_rw [inf_comm _ (g.level b)] at h
  rw [← LengthLattice.inf_iSup _ (directed_exhaust f),exhaust,inf_eq_left.mpr le_top] at h
  convert h using 1
  ext z
  obtain ⟨r,hr⟩ := exists_rat_lt z.1
  rw [_root_.Set.mem_ofPred,mem_iUnion]
  exact ⟨fun h => ⟨r,hr.le,h⟩, fun ⟨_,h⟩ => h.2⟩

lemma univ : Event f g ⊤ univ := by
  have h := iUnion (fun r : ℚ => fst (f := f) (g := g) r)
  rw [exhaust] at h
  convert h using 1
  symm
  apply eq_univ_of_forall
  intro z
  obtain ⟨r,hr⟩ := exists_rat_lt z.1
  exact mem_iUnion.mpr ⟨r,hr.le⟩

lemma iInter {ι : Sort*} [Countable ι] {x : ι → L} {s : ι → Set (ℝ × ℝ)}
    (h : ∀ i, Event f g (x i) (s i)) :
    Event f g (⨅ i, x i) (⋂ i, s i) :=
  countable_aux (A := Lᵒᵈ) (B := (Set (ℝ × ℝ))ᵒᵈ) (fun x s => Event f g x.ofDual s.ofDual) univ inter dec h

lemma exists_compact (f g : Score L) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ x, Event f g x {z | ∃ w ∈ K, w ≤ z} := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨_,by simpa using Event.empty (f := f) (g := g)⟩
  let C (q : ℚ × ℚ) := {z : ℝ × ℝ | q.1 ≤ z.1} ∪ {z | q.2 ≤ z.2}
  have hc (q) : Event f g (f.level q.1 ⊔ g.level q.2) (C q) :=
    union (fst _) (snd _)
  have hh := iInter (fun q : {q // K ⊆ C q} => hc q.val)
  refine ⟨_, hh.congr (EventuallyEqSet.of_eq ?_)⟩
  symm
  apply Set.ext; intro z
  rw [_root_.Set.mem_ofPred,mem_iInter]
  constructor
  · rintro ⟨w,hw,hwz⟩ ⟨q,hq⟩
    exact (hq hw).imp (·.trans hwz.1) (·.trans hwz.2)
  · intro hz
    let m (w : ℝ × ℝ) := max (w.1 - z.1) (w.2 - z.2)
    obtain ⟨w,hw,hmin⟩ := hK.exists_isMinOn hne (f := m) (by fun_prop)
    by_cases h : m w ≤ 0
    · exact ⟨w,hw,by simpa [Prod.le_def,m] using h⟩
    push Not at h
    obtain ⟨a,a₁,a₂⟩ := exists_rat_btwn (show z.1 < z.1 + m w by linarith)
    obtain ⟨b,b₁,b₂⟩ := exists_rat_btwn (show z.2 < z.2 + m w by linarith)

    have hq : K ⊆ C (a,b) := by
      intro v hv
      change (a:ℝ) ≤ v.1 ∨ (b:ℝ) ≤ v.2
      rcases le_max_iff.mp (show m w ≤ max _ _ from hmin hv) with h|h
      · left; linarith
      · right; linarith
    exact False.elim ((hz ⟨(a,b),hq⟩).elim (not_le.mpr a₁) (not_le.mpr b₁))

lemma exists_of_upper (hm : NullMeasurableSet s (f.pair g)) (hu : IsUpperSet s) :
    ∃ x, Event f g x s := by
  obtain ⟨t,ht,hmt,he⟩ := hm.exists_measurable_subset_ae_eq
  obtain ⟨ε,-,hp,hl⟩ := exists_seq_strictAnti_tendsto' (show (0 : ENNReal) < 1 by simp)
  choose K hK hc hμ using (fun n => hmt.exists_isCompact_sdiff_lt
    (measure_ne_top (f.pair g) _) (hp n).1.ne')
  let U n := {z | ∃ w ∈ K n, w ≤ z}
  have hu' : (⋃ n, U n) =ᵐ[f.pair g] s := by
    refine EventuallySubset.antisymm ?_ (he.superset.trans ?_)
    · apply Eventually.of_forall
      intro z hz
      obtain ⟨n,w,hw,hle⟩ := mem_iUnion.mp hz
      exact hu hle (ht (hK n hw))
    · rw [ae_le_set]
      apply nonpos_iff_eq_zero.mp
      refine ge_of_tendsto' hl (fun n => le_trans (measure_mono ?_) (hμ n).le)
      exact fun z hz => ⟨hz.1,fun hk => hz.2 (mem_iUnion.mpr ⟨n,z,hk,le_rfl⟩)⟩
  choose x hx using (fun n => exists_compact f g (hc n))
  exact ⟨_,(iUnion hx).congr hu'⟩

end Event
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
