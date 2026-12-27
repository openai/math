module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.State
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.AR.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Pairing

/-!
# Restricting positive-combination models

If all positive-combination marginal laws match (with exponential
moments), pair laws match by analyticity. Across one level split,
this gives the correct graded marginal laws. The grade of a sum then
equals the sum of grades by a one-sided inequality and equality of
traces. Thus positive-combination models propagate down the split
tree.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score

open SharedCat MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two-score joint law from nonnegative projections. -/
theorem pair_of_combo (f g : Score L) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    (he : ∀ t : ℝ, Integrable (fun x => Real.exp (t * x.1)) ν)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (f.scale a + g.scale b).law =
      ν.map (fun x => a * x.1 + b * x.2)) :
    f.pair g = ν := by
  have e : f.law = ν.map Prod.fst := by simpa using h 1 0 zero_le_one le_rfl
  refine H2.AR.planar_ext (fun t => ?_) he (fun a b ha hb => ?_)
  · change Integrable ((fun x => Real.exp (t * x)) ∘ Prod.fst) _
    rw [← integrable_map_measure (by fun_prop) (by fun_prop), pair_fst, e,
      integrable_map_measure (by fun_prop) (by fun_prop)]
    exact he t
  · rw [← h a b ha hb, law_add]
    rw [pair_scale _ _ ha, ← pair_swap (g.scale b) f, pair_scale _ _ hb, ← pair_swap f g]
    rw [Measure.map_map, Measure.map_map, Measure.map_map, Measure.map_map]
    all_goals first | rfl | fun_prop

/-- A positive-combination model. In applications the relation is
generated additively and homogeneously by a family of pairs. -/
structure Models (R : Score L → (Ω → ℝ) → Prop) (μ : Measure Ω) : Prop where
  zero : R 0 0
  add {f g X Y} : R f X → R g Y → R (f + g) (X + Y)
  scale {f X} : R f X → ∀ a : ℝ, 0 ≤ a → R (f.scale a) (a • X)
  ae {f X} : R f X → AEMeasurable X μ
  exp {f X} : R f X → ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ
  law {f X} : R f X → f.law = μ.map X

namespace Models
variable {R : Score L → (Ω → ℝ) → Prop} {μ : Measure Ω}
variable {f g : Score L} {X Y : Ω → ℝ}

theorem integrable (H : Models R μ) (hf : R f X) : Integrable X μ := by
  refine ((H.exp hf 1).add (H.exp hf (-1))).mono' (H.ae hf).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  simp only [Pi.add_apply,Real.norm_eq_abs,one_mul,neg_mul]
  exact abs_le.mpr ⟨by linarith [Real.exp_pos (X ω), Real.add_one_le_exp (-X ω)],
    by linarith [Real.exp_pos (-X ω), Real.add_one_le_exp (X ω)]⟩

theorem l1 (H : Models R μ) (hf : R f X) : f.L1 := by
  rw [L1,H.law hf,integrable_map_measure (by fun_prop) (H.ae hf)]
  exact H.integrable hf

private structure Valid (R : Score L → (Ω → ℝ) → Prop)
    (a b : L) [Fact (a ≤ b)] (ν : Measure Ω) : Prop where
  law {f : _} {X : _} : open scoped Classical in
    R f X → (f.grade a b).law =
      if h : AEMeasurable X ν then Measure.mapₗ (h.mk X) ν else 0
  add {f g : _} {X Y : _} : R f X → R g Y →
    (f+g).grade a b = f.grade a b + g.grade a b

variable {a b c : L} [hab : Fact (a ≤ b)]

/-- Below the measure of a model, every represented function is a.e. measurable.
Its graded law can therefore be read as an ordinary pushforward. -/
private theorem law_eq {ν : Measure Ω} (d : Valid R a b ν) (H : Models R μ)
    (h : ν ≤ μ) (hf : R f X) : (f.grade a b).law = ν.map X := by
  have hm := (H.ae hf).mono_measure h
  rw [d.law hf, dite_eq_left hm, Measure.mapₗ_mk_apply_of_aemeasurable hm]

private theorem root (H : Models R μ) [Fact ((⊥ : L) ≤ ⊤)] :
    Valid R ⊥ ⊤ μ where
  law {f X} h := by
    rw [dite_eq_left (H.ae h), Measure.mapₗ_mk_apply_of_aemeasurable (H.ae h)]
    simpa [H.law h] using f.law_grade ⊥ ⊤
  add _ _ := map_add_of _ _ _ _
    (fun x y => by ext; simp) (fun x y => by ext; simp)

private theorem pair_grade {ν : Measure Ω} [IsFiniteMeasure ν]
    (H : Models R μ) (d : Valid R a b ν) (h : ν ≤ μ)
    (hf : R f X) (hg : R g Y) :
    (f.grade a b).pair (g.grade a b) = ν.map (fun ω => (X ω,Y ω)) := by
  have hm := ((H.ae hf).prodMk (H.ae hg)).mono_measure h
  refine pair_of_combo _ _ _ (fun t => ?_) (fun t s ht hs => ?_)
  · rw [integrable_map_measure (by fun_prop) hm]
    exact (H.exp hf t).mono_measure h
  · have e := d.add (H.scale hf t ht) (H.scale hg s hs)
    have k (u : Score L) (r) : (u.scale r).grade a b = (u.grade a b).scale r :=
      map_scale ..
    rw [k,k] at e
    rw [← e,law_eq d H h (H.add (H.scale hf t ht) (H.scale hg s hs)),
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm]
    rfl

section Refine

variable [Fact (a ≤ c)] [Fact (c ≤ b)]

private theorem lo (f : Score L) (t : ℝ) :
    ↑((f.grade a c).level t) = (↑((f.grade a b).level t) : L) ⊓ c := by
  have hac : a ≤ c := Fact.out
  have hcb : c ≤ b := Fact.out
  simp only [level_grade,coe_gradeMap]
  rw [sup_comm _ a,sup_comm (_ ⊓ b) a, sup_inf_assoc_of_le _ hac, inf_assoc,
    inf_eq_right.mpr hcb]

private theorem hi (f : Score L) (t : ℝ) :
    ↑((f.grade c b).level t) = (↑((f.grade a b).level t) : L) ⊔ c := by
  have hac : a ≤ c := Fact.out
  simp [sup_assoc,hac]

private theorem lo_add
    (e : (f+g).grade a b = f.grade a b + g.grade a b) :
    f.grade a c + g.grade a c ≤ (f+g).grade a c := by
  rw [add_le_iff']
  intro x y
  change ((_:Icc a c) : L) ≤ _
  rw [Icc.coe_inf, lo (b:=b) (c:=c), lo (b:=b) (c:=c), lo (b:=b) (c:=c), e]
  refine le_inf ?_ (inf_le_left.trans inf_le_right)
  refine le_trans (inf_le_inf inf_le_left inf_le_left) ?_
  rw [← Icc.coe_inf]
  change (_ : Icc a b) ≤ (_ : Icc a b)
  exact inf_le_level_add le_rfl

private theorem hi_add
    (e : (f+g).grade a b = f.grade a b + g.grade a b) :
    (f+g).grade c b ≤ f.grade c b + g.grade c b := by
  rw [le_add_iff']
  intro x y
  change ((_:Icc c b) : L) ≤ _
  simp only [Icc.coe_sup,hi (a:=a) (c:=c),e]
  refine sup_le ?_ (le_sup_right.trans le_sup_left)
  refine le_trans ?_ (sup_le_sup le_sup_left le_sup_left)
  rw [← Icc.coe_sup]
  change (_ : Icc a b) ≤ (_ : Icc a b)
  exact level_add_le_sup le_rfl

private theorem laws_add (f : Score L) :
    (f.grade a c).law + (f.grade c b).law = (f.grade a b).law := by
  apply (Measure.add_left_inj (f.restrict a).law _ _).mp
  rw [law_grade, add_right_comm,law_grade,add_comm,law_grade]

end Refine

private theorem valid_of_law {ν : Measure Ω}
    (H : Models R μ) (h : ν ≤ μ)
    (hl : ∀ {f : _} {X : _}, R f X → (f.grade a b).law = ν.map X)
    (hc : ∀ {f g : _} {X Y : _}, R f X → R g Y →
      f.grade a b + g.grade a b ≤ (f+g).grade a b ∨
      (f+g).grade a b ≤ f.grade a b + g.grade a b) :
    Valid R a b ν := by
  have tr {f X} (hf : R f X) : (f.grade a b).trace = ∫ ω, X ω ∂ν := by
    rw [trace,hl hf,integral_map ((H.ae hf).mono_measure h) (by fun_prop)]
  constructor
  · intro f X hf
    have hm := (H.ae hf).mono_measure h
    rw [dite_eq_left hm, Measure.mapₗ_mk_apply_of_aemeasurable hm]
    exact hl hf
  intro f g X Y hf hg
  have lf := (H.l1 hf).grade a b
  have lg := (H.l1 hg).grade a b
  have l := (H.l1 (H.add hf hg)).grade a b
  have eq : ((f+g).grade a b).trace = (f.grade a b + g.grade a b).trace := by
    rw [trace_add lf lg,tr hf,tr hg,tr (H.add hf hg)]
    exact integral_add ((H.integrable hf).mono_measure h) ((H.integrable hg).mono_measure h)
  rcases hc hf hg with c|c
  · exact (eq_of_le_of_trace (lf.add lg) l c eq.le).symm
  · exact eq_of_le_of_trace l (lf.add lg) c eq.ge

private theorem fork {ν : Measure Ω} [IsFiniteMeasure ν]
    (H : Models R μ) (d : Valid R a b ν) (h : ν ≤ μ)
    (hg : R g Y) (t : ℝ)
    [Fact (a ≤ c)] [Fact (c ≤ b)]
    (ec : c = ↑((g.grade a b).level t)) :
    Valid R a c (ν.restrict {ω | t ≤ Y ω}) ∧
    Valid R c b (ν.restrict {ω | Y ω < t}) := by
  let s := {ω | t ≤ Y ω}
  have hs : NullMeasurableSet s ν := ((H.ae hg).mono_measure h).nullMeasurable measurableSet_Ici
  have lawL {f X} (hf : R f X) : (f.grade a c).law = (ν.restrict s).map X := by
    have hf' := (H.ae hf).mono_measure h
    have e := pair_grade H d h hf hg
    apply Measure.ext_of_Ici
    intro r
    rw [Measure.map_apply_of_aemeasurable hf'.restrict measurableSet_Ici,
      Measure.restrict_apply₀' hs]
    have p : ν (X ⁻¹' Ici r ∩ s) =
        (f.grade a b).pair (g.grade a b) (Ici r ×ˢ Ici t) := by
      rw [e, Measure.map_apply_of_aemeasurable
        (hf'.prodMk ((H.ae hg).mono_measure h)) (measurableSet_Ici.prod measurableSet_Ici)]
      rfl
    rw [p, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def, law_Ici, pair_rect, size_Icc, size_Icc, Icc.coe_inf,
      lo (b:=b)]
    rw [ec]
  have lawR {f X} (hf : R f X) : (f.grade c b).law = (ν.restrict sᶜ).map X := by
    apply (Measure.add_right_inj (f.grade a c).law _ _).mp
    rw [laws_add,law_eq d H h hf,lawL hf]
    have hf' := (H.ae hf).mono_measure h
    ext r hr
    rw [Measure.add_apply, Measure.map_apply_of_aemeasurable hf' hr,
      Measure.map_apply_of_aemeasurable hf'.restrict hr,
      Measure.map_apply_of_aemeasurable hf'.restrict hr,
      Measure.restrict_apply₀' hs, Measure.restrict_apply₀' hs.compl]
    exact (measure_inter_add_sdiff₀ _ hs).symm
  rw [show {ω | Y ω < t} = sᶜ by ext; simp [s]]
  exact ⟨valid_of_law H ((Measure.restrict_le_self).trans h) lawL
      (fun hf hk => .inl (lo_add (d.add hf hk))),
    valid_of_law H ((Measure.restrict_le_self).trans h) lawR
      (fun hf hk => .inr (hi_add (d.add hf hk)))⟩

variable {ι : Type*} {f₀ : ι → Score L} {X₀ : ι → Ω → ℝ}

private theorem valid [IsFiniteMeasure μ]
    (H : Models R μ) (k : ∀ i, R (f₀ i) (X₀ i)) {s : Set Ω} (h : Node f₀ X₀ a b s) :
    Valid R a b (μ.restrict s) := by
  revert hab
  induction h with
  | root => intro hab; rw [Measure.restrict_univ]; exact root H
  | @hit a b s h i t ih =>
    intro hchild
    have : Fact (a ≤ b) := ⟨h.le⟩
    have : Fact (_ ≤ b) := ⟨(h.miss i t).le⟩
    rw [inter_comm, ← Measure.restrict_restrict₀ (s := {ω | t ≤ X₀ i ω})
      ((H.ae (k i)).restrict.nullMeasurable measurableSet_Ici)]
    exact (fork (c := ((f₀ i).level t ⊓ b) ⊔ a) H ih Measure.restrict_le_self (k i) t rfl).1
  | @miss a b s h i t ih =>
    intro hchild
    have : Fact (a ≤ b) := ⟨h.le⟩
    have : Fact (a ≤ _) := ⟨(h.hit i t).le⟩
    rw [inter_comm, ← Measure.restrict_restrict₀ (s := {ω | X₀ i ω < t})
      ((H.ae (k i)).restrict.nullMeasurable measurableSet_Iio)]
    exact (fork (c := ((f₀ i).level t ⊓ b) ⊔ a) H ih Measure.restrict_le_self (k i) t rfl).2

theorem coherent [IsFiniteMeasure μ]
    (H : Models R μ) (k : ∀ i, R (f₀ i) (X₀ i)) :
    Coherent f₀ X₀ μ := by
  intro x y s h
  have : Fact (x ≤ y) := ⟨h.le⟩
  have e := law_univ ((0 : Score L).grade x y)
  rw [law_eq (valid H k h) H Measure.restrict_le_self H.zero,size_Icc,measureReal_def,
    Measure.map_apply (show Measurable (0 : Ω → ℝ) from measurable_const) MeasurableSet.univ] at e
  simpa [measureReal_def] using e.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Models
