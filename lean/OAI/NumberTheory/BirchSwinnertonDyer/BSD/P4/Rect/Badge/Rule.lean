module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Badge.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Frozen

/-! # Local rules for cut projectors

Local certification `Acts` is closed under Boolean operations; thus
we handle combinations of boxes and sectors once we handle generators.
Each such cut has the predicted rank, is determined even up to null
changes to its region, and respects both activation and extension
by zero.

`Acts.natural` also covers coefficient arrows (compatibility via
`send_fly`). For box regions we use a subbox (same-face); on retained
coordinates simply intersect slabs in those coordinates, `Acts.change`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rect.Badge

open Shore MeasureTheory Filter
open scoped Classical

variable {C : Context} {Y : Primary}
variable {A B : Plate}
variable {U V : Set (ℝ → ℝ)}

/-- `p` projects onto a frequency cut `U`. -/
structure Acts (U : Set (ℝ → ℝ)) (p : pane C Y A ⟶ pane C Y A) : Prop where
  measurable : MeasurableSet U
  rule : ∀ᶠ z in zoom A, p ≫ act C Y z.le = if z.x ∈ U then act C Y z.le else 0

namespace Acts

variable {p q : pane C Y A ⟶ pane C Y A}

lemma change (h : Acts U p) (mv : MeasurableSet V)
    (e : ∀ x ∈ A.set, x ∈ U ↔ x ∈ V) : Acts V p where
  measurable := mv
  rule := by
    filter_upwards [h.rule] with z hz
    simpa only [e _ (Plate.set_anti z.le z.mem)] using hz

lemma univ : Acts Set.univ (𝟙 (pane C Y A)) := ⟨.univ, .of_forall (by simp)⟩

lemma empty : Acts ∅ (0 : pane C Y A ⟶ pane C Y A) := ⟨.empty, .of_forall (by simp)⟩

lemma inter (h : Acts U p) (k : Acts V q) : Acts (U ∩ V) (p ≫ q) where
  measurable := h.measurable.inter k.measurable
  rule := by
    filter_upwards [h.rule,k.rule] with z h k
    rw [assoc, k]
    split
    · rw [h]; simp_all
    · simp_all

lemma compl (h : Acts U p) : Acts Uᶜ (𝟙 _ - p) where
  measurable := h.measurable.compl
  rule := by
    filter_upwards [h.rule] with z h
    rw [sub_comp, id_comp, h]
    by_cases a : z.x ∈ U <;> simp [a]

private lemma wt_le (h : Acts U p) (r : Slope C Y) :
    wt p ≤ ∫ x in locus A.face A.set ∩ locus A.face U, r.density x := by
  refine r.wt_bound Set.inter_subset_left
    ((measurable_locus (measurable_plate A)).inter (measurable_locus h.measurable)) p ?_
  filter_upwards [h.rule A.face le_rfl] with x ⟨d,pos,u⟩
  exact fun hx => ⟨d,pos,fun B ab e l m =>
    (u B ab e l m).trans (ite_eq_right fun v => hx ⟨Plate.set_anti ab m,v⟩)⟩

/-- Exact projector rank by squeezing both it and its complement. -/
lemma wt_eq (h : Acts U p) (ha : Here C A.face) (r : Slope C Y) :
    wt p = ∫ x in locus A.face A.set ∩ locus A.face U, r.density x := by
  refine le_antisymm (h.wt_le r) ?_
  have m := (measurable_locus (s := A.face) (measurable_plate A)).inter
    (measurable_locus h.measurable)
  have k := h.compl.wt_le r
  have e := setIntegral_sdiff m (r.integrable rfl) Set.inter_subset_left
  rw [Set.sdiff_self_inter] at e
  change _ ≤ ∫ x in locus A.face A.set \ locus A.face U, r.density x at k
  rw [e] at k
  have g := wt_add (𝟙 _ - p) p
  rw [sub_add_cancel, r.wt_id_eq rfl ha] at g
  linarith

lemma zero (h : Acts U p)
    (a : ∀ᵐ x ∂volume, fill A.face x ∈ A.set → fill A.face x ∉ U) : p = 0 := by
  by_cases ha : Here C A.face
  · obtain ⟨r⟩ := Slope.exists_slope C Y
    have e : (locus A.face A.set ∩ locus A.face U : Set _) =ᵐ[volume] (∅ : Set _) := by
      filter_upwards [a] with _ u
      exact propext (iff_of_false (fun t => u t.1 t.2) id)
    rw [← wt_nonpos, h.wt_eq ha r, setIntegral_congr_set e, setIntegral_empty]
  · exact ((cabinAQ C.R).map_isZero ((Backdrop.nominal C).K_out Y (.cell A) ha)).eq_of_tgt _ _

lemma absorbed (h : Acts U p) (k : Acts V q)
    (a : ∀ᵐ x ∂volume, fill A.face x ∈ A.set → fill A.face x ∈ U → fill A.face x ∈ V) :
    p ≫ q = p ∧ q ≫ p = p := by
  have e := (h.inter k.compl).zero
    (a.mono fun _ u ha t => t.2 (u ha t.1))
  have g := (k.compl.inter h).zero
    (a.mono fun _ u ha t => t.1 (u ha t.2))
  rw [comp_sub, comp_id] at e
  rw [sub_comp, id_comp] at g
  exact ⟨(sub_eq_zero.mp e).symm,(sub_eq_zero.mp g).symm⟩

lemma eq (h : Acts U p) (k : Acts V q)
    (a : ∀ᵐ x ∂volume, fill A.face x ∈ A.set → (fill A.face x ∈ U ↔ fill A.face x ∈ V)) :
    p = q :=
  ((h.absorbed k (a.mono fun _ u hx => (u hx).mp)).1).symm.trans
    (k.absorbed h (a.mono fun _ u hx => (u hx).mpr)).2

lemma unique (h : Acts U p) (k : Acts U q) : p = q :=
  h.eq k (.of_forall fun _ _ => Iff.rfl)

/-- Any arrow compatible with activations transports the projector. -/
lemma natural {Z : Primary} {r : pane C Z B ⟶ pane C Z B}
    (h : Acts U p) (k : Acts U r) (ab : A ≤ B) (f : pane C Y A ⟶ pane C Z B)
    (compat : ∀ D (bd : B ≤ D), ∃ g, f ≫ act C Z bd = act C Y (ab.trans bd) ≫ g) :
    p ≫ f = f ≫ r := by
  apply ext
  filter_upwards [(zoom_before ab).eventually h.rule, k.rule] with z u v
  change p ≫ act C Y (ab.trans z.le) = if z.x ∈ U then _ else 0 at u
  obtain ⟨g,e⟩ := compat _ z.le
  rw [assoc, assoc, e, ← assoc, u, v]
  split
  · exact e.symm
  · rw [zero_comp, comp_zero]

@[reassoc] lemma activate {r : pane C Y B ⟶ pane C Y B}
    (h : Acts U p) (k : Acts U r) (ab : A ≤ B) :
    p ≫ act C Y ab = act C Y ab ≫ r :=
  h.natural k ab _ fun _ _ => ⟨𝟙 _, by rw [act_act, comp_id]⟩

end Acts

abbrev inset (C : Context) (Y : Primary) (ab : A ≤ B) (e : A.face = B.face) :
    pane C Y B ⟶ pane C Y A :=
  (cabinAQ C.R).map ((Backdrop.nominal C).inset Y ab e)

@[reassoc] lemma inset_act (ab : A ≤ B) (e : A.face = B.face) :
    inset C Y ab e ≫ act C Y ab = 𝟙 _ := by
  rw [inset, act, ← Functor.map_comp, Backdrop.inset_act, CategoryTheory.Functor.map_id]

lemma acts_box (ab : A ≤ B) (e : A.face = B.face) :
    Acts B.set (act C Y ab ≫ inset C Y ab e) where
  measurable := measurable_plate B
  rule := by
    filter_upwards [zoom_box (B := B) e.ge] with z hz
    rw [assoc]
    split
    · next x =>
      have le := Plate.le_of_set (e.ge.trans z.le.1)
        (z.B.set_nonempty.mp ⟨_,z.mem⟩) (fun y hy => (hz _ hy).mpr x)
      rw [← act_act ab le, inset_act_assoc, act_act]
    · next x =>
      have d : Disjoint B.set z.B.set := Set.disjoint_left.mpr fun _ b m => x ((hz _ m).mp b)
      rw [inset, act, act, ← Functor.map_comp, Backdrop.inset_act_off _ _ _ _ _ d,
        Functor.map_zero, comp_zero]

variable {p q : pane C Y A ⟶ pane C Y A}
variable {r : pane C Y B ⟶ pane C Y B}

@[reassoc] lemma Acts.commute (h : Acts U p) (k : Acts V q) :
    p ≫ q = q ≫ p :=
  (h.inter k).unique ((Set.inter_comm V U) ▸ k.inter h)

@[reassoc] lemma Acts.extend (h : Acts U p) (k : Acts U r)
    (ab : A ≤ B) (e : A.face = B.face) :
    r ≫ inset C Y ab e = inset C Y ab e ≫ p := by
  have : Epi (act C Y ab) := epi_of_epi_fac (inset_act ab e)
  rw [← cancel_epi (act C Y ab), ← h.activate_assoc k, h.commute (acts_box ab e), assoc]

end BSD.P4.Rect.Badge

end OAI.NumberTheory.BirchSwinnertonDyer
