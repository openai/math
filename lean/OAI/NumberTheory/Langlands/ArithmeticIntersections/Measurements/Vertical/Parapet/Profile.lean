module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis

/-!
# Profile as point value, including zero

See manuscript X:spectrum.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable {d : Data p N L} {M : Model d}
variable {w v : d.W} {a : Apt N} {C D : Cell Plane} {t s b : ℝ}
variable {x x' : M.A w s} {y y' : M.A w t}

section

variable {q : Plane}

/-- Supremum of valuations (expressed via grade bounds) over all
open cells containing the point. At zero we use the same convention;
this makes our reading criterion particularly clean. -/
def level (a : Apt N) (x : M.A w s) (q : Plane) : WithTop ℝ :=
  sSup (WithTop.some '' {b | ∃ C : Cell Plane, q ∈ C ∧ Grade ((M.cuts w s a).proj C x) b})

lemma level_ge (hq : q ∈ C) (hx : Grade ((M.cuts w s a).proj C x) b) :
    (b : WithTop ℝ) ≤ level a x q :=
  le_csSup (OrderTop.bddAbove _) ⟨b,⟨C,hq,hx⟩,rfl⟩

lemma level_base (hx : Grade x b) (a q) : (b : WithTop ℝ) ≤ level a x q :=
  level_ge (Cell.mem_top _) (by simpa using hx)

lemma level_le {u : WithTop ℝ}
    (h : ∀ (b : ℝ) (C : Cell Plane), q ∈ C → Grade ((M.cuts w s a).proj C x) b → ↑b ≤ u) :
    level a x q ≤ u := by
  obtain ⟨b,hb⟩ := exists_grade ((M.cuts w s a).proj ⊤ x)
  apply csSup_le
  · exact ⟨_,b,⟨_,Cell.mem_top _,hb⟩,rfl⟩
  · rintro _ ⟨_,⟨_,hq,hx⟩,rfl⟩
    exact h _ _ hq hx

lemma level_open (hb : (b : WithTop ℝ) < level a x q) :
    ∃ C : Cell Plane, q ∈ C ∧ Grade ((M.cuts w s a).proj C x) b := by
  by_contra h
  exact hb.not_ge (level_le fun _ _ hq g => WithTop.coe_le_coe.mpr <|
    le_of_not_ge fun le => h ⟨_,hq,g.mono le⟩)

lemma isOpen_level (a) (x : M.A w s) (u : WithTop ℝ) :
    IsOpen {q | u < level a x q} := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro q hq
  obtain ⟨_,h,hb⟩ := WithTop.lt_iff_exists_coe_btwn.mp hq
  obtain ⟨C,hq,g⟩ := level_open hb
  exact ⟨C,fun _ hz => h.trans_le (level_ge hz g),C.isOpen,hq⟩

lemma firm {u v : WithTop ℝ} (h : ∀ b : ℝ, ↑b < u → ↑b ≤ v) : u ≤ v :=
  le_of_not_gt fun k =>
    let ⟨_,k,hb⟩ := WithTop.lt_iff_exists_coe_btwn.mp k
    k.not_ge (h _ hb)

@[simp] lemma level_zero (a q) : level a (0 : M.A w s) q = ⊤ :=
  top_unique (firm fun _ _ => level_base grade_zero ..)

@[simp] lemma level_neg (a) (x : M.A w s) (q) : level a (-x) q = level a x q := by
  simp [level]

section
variable [SpectrumLaw M]

theorem level_add (a) (x x' : M.A w s) (q) :
    min (level a x q) (level a x' q) ≤ level a (x+x') q := by
  refine firm fun _ h => ?_
  obtain ⟨C,hq,g⟩ := level_open (lt_min_iff.mp h).1
  obtain ⟨D,hq',g'⟩ := level_open (lt_min_iff.mp h).2
  refine level_ge (C := C ⊓ D) ⟨hq,hq'⟩ ?_
  rw [map_add]
  exact (grade_proj_mono g inf_le_left).add (grade_proj_mono g' inf_le_right)

theorem level_proj_le (a C) (x : M.A w s) (q) :
    level a x q ≤ level a ((M.cuts w s a).proj C x) q := by
  refine level_le fun _ D hq g => level_ge hq ?_
  rw [CellCuts.proj_comm]
  exact grade_proj _ _ g

theorem level_proj (hq : q ∈ C) (a) (x : M.A w s) :
    level a ((M.cuts w s a).proj C x) q = level a x q := by
  refine le_antisymm (level_le fun _ D hq' g => level_ge (C := D ⊓ C) ⟨hq',hq⟩ ?_)
    (level_proj_le ..)
  rwa [CellCuts.proj_proj] at g
end

variable [Law d] [Good M]

lemma level_map (h : w ≤ v) (a) (x : M.A w s) (q) :
    level a x q ≤ level a (M.map h x) q := by
  refine level_le fun _ _ hq g => level_ge hq ?_
  rw [← Good.map_cuts]
  exact grade_map h g

lemma level_free (h : d.Free w v) (a) (x : M.A w s) (q) :
    level a (M.map (BaseLaw.cost_le h) x) q = level a x q := by
  refine le_antisymm (level_le fun _ _ hq g => level_ge hq ?_) (level_map ..)
  rwa [← Good.map_cuts,grade_map_iff h] at g

end

/-!
# Gluing and infimum formula

Use volume-a.e. together with zero-point information on central cells.

-/

section

variable {q : Plane}

/-- Volume-a.e. plus zero. -/
def field : Filter Plane := ae volume ⊔ pure 0

lemma field_iff {P : Plane → Prop} :
    (∀ᶠ q in field, P q) ↔ (∀ᵐ q ∂volume, P q) ∧ P 0 := Iff.rfl

lemma field_cell (C : Cell Plane) :
    ∀ᶠ q in field, q ∈ closure (C : Set Plane) → q ∈ C :=
  ⟨C.closure_ae_eq.le,Cell.zero_mem_closure_iff.mp⟩

variable [SpectrumLaw M]

theorem ess_inf (hc : ¬ C.IsCentral) :
    Grade ((M.cuts w s a).proj C x) b ↔
      ∀ᵐ q ∂volume, q ∈ C → (b : WithTop ℝ) ≤ level a x q := by
  refine ⟨fun g => .of_forall fun _ hq => level_ge hq g, fun h => ?_⟩
  refine grade_of_lt fun _ hb => SpectrumLaw.glue hc ?_
  filter_upwards [h] with q h hq
  exact level_open ((WithTop.coe_lt_coe.mpr hb).trans_le (h hq))

theorem grade_proj_iff :
    Grade ((M.cuts w s a).proj C x) b ↔ ∀ᶠ q in field, q ∈ C → (b : WithTop ℝ) ≤ level a x q := by
  refine ⟨fun g => .of_forall fun _ hq => level_ge hq g, fun h => ?_⟩
  obtain ⟨ha,h0⟩ := field_iff.mp h
  by_cases hc : C.IsCentral
  swap; · exact (ess_inf hc).mpr ha
  refine grade_of_lt fun b' hb => ?_
  obtain ⟨D,hd,g⟩ := level_open ((WithTop.coe_lt_coe.mpr hb).trans_le (h0 hc))
  obtain ⟨S,k,hmem⟩ := Cell.exists_isSubdivision_mem (inf_le_left (a := C) (b := D))
  rw [← CellCuts.sum_proj _ k]
  refine grade_sum fun E hE => ?_
  by_cases he : E.IsCentral
  · rw [k.unique hE hmem he ⟨hc,hd⟩]
    exact grade_proj_mono g inf_le_right
  · exact ((ess_inf he).mpr (ha.mono fun _ h hq => h (k.le E hE hq))).mono hb.le

theorem grade_iff (a : Apt N) :
    Grade x b ↔ ∀ᶠ q in field, (b : WithTop ℝ) ≤ level a x q := by
  rw [← (M.cuts w s a).proj_top x, grade_proj_iff, CellCuts.proj_top]
  simp

theorem zero_iff (a : Apt N) :
    x = 0 ↔ ∀ᶠ q in field, level a x q = ⊤ :=
  ⟨by rintro rfl; simp, fun h => eq_zero_of_grade fun _ =>
    (grade_iff a).mpr (h.mono fun _ e => e ▸ le_top)⟩

omit [SpectrumLaw M] in
theorem level_off_closure (hx : (M.cuts w s a).On C x)
    (hq : q ∉ closure (C : Set Plane)) : level a x q = ⊤ := by
  obtain ⟨D,hD,k⟩ := Cell.exists_mem_subset (isClosed_closure.isOpen_compl.mem_nhds hq)
  have dj : Disjoint C D :=
    Cell.disjoint_iff_notMem.mpr fun _ hc hd => k hd (subset_closure hc)
  exact top_unique (firm fun _ _ => level_ge hD (by rw [hx.disjoint dj]; exact grade_zero))

theorem on_iff :
    (M.cuts w s a).On C x ↔ ∀ᶠ q in field, q ∉ C → level a x q = ⊤ := by
  constructor
  · exact fun hx => (field_cell C).mono fun _ h hq => level_off_closure hx (mt h hq)
  intro h
  rw [CellCuts.On,← sub_eq_zero,zero_iff a]
  filter_upwards [h] with q h
  by_cases hq : q ∈ C
  · rw [← level_proj hq,map_sub,CellCuts.proj_proj,inf_idem,sub_self,level_zero]
  · rw [sub_eq_add_neg]
    exact top_unique ((le_min ((h hq).ge.trans (level_proj_le ..))
      (by rw [level_neg,h hq])).trans (level_add ..))

end

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
