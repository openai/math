module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof.Pane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof.Finish

/-!
# Cubical correspondence for a layout
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof

open SharedCat
open Set Function MeasureTheory Filter
open scoped Classical
open Chart

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {ι : Type} [Fintype ι] {I : Ink ι} {g : Layout I X} {W : ℝ}
    {tint : Finset I.Color} {B : FreqBox} (C : Chart g W tint B)

def early (a : J) : Set (Ω ι) := {p | p.2 ⊥ ≤ a.val}

def slab (i : Option ι) (t : J) : Set (Ω ι) :=
  i.elim {p | p.1 < t.val} (fun i => {p | p.2 i ≤ t.val})


omit [Fintype ι] in
lemma event_eq (a) (y : Option ι → J) :
    early a ∩ (⋂ i, slab i (y i)) =
      Iio (y none).val ×ˢ Iic (depths a (y ∘ some)) := by
  ext p
  simp only [mem_inter_iff,mem_iInter,mem_prod,mem_Iic]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨k none, fun i => ?_⟩
    induction i using WithBot.recBotCoe
    · exact h
    · rename_i i; exact k (some i)
  · rintro ⟨h,k⟩
    refine ⟨k ⊥, ?_⟩
    rintro (_|i)
    · exact h
    · exact k i


lemma prob (a : J) (y : Option ι → J) :
    μ.real (early a ∩ (⋂ i, slab i (y i))) = a.val * ∏ i, (y i).val := by
  let t := y none
  let z := depths a (y ∘ some)
  have e : Iio t.val ∩ Ico 0 1 = Ico 0 t.val :=
    ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,
      fun h => ⟨h.2,h.1,h.2.trans_le t.property.2⟩⟩
  have hz : Cube z := depths_cube ..
  have f : Iic z ∩ Icc 0 1 = Icc 0 z :=
    ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,
      fun h => ⟨h.2,h.1,h.2.trans hz.2⟩⟩
  rw [event_eq,Measure.real,μ,Measure.prod_prod,
    Measure.restrict_apply' measurableSet_Ico,Measure.restrict_apply' measurableSet_Icc,e,f,
    Real.volume_Ico,Real.volume_Icc_pi,ENNReal.toReal_mul,sub_zero,
    ENNReal.toReal_ofReal t.property.1,ENNReal.toReal_prod]
  have ef (i) (_ : i ∈ (Finset.univ : Finset (Axis ι))) :
      (ENNReal.ofReal (z i - (0 : Axis ι → ℝ) i)).toReal = z i := by
    rw [Pi.zero_apply,sub_zero,ENNReal.toReal_ofReal (hz.1 i)]
  rw [Finset.prod_congr rfl ef,prod_axis,Fintype.prod_option,mul_left_comm]
  rfl


lemma no_tie (i : Axis ι) (t : ℝ) : ∀ᵐ p : Ω ι ∂μ, p.2 i ≠ t :=
  (Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict (Ico (0:ℝ) 1))
    (ν := volume.restrict (Icc (0 : Axis ι → ℝ) 1))).ae
      (ae_restrict_of_ae (Measure.ae_eval_ne (α := fun _ => ℝ) (fun _ => volume) i t))

def law : Laws (Option ι) (μ (ι := ι)) where
  age := early
  ageMeas _ := measurableSet_le ((measurable_pi_apply _).comp measurable_snd) measurable_const
  ageMono a b h p hp := le_trans (show p.2 ⊥ ≤ a.val from hp) h
  slab := slab
  slabMeas i t := by
    cases i
    · exact measurableSet_lt measurable_fst measurable_const
    · exact measurableSet_le ((measurable_pi_apply _).comp measurable_snd) measurable_const
  slabMono i := by
    intro a b h p hp
    change a.val ≤ b.val at h
    cases i
    · exact lt_of_lt_of_le hp h
    · exact le_trans hp h
  ageTop := by
    filter_upwards [ae_box] with p hp
    exact eq_true (show p ∈ early 1 from hp.2.2 ⊥)
  ageZero := by
    filter_upwards [ae_box,no_tie (ι := ι) ⊥ 0] with p hp hn
    exact eq_false (fun h => hn (le_antisymm h (hp.2.1 ⊥)))
  slabTop i := by
    filter_upwards [ae_box] with p hp
    apply eq_true
    cases i with
    | none => exact hp.1.2
    | some i => exact hp.2.2 i
  prob := prob


/-! ## Restrict band, then identify the jacket -/

lemma slab_bit (i : ι) (t : J) (d : Bool) : ∀ᵐ p : Ω ι ∂μ,
    p ∈ Finish.oriented law (some i) t d ↔
    (bif d then 1 - p.2 i else p.2 i) ≤ t.val := by
  filter_upwards [no_tie (ι := ι) i (1-t.val)] with p hp
  cases d
  · exact Iff.rfl
  · change (¬ p.2 i ≤ 1-t.val) ↔ 1-p.2 i ≤ t.val
    constructor
    · intro h; linarith [not_le.mp h]
    · intro h k; exact hp (by linarith)

lemma pane_finish {l r} (h : l ≤ r) (a y d) :
    Finish (model C) law (pane C l r a y d)
      {p | p.1 ∈ Ico l.val r.val ∧ p.2 ⊥ ≤ a.val ∧
        ∀ i : ι, (bif d i then 1 - p.2 i else p.2 i) ≤ (y i).val} := by
  let v (i : Option ι) := i.elim r y
  let o (i : Option ι) := i.elim false d
  rw [pane_band C h]
  apply ((Finish.block (model C) law a v o).inf (Finish.right _ _ none l)).congr
  filter_upwards [ae_all_iff.mpr (fun i => slab_bit i (y i) (d i))] with p hp
  apply propext
  change ((p ∈ (⋂ i, Finish.oriented law i (v i) (o i)) ∧ p.2 ⊥ ≤ a.val) ∧ ¬ p.1 < l.val) ↔ _
  rw [mem_iInter,not_lt]
  constructor
  · rintro ⟨⟨h,k⟩,j⟩
    exact ⟨⟨j,h none⟩,k,fun i => (hp i).mp (h (some i))⟩
  · rintro ⟨⟨j,m⟩,k,h⟩
    refine ⟨⟨?_,k⟩,j⟩
    rintro (_|i)
    · exact m
    · exact (hp i).mpr (h i)

lemma locate (B : FreqBox) (x : ℝ) (hl : B.x ≤ x) (hr : x ≤ B.y) :
    ∃ t : J, atBand B t = x := by
  have l := div_nonneg (sub_nonneg.mpr hl) B.len_pos.le
  have r : (x-B.x)/B.len ≤ 1 := (div_le_one B.len_pos).mpr (sub_le_sub_right hr _)
  refine ⟨⟨_,l,r⟩,?_⟩
  change B.x + B.len * ((x-B.x)/B.len) = x
  rw [mul_div_cancel₀ _ B.len_pos.ne',add_sub_cancel]

lemma jacket_finish {A : FreqBox} (h : A ≤ B) (d : ι → Bool)
    {y} (hy : Cube y) :
    Finish (model C) law (g.jacket tint A (C.paint d) y)
      {p | band B p ∈ A.band ∧ ages B A d p ≤ y} := by
  obtain ⟨hx,hz⟩ := FreqBox.band_subset.mp h.1
  obtain ⟨l,hl⟩ := locate B A.x hx (A.xy.le.trans hz)
  obtain ⟨r,hr⟩ := locate B A.y (hx.trans A.xy.le) hz
  have hlr : l < r := (band_inc B).lt_iff_lt.mp (by rw [hl,hr];exact A.xy)
  let v (i : ι) : J := ⟨y i,hy.1 _,hy.2 _⟩
  let a : J := ⟨y ⊥ * A.h/B.h,
    div_nonneg (mul_nonneg (hy.1 _) A.pos.le) B.pos.le,
    (div_le_one B.pos).mpr ((mul_le_of_le_one_left A.pos.le (hy.2 _)).trans h.2)⟩
  have ea : B.h * a.val = A.h * y ⊥ :=
    (mul_div_cancel₀ _ B.pos.ne').trans (mul_comm _ _)
  have e : g.jacket tint A (C.paint d) y = pane C l r a v d := by
    have he : 0 < depths a v ⊥ ↔ 0 < y ⊥ :=
      (div_pos_iff_of_pos_right B.pos).trans (mul_pos_iff_of_pos_right A.pos)
    rw [pane,_root_.dite_eq_left hlr]
    by_cases hp : 0 < y ⊥
    · rw [g.jacket_of_pos _ _ _ hp, g.jacket_of_pos _ _ _ (he.mpr hp)]
      exact congrArg (fun R => g.patch tint R (C.paint d) (fun i => y i))
        (FreqBox.ext hl.symm hr.symm ea.symm)
    · rw [Layout.jacket,_root_.dite_eq_right hp,Layout.jacket,_root_.dite_eq_right (mt he.mp hp)]
  rw [e]
  apply (pane_finish C hlr.le a v d).congr
  apply Eventually.of_forall
  intro p
  apply propext
  refine and_congr ?_ ?_
  · change (_ ≤ _ ∧ _ < _) ↔ A.x ≤ atBand B p.1 ∧ atBand B p.1 < A.y
    rw [← hl,← hr,(band_inc B).le_iff_le,(band_inc B).lt_iff_lt]

  · have e : ages B A d p ⊥ ≤ y ⊥ ↔ p.2 ⊥ ≤ a.val := by
      rw [ages_bot,div_le_iff₀ A.pos,mul_comm B.h, ← le_div_iff₀ B.pos]
    constructor
    · rintro ⟨k,m⟩ i
      induction i using WithBot.recBotCoe
      · exact e.mpr k
      · exact m _
    · exact fun k => ⟨e.mp (k ⊥),fun i => k i⟩

variable {C} [CompleteSpace X]

theorem fact {x u} (h : C.R x u) :
    size x = size (g.pad tint B) * μ.real u ∧ IsComplemented x := by
  have F : Finish (model C) law x u := by
    induction h with
    | bot => exact .bot
    | jacket h d hy => exact jacket_finish C h d hy
    | iSup _ ih => exact .iSup ih
    | iInf _ ih => exact .iInf ih
    | congr _ e ih => exact ih.congr e
  exact ⟨F.size_eq,F.comp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.ChartProof
