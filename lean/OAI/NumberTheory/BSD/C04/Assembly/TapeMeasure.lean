module
public import OAI.NumberTheory.BSD.C04.D.Laws
public import OAI.NumberTheory.BSD.C04.D.Cheap
import OAI.NumberTheory.BSD.C04.Down.Measure
import OAI.NumberTheory.BSD.C04.Slot.Parts
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

open HeckeWeil.AR MeasureTheory Set RankCircuits RankCircuits.EC

/-- Normalized volume strip estimate by translating the age coordinate.
No measurability needed. -/
theorem ageMeasure_real_le_of_shift {α : Type} [Fintype α]
    {h δ : ℝ} {a : α → ℝ} {R S : Set (Age α)}
    (hh : 0 < h) (ha : ∀ i, 0 < a i) (hδ : 0 ≤ δ)
    (hmem : ∀ x ∈ ageBox h a, δ < x.1 → x ∈ R → (x.1 - δ, x.2) ∈ S) :
    (ageMeasure h a).real R ≤ (ageMeasure h a).real S + δ / h := by
  let μ := ageMeasure h a
  suffices ((μ.real R) - μ.real S) * h ≤ δ by
    rw [← sub_le_iff_le_add', le_div_iff₀ hh]
    exact this
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  let shift (x : Age α) := x + (-δ, 0)
  let D := shift ⁻¹' (S ∩ ageBox h a)
  let strip : Set (Age α) := Age.uPrefix (ι := α) d
  have hD : μ.real D ≤ μ.real S := by
    apply ENNReal.toReal_mono (measure_ne_top μ S)
    change ageMeasure h a D ≤ ageMeasure h a S
    rw [ageMeasure_eq, Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply' isOpen_ageBox.measurableSet,
      Measure.restrict_apply' isOpen_ageBox.measurableSet]
    simp only [smul_eq_mul]
    apply mul_le_mul_right
    exact (measure_mono inter_subset_left).trans (measure_preimage_add_right
      (volume.prod (Measure.pi fun _ : α => volume)) (-δ, 0) (S ∩ ageBox h a)).le
  have hs : μ.real strip ≤ d / h := by
    rw [show μ.real strip = _ from Age.real_uPrefix ha d]
    gcongr
    exact max_le (min_le_left ..) (hδ.trans hd.le)
  have hR : μ.real R ≤ μ.real (D ∪ strip) := by
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [ageMeasure_ae h a] with x hx
    intro hxR
    rcases lt_or_ge x.1 d with hlt | hle
    · exact Or.inr hlt
    left
    have hu := hd.trans_le hle
    change shift x ∈ S ∩ ageBox h a
    rw [show shift x = (x.1 - δ, x.2) by ext <;> simp [shift, sub_eq_add_neg]]
    refine ⟨hmem x hx hu hxR, mem_ageBox.mpr ?_⟩
    rw [mem_ageBox] at hx
    exact ⟨⟨sub_pos.mpr hu, lt_of_le_of_lt (sub_le_self _ hδ) hx.1.2⟩, hx.2⟩
  rw [← le_div_iff₀ hh, sub_le_iff_le_add']
  exact hR.trans ((measureReal_union_le _ _).trans (add_le_add hD hs))

variable {E : Geo} {α : Type} [Fintype α]
variable {ι : Type} [Finite ι] {pr : Set Nat.Primes} {L : Type*}

namespace TapeLaws

variable [RankLat L] {C : ℝ} {X : State ι}
  {ht : L → WithTop ℝ} {ov : Sector → ℝ → L → L → ℝ}
  {g : TapeSym ι pr → L} (law : TapeLaws E C X ht ov g)
include law

/-- Inclusion of events gives the same inequality for tape terms. -/
theorem frame_le (B : Box) (hu : B.m ≤ X.2) {v : α → Col ι} (hv : ValidFrame X.1 v)
    (P : α → Pt) (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E)
    (s t : TapeTerm (TapeAtom α))
    (hs : s.All (TapeAtom.Ok B.h)) (ht' : t.All (TapeAtom.Ok B.h))
    (hle : ∀ x ∈ ageBox B.h (fun i => X.span (v i)),
      x ∈ s.eval TapeAtom.event → x ∈ t.eval TapeAtom.event) :
    s.eval (fun a => g (a.sym B.band v P)) ≤ t.eval (fun a => g (a.sym B.band v P)) := by
  rw [← sup_eq_right]
  symm
  apply eq_of_len_eq le_sup_right
  rw [law.frame_rank B hu hv P hP t ht', ← TapeTerm.eval,
    law.frame_rank B hu hv P hP (.sup s t) ⟨hs, ht'⟩, TapeTerm.eval]
  congr 1
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [ageMeasure_ae B.h (fun i => X.span (v i))] with x hx
  exact propext (or_iff_right_of_imp (hle x hx)).symm

/-- Exact length of a box cut. -/
theorem len_box (B : Box) (hu : B.m ≤ X.2) :
    len (g (.box B)) = X.boxRank B := by
  let v : Empty → Col ι := Empty.elim
  have hv : ValidFrame X.1 v := .of_subsingleton fun i => Empty.elim i
  have h := law.frame_rank B hu hv Empty.elim (fun i => Empty.elim i)
    (.gen (.age B.h)) ⟨trivial, le_rfl⟩
  simp only [TapeTerm.eval, TapeAtom.sym, TapeAtom.event_age,
    Age.real_uPrefix (fun (i : Empty) => Empty.elim i), min_self, max_eq_left B.pos.le,
    div_self B.pos.ne', mul_one] at h
  exact h

/-- Nesting in a common box. -/
theorem age_le_age (B : Box) (hu : B.m ≤ X.2) {s t : ℝ} (hst : s ≤ t) (htb : t ≤ B.h) :
    g (.age B.band s) ≤ g (.age B.band t) :=
  law.frame_le B hu (v := fun i : Empty => Empty.elim i)
    (.of_subsingleton fun i => Empty.elim i) Empty.elim (fun i => Empty.elim i)
    (.gen (.age s)) (.gen (.age t)) ⟨trivial, hst.trans htb⟩ ⟨trivial, htb⟩ (by
      simp only [TapeTerm.eval, TapeAtom.event_age]
      exact fun _ _ hx => lt_of_lt_of_le hx hst)

/-- Nesting under subboxes. -/
theorem box_mono {B B' : Box} (h : B ≤ B') (hu : B'.m ≤ X.2) :
    g (.box B) ≤ g (.box B') := by
  let D : Box := ⟨B.band, B'.h, B'.pos⟩
  have hD : D ≤ B' := ⟨h.1, le_rfl⟩
  calc
    _ ≤ g (.box D) := law.age_le_age D ((Box.m_mono hD).trans hu) h.2 le_rfl
    _ ≤ _ := by
      obtain ⟨r, hr, hm⟩ := Band.exists_parts_mem h.1.1 h.1.2
      rw [show g (.box B') = _ from law.age_parts B' hu hr]
      exact le_iSup (fun I : r => g (.age I B'.h)) (⟨B.band, hm⟩ : ↑r)

end TapeLaws

namespace AgeTrial

variable (z : AgeTrial E α)

/-- Term giving the cut of the trial. -/
def template (t : ℝ) : TapeTerm (TapeAtom α) :=
  .meetAllCons (fun i => .gen (.pt i z.β (z.β * z.d i - t))) (.gen (.age (z.h - t)))

/-- Term translated to basic tape symbols. -/
def cutTerm (v : α → Col ι) (t : ℝ) : TapeTerm (TapeSym ι pr) :=
  (z.template t).map (TapeAtom.sym z.B.band v z.P)

/-- Age event indexed by the threshold. -/
def region (t : ℝ) : LowerSet (Age α) :=
  (z.template t).eval TapeAtom.event

theorem template_all {t : ℝ} (ht : 0 ≤ t) :
    (z.template t).All (TapeAtom.Ok z.B.h) := by
  rw [template, TapeTerm.all_meetAllCons]
  exact ⟨⟨trivial, (sub_le_self _ ht).trans z.h_le⟩, fun i =>
    ⟨z.β_pos, (sub_le_self _ ht).trans (z.mul_le i)⟩⟩

theorem mem_region {t : ℝ} {x : Age α} :
    x ∈ z.region t ↔
      x.1 < z.h - t ∧ ∀ i, x.1 + z.β * x.2 i < z.β * z.d i - t := by
  simp [region, template, TapeAtom.mem_event_pt z.β_pos.le]

theorem antitone_region : Antitone z.region :=
  fun _ _ h _ hx =>
    let ⟨h₁, h₂⟩ := z.mem_region.mp hx
    z.mem_region.mpr ⟨h₁.trans_le (sub_le_sub_left h _),
      fun i => (h₂ i).trans_le (sub_le_sub_left h _)⟩

theorem region_shift {s t : ℝ} {x : Age α} (hx : x ∈ z.region s) :
    (x.1 - (t - s), x.2) ∈ z.region t := by
  obtain ⟨h₁, h₂⟩ := z.mem_region.mp hx
  rw [mem_region]
  dsimp only
  constructor
  · cash only [h₁]
  · intro i; cash only [h₂ i]

omit [Fintype α] in
theorem point_mem (i : α) : z.P i ∈ ShaFiniteness.Algebraic E :=
  ShaFiniteness.Defined.algebraic z.F (z.defined i)

omit [Finite ι] in
theorem template_eval [CompleteLattice L] (g : TapeSym ι pr → L) (v : α → Col ι) (t : ℝ) :
    (z.template t).eval (fun a => g (a.sym z.B.band v z.P)) = z.cut g v t := by
  simp [template, cut]

omit [Finite ι] in
theorem cutTerm_eval [CompleteLattice L] (g : TapeSym ι pr → L) (v : α → Col ι) (t : ℝ) :
    (z.cutTerm v t).eval g = z.cut g v t := by
  rw [cutTerm, TapeTerm.eval_map, template_eval]

variable [RankLat L] {C : ℝ} {X : State ι}
  {ht : L → WithTop ℝ} {ov : Sector → ℝ → L → L → ℝ}
  {g : TapeSym ι pr → L} {v : α → Col ι}
  (law : TapeLaws E C X ht ov g)
  {T : AgeError.Output} (ha : z.Applies T X v)
include law ha

theorem len_cut {s : ℝ} (hs : 0 ≤ s) :
    len (z.cut g v s) = X.boxRank z.B * (ageMeasure z.B.h z.a).real (z.region s) := by
  rw [← z.template_eval,
    law.frame_rank z.B ha.usable ha.valid z.P z.point_mem _ (z.template_all hs),
    funext ha.span]
  rfl

theorem cut_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    z.cut g v t ≤ z.cut g v s := by
  rw [← z.template_eval, ← z.template_eval]
  exact law.frame_le z.B ha.usable ha.valid z.P z.point_mem _ _
    (z.template_all (hs.trans hst)) (z.template_all hs)
    (fun _ _ hx => z.antitone_region hst hx)

/-- Trial cuts move Lipschitz-continuously in the threshold,
uniformly among tapes with the same widths. -/
theorem dist_cut_le {s t : ℝ} (hs : 0 ≤ s) (ht' : 0 ≤ t) :
    dist (z.cut g v s) (z.cut g v t) ≤ X.boxRank z.B * (|s - t| / z.B.h) := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this ht' hs (le_of_not_ge hst)
  have hmass : 0 ≤ X.boxRank z.B := by
    rw [← law.len_box z.B ha.usable]
    exact len_nonneg _
  rw [dist_comm, dist_rank_of_le (z.cut_anti law ha hs hst),
    z.len_cut law ha hs, z.len_cut law ha ht', ← mul_sub,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  apply mul_le_mul_of_nonneg_left _ hmass
  exact sub_le_iff_le_add'.mpr (ageMeasure_real_le_of_shift z.B.pos
    (fun i => (z.d_pos i).trans_le (z.d_le i)) (sub_nonneg.mpr hst)
    (fun _ _ _ => z.region_shift))

end AgeTrial

end OAI.NumberTheory.BSD.C04
