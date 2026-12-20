module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Realization

/-!
# Clock recovery

Marginal coordinates reconstructed from prefix events. At each pair of
prefix thresholds, a frame clock gives a lower bound for joint CDF and
the complementary horizontal frame forces equality. Thus we get the
joint Lebesgue law. All subbox clocks are then identified mod null by
containments and mass.
-/

open MeasureTheory Filter Set Topology
namespace OAI.NumberTheory.BSD.RADCOM.Trials

public lemma measurable_rect (B) : MeasurableSet (rect B) :=
  measurableSet_Ioo.prod measurableSet_Ico

public lemma rect_mono {A B} (h : A ≤ B) : rect A ⊆ rect B :=
  prod_mono (Ioo_subset_Ioo h.1.1 h.1.2) (Ico_subset_Ico le_rfl h.2)

public lemma volumeReal_rect (B) : volume.real (rect B) = B.mass := by
  simp [rect, Measure.real, Band.carrier, Box.mass, Band.ell, Measure.volume_eq_prod,
    B.lo_lt_hi.le, B.h_nonneg, mul_comm]

public lemma finite_rect (B) : IsFiniteMeasure (volume.restrict (rect B)) := by
  constructor
  simp [rect, Band.carrier, Measure.volume_eq_prod]
  finiteness

namespace Clock

/-! ## Quantile helper -/

variable {μ : Measure Ω} [IsFiniteMeasure μ]

lemma force {s t : Set Ω} (hs : MeasurableSet s) (sub : s ≤ᵐ[μ] t)
    (h : μ.real t ≤ μ.real s) : s =ᵐ[μ] t :=
  ae_eq_of_ae_subset_of_measure_ge sub
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h)
    hs.nullMeasurableSet (measure_ne_top _ _)

lemma mono {s t : Set Ω} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- Recover coordinate from a nested family of clocks. -/
lemma quantile {a b : ℝ} (hab : a ≤ b) (E : Ioc a b → Set Ω)
    (meas : ∀ t, MeasurableSet (E t))
    (le : ∀ s t, s ≤ t → E s ≤ᵐ[μ] E t)
    {k : ℝ} (mass : ∀ t, μ.real (E t) = ((t : ℝ) - a) * k)
    (total : μ.real univ = (b - a) * k) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, f ω ∈ Icc a b) ∧
      (∀ᵐ ω ∂μ, f ω ∈ Ico a b) ∧
      ∀ t : Ioc a b, (f ⁻¹' Iio t.val) =ᵐ[μ] E t := by
  classical
  let g (q : ℚ) ω := if h : (q : ℝ) ∈ Ioc a b then
    if ω ∈ E ⟨q, h⟩ then (q : ℝ) else b else b
  have hg q ω : g q ω ∈ Icc a b := by
    dsimp only [g]
    split_ifs with h
    · exact ⟨h.1.le, h.2⟩
    all_goals exact ⟨hab, le_rfl⟩
  let f ω := ⨅ q, g q ω
  have fm : Measurable f := by
    refine Measurable.iInf fun q => ?_
    by_cases h : (q : ℝ) ∈ Ioc a b
    · simp only [g, dite_eq_left h]
      exact measurable_const.ite (meas _) measurable_const
    · simp only [g, dite_eq_right h]
      exact measurable_const
  have bd ω : BddBelow (range fun q => g q ω) :=
    ⟨a, by rintro _ ⟨q,rfl⟩; exact (hg q ω).1⟩
  have lo ω : a ≤ f ω := le_ciInf fun q => (hg q ω).1
  have hi ω : f ω ≤ b := (ciInf_le (bd ω) 0).trans (hg 0 ω).2
  have lower {t : ℝ} (ht : t ∈ Icc a b) : (t - a) * k ≤ μ.real (f ⁻¹' Iio t) := by
    rcases ht.1.eq_or_lt with he|hl
    · rw [← he, sub_self, zero_mul]; exact measureReal_nonneg
    by_contra! h
    have nh : ∀ᶠ x in 𝓝 t, a < x ∧ μ.real (f ⁻¹' Iio t) < (x - a) * k :=
      (eventually_gt_nhds hl).and
        (((continuous_id.sub continuous_const).mul continuous_const).continuousAt.eventually
          (eventually_gt_nhds h))
    obtain ⟨x,y,hxy,u⟩ := mem_nhds_iff_exists_Ioo_subset.mp nh
    obtain ⟨q,hq,l⟩ := exists_rat_btwn hxy.1
    obtain ⟨p,r⟩ := u ⟨hq, l.trans hxy.2⟩
    have v : (q : ℝ) ∈ Ioc a b := ⟨p, l.le.trans ht.2⟩
    apply r.not_ge
    calc
      _ = μ.real (E ⟨q,v⟩) := (mass _).symm
      _ ≤ _ := by
        refine measureReal_mono ?_
        intro ω hw
        change f ω < t
        exact (ciInf_le (bd ω) q).trans_lt (by simpa only [g, dite_eq_left v, ite_eq_left hw] using l)
  refine ⟨f, fm, fun ω => ⟨lo ω, hi ω⟩, ?_, ?_⟩
  · have eq := force (fm measurableSet_Iio) (t := univ)
      (Eventually.of_forall (fun _ _ => trivial))
      (total.le.trans (lower ⟨hab, le_rfl⟩))
    exact eq.mono fun ω e => ⟨lo _, e.mpr trivial⟩
  · intro t
    refine force (fm measurableSet_Iio) ?_ (by rw [mass]; exact lower ⟨t.property.1.le,t.property.2⟩)
    have : ∀ q, {ω | g q ω < t} ≤ᵐ[μ] E t := by
      intro q
      by_cases h : (q : ℝ) ∈ Ioc a b ∧ (q : ℝ) < t
      · filter_upwards [le ⟨q,h.1⟩ t h.2.le] with ω he l
        apply he
        by_contra hx
        change g q ω < _ at l
        change ω ∉ E _ at hx
        simp only [g, dite_eq_left h.1, ite_eq_right hx] at l
        exact t.property.2.not_gt l
      · refine Eventually.of_forall fun ω l => ?_
        exfalso
        change g q ω < _ at l
        unfold g at l
        split_ifs at l with p
        · exact h ⟨p,l⟩
        all_goals exact t.property.2.not_gt l
    filter_upwards [ae_all_iff.mpr this] with ω he l
    obtain ⟨q,k⟩ := (ciInf_lt_iff (bd ω)).mp l
    exact he q k

/-! ## Prefix rectangles -/

@[expose] public def pairs : Set (Set (ℝ × ℝ)) :=
  image2 (· ×ˢ ·) (range Iio) (range Iio)

public lemma piSystem : IsPiSystem pairs := isPiSystem_Iio.prod isPiSystem_Iio

public lemma generate : MeasurableSpace.generateFrom pairs = Prod.instMeasurableSpace := by
  have h : IsCountablySpanning (range (Iio (α := ℝ))) :=
    ⟨fun n => Iio n, fun n => mem_range_self _, eq_univ_of_forall (fun x =>
      mem_iUnion.mpr (exists_nat_gt x))⟩
  exact generateFrom_eq_prod (borel_eq_generateFrom_Iio ℝ).symm
    (borel_eq_generateFrom_Iio ℝ).symm h h

noncomputable section

def X (B : Box) (s : Ioc B.lo B.hi) : Box :=
  B.withBand ⟨B.lo, s, s.property.1, (sub_le_sub s.property.2 le_rfl).trans B.small⟩

def Y (B : Box) (t : Ioc 0 B.h) : Box :=
  ⟨B.band, t, t.property.1.le⟩

def frame (B : Box) (s : Ioc B.lo B.hi) (t : Ioc 0 B.h) : Box :=
  ⟨(X B s).band, t, t.property.1.le⟩

lemma X_le (B s) : X B s ≤ B := ⟨⟨le_rfl, s.property.2⟩, le_rfl⟩
lemma Y_le (B t) : Y B t ≤ B := ⟨le_rfl, t.property.2⟩

lemma frame_X (B s t) : frame B s t ≤ X B s := ⟨le_rfl,t.property.2⟩
lemma frame_Y (B s t) : frame B s t ≤ Y B t := ⟨(X_le B s).1, le_rfl⟩

def support (B : Box) := Ico B.lo B.hi ×ˢ Ico 0 B.h

lemma rect_support (B) : rect B ⊆ support B := prod_mono Ioo_subset_Ico_self Subset.rfl

lemma clip (B) {E} (h : E ∈ pairs) :
    (∀ x ∈ support B, x ∉ E) ∨
    ∃ (s : Ioc B.lo B.hi) (t : Ioc 0 B.h),
      (∀ x ∈ support B, x ∈ E ↔ x.1 < s ∧ x.2 < t) ∧
      E ∩ rect B = rect (frame B s t) := by
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := h
  by_cases hx : ∃ x ∈ support B, x ∈ Iio a ×ˢ Iio b
  swap
  · exact .inl (fun x k l => hx ⟨x,k,l⟩)
  obtain ⟨x,⟨⟨x₁,x₂⟩,⟨x₃,x₄⟩⟩,xa,xb⟩ := hx
  let s : Ioc B.lo B.hi :=
    ⟨min a B.hi, x₁.trans_lt (lt_min xa x₂), min_le_right ..⟩
  let t : Ioc 0 B.h := ⟨min b B.h, x₃.trans_lt (lt_min xb x₄), min_le_right ..⟩
  have h (x) (hx : x ∈ support B) :
      x ∈ Iio a ×ˢ Iio b ↔ x.1 < s ∧ x.2 < t := by
    simp [s,t,hx.1.2,hx.2.2]
  refine .inr ⟨s,t,h, ?_⟩
  ext y
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨r,k⟩ := (h y (rect_support B q)).mp p
    exact ⟨⟨q.1.1,r⟩, q.2.1,k⟩
  · intro p
    have q := rect_mono ((frame_X ..).trans (X_le ..)) p
    exact ⟨(h y (rect_support B q)).mpr ⟨p.1.2,p.2.2⟩, q⟩

public lemma clip_rect (B : Box) {E} (h : E ∈ pairs) :
    E ∩ rect B = ∅ ∨ ∃ A ≤ B, E ∩ rect B = rect A := by
  rcases clip B h with k|⟨s,t,_,e⟩
  · exact .inl (eq_empty_iff_forall_notMem.mpr (fun x hx => k x (rect_support B hx.2) hx.1))
  · exact .inr ⟨_, (frame_X ..).trans (X_le ..), e⟩

/-! ## Joint law -/

variable {C : Sheet} [C.Length] {c : Cell C} (h : c.Realization μ)
include h

lemma prefix_mass (s t) :
    μ.real (event (clock (X c.box s)) ∩ event (clock (Y c.box t))) =
      (frame c.box s t).mass := by
  let A := event (clock (X c.box s))
  let B := event (clock (Y c.box t))
  change μ.real (A ∩ B) = _
  apply le_antisymm
  swap
  · rw [← h.clock_measure ((frame_X ..).trans (X_le ..))]
    apply mono
    filter_upwards [h.clock_mono (frame_X c.box s t) (X_le ..),
      h.clock_mono (frame_Y c.box s t) (Y_le ..)] with _ k l x using ⟨k x,l x⟩
  have mB := h.clock_measure (Y_le c.box t)
  change μ.real B = t * (c.box.hi - c.box.lo) at mB
  change μ.real (A ∩ B) ≤ t * (s - c.box.lo)
  rcases s.property.2.eq_or_lt with e|l
  · rw [e, ← mB]
    exact measureReal_mono inter_subset_right
  -- complementary frame
  let I : Band := ⟨s, c.box.hi, l, (sub_le_sub le_rfl s.property.1.le).trans c.box.small⟩
  let Z := (Y c.box t).withBand I
  have zy : Z ≤ Y c.box t := ⟨⟨s.property.1.le, le_rfl⟩, le_rfl⟩
  have z := zy.trans (Y_le ..)
  have sub : event (clock Z) ≤ᵐ[μ] (B \ (A ∩ B) : Set Ω) := by
    filter_upwards [h.clock_mono zy (Y_le ..), h.clock_excludes z (X_le c.box s) (.inr le_rfl)]
      with _ k l x using ⟨k x, fun y => (l x) y.1⟩
  have u := mono sub
  have m : MeasurableSet (A ∩ B) := (measurableSet_event _).inter (measurableSet_event _)
  rw [h.clock_measure z, measureReal_sdiff inter_subset_right m, mB] at u
  change t * (c.box.hi - s) ≤ _ at u
  linarith only [u]

variable {f : Ω → ℝ × ℝ} (fm : Measurable f)
    (fs : ∀ᵐ ω ∂μ, f ω ∈ support c.box)
    (fx : ∀ s : Ioc c.box.lo c.box.hi,
      {ω | (f ω).1 < s} =ᵐ[μ] event (clock (X c.box s)))
    (fy : ∀ t : Ioc 0 c.box.h,
      {ω | (f ω).2 < t} =ᵐ[μ] event (clock (Y c.box t)))

include fm fs fx fy

lemma joint : MeasurePreserving f μ (volume.restrict (rect c.box)) := by
  have := finite_rect c.box
  have aux (ν₁ ν₂ : Measure (ℝ × ℝ)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (E)
      (e : ν₁.real E = ν₂.real E) : ν₁ E = ν₂ E :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp e
  refine ⟨fm, ext_of_generate_finite pairs generate.symm piSystem ?_ (aux _ _ _ ?_)⟩
  · intro E hE
    have m : MeasurableSet E := generate ▸ MeasurableSpace.measurableSet_generateFrom hE
    apply aux
    rw [Measure.real, Measure.real, Measure.map_apply fm m, Measure.restrict_apply m]
    change μ.real (f ⁻¹' E) = volume.real (E ∩ _)
    rcases clip c.box hE with k|⟨s,t,l,e⟩
    · have e : E ∩ rect c.box = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun x hx => k x (rect_support _ hx.2) hx.1)
      have z : (f ⁻¹' E) =ᵐ[μ] (∅ : Set Ω) :=
        fs.mono (fun _ hx => propext (iff_of_false (k _ hx) id))
      rw [measureReal_congr z, e, measureReal_empty, measureReal_empty]
    · rw [e, volumeReal_rect, ← prefix_mass h]
      apply measureReal_congr
      filter_upwards [fs, fx s, fy t] with _ x p q
      exact propext ((l _ x).trans (and_congr (iff_of_eq p) (iff_of_eq q)))
  · rw [Measure.real, Measure.map_apply fm .univ, preimage_univ, Measure.real, Measure.restrict_apply_univ]
    exact h.total.trans (volumeReal_rect _).symm

omit h fm fs fx fy [IsFiniteMeasure μ] in
public lemma vertical_null {B : Box} (p : MeasurePreserving f μ (volume.restrict (rect B))) (x : ℝ) :
    ∀ᵐ ω ∂μ, (f ω).1 ≠ x := by
  refine p.quasiMeasurePreserving.ae (p := fun z => z.1 ≠ x) ?_
  refine ae_restrict_of_ae ?_
  have e : {z : ℝ × ℝ | ¬ z.1 ≠ x} = {x} ×ˢ univ := by ext; simp
  rw [ae_iff, e]
  simp [Measure.volume_eq_prod]

lemma frame_event {A} (ha : A ≤ c.box) :
    (f ⁻¹' rect A) =ᵐ[μ] event (clock A) := by
  have p := joint h fm fs fx fy
  symm
  refine force (measurableSet_event _) ?_ ?_
  swap
  · rw [p.measureReal_preimage (measurable_rect _).nullMeasurableSet, h.clock_measure ha,
      Measure.real, Measure.restrict_apply (measurable_rect _),
      inter_eq_self_of_subset_left (rect_mono ha)]
    exact (volumeReal_rect _).le
  rcases A.h_nonneg.eq_or_lt with z|a
  · have e : event (clock A) =ᵐ[μ] (∅ : Set Ω) := by
      rw [ae_eq_empty, ← measureReal_eq_zero_iff, h.clock_measure ha, Box.mass, ← z, zero_mul]
    exact e.le.trans (Eventually.of_forall (fun _ => False.elim))
  have lower : ∀ᵐ ω ∂μ, ω ∈ event (clock A) → A.lo ≤ (f ω).1 := by
    rcases ha.1.1.eq_or_lt with e|l
    · exact fs.mono (fun _ k _ => e ▸ k.1.1)
    let r : Ioc c.box.lo c.box.hi := ⟨A.lo, l, A.lo_lt_hi.le.trans ha.1.2⟩
    filter_upwards [fx r, h.clock_excludes ha (X_le _ r) (.inr le_rfl)]
      with _ x y a using le_of_not_gt (fun b => y a (x.mp b))
  let s : Ioc c.box.lo c.box.hi := ⟨A.hi, ha.1.1.trans_lt A.lo_lt_hi, ha.1.2⟩
  let t : Ioc 0 c.box.h := ⟨A.h, a, ha.2⟩
  have x : A ≤ X c.box s := ⟨⟨ha.1.1, le_rfl⟩, ha.2⟩
  have y : A ≤ Y c.box t := ⟨ha.1, le_rfl⟩
  filter_upwards [lower, vertical_null p A.lo, fs, fx s, fy t,
      h.clock_mono x (X_le ..), h.clock_mono y (Y_le ..)]
    with _ l n k e g u v b using ⟨⟨(l b).lt_of_ne n.symm, e.mpr (u b)⟩, k.2.1, g.mpr (v b)⟩

end
end Clock

namespace Cell
open Clock

variable {C : Sheet} [C.Length] {c : Cell C}

public lemma Good.exists_stage (hc : c.Good) : ∃ m, c.StageLaws m := by
  obtain ⟨μ, fin, realize⟩ := hc.exists_realization
  have h : c.Realization μ := ⟨hc, fin, realize⟩
  obtain ⟨f,fm,fc,fs,fx⟩ := quantile c.box.lo_lt_hi.le (fun s => event (clock (X c.box s)))
    (fun _ => measurableSet_event _) (fun _ _ le => h.clock_mono ⟨⟨le_rfl,le⟩,le_rfl⟩ (X_le ..))
    (k := c.box.h) (fun s => (h.clock_measure (X_le _ s)).trans (mul_comm ..))
    (h.total.trans (mul_comm ..))
  obtain ⟨g,gm,gc,gs,gy⟩ := quantile c.box.h_nonneg (fun t => event (clock (Y c.box t)))
    (fun _ => measurableSet_event _) (fun _ _ le => h.clock_mono ⟨le_rfl,le⟩ (Y_le ..))
    (k := c.box.ell) (fun t => by rw [sub_zero]; exact h.clock_measure (Y_le ..))
    (by rw [sub_zero]; exact h.total)
  exact ⟨⟨μ, fun ω => (f ω, g ω)⟩, fin, realize,
    joint h (fm.prodMk gm) (fs.and gs) fx gy,
    (fun ω => ⟨fc ω, gc ω⟩),
    fun ha => frame_event h (fm.prodMk gm) (fs.and gs) fx gy ha⟩

end Cell
end OAI.NumberTheory.BSD.RADCOM.Trials
