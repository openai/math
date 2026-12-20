module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Fraction
public import OAI.NumberTheory.BSD.RADCOM.C07.A.SyntaxBasic

/-!
# Event fractions

API for event probabilities, including independence via splicing
noise coordinates.

Two versions: `share` works at a fixed clock, with the caps `h i`
also fixed at that clock. `frac` takes caps depending on the
log-frequency.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones

open MeasureTheory Set Filter

namespace noise

theorem eval (i : ℕ) : MeasurePreserving (fun u => u i) noise intervalLaw :=
  measurePreserving_eval_infinitePi (fun _ => intervalLaw) i

theorem support : ∀ᵐ u ∂noise, ∀ i, u i ∈ Ioc (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i =>
    (eval i).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioc)

theorem splice (s : Finset ℕ) :
    MeasurePreserving (fun uv i => if i ∈ s then uv.1 i else uv.2 i)
      (noise.prod noise) noise := by
  let f (uv : (ℕ → ℝ) × (ℕ → ℝ)) (i : ℕ) :=
    if i ∈ s then uv.1 i else uv.2 i
  have mf : Measurable f := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ s
    · simp only [f, ite_eq_left hi]; fun_prop
    · simp only [f, ite_eq_right hi]; fun_prop
  refine ⟨mf, Measure.eq_infinitePi _ ?_⟩
  intro a t ht
  have eq : f ⁻¹' (a : Set ℕ).pi t =
      ((↑(a ∩ s) : Set ℕ).pi t) ×ˢ ((↑(a \ s) : Set ℕ).pi t) := by
    ext uv
    constructor
    · intro h
      change f uv ∈ (a : Set ℕ).pi t at h
      constructor
      · intro i hi
        obtain ⟨ha,hs⟩ := Finset.mem_inter.mp hi
        simpa only [f, ite_eq_left hs] using h i ha
      · intro i hi
        obtain ⟨ha,hs⟩ := Finset.mem_sdiff.mp hi
        simpa only [f, ite_eq_right hs] using h i ha
    · rintro ⟨l,r⟩ i hi
      by_cases hs : i ∈ s
      · simpa only [f, ite_eq_left hs] using l i (Finset.mem_inter.mpr ⟨hi,hs⟩)
      · simpa only [f, ite_eq_right hs] using r i (Finset.mem_sdiff.mpr ⟨hi,hs⟩)
  rw [Measure.map_apply mf (.pi (to_countable _) (fun i _ => ht i)),
    eq, Measure.prod_prod]
  unfold noise
  rw [Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_inter_mul_prod_sdiff ..

/-- Redeal one coordinate. -/
theorem renew (i : ℕ) :
    MeasurePreserving (fun ru j => if j = i then ru.1 else ru.2 j)
      (intervalLaw.prod noise) noise := by
  let upd (ru : ℝ × (ℕ → ℝ)) (j : ℕ) := if j = i then ru.1 else ru.2 j
  have m : Measurable upd := by
    apply Measurable.of_eval
    intro j
    by_cases h : j = i
    · simp only [upd, ite_eq_left h]; fun_prop
    · simp only [upd, ite_eq_right h]; fun_prop
  have h := (eval i).prod (MeasurePreserving.id noise)
  refine ⟨m, ?_⟩
  rw [← h.map_eq, Measure.map_map m h.measurable]
  have eq : upd ∘ (Prod.map (fun u : ℕ → ℝ => u i) id) =
      fun uv j => if j ∈ ({i} : Finset ℕ) then uv.1 j else uv.2 j := by
    funext uv j
    by_cases hj : j = i <;> simp [upd, hj]
  rw [eq]
  exact (splice {i}).map_eq

end noise

namespace Event

variable {e f : Event} {x : ℝ × ℝ} {h k u : ℕ → ℝ}
  {H K : ℕ → ℝ → ℝ} {B B' : Box} {s t : Finset ℕ}
  {X : Type*} [MeasurableSpace X] {n : X → ℕ → ℝ} {z : X → ℝ × ℝ}

/-! ### Measurability -/

private theorem meas_holds_aux
    (hm : ∀ a ∈ e.vars, MeasurableSet {j | a.Holds (z j) (n j)}) :
    MeasurableSet {j | e.Holds (z j) (n j)} := by
  induction e with
  | var => exact hm _ (mem_singleton _)
  | top => exact MeasurableSet.univ
  | bot => exact MeasurableSet.empty
  | sup _ _ ih jh =>
    exact (ih fun a ha => hm a (.inl ha)).union (jh fun a ha => hm a (.inr ha))
  | inf _ _ ih jh =>
    exact (ih fun a ha => hm a (.inl ha)).inter (jh fun a ha => hm a (.inr ha))

theorem Valid.meas_holds (he : e.Valid B s) (hz : Measurable z)
    (hn : ∀ i ∈ s, Measurable fun j => n j i) :
    MeasurableSet {j | e.Holds (z j) (n j)} := by
  apply meas_holds_aux
  rintro (a | b) ha
  · have va := Atom.valid_cone.mp (he _ ha)
    exact measurableSet_le (Finset.measurable_fun_sum _ fun i hi => hn i (va.sub hi))
      (va.price.surplus.measurable.comp hz)
  · exact Cell.measurableSet_half.preimage hz

theorem meas_holds_at (e : Event) (x : ℝ × ℝ)
    (hn : ∀ i, Measurable fun j => n j i) :
    MeasurableSet {j | e.Holds x (n j)} := by
  apply meas_holds_aux
  rintro (a | b) _
  · exact measurableSet_le (Finset.measurable_fun_sum _ fun i _ => hn i) measurable_const
  · exact Cell.measurableSet_half.preimage measurable_const

theorem meas_region : MeasurableSet (e.region h x) :=
  meas_holds_at e x (fun i => (measurable_pi_apply i).mul_const _)

theorem Valid.meas_share {g : X → ℕ → ℝ}
    (he : e.Valid B s) (hz : Measurable z) (hg : ∀ i ∈ s, Measurable fun j => g j i) :
    Measurable fun j => e.share (g j) (z j) := by
  have hm : MeasurableSet {ju : X × (ℕ → ℝ) | e.Holds (z ju.1) (fun i => ju.2 i * g ju.1 i)} :=
    he.meas_holds (hz.comp measurable_fst) fun i hi =>
      ((measurable_pi_apply i).comp measurable_snd).mul ((hg i hi).comp measurable_fst)
  exact (measurable_measure_prodMk_left (ν := noise) hm).ennreal_toReal

theorem Valid.meas_frac (he : e.Valid B s) (hH : ∀ i ∈ s, Measurable (H i)) :
    Measurable (e.frac H) :=
  he.meas_share measurable_id fun i hi => (hH i hi).comp measurable_fst

theorem mem_region : u ∈ e.region h x ↔ e.Holds x (fun i => u i * h i) := Iff.rfl

theorem share_nonneg : 0 ≤ e.share h x := measureReal_nonneg
theorem share_le_one : e.share h x ≤ 1 := measureReal_le_one
theorem norm_share_le : ‖e.share h x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg share_nonneg]; exact share_le_one

theorem frac_nonneg : 0 ≤ e.frac H x := share_nonneg
theorem frac_le_one : e.frac H x ≤ 1 := share_le_one
theorem norm_frac_le : ‖e.frac H x‖ ≤ 1 := norm_share_le

theorem Valid.integrable_frac {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (he : e.Valid B s) (hH : ∀ i ∈ s, Measurable (H i)) :
    Integrable (e.frac H) μ :=
  .of_bound (he.meas_frac hH).aestronglyMeasurable 1 (.of_forall fun _ => norm_frac_le)

theorem Valid.integrableOn_frac {μ : Measure (ℝ × ℝ)} {d : Set (ℝ × ℝ)}
    (he : e.Valid B s) (hH : ∀ i ∈ s, Measurable (H i)) (hd : μ d < ⊤) :
    IntegrableOn (e.frac H) d μ := by
  have := isFiniteMeasure_restrict.mpr hd.ne
  exact he.integrable_frac hH

/-! ### Order -/

theorem share_le (hh : ∀ u : ℕ → ℝ, (∀ i, u i ∈ Ioc (0 : ℝ) 1) →
    e.Holds x (fun i => u i * h i) → f.Holds x (fun i => u i * k i)) :
    e.share h x ≤ f.share k x := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [noise.support] with u hu using hh u hu

theorem share_eq (hh : ∀ u : ℕ → ℝ, (∀ i, u i ∈ Ioc (0 : ℝ) 1) →
    (e.Holds x (fun i => u i * h i) ↔ f.Holds x (fun i => u i * k i))) :
    e.share h x = f.share k x :=
  (share_le fun u hu => (hh u hu).mp).antisymm (share_le fun u hu => (hh u hu).mpr)

theorem frac_le (hh : ∀ u : ℕ → ℝ, (∀ i, u i ∈ Ioc (0 : ℝ) 1) →
    e.Holds x (fun i => u i * H i x.1) → f.Holds x (fun i => u i * K i x.1)) :
    e.frac H x ≤ f.frac K x :=
  share_le hh

theorem frac_eq (hh : ∀ u : ℕ → ℝ, (∀ i, u i ∈ Ioc (0 : ℝ) 1) →
    (e.Holds x (fun i => u i * H i x.1) ↔ f.Holds x (fun i => u i * K i x.1))) :
    e.frac H x = f.frac K x :=
  share_eq hh

theorem Valid.share_anti (he : e.Valid B s) (hh : ∀ i ∈ s, h i ≤ k i) :
    e.share k x ≤ e.share h x :=
  share_le fun _ hu => he.holds_anti fun i hi =>
    mul_le_mul_of_nonneg_left (hh i hi) (hu i).1.le

theorem Valid.share_congr (he : e.Valid B s) (hh : ∀ i ∈ s, h i = k i) :
    e.share h x = e.share k x :=
  share_eq fun _ _ => he.holds_congr fun i hi => by rw [hh i hi]

theorem Valid.frac_anti (he : e.Valid B s) (hh : ∀ i ∈ s, H i x.1 ≤ K i x.1) :
    e.frac K x ≤ e.frac H x :=
  he.share_anti hh

theorem Valid.frac_congr (he : e.Valid B s) (hh : ∀ i ∈ s, H i x.1 = K i x.1) :
    e.frac H x = e.frac K x :=
  he.share_congr hh

@[simp] theorem share_top : share .top h x = 1 := by
  change noise.real univ = _
  simp
@[simp] theorem share_bot : share .bot h x = 0 := measureReal_empty
@[simp] theorem frac_top : frac .top H x = 1 := share_top
@[simp] theorem frac_bot : frac .bot H x = 0 := share_bot

theorem share_zero
    (hh : ∀ u : ℕ → ℝ, (∀ i, u i ∈ Ioc (0 : ℝ) 1) → ¬ e.Holds x (fun i => u i * h i)) :
    e.share h x = 0 := by
  rw [← share_bot (h := h) (x := x)]
  exact share_eq fun u hu => iff_false_intro (hh u hu)

theorem share_one
    (hh : ∀ u : ℕ → ℝ, (∀ i, u i ∈ Ioc (0 : ℝ) 1) → e.Holds x (fun i => u i * h i)) :
    e.share h x = 1 := by
  rw [← share_top (h := h) (x := x)]
  exact share_eq fun u hu => iff_true_intro (hh u hu)

theorem share_val :
    share (.sup e f) h x + share (.inf e f) h x = e.share h x + f.share h x :=
  measureReal_union_add_inter meas_region
theorem frac_val :
    frac (.sup e f) H x + frac (.inf e f) H x = e.frac H x + f.frac H x :=
  share_val

theorem share_box : (box B).share h x = (B.cell.half.indicator (fun _ => (1 : ℝ))) x := by
  by_cases hx : x ∈ B.cell.half
  · rw [indicator_of_mem hx]
    exact share_one fun _ _ => hx
  · rw [indicator_of_notMem hx]
    exact share_zero fun _ _ => hx

theorem frac_box : (box B).frac H x = (B.cell.half.indicator (fun _ => (1 : ℝ))) x :=
  share_box

theorem frac_inf_box : frac (.inf e (box B)) H x = B.cell.half.indicator (e.frac H) x := by
  by_cases hx : x ∈ B.cell.half
  · rw [indicator_of_mem hx]
    exact frac_eq fun _ _ => and_iff_left hx
  · rw [indicator_of_notMem hx]
    exact share_zero fun _ _ hh => hx hh.2

/-! ### Independence -/

theorem Valid.share_disjoint (he : e.Valid B s) (hf : f.Valid B' t) (hd : Disjoint s t) :
    share (.inf e f) h x = e.share h x * f.share h x := by
  unfold share
  rw [← (noise.splice s).measureReal_preimage meas_region.nullMeasurableSet]
  have eq :
      (fun uv : (ℕ → ℝ) × (ℕ → ℝ) => fun i => if i ∈ s then uv.1 i else uv.2 i) ⁻¹'
        region (.inf e f) h x = (e.region h x ×ˢ f.region h x) := by
    ext uv
    simp only [mem_preimage, mem_region, holds_inf, mem_prod]
    apply and_congr
    · exact he.holds_congr fun i hi => by rw [ite_eq_left hi]
    · exact hf.holds_congr fun i hi => by rw [ite_eq_right (Finset.disjoint_right.mp hd hi)]
  rw [eq]
  simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]

theorem Valid.frac_disjoint (he : e.Valid B s) (hf : f.Valid B' t) (hd : Disjoint s t) :
    frac (.inf e f) H x = e.frac H x * f.frac H x :=
  he.share_disjoint hf hd

end Event

variable {Λ : Type*}

theorem Shape.meas_cap (sh : Shape) (p : Pairing Λ) (i : ℕ) :
    Measurable (sh.cap p i) := by
  unfold cap Cones.cap harm
  fun_prop

theorem Cell.measure_half_lt_top (c : Cell) (μ : Measure (ℝ × ℝ))
    [IsFiniteMeasureOnCompacts μ] : μ c.half < ⊤ :=
  (measure_mono Cell.half_subset).trans_lt Cell.compact_closed.measure_lt_top

theorem Event.Valid.integrableOn_half {B : Box} {s : Finset ℕ} {e : Event}
    (he : e.Valid B s) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasureOnCompacts μ]
    (sh : Shape) (p : Pairing Λ) (c : Cell) :
    IntegrableOn (e.frac (sh.cap p)) c.half μ :=
  he.integrableOn_frac (fun _ _ => sh.meas_cap _ _) (c.measure_half_lt_top μ)

end OAI.NumberTheory.BSD.RADCOM.Cones
