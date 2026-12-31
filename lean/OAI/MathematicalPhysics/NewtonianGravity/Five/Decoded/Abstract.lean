module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.HistorySpec

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Decoded

open MeasureTheory Filter Topology Set
open scoped FastWave
open scoped FastNormed

@[expose] public section

variable {X : Type}

/-- Weights on successful outcomes; leftover mass assigned to ⊥ (failure). -/
structure Law (p : X → ℝ) : Prop where
  nonneg (x) : 0 ≤ p x
  summable : Summable p
  bound : ∑' x, p x ≤ 1

/-- Quantum and classical windows: convergence facts needed to analyze the limits.
`q h r` denotes the quantum weights, `w r` the classical window weights. -/
structure Quantum (q : ℝ → ℝ → X → ℝ) (w : ℝ → X → ℝ) : Prop where
  law (h r : ℝ) : Law (q h r)
  fixed (r x) : Tendsto (fun h => q h r x) (𝓝[>] 0) (𝓝 (w r x))
  finite (r) : {x | ∃ h, q h r x ≠ 0}.Finite
  lower (r x c) (hc : c < w r x) (R : ℝ → ℝ) (hR : ∀ᶠ h in 𝓝[>] 0, r ≤ R h) :
    ∀ᶠ h in 𝓝[>] 0, c ≤ q h (R h) x
  continuous (h) : Continuous (fun r => ∑' x, q h r x)
  tends (h) : Tendsto (fun r => ∑' x, q h r x) atTop (𝓝 1)

end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type} {X : ι → Type}

@[expose] public section

variable (E X) in
/-- Windows for a family of readings, with successful labels `X i`.
`stable` ensures strong continuity of the projections. -/
structure Experiment where
  axis : ι → Axis
  time : ι → ℝ
  cell : (i : ι) → ℝ → X i → Set (OnePoint E)
  meas (i r x) : MeasurableSet (cell i r x)
  disjoint (i r) : Pairwise (Function.onFun Disjoint (cell i r))
  mono (i x) : Monotone (fun r => cell i r x)
  cover (i) (y : E) : ∃ r x, (y : OnePoint E) ∈ cell i r x
  finite (i r) : {x | (cell i r x).Nonempty}.Finite
  stable (i r x) : ∀ᵐ y : E ∂volume, ∀ᶠ s in 𝓝 r,
    (y : OnePoint E) ∈ cell i s x ↔ (y : OnePoint E) ∈ cell i r x

namespace Experiment

variable (B : Experiment E X) (S : System E) (μ : ProbabilityMeasure (E × E))
  (ψ : ℝ → State E)

/-- List order as in operator product (rightmost test acts first). -/
def history (l : List ι) (r : ℝ) (x : ∀ i, X i) : History E Unit :=
  l.map fun i => (.sharp (B.axis i) (B.cell i r (x i)) (B.meas ..), .const _ (B.time i))

def q (l : List ι) (h r : ℝ) (x : ∀ i, X i) : ℝ :=
  (ψ h).weight ((B.history l r x).op S h ())

def w (r : ℝ) (x : ∀ i, X i) : ℝ :=
  μ.toMeasure.real {z | ∀ i, (B.axis i).proj (S.F (B.time i) z) ∈ B.cell i r (x i)}

end Experiment
end

open LP Sharp
open scoped InnerProductSpace ENNReal

namespace Experiment

/-! ## Bookkeeping for successive resolutions of the identity -/

/-- Subprobability (or probability if `full`), scaled to input mass `m`. -/
structure Weights (full : Prop) (m : ℝ) {A : Type} (p : A → ℝ) : Prop where
  nonneg (x) : 0 ≤ p x
  sum : Summable p
  le : ∑' x, p x ≤ m
  eq (h : full) : ∑' x, p x = m

section
variable {full : Prop} {m : ℝ}

lemma Weights.prod {A D : Type} {p : A → ℝ} (hp : Weights full m p)
    {q : A × D → ℝ} (hq : ∀ a, Weights full (p a) (fun d => q (a, d))) :
    Weights full m q := by
  have h₀ (x) : 0 ≤ q x := (hq x.1).nonneg _
  have hs : Summable (fun a => ∑' d, q (a, d)) :=
    .of_nonneg_of_le (fun _ => tsum_nonneg fun _ => h₀ _) (fun a => (hq a).le) hp.sum
  have ht := (summable_prod_of_nonneg h₀).mpr ⟨fun a => (hq a).sum, hs⟩
  refine ⟨h₀, ht, ?_, fun h => ?_⟩
  · rw [ht.tsum_prod]
    exact (hs.tsum_le_tsum (fun a => (hq a).le) hp.sum).trans hp.le
  · rw [ht.tsum_prod]
    exact (tsum_congr fun a => (hq a).eq h).trans (hp.eq h)

open Classical in
/-- The successive one-step weight rule gives the total weight bound.
In the induction we enumerate assignments on just the current list. -/
lemma chain_weights (defaultTuple : ∀ i, X i)
    (w : List ι → (∀ i, X i) → ℝ) (ini : ∀ x, w [] x = 1)
    (step : ∀ i l x, i ∉ l → Weights full (w l x)
      (fun a => w (i :: l) (Function.update x i a)))
    (l : List ι) (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    Weights full 1 (w l) := by
  have aux (k : List ι) (hk : k.Nodup) :
      ∃ (A : Type) (f : A → ∀ i, X i),
        (∀ a b, (∀ i ∈ k, f a i = f b i) → a = b) ∧
        (∀ x : ∀ i, X i, ∃ a, ∀ i ∈ k, f a i = x i) ∧
        Weights full 1 (w k ∘ f) := by
    induction k with
    | nil =>
      refine ⟨Unit, fun _ => defaultTuple, by simp, by simp, ?_⟩
      simp only [Function.comp_def, ini]
      exact ⟨fun _ => zero_le_one, (hasSum_fintype _).summable, by simp, by simp⟩
    | cons i k ih =>
      obtain ⟨hi, hk⟩ := List.nodup_cons.mp hk
      obtain ⟨A, f, inj, surj, hw⟩ := ih hk
      have ne j (hj : j ∈ k) : j ≠ i := ne_of_mem_of_not_mem hj hi
      refine ⟨A × X i, fun p => Function.update (f p.1) i p.2, ?_, ?_,
        hw.prod (fun a => step i k (f a) hi)⟩
      · rintro ⟨a, x⟩ ⟨b, y⟩ h
        refine Prod.ext (inj a b (fun j hj => ?_)) ?_
        · simpa [ne j hj] using h j (List.mem_cons_of_mem _ hj)
        · simpa using h i List.mem_cons_self
      · intro x
        obtain ⟨a, ha⟩ := surj x
        refine ⟨(a, x i), fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · simp
        · simpa [ne j hj] using ha j hj
  obtain ⟨A, f, inj, surj, hw⟩ := aux l nd
  let e := Equiv.ofBijective f ⟨fun _ _ h => inj _ _ (fun i _ => congrFun h i), fun x =>
    let ⟨a, ha⟩ := surj x
    ⟨a, funext fun i => ha i (all i)⟩⟩
  refine ⟨?_, e.summable_iff.mp hw.sum, ?_, fun h => ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := e.surjective x
    exact hw.nonneg a
  · exact (e.tsum_eq _).symm.trans_le hw.le
  · exact (e.tsum_eq _).symm.trans (hw.eq h)

end

lemma Weights.partition {full : Prop} {A Y : Type} [Countable A] [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {s : A → Set Y} (m : ∀ a, MeasurableSet (s a))
    (disj : Pairwise (Function.onFun Disjoint s)) (cover : full → ⋃ a, s a = univ) :
    Weights full (μ.real univ) (fun a => μ.real (s a)) := by
  have h : μ (⋃ a, s a) = ∑' a, μ (s a) := measure_iUnion disj m
  have e : μ.real (⋃ a, s a) = ∑' a, μ.real (s a) := by
    simp only [measureReal_def, h, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  refine ⟨fun _ => measureReal_nonneg, ENNReal.summable_toReal (h ▸ measure_ne_top _ _), ?_,
    fun hf => ?_⟩
  · exact e.symm.trans_le (measureReal_mono (subset_univ _))
  · rw [← e, cover hf]

/-! ## One cut on a purified vector -/

section
variable {H Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasureSpace Y] (U : H ≃ₗᵢ[ℂ] Wave Y)

def mass (v : LP H) : Measure Y :=
  Measure.sum fun n => sqLaw (U (v n))

lemma mass_univ' (v : LP H) : mass U v univ = ENNReal.ofReal (‖v‖ ^ 2) := by
  simp_rw [mass, Measure.sum_apply _ MeasurableSet.univ, sqLaw_univ, U.norm_map]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) v.hasSum_sq.summable,
    v.hasSum_sq.tsum_eq]

instance (v : LP H) : IsFiniteMeasure (mass U v) where
  measure_univ_lt_top := by rw [mass_univ']; exact ENNReal.ofReal_lt_top

lemma mass_univ (v : LP H) : (mass U v).real univ = ‖v‖ ^ 2 := by
  rw [measureReal_def, mass_univ', ENNReal.toReal_ofReal (sq_nonneg _)]

variable {s t : Set Y}

lemma cut_mass (m : MeasurableSet s) (v : LP H) :
    ‖lift (cut U s) v‖ ^ 2 = (mass U v).real s := by
  rw [measureReal_def, mass, Measure.sum_apply _ m,
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), ← (lift _ v).hasSum_sq.tsum_eq]
  exact tsum_congr (fun _ => cut_norm U m _)

lemma cut_le (m : MeasurableSet s) (v : LP H) : ‖lift (cut U s) v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), cut_mass U m, ← mass_univ U v]
  exact measureReal_mono (subset_univ _)

/-- The inner product against `v` barely changes under an enlarged cut if
`v` already almost passes the original cut. -/
lemma cut_error (ms : MeasurableSet s) (mt : MeasurableSet t) (h : s ⊆ t)
    (v w : LP H) (hw : ‖w‖ ≤ 1) :
    ‖⟪v, w⟫_ℂ - ⟪v, lift (cut U t) w⟫_ℂ‖ ≤
      Real.sqrt (‖v‖ ^ 2 - ‖lift (cut U s) v‖ ^ 2) := by
  have e : ⟪lift (cut U tᶜ) v, w⟫_ℂ = ⟪v, w⟫_ℂ - ⟪v, lift (cut U t) w⟫_ℂ := by
    refine (hasSum_inner ..).unique <|
      ((hasSum_inner ..).sub (hasSum_inner ..)).congr_fun fun n => ?_
    rw [lift_apply, cut_inner U mt.compl, cut_compl U mt, inner_sub_right]
    rfl
  rw [← e]
  refine (norm_inner_le_norm ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (Real.le_sqrt_of_sq_le ?_))
  rw [cut_mass U ms, cut_mass U mt.compl, ← mass_univ U v,
    ← measureReal_add_measureReal_compl ms, add_sub_cancel_left]
  exact measureReal_mono (compl_subset_compl.mpr h)

end

/-! ## Outcome weights up to and including infinite radius -/

variable (B : Experiment E X) (S : System E) (μ : ProbabilityMeasure (E × E))
  (ψ : ℝ → State E)

def window (i : ι) : Option ℝ → X i → Set (OnePoint E)
  | some r, x => B.cell i r x
  | none, x => ⋃ r, B.cell i r x

lemma measurable_window (i r x) : MeasurableSet (B.window i r x) := by
  cases r with
  | some => exact B.meas ..
  | none => exact .iUnion_of_monotone (B.mono i x) (fun _ => B.meas ..)

def area (i : ι) (r : Option ℝ) (x : X i) : Set E := OnePoint.some ⁻¹' B.window i r x

lemma measurable_area (i r x) : MeasurableSet (B.area i r x) :=
  OnePoint.continuous_coe.measurable (B.measurable_window ..)

lemma disjoint_area (i r) : Pairwise (Function.onFun Disjoint (B.area i r)) := by
  intro x y h
  refine disjoint_left.mpr fun z hx hy => ?_
  cases r with
  | some r => exact disjoint_left.mp (B.disjoint i r h) hx hy
  | none =>
    obtain ⟨r, hx⟩ := mem_iUnion.mp hx
    obtain ⟨s, hy⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (B.disjoint i (max r s) h)
      (B.mono i x (le_max_left ..) hx) (B.mono i y (le_max_right ..) hy)

lemma cover_area (i) : ⋃ x, B.area i none x = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨r, x, hx⟩ := B.cover i z
  exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨r, hx⟩⟩

def basis (h : ℝ) (i : ι) : Wave E ≃ₗᵢ[ℂ] Wave E :=
  (Hamilton.evolution S.pot h (B.time i)).trans ((B.axis i).repr h)

def op (h : ℝ) (l : List ι) (r : Option ℝ) (x : ∀ i, X i) : Wave E →L[ℂ] Wave E :=
  History.op S h () <| l.map fun i =>
    (.sharp (B.axis i) _ (B.measurable_window i r (x i)), .const _ (B.time i))

lemma op_nil (h r x) : B.op S h [] r x = .id .. := by
  simp only [op, List.map_nil, History.op]

lemma op_cons (h i l r x) : B.op S h (i :: l) r x =
    cut (B.basis S h i) (B.area i r (x i)) ∘L B.op S h l r x := by
  rw [op, List.map_cons, History.op]
  rfl

/-- Purified history vector. -/
def out (h : ℝ) (l : List ι) (r : Option ℝ) (x : ∀ i, X i) : LP (Wave E) :=
  lift (B.op S h l r x) (ψ h).purify

lemma norm_out (h l r x) :
    ‖B.out S ψ h l (some r) x‖ ^ 2 = B.q S ψ l h r x :=
  ((ψ h).weight_eq _).symm

lemma out_nil (h r x) : B.out S ψ h [] r x = (ψ h).purify := by
  rw [out, op_nil]; rfl

lemma out_cons (h i l r x) : B.out S ψ h (i :: l) r x =
    lift (cut (B.basis S h i) (B.area i r (x i))) (B.out S ψ h l r x) := by
  rw [out, op_cons, lift_comp]; rfl

open Classical in
lemma out_update (h i l r x a) (hi : i ∉ l) :
    B.out S ψ h l r (Function.update x i a) = B.out S ψ h l r x := by
  induction l with
  | nil => rw [out_nil, out_nil]
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [out_cons, ih hi.2, Function.update_of_ne (Ne.symm hi.1), ← out_cons]

lemma out_le (h l r x) : ‖B.out S ψ h l r x‖ ≤ 1 := by
  induction l with
  | nil => rw [out_nil, (ψ h).norm_purify]
  | cons i l ih =>
    rw [out_cons]
    exact (cut_le _ (B.measurable_area ..) _).trans ih

lemma weights [∀ i, Countable (X i)] (h l r) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    Weights (r = none) 1 (fun x => ‖B.out S ψ h l r x‖ ^ 2) := by
  classical
  refine chain_weights (fun i => (B.cover i 0).choose_spec.choose)
    (fun l x => ‖B.out S ψ h l r x‖ ^ 2) ?_ ?_ l hl hall
  · intro x
    rw [out_nil, (ψ h).norm_purify, one_pow]
  · intro i k x hi
    simp only [out_cons, Function.update_self, out_update _ _ _ _ _ _ _ _ _ hi,
      cut_mass _ (B.measurable_area ..)]
    rw [← mass_univ (B.basis S h i)]
    exact Weights.partition _ (B.measurable_area i r) (B.disjoint_area ..)
      (by rintro rfl; exact B.cover_area i)

lemma law [∀ i, Countable (X i)] (l) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (h r) :
    Law (B.q S ψ l h r) := by
  have hw := B.weights S ψ h l (some r) hl hall
  simp only [norm_out] at hw
  exact ⟨hw.nonneg, hw.sum, hw.le⟩

/-! ## Continuity and exhaustion -/

lemma cells (h l r x) (hne : B.out S ψ h l r x ≠ 0) :
    ∀ i ∈ l, (B.area i r (x i)).Nonempty := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [out_cons] at hne
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · by_contra he
      have hp := sq_pos_of_pos (norm_pos_iff.mpr hne)
      rw [cut_mass _ (B.measurable_area ..), not_nonempty_iff_eq_empty.mp he,
        measureReal_empty] at hp
      exact lt_irrefl _ hp
    · exact ih (fun he => hne (by rw [he, map_zero])) i hi

lemma local_finite [Finite ι] (l) (hall : ∀ i, i ∈ l) (r) :
    {x | ∃ h, ∃ s ≤ r, B.q S ψ l h s x ≠ 0}.Finite := by
  refine (Set.Finite.pi' (fun i => B.finite i r)).subset ?_
  rintro x ⟨h, s, hs, hne⟩ i
  rw [← norm_out] at hne
  obtain ⟨y, hy⟩ := B.cells S ψ h l (some s) x
    (fun he => hne (by rw [he, norm_zero]; simp)) i (hall i)
  exact ⟨↑y, B.mono i (x i) hs hy⟩

lemma stable_limit (h l) {f : Filter ℝ} [f.IsCountablyGenerated] {r : Option ℝ}
    (hr : ∀ i x, ∀ᵐ y, ∀ᶠ s in f, y ∈ B.area i (some s) x ↔ y ∈ B.area i r x)
    (x : ∀ i, X i) :
    Tendsto (fun s => B.q S ψ l h s x) f (𝓝 (‖B.out S ψ h l r x‖ ^ 2)) := by
  have hs : Strong f (fun s => B.op S h l (some s) x) (B.op S h l r x) := by
    induction l with
    | nil =>
      simp only [op_nil]
      exact ⟨fun _ _ => le_rfl, fun h => h⟩
    | cons i l ih =>
      simp only [op_cons]
      exact (strong_cut _ (fun _ => B.measurable_area ..) (B.measurable_area ..)
        (hr ..)).comp ih
  rw [out, ← Ensemble.weight_eq]
  exact hs.weight (ψ h)

lemma continuous_total [Finite ι] (l) (hall : ∀ i, i ∈ l) (h) :
    Continuous (fun r => ∑' x, B.q S ψ l h r x) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  have ht (x) : Tendsto (fun s => B.q S ψ l h s x) (𝓝 r) (𝓝 (B.q S ψ l h r x)) := by
    rw [← norm_out B S ψ h l r x]
    exact B.stable_limit S ψ h l (r := some r) (f := 𝓝 r) (fun i a => B.stable i r a) x
  obtain ⟨R, hR⟩ := exists_gt r
  let J := (B.local_finite S ψ l hall R).toFinset
  have eq s (hs : s ≤ R) : ∑' x, B.q S ψ l h s x = ∑ x ∈ J, B.q S ψ l h s x :=
    tsum_eq_sum (fun x hx => by
      by_contra hne
      exact hx ((Finite.mem_toFinset _).mpr ⟨h, s, hs, hne⟩))
  rw [ContinuousAt, eq r hR.le]
  exact (tendsto_finsetSum J (fun x _ => ht x)).congr'
    ((eventually_le_nhds hR).mono fun s hs => (eq s hs).symm)

lemma stable_none (i x) :
    ∀ᵐ y, ∀ᶠ s in atTop, y ∈ B.area i (some s) x ↔ y ∈ B.area i none x := by
  refine .of_forall fun y => ?_
  by_cases hy : y ∈ B.area i none x
  · obtain ⟨r, hr⟩ := mem_iUnion.mp hy
    exact (eventually_ge_atTop r).mono fun s hs => iff_of_true (B.mono i x hs hr) hy
  exact .of_forall fun s => iff_of_false (fun hx => hy (mem_iUnion.mpr ⟨s, hx⟩)) hy

lemma tends_total [∀ i, Countable (X i)] (l) (hl : l.Nodup) (hall : ∀ i, i ∈ l) (h) :
    Tendsto (fun r => ∑' x, B.q S ψ l h r x) atTop (𝓝 1) := by
  have hw := B.weights S ψ h l none hl hall
  have law := B.law S ψ l hl hall h
  refine tendsto_order.2 ⟨fun a ha => ?_, fun _ hb =>
    .of_forall fun r => (law r).bound.trans_lt hb⟩
  rw [← hw.eq rfl] at ha
  obtain ⟨J, hJ⟩ := (hw.sum.hasSum.eventually (lt_mem_nhds ha)).exists
  have ht := tendsto_finsetSum J (fun x _ => B.stable_limit S ψ h l B.stable_none x)
  exact (ht.eventually (lt_mem_nhds hJ)).mono fun r hr =>
    lt_of_lt_of_le hr ((law r).summable.sum_le_tsum J (fun x _ => (law r).nonneg x))

/-! ## The semiclassical limit -/

/-- Limit for all covering lists (allowing repeats) of the same fixed windows. -/
def SameEvent (r : ℝ) (x : ∀ i, X i) (w : ℝ) : Prop :=
  ∀ l, (∀ i, i ∈ l) → Tendsto (fun h => B.q S ψ l h r x) (𝓝[>] 0) (𝓝 w)

lemma same_event
    (good : ∀ᵐ z ∂μ.toMeasure, ∀ t, z ∈ S.good t)
    (clear : ∀ i r x, ∀ᵐ z ∂μ.toMeasure,
      (B.axis i).proj (S.F (B.time i) z) ∉ frontier (B.cell i r x))
    (hh : Histories S Unit (𝓝[>] 0) id ψ μ)
    (r x) : B.SameEvent S ψ r x (B.w S μ r x) := by
  intro l hall
  have hs : (B.history l r x).Sharp := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    trivial
  have hg : () ∈ (B.history l r x).good S μ := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact (good.mono fun _ hz => hz (B.time i)).and (clear i r (x i))
  have e : (B.history l r x).event S () =
      {z | ∀ i, (B.axis i).proj (S.F (B.time i) z) ∈ B.cell i r (x i)} := by
    ext z
    simp [History.event, history, hall, Observation.symbol, Set.indicator]
  rw [w, ← e]
  exact (hh.probability _ hs).tendsto hg tendsto_const_nhds

lemma telescope {r x w} (he : B.SameEvent S ψ r x w)
    (l : List ι) (hall : ∀ i, i ∈ l)
    (R : ℝ → ℝ) (hR : ∀ᶠ h in 𝓝[>] 0, r ≤ R h) :
    let v := fun h => B.out S ψ h l (some r) x
    ∀ k, Tendsto (fun h => ⟪v h, (ψ h).purify⟫_ℂ - ⟪v h, B.out S ψ h k (some (R h)) x⟫_ℂ)
      (𝓝[>] 0) (𝓝 0) := by
  intro v k
  induction k with
  | nil => simp [out_nil]
  | cons i k ih =>
    -- Appending test i to the original history gives the same limit;
    -- so the squared norm lost to that test tends to zero on v.
    have hdiff := ((he l hall).sub (he (i :: l)
      (fun j => List.mem_cons_of_mem _ (hall j)))).sqrt
    rw [sub_self, Real.sqrt_zero] at hdiff
    refine ih.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hdiff)
    filter_upwards [hR] with h hh
    rw [dist_sub_left, dist_eq_norm, ← norm_out, ← norm_out, out_cons, out_cons]
    refine cut_error _ (B.measurable_area ..) (B.measurable_area ..) ?_ _ _ (B.out_le ..)
    exact preimage_mono (B.mono i (x i) hh)

lemma lower_sq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v y : H) :
    ‖v‖ ^ 2 - 2 * RCLike.re ((⟪v, u⟫_ℂ - ⟪v, y⟫_ℂ) - (⟪v, u⟫_ℂ - ⟪v, v⟫_ℂ)) ≤ ‖y‖ ^ 2 := by
  rw [sub_sub_sub_cancel_left, map_sub, inner_self_eq_norm_sq]
  have h := sq_nonneg ‖v - y‖
  rw [norm_sub_sq (𝕜 := ℂ)] at h
  linarith only [h]

lemma lower {r x w} (he : B.SameEvent S ψ r x w)
    (l : List ι) (hall : ∀ i, i ∈ l) (c : ℝ) (hc : c < w)
    (R : ℝ → ℝ) (hR : ∀ᶠ h in 𝓝[>] 0, r ≤ R h) :
    ∀ᶠ h in 𝓝[>] 0, c ≤ B.q S ψ l h (R h) x := by
  -- Compare enlarged and original overlaps with v by telescoping both chains.
  have d := (B.telescope S ψ he l hall R hR l).sub
    (B.telescope S ψ he l hall (fun _ => r) (.of_forall fun _ => le_rfl) l)
  have ht := (he l hall).sub (((Complex.continuous_re.tendsto _).comp d).const_mul 2)
  rw [sub_self, Complex.zero_re, mul_zero, sub_zero] at ht
  filter_upwards [ht.eventually (lt_mem_nhds hc)] with h hh
  refine le_trans (le_of_lt hh) ?_
  rw [← norm_out, ← norm_out]
  exact lower_sq ..

public theorem quantum [Finite ι] [∀ i, Countable (X i)]
    (good : ∀ᵐ z ∂μ.toMeasure, ∀ t, z ∈ S.good t)
    (clear : ∀ i r x, ∀ᵐ z ∂μ.toMeasure,
      (B.axis i).proj (S.F (B.time i) z) ∉ frontier (B.cell i r x))
    (hh : Histories S Unit (𝓝[>] 0) id ψ μ)
    (l : List ι) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    Quantum (B.q S ψ l) (B.w S μ) := by
  have he := B.same_event S μ ψ good clear hh
  exact {
    law := B.law S ψ l hl hall
    fixed := fun r x => he r x l hall
    finite := fun r => (B.local_finite S ψ l hall r).subset
      (fun _ ⟨h, hn⟩ => ⟨h, r, le_rfl, hn⟩)
    lower := fun r x => B.lower S ψ (he r x) l hall
    continuous := B.continuous_total S ψ l hall
    tends := B.tends_total S ψ l hl hall
  }

end Experiment
end OAI.MathematicalPhysics.NewtonianGravity.Five.Decoded
