module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Experiment
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Four.Measure
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Fiber
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Levels.Chart

open Filter Function MeasureTheory Metric Module Set
open scoped ENNReal Topology FastNormed

/-! ## Mixture assembly -/

section Assembly

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [Rep X]

/-- There is a computable probability with continuous positive density
which also gives a way to price subsets in effectively compact pieces of `S`. -/
def HasMajorant (o : Oracle) (μ : Measure X) (S : Set X) : Prop :=
  ∃ ν : Measure X, IsProbabilityMeasure ν ∧ Comp o ν ∧ PosDensity ν μ S ∧
    ∀ K : ℕ → Set X,
      Comp o (fun i (U : Set X) => K i ⊆ U) →
      (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ S) →
      ∃ c : ℕ → ℕ, Comp o c ∧ ∀ i, μ.restrict (K i) ≤ c i • ν

variable {o : Oracle} {S : Set X} {μ ν : Measure X}

/-- Normalize the candidate measure. A positive lower-semicomputable minorant
of the density will let us find lower bounds on compact pieces. We allow an
arbitrary constant scale `c` on the reference measure. -/
lemma normalize [T2Space X] [OpensMeasurableSpace X] [TopRep X]
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (hne : μ ≠ 0) (hs : ∀ᵐ x ∂μ, x ∈ S)
    {d : X → ℝ} (hd : Measurable d) (hcd : ContinuousOn d S)
    (hd' : ν = μ.withDensity fun x => ENNReal.ofReal (d x))
    (hv : Comp o ν) (hu : Comp o (upper (ν univ))) (hf : ν univ ≠ ∞)
    {w : X → ℝ≥0∞} (cw : Comp o (fun x => lower (w x)))
    (hw : ∀ x, w x ≤ ENNReal.ofReal (d x)) (hp : ∀ x ∈ S, w x ≠ 0) :
    HasMajorant o (c • μ) S := by
  have pd (x) (h : x ∈ S) : 0 < d x :=
    ENNReal.ofReal_pos.mp ((pos_iff_ne_zero.mpr (hp x h)).trans_le (hw x))
  have hpos : ν univ ≠ 0 := by
    have h : PosDensity ν μ S := ⟨d, hd, hcd, pd, hd'⟩
    exact fun he => Measure.measure_univ_ne_zero.mpr hne (h.ac' hs he)
  refine ⟨(ν univ)⁻¹ • ν, ⟨ENNReal.inv_mul_cancel hpos hf⟩, ?_, ?_, ?_⟩
  · exact comp_measure_iff.mpr (EffENNReal.lower_mul (EffENNReal.lower_inv hu.const)
      (comp_measure_iff.mp hv))
  · let a := c⁻¹ * (ν univ)⁻¹
    have hat : a ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc) (ENNReal.inv_ne_top.mpr hpos)
    have hap : 0 < a.toReal := ENNReal.toReal_pos
      (mul_ne_zero (ENNReal.inv_ne_zero.mpr hc') (ENNReal.inv_ne_zero.mpr hf)) hat
    refine ⟨fun x => a.toReal * d x, measurable_const.mul hd, continuousOn_const.mul hcd,
      fun x h => mul_pos hap (pd x h), ?_⟩
    simp_rw [ENNReal.ofReal_mul hap.le, ENNReal.ofReal_toReal hat]
    rw [withDensity_smul_measure, show (fun x => a * ENNReal.ofReal (d x)) =
      a • (fun x => ENNReal.ofReal (d x)) from rfl, withDensity_smul' _ _ hat, ← hd',
      smul_smul, show c * a = (ν univ)⁻¹ by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc hc', one_mul]]
  · intro K cK hK hsub
    -- Uniformly find n such that n * w exceeds the scale on the compact set.
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top hf hc')
    let U (n : ℕ) := {x | (N : ℝ≥0∞) < n * w x}
    have cu : Comp o U := by unfold U; effective
    have mono : Monotone U := fun _ _ h _ hx =>
      (show (_ : ℝ≥0∞) < _ from lt_of_lt_of_le hx (mul_le_mul_left (Nat.cast_le.mpr h) _))
    have ct : Comp o (fun i n => K i ⊆ U n) := by effective
    have ex (i) : ∃ n, K i ⊆ U n := by
      refine (hK i).elim_directed_cover U
        (fun n => (cu.app (by effective)).isOpen) ?_ mono.directed_le
      intro x hx
      have hpx := hp x (hsub i hx)
      have ft := ENNReal.natCast_ne_top N
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top ft hpx).ne
      exact mem_iUnion.mpr ⟨n, (ENNReal.div_lt_iff (.inl hpx) (.inr ft)).mp hn⟩
    obtain ⟨n, cn, hn⟩ := ct.search ex
    refine ⟨n, cn, fun i => ?_⟩
    have hK' := (hK i).measurableSet
    have h : (ν univ * c) • μ.restrict (K i) ≤ (n i : ℝ≥0∞) • ν := by
      refine le_trans (b := ((n i : ℝ≥0∞) • ν).restrict (K i)) ?_ Measure.restrict_le_self
      nth_rw 2 [hd']
      rw [← withDensity_smul _ hd.ennreal_ofReal, restrict_withDensity hK', ← withDensity_const]
      exact withDensity_mono ((ae_restrict_mem hK').mono fun x hx =>
        (lt_trans hN (hn i hx)).le.trans (mul_le_mul' le_rfl (hw x)))
    have mono' : Monotone (fun ξ : Measure X => (ν univ)⁻¹ • ξ) :=
      fun _ _ h s => mul_le_mul' le_rfl (h s)
    have h' := mono' h
    dsimp only at h'
    rwa [smul_smul, ← mul_assoc, ENNReal.inv_mul_cancel hpos hf, one_mul,
      ← Measure.restrict_smul, smul_comm, Nat.cast_smul_eq_nsmul] at h'

def weight (i : ℕ) : ℝ := 1 / 2 / 2 ^ i

lemma weight_pos (i) : 0 < weight i := by unfold weight; positivity

@[local effective] lemma comp_weight : Comp o weight := by
  unfold weight
  effective <;> exact fun _ => by positivity

def wgt (i : ℕ) := ENNReal.ofReal (weight i)

@[local effective] lemma comp_wgt : Comp o wgt := by unfold wgt; effective

/-- Superpose the densities of countably many charts.
`l` provides effective minorants; `u` is an envelope. -/
lemma mix [T2Space X] [OpensMeasurableSpace X] [TopRep X]
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (hne : μ ≠ 0) (hs : ∀ᵐ x ∂μ, x ∈ S)
    {u : X → ℝ} {f l : ℕ → X → ℝ}
    (hf : ∀ i, Continuous (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    (hu : ∀ x ∈ S, ContinuousAt u x) (hu' : ∀ i x, f i x ≤ u x)
    (cl : Comp o l) (hl : ∀ i x, l i x ≤ f i x)
    (hp : ∀ x ∈ S, ∃ i, 0 < l i x)
    (comp : ∀ ν : Measure X, (∀ A, MeasurableSet A →
      ν A = ∑' i, wgt i * ∫⁻ x in A, ENNReal.ofReal (f i x) ∂μ) →
      Comp o ν ∧ Comp o (upper (ν univ)) ∧ ν univ ≠ ∞) :
    HasMajorant o (c • μ) S := by
  let g i x := weight i * f i x
  let d x := ∑' i, g i x
  have cg i : Continuous (g i) := continuous_const.mul (hf i)
  have pos x i : 0 ≤ g i x := mul_nonneg (weight_pos i).le (hf0 i x)
  have hw : Summable weight := summable_geometric_two' 1
  have sum x : Summable (fun i => g i x) :=
    (hw.mul_right (u x)).of_nonneg_of_le (pos x) (fun i =>
      mul_le_mul_of_nonneg_left (hu' i x) (weight_pos i).le)
  have cd : ContinuousOn d S := by
    intro x hx
    obtain ⟨a, ha⟩ := exists_gt (u x)
    have nv := (hu x hx).eventually (eventually_lt_nhds ha)
    have : ContinuousOn d {x | u x < a} := by
      refine continuousOn_tsum (fun i => (cg i).continuousOn) (hw.mul_right a)
        (fun i x (hx : u x < a) => ?_)
      rw [Real.norm_of_nonneg (pos x i)]
      exact mul_le_mul_of_nonneg_left ((hu' i x).trans hx.le) (weight_pos i).le
    exact (this.continuousAt nv).continuousWithinAt
  let ν := μ.withDensity fun x => ENNReal.ofReal (d x)
  have formula (A) (hA : MeasurableSet A) :
      ν A = ∑' i, wgt i * ∫⁻ x in A, ENNReal.ofReal (f i x) ∂μ := by
    unfold ν d
    simp_rw [withDensity_apply _ hA, ENNReal.ofReal_tsum_of_nonneg (pos _) (sum _)]
    rw [lintegral_tsum (fun i => (cg i).measurable.ennreal_ofReal.aemeasurable)]
    refine tsum_congr fun i => ?_
    unfold g
    simp_rw [ENNReal.ofReal_mul (weight_pos _).le]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  obtain ⟨cv, cv', ht⟩ := comp ν formula
  let w i x := ENNReal.ofReal (weight i * l i x)
  refine normalize hc hc' hne hs (Measurable.tsum (fun i => (cg i).measurable)) cd
    rfl cv cv' ht (w := fun x => ⨆ i, w i x) (by unfold w; effective) ?_ ?_
  · exact fun x => iSup_le fun i => ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (hl i x) (weight_pos i).le).trans
        ((sum x).le_tsum i (fun j _ => pos x j)))
  · intro x hx
    obtain ⟨i, hi⟩ := hp x hx
    exact ne_of_gt (lt_iSup_iff.mpr ⟨i, ENNReal.ofReal_pos.mpr (mul_pos (weight_pos i) hi)⟩)

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [Rep Y]
    [TopRep Y] [OpensMeasurableSpace Y]

/-- Compute the mixture. In free space `Y` each component can be tested with
a lower-semicomputable integrand. On univ the integrands are computable, so
we can also account for the remainder against a known finite mass. -/
lemma via_free [OpensMeasurableSpace X] [TopRep X]
    {C : ℝ≥0∞} (cC : Comp o C) (hC : C ≠ ∞)
    {m : ℕ → Measure Y} (cm : Comp o m) (hm : ∀ i, m i univ = C)
    {p : ℕ → Set X → Y → ℝ≥0∞}
    (cl : Comp o (fun i A y => lower (p i A y)))
    (cu : Comp o (fun i y => upper (p i univ y)))
    (hle : ∀ i y, p i univ y ≤ 1)
    (eq : ∀ A, MeasurableSet A → ν A = ∑' i, wgt i * ∫⁻ y, p i A y ∂m i) :
    Comp o ν ∧ Comp o (upper (ν univ)) ∧ ν univ ≠ ∞ := by
  constructor
  · refine comp_measure_iff.mpr (Comp.of_based (fun A cA => ?_))
    simp_rw [eq _ (cA.measurableSet_slice _)]
    effective
  have hw : ∑' i, wgt i = 1 := by
    unfold wgt
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (weight_pos i).le)
      (summable_geometric_two' 1)]
    unfold weight
    rw [tsum_geometric_two', ENNReal.ofReal_one]
  let R := ∑' i, wgt i * ∫⁻ y, 1 - p i univ y ∂m i
  have mass : ν univ + R = C := by
    unfold R
    rw [eq _ MeasurableSet.univ, ← ENNReal.tsum_add]
    refine Eq.trans (b := ∑' i, wgt i * C) (tsum_congr fun i => ?_) ?_
    · have : Comp o (p i univ) := by
        apply Comp.of_cuts _ (cu.app (by effective))
        exact (cl.app (by effective)).app (show Comp o (fun _ : X => True) by effective)
      rw [← mul_add, ← lintegral_add_left this.continuous.measurable]
      simp_rw [add_tsub_cancel_of_le (hle _ _), lintegral_one, hm]
    · rw [ENNReal.tsum_mul_right, hw, one_mul]
  have ne := ENNReal.add_ne_top.mp (mt (mass.symm.trans ·) hC)
  refine ⟨?_, ne.1⟩
  rw [show ν univ = C - R by rw [← mass, ENNReal.add_sub_cancel_right ne.2]]
  have : Comp o (fun _ : ℕ => upper (C - R)) := by
    apply EffENNReal.upper_sub (by effective) _ (fun _ => Or.inl hC)
    unfold R
    effective
  exact this.app (x := 0) (by effective)

end Assembly

/-! ## Tents in image space -/

section Tents

variable {E F : Type} [MetricSpace E]
    {a : E} {r : ℝ} {g : E → F}

/-- We use a continuous taper to zero at the boundary of a cell. -/
def tent (a : E) (r : ℝ) (x : E) : ℝ := max (r - dist x a) 0

lemma continuous_tent : Continuous (tent a r) :=
  (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const

lemma tent_pos {x : E} : 0 < tent a r x ↔ dist x a < r := by
  rw [tent, lt_max_iff, or_iff_left (lt_irrefl _), sub_pos]

lemma tent_nonneg (x : E) : 0 ≤ tent a r x := le_max_right ..

lemma tent_zero {x : E} (h : x ∉ closedBall a r) : tent a r x = 0 :=
  le_antisymm (not_lt.mp fun hx => h (tent_pos.mp hx).le) (tent_nonneg x)

lemma tent_le (h : r < 1) (x : E) : tent a r x ≤ 1 :=
  max_le ((sub_le_self _ dist_nonneg).trans h.le) zero_le_one

/-- Push the tent to image space. On the cell, we will have injectivity;
this will be the tent value at the unique preimage in `A`, else zero. -/
def splash (a : E) (r : ℝ) (g : E → F) (A : Set E) (y : F) : ℝ≥0∞ :=
  ⨆ x, ⨆ _ : x ∈ closedBall a r ∧ x ∈ A ∧ g x = y, ENNReal.ofReal (tent a r x)

lemma splash_le (h : r < 1) (A : Set E) (y : F) : splash a r g A y ≤ 1 :=
  iSup₂_le fun _ _ => ENNReal.ofReal_le_one.mpr (tent_le h _)

lemma splash_zero {A : Set E} {y : F}
    (h : ¬∃ x ∈ closedBall a r, x ∈ A ∧ g x = y) :
    splash a r g A y = 0 :=
  nonpos_iff_eq_zero.mp (iSup₂_le fun x hx => (h ⟨x, hx⟩).elim)

variable [NormedAddCommGroup F]

/-- g is injective on the cell and open and continuous at each of its points. -/
structure Good (a : E) (r : ℝ) (g : E → F) : Prop where
  inj : InjOn g (closedBall a r)
  map (x) : x ∈ closedBall a r → Filter.map g (𝓝 x) = 𝓝 (g x)

lemma Good.splash_eq (h : Good a r g) {A : Set E} {x : E}
    (hx : x ∈ closedBall a r) (hx' : x ∈ A) :
    splash a r g A (g x) = ENNReal.ofReal (tent a r x) := by
  apply le_antisymm (iSup₂_le (fun z hz => by rw [h.inj hz.1 hx hz.2.2]))
  exact le_iSup₂_of_le x ⟨hx, hx', rfl⟩ le_rfl

variable {D : Set E}

/-- Upper test using compactness. The auxiliary witnesses of membership in
`D` throughout are to evaluate g effectively. -/
lemma Good.splash_lt (h : Good a r g) (hs : closedBall a r ⊆ D) (y : F) (q) :
    splash a r g univ y < q ↔ 0 < q ∧
      ∀ x ∈ closedBall a r, ∃ hx : x ∈ D,
        0 < dist (D.domRestrict g ⟨x, hx⟩) y ∨ ENNReal.ofReal (tent a r x) < q := by
  simp only [domRestrict_apply]
  constructor
  · intro lt
    refine ⟨zero_le.trans_lt lt, fun x hx => ⟨hs hx, ?_⟩⟩
    rcases eq_or_ne (g x) y with rfl | ne
    · right
      rwa [h.splash_eq hx (mem_univ x)] at lt
    · exact Or.inl (dist_pos.mpr ne)
  · rintro ⟨pos, h'⟩
    by_cases ex : ∃ x ∈ closedBall a r, x ∈ univ ∧ g x = y
    · obtain ⟨x, hx, hx', rfl⟩ := ex
      rw [h.splash_eq hx hx']
      obtain ⟨-, lt⟩ := h' x hx
      exact lt.resolve_left (by rw [dist_self]; exact lt_irrefl _)
    · rwa [splash_zero ex]

/-- Lower test. Find an interior point mapped closer to y than all
"bad" points of the cell (outside A or tent too low). Then a minimizer
of the image distance must also be good; being interior, it must give
an exact inverse. The converse follows by injectivity. -/
lemma Good.lt_splash [ProperSpace E] [NormedSpace ℝ F]
    (h : Good a r g) (hs : closedBall a r ⊆ D) (A : Set E) (y : F) (q) :
    q < splash a r g A y ↔
      ∃ x, ∃ hx : x ∈ D, dist x a < r ∧
        ∀ z ∈ closedBall a r, ∃ hz : z ∈ D,
          dist (D.domRestrict g ⟨x, hx⟩) y < dist (D.domRestrict g ⟨z, hz⟩) y ∨
          (z ∈ A ∧ q < ENNReal.ofReal (tent a r z)) := by
  simp only [domRestrict_apply]
  constructor
  · simp only [splash, lt_iSup_iff]
    rintro ⟨x, ⟨hx, hx', rfl⟩, lt⟩
    refine ⟨x, hs hx, tent_pos.mp (ENNReal.ofReal_pos.mp (zero_le.trans_lt lt)),
      fun z hz => ⟨hs hz, ?_⟩⟩
    rw [dist_self]
    rcases eq_or_ne z x with rfl | ne
    · exact Or.inr ⟨hx', lt⟩
    · exact Or.inl (dist_pos.mpr fun he => ne (h.inj hz hx he))
  · rintro ⟨x, -, hx, hx'⟩
    have cont : ContinuousOn (fun z => dist (g z) y) (closedBall a r) := fun z hz =>
      ContinuousAt.continuousWithinAt (Tendsto.dist (h.map z hz).le tendsto_const_nhds)
    obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall a r).exists_isMinOn ⟨x, hx.le⟩ cont
    obtain ⟨-, h'⟩ := hx' z hz
    obtain ⟨hz', lt⟩ := h'.resolve_left (hmin hx.le).not_gt
    have mem := tent_pos.mp (ENNReal.ofReal_pos.mp (zero_le.trans_lt lt))
    have eq : g z = y := by
      have hv : {w | dist (g z) y ≤ dist w y} ∈ 𝓝 (g z) := by
        rw [← h.map _ hz, mem_map]
        exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr mem))
          (fun _ hw => hmin (ball_subset_closedBall hw))
      by_contra ne
      have : g z ∈ closure (ball y (dist (g z) y)) := by
        rw [closure_ball _ (dist_ne_zero.mpr ne)]
        exact mem_closedBall.mpr le_rfl
      obtain ⟨_, le, lt⟩ := mem_closure_iff_nhds.mp this _ hv
      exact (mem_ball.mp lt).not_ge le
    rwa [← eq, h.splash_eq hz hz']

variable [Rep E] [EffMetric E] {o : Oracle}

@[local effective] lemma comp_tent : Comp o (tent (E := E)) := by
  unfold tent; effective

lemma comp_splash [ProperSpace E] [EffOvert E] [EffProper E]
    [NormedSpace ℝ F] [Rep F] [EffMetric F]
    {a : ℕ → E} {r : ℕ → ℝ} {g : ℕ → E → F}
    (ca : Comp o a) (cr : Comp o r) (cd : Comp o D)
    (cg : Comp o (fun i => D.domRestrict (g i)))
    (h : ∀ i, Good (a i) (r i) (g i))
    (hs : ∀ i, closedBall (a i) (r i) ⊆ D) :
    Comp o (fun i A y => lower (splash (a i) (r i) (g i) A y)) ∧
    Comp o (fun i y => upper (splash (a i) (r i) (g i) univ y)) := by
  constructor
  · show Comp o (fun i A y q => lower (splash (a i) (r i) (g i) A y) q)
    simp only [ennreal_lower, (h _).lt_splash (hs _)]
    effective
  · show Comp o (fun i y q => upper (splash (a i) (r i) (g i) univ y) q)
    simp only [ennreal_upper, (h _).splash_lt (hs _)]
    effective

end Tents

/-! ## Geometry of the charts -/

section Geometry

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Choosing coordinate projections -/

section Coordinates

variable {ι : Type} {d : ℕ}

/-- A projection using `d` chosen coordinates. -/
def project (p : ι → (E →L[ℝ] ℝ)) (i : Fin d → ι) : E →L[ℝ] Fin d → ℝ :=
  .pi (fun j => p (i j))

/-- Enough projections: some `d` coordinates complement the given surjection `L`.
We select the coordinates one by one. -/
lemma exists_project [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {p : ι → (E →L[ℝ] ℝ)} (hp : ∀ x : E, x ≠ 0 → ∃ i, p i x ≠ 0)
    (hd : finrank ℝ E = finrank ℝ F + d)
    {L : E →L[ℝ] F} (hL : Surjective L) :
    ∃ i : Fin d → ι, Injective (L.prod (project p i)) := by
  induction d generalizing F with
  | zero =>
    rw [add_zero] at hd
    have h : Injective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hd).mpr hL
    exact ⟨Fin.elim0, fun _ _ hxy => h (congrArg Prod.fst hxy)⟩
  | succ d ih =>
    have h : ¬ Injective L := fun h' => by
      have := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) h'
      omega
    rw [injective_iff_map_eq_zero] at h
    push Not at h
    obtain ⟨v, hv, hv'⟩ := h
    obtain ⟨i, hi⟩ := hp v hv'
    have hsur : Surjective (L.prod (p i)) := by
      rintro ⟨y, b⟩
      obtain ⟨x, hx⟩ := hL y
      refine ⟨x + ((b - p i x) / p i v) • v, Prod.ext ?_ ?_⟩
      · change L _ = y
        rw [map_add, map_smul, hx, hv, smul_zero, add_zero]
      · change p i _ = b
        rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hi, add_sub_cancel]
    obtain ⟨j, hj⟩ := ih (by rw [finrank_prod, finrank_self, hd]; omega) hsur
    let j' : Fin (d + 1) → ι := Fin.cons i j
    refine ⟨j', fun x y hxy => ?_⟩
    have hp' (k) : p (j' k) x = p (j' k) y :=
      congrFun (congrArg Prod.snd hxy) k
    have hxyL : L x = L y := congrArg Prod.fst hxy
    refine hj (Prod.ext (Prod.ext hxyL (hp' 0)) (funext fun k => ?_))
    change p (j k) x = p (j k) y
    simpa only [j', Fin.cons_succ] using hp' k.succ

end Coordinates

/-! ### A practical derivative test -/

section Certification

def mesh (m : ℕ) : ℝ := (m + 1 : ℝ)⁻¹

lemma mesh_pos (m) : 0 < mesh m := by unfold mesh; positivity

def close (m : ℕ) (x y : F) : Prop := mesh m < ‖x‖ ∧ ‖x - y‖ < mesh m

/-- Certification test on derivatives, to be used on closed balls. -/
def Certified (L : E → (E →L[ℝ] F)) (m : ℕ) (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ v : E, ‖v‖ = 1 → close m (L x v) (L y v)

variable {L : E → (E →L[ℝ] F)} {m : ℕ} {S : Set E}

lemma Certified.lower (h : Certified L m S) {x v : E}
    (hx : x ∈ S) (hv : v ≠ 0) : mesh m * ‖v‖ < ‖L x v‖ := by
  have hv' := norm_pos_iff.mpr hv
  have := (h x hx x hx (‖v‖⁻¹ • v) (norm_smul_inv_norm (𝕜 := ℝ) hv)).1
  rwa [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv'.le),
    lt_inv_mul_iff₀ hv', mul_comm ‖v‖] at this

lemma Certified.injOn (h : Certified L m S) (hc : Convex ℝ S) {g : E → F}
    (hd : ∀ x ∈ S, HasFDerivAt g (L x) x) : InjOn g S := by
  intro x hx y hy he
  have hb : ∀ z ∈ S, ‖L z - L x‖ ≤ mesh m :=
    fun z hz => ContinuousLinearMap.opNorm_le_of_unit_norm (mesh_pos m).le
      fun v hv => (h z hz x hx v hv).2.le
  have := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hd z hz).hasFDerivWithinAt) hb hx hy
  rw [he, sub_self, zero_sub, norm_neg] at this
  by_contra hne
  exact (h.lower hx (sub_ne_zero.mpr (Ne.symm hne))).not_ge this

lemma Certified.inverse [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Certified L m S) (hd : finrank ℝ E = finrank ℝ F) {x : E} (hx : x ∈ S) :
    ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = L x ∧ ‖(e.symm : F →L[ℝ] E)‖ ≤ m + 1 := by
  have hl (v : E) : ‖v‖ ≤ (m + 1 : ℝ) * ‖L x v‖ := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact ((inv_mul_lt_iff₀ (by positivity)).mp (h.lower hx hv)).le
  have hi : Injective (L x) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have := hl v
    rw [hv, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  have hb : Bijective (L x) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L x).toLinearMap) hd).mp hi⟩
  let e := (LinearEquiv.ofBijective (L x).toLinearMap hb).toContinuousLinearEquiv
  refine ⟨e, rfl, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  have : ‖e.symm v‖ ≤ (m + 1 : ℝ) * ‖e (e.symm v)‖ := hl _
  rwa [e.apply_symm_apply] at this

lemma certified_singleton [FiniteDimensional ℝ E] {x : E}
    (hi : Injective (L x)) : ∃ m, Certified L m {x} := by
  -- Lower bound on sphere, at x.
  have pos (v) (hv : v ∈ sphere 0 1) : 0 < ‖L x v‖ :=
    norm_pos_iff.mpr fun he => by
      rw [(injective_iff_map_eq_zero _).mp hi _ he, mem_sphere_zero_iff_norm, norm_zero] at hv
      exact zero_ne_one hv
  obtain ⟨c, hc, hc'⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    (L x).continuous.norm.continuousOn pos
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  rw [one_div] at hm
  refine ⟨m, ?_⟩
  rintro _ rfl _ rfl v hv
  rw [close, sub_self, norm_zero]
  exact ⟨hm.trans_le (hc' v (mem_sphere_zero_iff_norm.mpr hv)), mesh_pos m⟩

end Certification

section Tariff

variable [MeasureSpace E] [MeasureSpace F]

variable (E F) in
/-- Inverse Jacobian bound. Even if volume normalizations aren't
computable, this integer only uses a fixed integer from the spaces. -/
def tariff (m : ℕ) : ℕ :=
  ⌈volume.real (ball (0 : E) 1) / volume.real (ball (0 : F) 1)⌉₊
    * (m + 1) ^ finrank ℝ F

variable [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [FiniteDimensional ℝ F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

lemma Certified.tariff_bound {L : E → (E →L[ℝ] F)} {m : ℕ} {S : Set E}
    (h : Certified L m S) (hd : finrank ℝ E = finrank ℝ F) {x : E} (hx : x ∈ S) :
    mesh (tariff E F m) ≤ jac (L x) := by
  obtain ⟨e, he, hm⟩ := h.inverse hd hx
  rw [← he]
  have he' : 0 < jac (e : E →L[ℝ] F) := jac_pos.mpr e.bijective
  rw [mesh, inv_le_comm₀ (by positivity) he', ← jac_symm]
  refine (jac_le _ hm).trans (le_trans ?_ (lt_add_one _).le)
  rw [tariff, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

end Tariff

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

def chart (f : E → B) (q : E →L[ℝ] F) (x : E) := (f x, q x)

def derivChart (f : E → B) (q : E →L[ℝ] F) :=
  fderiv ℝ (chart f q)

/-- Certification condition. -/
def Valid (D : Set E) (f : E → B) (q : E →L[ℝ] F) (a : E) (r : ℝ) (m : ℕ) :=
  r < 1 ∧ closedBall a r ⊆ D ∧ Certified (derivChart f q) m (closedBall a r)

variable {D : Set E} {f : E → B} {q : E →L[ℝ] F} {a : E} {r : ℝ} {m : ℕ}

lemma contDiffAt_chart {x : E} (hf : ContDiffAt ℝ 1 f x) (q : E →L[ℝ] F) :
    ContDiffAt ℝ 1 (chart f q) x :=
  hf.prodMk q.contDiff.contDiffAt

lemma derivChart_eq {x : E} (hf : ContDiffAt ℝ 1 f x) (q : E →L[ℝ] F) :
    derivChart f q x = (fderiv ℝ f x).prod q :=
  ((hf.differentiableAt one_ne_zero).hasFDerivAt.prodMk q.hasFDerivAt).fderiv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ B]

variable (hd : finrank ℝ E = finrank ℝ (B × F))
  (hf : ∀ x ∈ D, ContDiffAt ℝ 1 f x)

include hd hf in
lemma Valid.good (h : Valid D f q a r m) : Good a r (chart f q) := by
  have deriv (x) (hx : x ∈ closedBall a r) :
      HasStrictFDerivAt (chart f q) (derivChart f q x) x :=
    (contDiffAt_chart (hf _ (h.2.1 hx)) q).hasStrictFDerivAt one_ne_zero
  refine ⟨h.2.2.injOn (convex_closedBall ..) (fun x hx => (deriv x hx).hasFDerivAt),
    fun x hx => ?_⟩
  obtain ⟨e, he, -⟩ := h.2.2.inverse hd hx
  exact (he.symm ▸ deriv x hx :
    HasStrictFDerivAt (chart f q) (e : E →L[ℝ] _) x).map_nhds_eq_of_equiv

include hd hf in
lemma Valid.regular (h : Valid D f q a r m) {x : E} (hx : x ∈ closedBall a r) :
    x ∈ regularSet f := by
  have diff := hf _ (h.2.1 hx)
  obtain ⟨e, he, -⟩ := h.2.2.inverse hd hx
  rw [derivChart_eq diff] at he
  refine ⟨diff, fun b => ?_⟩
  have surj : Surjective ((fderiv ℝ f x).prod q) := he ▸ e.surjective
  obtain ⟨v, hv⟩ := surj (b, 0)
  exact ⟨v, congrArg Prod.fst hv⟩

/-! ### Volume formula -/

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [MeasureSpace B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

def J (f : E → B) (q : E →L[ℝ] F) (x : E) := jac (derivChart f q x)

lemma cont_J {x : E} (hx : ContDiffAt ℝ 1 f x) (q : E →L[ℝ] F) :
    ContinuousAt (J f q) x :=
  continuous_jac.continuousAt.comp
    ((contDiffAt_chart hx q).continuousAt_fderiv one_ne_zero)

include hf in
lemma Valid.cont (h : Valid D f q a r m) :
    Continuous (fun x => J f q x * tent a r x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ closedBall a r
  · exact (cont_J (hf _ (h.2.1 hx)) q).mul continuous_tent.continuousAt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    rw [tent_zero hy, mul_zero]

include hd hf in
/-- Component change of variables to free space. -/
lemma Valid.area (h : Valid D f q a r m) (hD : MeasurableSet D)
    (b : B) {A : Set E} (hA : MeasurableSet A) {C} (hC : ‖q‖ < C) :
    ∫⁻ x in A, ENNReal.ofReal (J f q x * tent a r x)
        ∂((fiberVol f b).restrict (regFiber f b ∩ D)) =
      ∫⁻ y in ball (q a) C, splash a r (chart f q) A (b, y) := by
  let S := closedBall a r ∩ (A ∩ (regFiber f b ∩ D))
  have hs : MeasurableSet S := measurableSet_closedBall.inter
    (hA.inter ((measurableSet_regFiber f b).inter hD))
  have sub : S ⊆ regFiber f b := fun _ hx => hx.2.2.1
  have good := h.good hd hf
  have inj : InjOn q S := fun _ hx _ hy he =>
    good.inj hx.1 hy.1 (Prod.ext ((sub hx).2.trans (sub hy).2.symm) he)
  have carries : Carries ((fiberVol f b).withDensity (fun x => ENNReal.ofReal (J f q x)))
      volume q S :=
    (piecewiseCarries_coordinates (by rw [← finrank_prod, hd]) hs sub
      (fun _ _ => q.contDiff.contDiffAt)).carries inj
  -- Reduce the integrals to q '' S and S.
  have supp : support (fun y => splash a r (chart f q) A (b, y)) ⊆ q '' S := by
    intro y hy
    by_contra hn
    refine hy (splash_zero ?_)
    rintro ⟨x, hx, hx', he⟩
    exact hn ⟨x, ⟨hx, hx', ⟨h.regular hd hf hx, congrArg Prod.fst he⟩, h.2.1 hx⟩,
      congrArg Prod.snd he⟩
  have ball_sub : q '' S ⊆ ball (q a) C := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_ball.mpr ((q.dist_le_opNorm _ _).trans_lt ?_)
    have hle := (mem_closedBall.mp hx.1).trans h.1.le
    exact (mul_le_of_le_one_right (norm_nonneg _) hle).trans_lt hC
  have suppt : support (fun x => ENNReal.ofReal (J f q x * tent a r x)) ⊆ closedBall a r :=
    fun x hx => by
      by_contra he
      exact hx (by dsimp only; rw [tent_zero he, mul_zero, ENNReal.ofReal_zero])
  -- On S the splash really gives the tent.
  have agrees : EqOn (fun x => splash a r (chart f q) A (b, q x))
      (fun x => ENNReal.ofReal (tent a r x)) S := fun x hx => by
    rw [← (sub hx).2]
    exact good.splash_eq hx.1 hx.2.1
  have cont : ContinuousOn (J f q) S := fun _ hx =>
    (cont_J (hf _ hx.2.2.2) q).continuousWithinAt
  have meas : AEMeasurable (J f q) ((fiberVol f b).restrict S) :=
    aemeasurable_restrict_of_measurable_subtype hs (continuousOn_iff_continuous_domRestrict.mp
      cont).measurable
  rw [Measure.restrict_restrict hA, ← setLIntegral_eq_of_support_subset suppt,
    Measure.restrict_restrict measurableSet_closedBall,
    setLIntegral_eq_of_support_subset (supp.trans ball_sub),
    ← setLIntegral_eq_of_support_subset supp,
    carries.lintegral_image (fun y => splash a r (chart f q) A (b, y)),
    setLIntegral_congr_fun hs agrees, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul₀ meas.ennreal_ofReal
      continuous_tent.measurable.ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun x => ENNReal.ofReal_mul (jac_nonneg _)

end Geometry

/-! ## Enumerating charts and computing the majorant -/

variable {o : Oracle}

variable {ι : Type} [Rep ι]
variable {E F B α : Type} [Rep E] [Rep F] [Rep B] [Rep α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [EffNormedSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [EffNormedSpace F]

@[local effective] lemma comp_mesh : Comp o mesh := by
  unfold mesh
  effective
  exact fun _ => by positivity

lemma comp_close : Comp o (close (F := F)) := by unfold close; effective

variable [EffProper E]

lemma comp_unit {p : ι → E → Prop} (hp : Comp o p) :
    Comp o (fun i => ∀ v, ‖v‖ = 1 → p i v) := by
  refine Comp.of_iff
    (q := fun i => ∀ v ∈ closedBall (0 : E) 1, ‖v‖ ≠ 1 ∨ p i v) ?_ (by effective)
  exact fun i => ⟨fun h v _ => imp_iff_not_or.mp (h v), fun h v hv =>
    imp_iff_not_or.mpr (h v (by rw [mem_closedBall, dist_zero_right, hv])) hv⟩

attribute [local effective] comp_close comp_unit in
lemma comp_certified {L : ι → E → (E →L[ℝ] F)} {D : Set E}
    (hD : Comp o D) (hL : Comp o (fun i (x : D) v => L i x v)) :
    Comp o (fun i m a r =>
      closedBall a r ⊆ D ∧ Certified (L i) m (closedBall a r)) := by
  let J i (x : D) v := L i x v
  change Comp o J at hL
  have equiv (i m a r) :
      (closedBall a r ⊆ D ∧ Certified (L i) m (closedBall a r)) ↔
        ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r,
          ∃ h : x ∈ D ∧ y ∈ D,
            ∀ v, ‖v‖ = 1 → close m (J i ⟨x, h.1⟩ v) (J i ⟨y, h.2⟩ v) := by
    constructor
    · rintro ⟨hs, hc⟩ x hx y hy
      exact ⟨⟨hs hx, hs hy⟩, hc x hx y hy⟩
    · intro h
      exact ⟨fun x hx => (h x hx x hx).choose.1, fun x hx y hy => (h x hx y hy).choose_spec⟩
  simp_rw [equiv]
  effective

variable [NormedAddCommGroup B] [NormedSpace ℝ B] [EffNormedSpace B]
    {G : α → (E →L[ℝ] F)} {u : ℕ → E} {D : Set E} {f : E → B}

/-- Effective enumeration. Four pieces per chart: center a, radius r,
projection index i, inverse norm index m. Repetitions allowed. -/
lemma enumerate_cells [TopRep E] [Based E] [FiniteDimensional ℝ E] [Disc α]
    (hu : DenseRange u) (cu : Comp o u)
    (hG : ∀ L : E →L[ℝ] B, Surjective L → ∃ i, Injective (L.prod (G i)))
    (cG : Comp o (fun i x => G i x))
    (cD : Comp o D)
    (hf : ∀ x ∈ D, ContDiffAt ℝ 1 f x)
    (cdf : Comp o (fun (x : D) v => fderiv ℝ f x v))
    (hne : (regularSet f ∩ D).Nonempty) :
    ∃ (a : ℕ → E) (r : ℕ → ℝ) (i : ℕ → α) (m : ℕ → ℕ),
      Comp o a ∧ Comp o r ∧ Comp o i ∧ Comp o m ∧
      (∀ n, Valid D f (G (i n)) (a n) (r n) (m n)) ∧
      ∀ x ∈ regularSet f ∩ D, ∃ n, dist x (a n) < r n := by
  let P (c : (ℕ × ℚ) × α × ℕ) :=
    Valid D f (G c.2.1) (u c.1.1) c.1.2 c.2.2
  have cv : Comp o (fun i m a r => Valid D f (G i) a r m) := by
    have cg : Comp o (fun i (x : D) v => derivChart f (G i) x v) := by
      simp_rw [derivChart_eq (hf _ (Subtype.property _)), ContinuousLinearMap.prod_apply]
      effective
    have := comp_certified cD cg
    unfold Valid
    effective
  have cp : Comp o P := by unfold P; effective
  have cov (x) (hx : x ∈ regularSet f ∩ D) : ∃ c, P c ∧ dist x (u c.1.1) < c.1.2 := by
    obtain ⟨⟨hd, hs⟩, hxD⟩ := hx
    obtain ⟨i, hi⟩ := hG _ hs
    -- Certification succeeds for the singleton ball, and is open
    -- because semidecidable. So we can get x even in a cell interior.
    obtain ⟨m, hm⟩ := certified_singleton (L := derivChart f (G i)) (x := x)
      (by rw [derivChart_eq hd]; exact hi)
    have hx0 : Valid D f (G i) x 0 m := by
      rw [Valid, closedBall_zero]
      exact ⟨zero_lt_one, singleton_subset_iff.mpr hxD, hm⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp
      (((cv.app (Disc.comp i)).app (Disc.comp m)).uncurry.isOpen) (x, 0) hx0
    obtain ⟨n, hn⟩ := hu.exists_dist_lt x hr
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hn
    refine ⟨((n, q), i, m), hb (a := (u n, ↑q)) ?_, hq⟩
    rw [mem_ball, Prod.dist_eq, Real.dist_0_eq_abs,
      abs_of_nonneg (dist_nonneg.trans hq.le), dist_comm]
    exact max_lt hn hq'
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, hc, -⟩ := cov x hx
  obtain ⟨e, ce, he, hr⟩ := cp.enumerate' ⟨c, hc⟩
  refine ⟨fun n => u (e n).1.1, fun n => (e n).1.2, fun n => (e n).2.1, fun n => (e n).2.2,
    by effective, by effective, by effective, by effective, he, fun x hx => ?_⟩
  obtain ⟨c, hc, hx⟩ := cov x hx
  obtain ⟨n, rfl⟩ := hr c hc
  exact ⟨n, hx⟩

variable [TopRep E] [Based E] [TopRep F] [EffOvert E] [Disc α] [Finite α]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ B]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [MeasureSpace B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    {b : B} {c : ℝ≥0∞}

attribute [local effective] comp_tent

lemma majorant_aux (hu : DenseRange u) (cu : Comp o u)
    (hd : finrank ℝ E = finrank ℝ (B × F))
    (hG : ∀ L : E →L[ℝ] B, Surjective L → ∃ i, Injective (L.prod (G i)))
    (cG : Comp o (fun i x => G i x))
    (cv : Comp o (volume : Measure F))
    (cmass : ∀ n : ℕ, Comp o (volume (ball (0 : F) (n + 1))))
    (cD : Comp o D)
    (hf : ∀ x ∈ D, ContDiffAt ℝ 1 f x)
    (cf : Comp o (D.domRestrict f))
    (cdf : Comp o (fun (x : D) v => fderiv ℝ f x v))
    (cb : Comp o b)
    (hne : (regularSet f ∩ D).Nonempty)
    (hc : c ≠ 0) (hc' : c ≠ ∞) (hne' : (fiberVol f b).restrict (regFiber f b ∩ D) ≠ 0) :
    HasMajorant o (c • (fiberVol f b).restrict (regFiber f b ∩ D)) (regFiber f b ∩ D) := by
  obtain ⟨a, r, i, m, ca, cr, ci, cm, h, cov⟩ :=
    enumerate_cells hu cu hG cG cD hf cdf hne
  have hD := cD.isOpen.measurableSet
  -- Geometric series of chart contributions. Bound above by the
  -- Jacobians, below using the certificate estimates.
  let := Fintype.ofFinite α
  let cost n := mesh (tariff E (B × F) (m n))
  refine mix hc hc' hne' (ae_restrict_mem ((measurableSet_regFiber ..).inter hD))
    (fun n => (h n).cont hf) (fun _ _ => mul_nonneg (jac_nonneg _) (tent_nonneg _))
    (u := fun x => ∑ j, J f (G j) x) ?_ ?_
    (l := fun n x => cost n * tent (a n) (r n) x) ?_ ?_ ?_ ?_
  · exact fun x hx => tendsto_finsetSum _ (fun _ _ => cont_J (hf x hx.2) _)
  · intro n x
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => J f (G j) x)
      (fun _ _ => jac_nonneg _) (Finset.mem_univ (i n)))
    exact mul_le_of_le_one_right (jac_nonneg _) (tent_le (h n).1 _)
  · have costc : Comp o cost := by
      unfold cost tariff
      effective
    effective
  · intro n x
    by_cases hx : x ∈ closedBall (a n) (r n)
    · exact mul_le_mul_of_nonneg_right ((h n).2.2.tariff_bound hd hx) (tent_nonneg _)
    · rw [tent_zero hx, mul_zero, mul_zero]
  · intro x hx
    obtain ⟨n, hn⟩ := cov x ⟨hx.1.1, hx.2⟩
    exact ⟨n, mul_pos (mesh_pos _) (tent_pos.mpr hn)⟩
  -- Computing this mixture.
  intro ν eq
  let q n := G (i n)
  have cq : Comp o (fun n x => q n x) := by unfold q; effective
  obtain ⟨l, hl⟩ := Finite.bddAbove_range (fun j => ‖G j‖)
  obtain ⟨N, hN⟩ := exists_nat_gt l
  have bound (n) : ‖q n‖ < N + 1 :=
    (hl ⟨i n, rfl⟩).trans_lt (hN.trans (lt_add_one _))
  have cg : Comp o (fun n => D.domRestrict (chart f (q n))) := by
    show Comp o (fun n x => (D.domRestrict f x, q n x))
    effective
  obtain ⟨clo, chi⟩ := comp_splash ca cr cD cg
    (fun n => (h n).good hd hf) (fun n => (h n).2.1)
  refine via_free (cmass N) measure_ball_lt_top.ne
    (m := fun n => volume.restrict (ball (q n (a n)) (N + 1))) ?_ ?_
    (p := fun n A y => splash (a n) (r n) (chart f (q n)) A (b, y))
    (by effective) (by effective) (fun n _ => splash_le (h n).1 ..) ?_
  · apply Comp.measure_restrict cv.const
    show Comp o (fun n y => dist y (q n (a n)) < N + 1)
    effective
  · intro n
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
  · intro A hA
    rw [eq A hA]
    exact tsum_congr (fun n => congrArg _ ((h n).area hd hf hD b hA (bound n)))

/-- Effective majorant on a regular fiber of nonzero volume. Use an
effective dense sequence in ambient space and effective coordinates,
meaning a finite separating family of linear forms. -/
theorem majorant (hu : DenseRange u) (cu : Comp o u)
    {p : α → (E →L[ℝ] ℝ)} (cp : Comp o (fun i x => p i x))
    (hp : ∀ x : E, x ≠ 0 → ∃ i, p i x ≠ 0)
    (cD : Comp o D)
    (hf : ∀ x ∈ D, ContDiffAt ℝ 1 f x)
    (cf : Comp o (D.domRestrict f))
    (cdf : Comp o (fun (x : D) v => fderiv ℝ f x v))
    (cb : Comp o b)
    (hc : c ≠ 0) (hc' : c ≠ ∞) (hne : c • (fiberVol f b).restrict D ≠ 0) :
    HasMajorant o (c • (fiberVol f b).restrict D) (regFiber f b ∩ D) := by
  have eq : (fiberVol f b).restrict D = (fiberVol f b).restrict (regFiber f b ∩ D) := by
    rw [inter_comm, ← Measure.restrict_restrict cD.isOpen.measurableSet,
      Measure.restrict_eq_self_of_ae_mem (ae_mem_regFiber f b)]
  rw [eq] at hne ⊢
  have hv : (fiberVol f b).restrict (regFiber f b ∩ D) ≠ 0 :=
    fun h => hne (by rw [h, smul_zero])
  obtain ⟨x, hx⟩ : (regFiber f b ∩ D).Nonempty :=
    nonempty_iff_ne_empty.mpr fun h => hv (by rw [h, Measure.restrict_empty])
  let d := finrank ℝ E - finrank ℝ B
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ f x).toLinearMap) hx.1.1.2
  have hd : finrank ℝ E = finrank ℝ B + d := (Nat.add_sub_of_le hle).symm
  refine majorant_aux (G := project (d := d) p) hu cu ?_ (fun _ => exists_project hp hd)
    ?_ Comp.volume_fin_real ?_ cD hf cf cdf cb ⟨x, hx.1.1, hx.2⟩ hc hc' hv
  · rwa [finrank_prod, finrank_pi, Fintype.card_fin]
  · show Comp o (fun (i : Fin d → α) x j => p (i j) x)
    effective
  · intro n
    rw [Real.volume_pi_ball _ (by positivity)]
    effective

end OAI.MathematicalPhysics.NewtonianGravity.Four.Levels.Chart

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

/-! ## Application -/

open Set MeasureTheory

variable {N d : ℕ} {o : Oracle}

namespace Constraint

local notation "X" => Phase (Fin N) d

/-! ### Effective constraint calculus -/

/-- Represent the constraint values in their natural Cartesian spaces. -/
public instance targetRep (l : Level d) : Rep l.Target :=
  match l with
  | .lab => inferInstanceAs (Rep (Fin 0 → ℝ))
  | .labEnergy .. => inferInstanceAs (Rep ℝ)
  | .labJoint .. => inferInstanceAs (Rep (ℝ × Biv d))
  | .centered => inferInstanceAs (Rep (V d × V d))
  | .energy .. => inferInstanceAs (Rep ((V d × V d) × ℝ))
  | .joint .. => inferInstanceAs (Rep (Trunk d))

public instance targetEff (l : Level d) : EffNormedSpace l.Target :=
  match l with
  | .lab => inferInstanceAs (EffNormedSpace (Fin 0 → ℝ))
  | .labEnergy .. => inferInstanceAs (EffNormedSpace ℝ)
  | .labJoint .. => inferInstanceAs (EffNormedSpace (ℝ × Biv d))
  | .centered => inferInstanceAs (EffNormedSpace (V d × V d))
  | .energy .. => inferInstanceAs (EffNormedSpace ((V d × V d) × ℝ))
  | .joint .. => inferInstanceAs (EffNormedSpace (Trunk d))

lemma comp_proj (l : Level d) : Comp o (fun x => l.proj x) := by
  cases l
  · show Comp o (fun _ : Trunk d => (0 : Fin 0 → ℝ)); effective
  · show Comp o (fun x : Trunk d => x.2.1); effective
  · show Comp o (fun x : Trunk d => x.2); effective
  · show Comp o (fun x : Trunk d => x.1); effective
  · show Comp o (fun x : Trunk d => (x.1, x.2.1)); effective
  · show Comp o (fun x : Trunk d => x); effective

variable {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)}

/-- The constraints are computable on the ordinary domain. -/
public lemma comp_integrals (hm : Comp o m) (ht : m.total ≠ 0) :
    CompOn o (m.integrals l) ordinary := by
  have hc : Comp o (fun x : (ordinary : Set X) => l.proj (m.com x.val, m.H x.val, m.J x.val)) := by
    have := comp_proj (o := o) l
    effective
    · exact fun _ => ht
    · exact fun x => x.property
  exact hc

lemma comp_fderiv_integrals (hm : Comp o m) (ht : m.total ≠ 0) :
    Comp o (fun (x : (ordinary : Set X)) v => fderiv ℝ (m.integrals l) x v) := by
  have formula (x : (ordinary : Set X)) v :
      fderiv ℝ (m.integrals l) x v =
        l.proj (m.com v, m.pairing x.val.2 v.2 - m.pairing (m.accel x.val.1) v.1,
          m.J (v.1, x.val.2) + m.J (x.val.1, v.2)) := by
    rw [m.fderiv_integrals_apply l x.property, m.fderiv_trunk_apply x.property,
      m.fderiv_H_apply x.property, m.fderiv_J_apply]
    rfl
  simp only [formula]
  have := comp_proj (o := o) l
  effective
  · exact fun _ => ht
  · exact fun x => x.1.property

/-- Recover the value by testing observations: an observation holds iff
the probability of being in-domain with that observation is positive. -/
lemma value_of_ae {E F : Type} [Rep E] [MeasurableSpace E] [Rep F] [Based F]
    {ν : Measure E} [IsProbabilityMeasure ν] (hc : Comp o ν)
    {S : Set E} (hs : Comp o S) {f : E → F} {b : F} (hf : CompOn o f S)
    (hv : ∀ᵐ x ∂ν, x ∈ S ∧ f x = b) : Comp o b := by
  refine Based.presents.value_iff.mpr ?_
  let t (i) := {x | ∃ _ : x ∈ S, obs (f x) i}
  have c : Comp o t := by
    let g (x : S) := f x
    change Comp o g at hf
    change Comp o (fun i x => ∃ h : x ∈ S, obs (g ⟨x, h⟩) i)
    effective
  refine Comp.of_iff (q := fun i => 0 < ν (t i)) ?_ (by effective)
  intro i
  rw [← not_iff_not, not_lt, nonpos_iff_eq_zero, ← compl_mem_ae_iff]
  constructor
  · intro h
    filter_upwards [hv] with x hx
    rintro ⟨-, hobs⟩
    exact h (hx.2 ▸ hobs)
  · intro h he
    obtain ⟨x, hx, h⟩ := (hv.and h).exists
    exact h ⟨hx.1, hx.2.symm ▸ he⟩

/-! ### Effective ambient data -/

lemma dense_of_disc {α β : Type} [Rep α] [Disc α] [Nonempty α]
    [Rep β] [TopologicalSpace β] {f : α → β} (hd : DenseRange f) (hf : Comp o f) :
    ∃ u : ℕ → β, DenseRange u ∧ Comp o u := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨fun n => (Disc.decode n).elim (f a) f, Dense.mono ?_ hd, by effective⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨Disc.encode x, by beta_reduce; rw [Disc.decode_encode]; rfl⟩

lemma dense_phase : ∃ u : ℕ → X, DenseRange u ∧ Comp o u := by
  let f := Pi.map fun _ : Fin d => fun q : ℚ => (q : ℝ)
  have hd : DenseRange f := .piMap fun _ => Rat.denseRange_cast
  let g := Pi.map fun _ : Fin N => WithLp.toLp 2 ∘ f
  have hd' : DenseRange g := .piMap fun _ =>
    (WithLp.toLp_surjective 2).denseRange.comp hd (PiLp.continuous_toLp ..)
  refine dense_of_disc (hd'.prodMap hd') ?_
  let A := Fin N → Fin d → ℚ
  show Comp o (fun w : A × A => (g w.1, g w.2))
  unfold g f Pi.map Function.comp
  effective

open ContinuousLinearMap in
def coord (k : Bool × Fin N × Fin d) : X →L[ℝ] ℝ :=
  let p : X →L[ℝ] Config (Fin N) d := if k.1 then snd .. else fst ..
  let q : Config (Fin N) d →L[ℝ] V d := proj k.2.1
  let r : V d →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) k.2.2
  r.comp (q.comp p)

lemma coord_sep (x : X) (hx : x ≠ 0) : ∃ k, coord k x ≠ 0 := by
  by_contra! h
  apply hx
  ext i j
  · exact h (false, i, j)
  · exact h (true, i, j)

lemma comp_coord : Comp o (fun k (x : X) => coord k x) := by
  have eq k (x : X) :
      coord k x = if k.1 then x.2 k.2.1 k.2.2 else x.1 k.2.1 k.2.2 := by
    unfold coord
    split <;> rfl
  simp only [eq]
  effective

end Constraint

/-! ### Computable experiments -/

variable {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)}

/-- If a computable experiment exists then constraint values are computable. -/
public lemma LevelExperiment.value (h : LevelExperiment m l μ) :
    Comp (volumeOracle m l) l.value := by
  have := h.prob
  let : Based l.Target := by
    cases l <;> dsimp only [Level.Target, Constraint.targetRep] <;> infer_instance
  refine Constraint.value_of_ae h.comp Mechanics.comp_ordinary
    (Constraint.comp_integrals (Comp.volumeOracle_masses m l) (h.total.symm ▸ one_ne_zero)) ?_
  exact h.ae_locus.mono fun _ hx => ⟨hx.2, hx.1.2⟩

-- Typeclass depth for Haar volume on phase space.
set_option synthInstance.maxSize 512 in
/-- Existence of a computable experiment, with effective bounds to
majorize level volume on compact pieces. -/
public lemma LevelExperiment.exists_majorant
    (h : Setup m d) (hv : Comp (volumeOracle m l) l.value) (hne : m.vol l ≠ 0) :
    ∃ ν, LevelExperiment m l ν ∧
      ∀ (K : ℕ → Set (Phase (Fin N) d)),
      Comp (volumeOracle m l) (fun i (U : Set _) => K i ⊆ U) →
      (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ m.locus l) →
      ∃ c : ℕ → ℕ, Comp (volumeOracle m l) c ∧
        ∀ i, (m.vol l).restrict (K i) ≤ c i • ν := by
  have hm := Comp.volumeOracle_masses m l
  have ht : m.total ≠ 0 := h.total.symm ▸ one_ne_zero
  obtain ⟨u, hu, cu⟩ := Constraint.dense_phase (N := N) (d := d) (o := volumeOracle m l)
  obtain ⟨ν, hn, cn, hd, bound⟩ := Levels.Chart.majorant hu cu
    Constraint.comp_coord Constraint.coord_sep Mechanics.comp_ordinary
    (fun _ => m.contDiffAt_integrals l) (Constraint.comp_integrals hm ht)
    (Constraint.comp_fderiv_integrals hm ht) hv (h.pos.scaling_pos d).ne'
    (m.scaling_lt_top d).ne hne
  exact ⟨ν, ⟨h, hn, hd, cn⟩, bound⟩

/-- Existence of a computable experiment. -/
public lemma LevelExperiment.exists
    (h : Setup m d) (hv : Comp (volumeOracle m l) l.value) (hne : m.vol l ≠ 0) :
    ∃ ν, LevelExperiment m l ν := by
  obtain ⟨ν, hν, -⟩ := LevelExperiment.exists_majorant h hv hne
  exact ⟨ν, hν⟩

end OAI.MathematicalPhysics.NewtonianGravity.Four
