module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.IntegrationProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI

/-!
# The bridge to real integrals

The renderer on a raw box represents integration on the corresponding
symbolic box, by a sandwich property (`Rails`). Proof: comparison with
midpoint sums via tiny cells.

Consequences: strict positivity, support consistency, concatenation of
intervals. For some of these it suffices to use the existence of a continuous
representative and apply classical results in the raw space.

Also pass to volume and lattice on the full space, reducing to large cubes
for liftable inputs of bounded support. This gives the rendering theorems
for full space and finishes the render contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section
open scoped FastAdd

section
namespace IntegrationProof
open Ultra ZBox
open Cart (Index coord)

open MeasureTheory Filter Render

/-! ## The raw partition -/

theorem cover_of_sum {R ι : Type} [MeasurableSpace R] {μ : Measure R} [IsFiniteMeasure μ]
    {s : ι → Set R} {t : Finset ι} (hm : ∀ i ∈ t, MeasurableSet (s i))
    (hd : (t : Set ι).PairwiseDisjoint s) (he : ∑ i ∈ t, μ.real (s i) = μ.real Set.univ) :
    ∀ᵐ x ∂μ, x ∈ ⋃ i ∈ t, s i := by
  rw [ae_iff]
  change μ (⋃ i ∈ t, s i)ᶜ = 0
  rw [← measureReal_eq_zero_iff, measureReal_compl (t.measurableSet_biUnion hm),
    measureReal_biUnion_finset hd hm, he, sub_self]

theorem reassigns_of_partition {R : Type} [MeasurableSpace R] {μ : Measure R} [IsFiniteMeasure μ]
    {c : ℝ} (hc : c ≠ 0) (q : Rule R) (P : R → R → Prop)
    (hq : q.mass = c * μ.real Set.univ)
    (s : q.Index → Set R) (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s))
    (hp : ∀ i, ∀ x ∈ s i, P x (q.x i))
    (hw : ∀ i, c * μ.real (s i) = q.weight i) :
    q.Reassigns μ c P := by
  have h : (q.indices : Set q.Index).PairwiseDisjoint s := fun _ _ _ _ e => hd e
  refine Rule.reassigns_of_cells s (fun i _ => hm i) h ?_ (fun i _ => hw i)
  refine (cover_of_sum (fun i _ => hm i) h ?_).mono ?_
  · apply mul_left_cancel₀ hc
    rw [Finset.mul_sum, ← hq]
    exact Finset.sum_congr rfl fun i _ => hw i
  · intro x hx
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨i,hi,hx,hp i x hx⟩

theorem orientation_abs (a b : ℝ) : orientation a b * |b-a| = b-a := by
  rw [orientation]
  split
  next h => rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
  next h => rw [neg_one_mul, abs_of_neg (sub_neg.mpr (lt_of_not_ge h)), neg_neg]

theorem vol_interval (a b : ℝ) : volume.real (Set.uIcc a b) = |b-a| := by
  rcases le_total a b with h | h
  · rw [Set.uIcc_of_le h, Real.volume_real_Icc, abs_of_nonneg (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr h)]
  · rw [Set.uIcc_of_ge h, Real.volume_real_Icc, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h)]

namespace Cell

@[expose] def edge (a b : ℝ) (n i : ℕ) : ℝ := a + (b-a)*(i/n)

@[expose] def cell (a b : ℝ) {n} (i : Fin n) : Set ℝ :=
  Set.uIoc (edge a b n i) (edge a b n (i+1))

variable (a b : ℝ) {n : ℕ}

theorem sub (i : Fin n) : cell a b i ⊆ Set.uIcc a b := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  have h {j} (hj : j ≤ n) : edge a b n j ∈ Set.uIcc a b :=
    between _ _ ⟨by positivity, (div_le_one hn).mpr (Nat.cast_le.mpr hj)⟩
  exact Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_uIcc (h i.isLt.le) (h i.isLt))

theorem disjoint_lt {i j : Fin n} (h : i < j) : Disjoint (cell a b i) (cell a b j) := by
  have g : Monotone (fun i : ℕ => (i:ℝ)/n) :=
    fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
  rcases le_total a b with hab | hab
  · have m : Monotone (edge a b n) :=
      fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left (g h) (sub_nonneg.mpr hab))
    rw [cell, cell, Set.uIoc_of_le (m (Nat.le_succ _)), Set.uIoc_of_le (m (Nat.le_succ _))]
    exact Set.Ioc_disjoint_Ioc_of_le (m h)
  · have m : Antitone (edge a b n) :=
      fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonpos_left (g h) (sub_nonpos.mpr hab))
    rw [cell, cell, Set.uIoc_of_ge (m (Nat.le_succ _)), Set.uIoc_of_ge (m (Nat.le_succ _))]
    exact (Set.Ioc_disjoint_Ioc_of_le (m h)).symm

theorem edge_sub (i : ℕ) : edge a b n (i+1) - edge a b n i = (b-a)/n := by
  rw [edge, edge, add_sub_add_left_eq_sub, ← mul_sub, ← sub_div, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left, mul_one_div]

theorem near {i : Fin n} {x : ℝ} (hx : x ∈ cell a b i) :
    |(a + (b-a)*tick n i) - x| ≤ |(b-a)/n| := by
  rw [← edge_sub a b (i:ℕ)]
  refine Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc (Set.uIoc_subset_uIcc hx) ?_)
  have e : a + (b-a)*tick n i = edge a b n i + (edge a b n (i+1) - edge a b n i)*(1/2) := by
    rw [edge_sub, edge, tick, add_div, mul_add, add_assoc, div_mul_eq_mul_div, mul_div_assoc]
  rw [e]
  exact between _ _ ⟨by norm_num, by norm_num⟩

theorem volume_cell (i : Fin n) :
    orientation a b * volume.real (cell a b i) = (b-a)/n := by
  rw [Measure.real, cell, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _),
    edge_sub, abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n), ← mul_div_assoc, orientation_abs]

end Cell

section
variable {ι : Type} [Fintype ι]

theorem vol_pi (s : ι → Set ℝ) :
    volume.real (Set.univ.pi s) = ∏ i, volume.real (s i) := by
  rw [Measure.real, volume_pi_pi, ENNReal.toReal_prod]
  rfl

theorem vol_box (u v : ι → ℝ) :
    volume.real (Set.uIcc u v) = ∏ i, |v i - u i| := by
  have e : Set.uIcc u v = Set.univ.pi (fun i => Set.uIcc (u i) (v i)) :=
    Set.ext fun _ => raw_mem.trans Set.mem_univ_pi.symm
  rw [e, vol_pi]
  exact Finset.prod_congr rfl (fun i _ => vol_interval ..)

theorem sign_vol (u v : ι → ℝ) :
    boxSign u v * volume.real (Set.uIcc u v) = width u v := by
  rw [vol_box, boxSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => orientation_abs ..)

theorem boxSign_cases (u v : ι → ℝ) : boxSign u v = 1 ∨ boxSign u v = -1 := by
  have h : |boxSign u v| = 1 := by
    rw [boxSign, Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [orientation]
    split
    · exact abs_one
    · rw [abs_neg, abs_one]
  exact (abs_eq zero_le_one).mp h

omit [Fintype ι] in
theorem box_compact (u v : ι → ℝ) : IsCompact (Set.uIcc u v) :=
  isCompact_Icc

@[expose] def Tiny (n : ℕ) (u v x y : ι → ℝ) :=
  x ∈ Set.uIcc u v ∧ ∀ i, |y i - x i| ≤ |(v i - u i)/n|

theorem mid_reassigns {n : ℕ} (hn : 0 < n) (u v : ι → ℝ) :
    (midpointRule n u v).Reassigns (volume.restrict (Set.uIcc u v)) (boxSign u v) (Tiny n u v) := by
  let s (j : ι → Fin n) := Set.univ.pi fun i => Cell.cell (u i) (v i) (j i)
  have hm (j) : MeasurableSet (s j) := .univ_pi (fun _ => measurableSet_uIoc)
  have hs (j) : s j ⊆ Set.uIcc u v :=
    fun _ hx => raw_mem.mpr fun i => Cell.sub _ _ _ (Set.mem_univ_pi.mp hx i)
  have : IsFiniteMeasure (volume.restrict (Set.uIcc u v)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (box_compact u v).measure_lt_top⟩
  refine reassigns_of_partition ?_ _ _ ?_ s hm ?_ ?_ ?_
  · rcases boxSign_cases u v with h | h <;> simp [h]
  · rw [midpoint_mass hn, measureReal_restrict_apply_univ, sign_vol]
  · intro j k h
    refine Set.disjoint_left.mpr fun x hx hy => h (funext fun i => ?_)
    by_contra e
    rcases lt_or_gt_of_ne e with e|e
    · exact Set.disjoint_left.mp (Cell.disjoint_lt _ _ e)
        (Set.mem_univ_pi.mp hx i) (Set.mem_univ_pi.mp hy i)
    · exact Set.disjoint_left.mp (Cell.disjoint_lt _ _ e)
        (Set.mem_univ_pi.mp hy i) (Set.mem_univ_pi.mp hx i)
  · exact fun j _ hx => ⟨hs j hx, fun i => Cell.near _ _ (Set.mem_univ_pi.mp hx i)⟩
  · intro j
    rw [measureReal_restrict_apply (hm j), Set.inter_eq_self_of_subset_left (hs j)]
    rw [boxSign, vol_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Cell.volume_cell ..

end

/-! ## Rails on Cartesian powers -/

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

section Pi
variable {ι : Type} [Fintype ι] {a b : ι → K} {u v : Hy (ι → ℝ)}

theorem recover_pi (hu : Reads a u) (hv : Reads b v)
    {x : Hy (ι → ℝ)} (hx : Ev (x ∈ Set.uIcc u v)) :
    ∃ z ∈ (boxZ a b).set, Reads z x := by
  choose z hz hr using fun i => recover_uicc (hu i) (hv i) (hx.mono fun h => raw_mem.mp h i)
  exact ⟨z, fun i => hz i.1, hr⟩

theorem mid_samples [GenericTheory] (hu : Reads a u) (hv : Reads b v) :
    Samples (boxZ a b) (midpointRule mesh u v) where
  valid := {
    signed := .of_forall (midpoint_signed ..)
    nodes hx := recover_pi hu hv (hx.mono fun h => midpoint_sub _ _ _ h)
    mass := (reads_prod (fun i => (hv i).sub (hu i)) Finset.univ).moderate.congr
      (mesh_pos.mono fun h => (midpoint_mass h ..).symm)
  }
  reads_k {f g} hf := by
    let := Fintype.ofFinite (Index (ι → K))
    have gm : CModels f (fun x => g (x ∘ (ixPi ι).symm)) (boxZ a b).set :=
      fun _ hx _ hy => hf hx (fun i => hy ⟨i,()⟩)
    have hu' : Reads (coord a) (u ∘ ixPi ι) := fun i => hu i.1
    have hv' : Reads (coord b) (v ∘ ixPi ι) := fun i => hv i.1
    exact (reads_mid hu' hv' gm).congr (.of_forall (mid_reindex ..).symm)

theorem measureRails_boxZ_pi [GenericTheory] (hu : Reads a u) (hv : Reads b v) :
    MeasureRails (boxZ a b) (volume.restrict (Set.uIcc u v)) (boxSign u v) := by
  refine (mid_samples hu hv).measureRails (mesh_pos.mono fun h => mid_reassigns h u v) ?_
  intro x y h
  obtain ⟨z,hz,hr⟩ := recover_pi hu hv h.left
  refine ⟨z,hz,hr,fun i => (hr i).of_flat ?_⟩
  have hf : Flat ((v i - u i)/mesh) := by
    have h := ((hv i).sub (hu i)).mul (reads_zero_iff.mpr mesh_fine.2)
    rw [mul_zero] at h
    exact reads_zero_iff.mp (h.congr (.of_forall (mul_one_div ..)))
  exact hf.of_bound (.of_abs_le (h.mono fun h => h.2 i))

end Pi

theorem rails_pull {R S : Type} [MeasurableSpace R] [MeasurableSpace S]
    {m : Hy (Measure R)} {n : Hy (Measure S)} {c : Hy ℝ} {g : Hy (S → ℝ)} {a : K}
    (e : R ≃ᵐ S) (he : Ev (MeasurePreserving e m n)) (h : Rails a g n c) :
    Rails a (g ∘ e) m c := by
  obtain ⟨l,u,H,hl,hu⟩ := h
  refine ⟨l ∘ e, u ∘ e, (H.and he).mono ?_, hl.congr (he.mono ?_), hu.congr (he.mono ?_)⟩
  · rintro _ ⟨⟨il,iu,lg,gu⟩, he⟩
    exact ⟨he.integrable_comp_of_integrable il, he.integrable_comp_of_integrable iu,
      he.quasiMeasurePreserving.ae lg, he.quasiMeasurePreserving.ae gu⟩
  · exact fun h => congrArg (c * ·) (h.integral_comp e.measurableEmbedding _).symm
  · exact fun h => congrArg (c * ·) (h.integral_comp e.measurableEmbedding _).symm

omit [Zoom] in
theorem box_unary (u v : ℝ) : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ).symm
    (volume.restrict (Set.uIcc u v)) (volume.restrict (Set.uIcc (fun _ => u) (fun _ => v))) := by
  have h := (volume_preserving_funUnique Unit ℝ).restrict_preimage
    (measurableSet_Icc (a:=min u v) (b:=max u v))
  apply MeasurePreserving.symm
  have e : Set.uIcc (fun _ : Unit => u) (fun _ => v) =
      MeasurableEquiv.funUnique Unit ℝ ⁻¹' Set.uIcc u v :=
    Set.ext fun _ => raw_mem.trans ⟨fun h => h (), fun h _ => h⟩
  rw [e]
  exact h

variable [GenericTheory]

omit [GenericTheory] in
theorem reindex_scalar : Cart.Reindex (fun x : Unit → K => x ()) :=
  (Cart.reindex_coord (A:=K)).symm

theorem measureRails_boxZ_k {a b : K} {u v : Hy ℝ}
    (hu : Reads a u) (hv : Reads b v) :
    MeasureRails (boxZ a b) (volume.restrict (Set.uIcc u v)) (orientation u v) := by
  intro f g hf
  have hu' : Reads (fun _ : Unit => a) (fun _ => u) := fun _ => hu
  have hv' : Reads (fun _ : Unit => b) (fun _ => v) := fun _ => hv
  have gm : ModelsOn (fun x : Unit → K => f (x ())) (fun y => g (y ()))
      (boxZ (fun _ => a) (fun _ => b)).set :=
    fun _ hx _ hy => hf (mem_boxZ_set_pi.mp hx ()) (hy ())
  have h := measureRails_boxZ_pi hu' hv' gm
  rw [boxZ_reindex (a:=fun _ => a) (b:=fun _ => b) (f:=f) reindex_scalar ⟨_, hf⟩] at h
  have e : (fun [UIdx] => boxSign (fun _ : Unit => u) (fun _ => v)) =
      (fun [UIdx] => orientation u v) :=
    funext (fun _ => Fintype.prod_unique _)
  rw [e] at h
  exact (rails_pull _ (.of_forall (box_unary u v)) h :)

/-! ## The scalar bridge on any Cartesian box -/

section
variable [Fintype (Index A)] {a b : A} {u v : Hy (Index A → ℝ)}
variable {f : A → K} {g : Hy ((Index A → ℝ) → ℝ)}

theorem box_rails (hu : Reads (coord a) u) (hv : Reads (coord b) v)
    (hg : CModels f g (boxZ a b).set) :
    Rails (integralZ (boxZ a b) f) g (volume.restrict (Set.uIcc u v)) (boxSign u v) := by
  let fc := fun x => f (coord.symm x)
  have gm : ModelsOn fc g (boxZ (coord a) (coord b)).set := by
    intro x hx y hy
    refine hg ?_ ?_
    · refine Cart.reindex_coord.mem_uIcc_iff.mp ?_
      rw [LinearEquiv.apply_symm_apply]; exact hx
    · rw [LinearEquiv.apply_symm_apply]
      exact hy
  have e := boxZ_reindex Cart.reindex_coord ⟨_, gm⟩
  have e' : (fun x => fc (coord x)) = f :=
    funext fun x => congrArg f (coord.symm_apply_apply x)
  rw [e'] at e; rw [e]
  exact measureRails_boxZ_pi hu hv gm

theorem box_reads (hu : Reads (coord a) u) (hv : Reads (coord b) v)
    (hg : CModels f g (boxZ a b).set) (hi : Ev (Integrable g)) :
    Reads (integralZ (boxZ a b) f) (boxSign u v * ∫ x in Set.uIcc u v, g x) :=
  (box_rails hu hv hg).reads (hi.mono fun h => h.integrableOn)

theorem box_ordered (hu : Reads (coord a) u) (hv : Reads (coord b) v) (hle : Ev (u ≤ v))
    (hg : CModels f g (boxZ a b).set) (hi : Ev (Integrable g)) :
    Reads (integralZ (boxZ a b) f) (∫ x in Set.Icc u v, g x) :=
  (box_reads hu hv hg hi).congr (hle.mono fun h => by
    rw [boxSign_of_le h, one_mul, Set.uIcc_of_le h])

omit [GenericTheory] in
theorem continuous_model [FilterTheory]
    {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {s : Set A} (hf : LiftsOn f s) :
    ∃ g : Hy ((Index A → ℝ) → ℝ), CModels f g s ∧ Ev (Continuous g) ∧ Ev (Integrable g) := by
  have hg : LiftsOn (fun x => f (coord.symm x)) (coord.symm ⁻¹' s) :=
    hf.comp (Cart.reindex_coord.symm.lifts.mono (Set.subset_univ _)) (fun _ h => h)
  obtain ⟨g,hg,h⟩ := hg.exists_continuous
  refine ⟨_, ?_, h.left, h.mono fun h => h.1.integrable_of_hasCompactSupport h.2⟩
  intro x hx y hy
  rw [← coord.symm_apply_apply x]
  exact hg (show coord.symm (coord x) ∈ s by rwa [LinearEquiv.symm_apply_apply]) hy

end

omit [Zoom] [GenericTheory] in
theorem boxSign_reverse {ι : Type} [Fintype ι] (u v : ι → ℝ) (g : (ι → ℝ) → ℝ) :
    boxSign v u * (∫ x in Set.uIcc v u, g x) =
      (-1) ^ Fintype.card ι * (boxSign u v * ∫ x in Set.uIcc u v, g x) := by
  rw [Set.uIcc_comm v u]
  by_cases h : volume.real (Set.uIcc u v) = 0
  · rw [measureReal_eq_zero_iff (box_compact u v).measure_lt_top.ne] at h
    rw [Measure.restrict_eq_zero.mpr h, integral_zero_measure, mul_zero, mul_zero, mul_zero]
  · have e : boxSign v u = (-1) ^ Fintype.card ι * boxSign u v := by
      refine mul_right_cancel₀ h ?_
      rw [mul_assoc, sign_vol u v, Set.uIcc_comm, sign_vol, width, width]
      simp_rw [show ∀ i, u i - v i = -1 * (v i - u i) from fun i => by rw [neg_one_mul, neg_sub]]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [e, mul_assoc]

omit [GenericTheory] in
theorem box_set_comm (a b : A) : (boxZ a b).set = (boxZ b a).set :=
  Set.ext fun _ => forall_congr' (fun _ => by rw [Set.uIcc_comm])

variable [FilterTheory]

variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem box_reverse {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : A → B} {a b : A} (hf : LiftsOn f (boxZ a b).set) :
    integralZ (boxZ b a) f =
      ((-1 : K) ^ Nat.card (Index A)) • integralZ (boxZ a b) f := by
  let := Fintype.ofFinite (Index A)
  refine coord.injective (funext fun i => ?_)
  rw [coord_smul, Cart.coord_integralZ, Cart.coord_integralZ, Nat.card_eq_fintype_card]
  obtain ⟨g,hg,_,hi⟩ := continuous_model (hf.coord.apply i)
  refine (box_reads (.rep _) (.rep _) ?_ hi).eq
    ((Reads.one.neg.pow _).mul (box_reads (.rep _) (.rep _) hg hi))
    (.of_forall (boxSign_reverse ..))
  rwa [box_set_comm]

/-! ## Intervals -/

section
variable {f : K → B} {a b c : K}

theorem boxZ_symm_k (hf : LiftsOn f (Set.uIcc a b)) :
    integralZ (boxZ b a) f = -integralZ (boxZ a b) f := by
  have h : Nat.card (Index K) = 1 := Nat.card_unique (α := Unit)
  rw [box_reverse, h, pow_one, neg_one_smul]
  rwa [boxZ_set_k]

omit [FilterTheory] in
theorem box_interval {u v : Hy ℝ} {g : Hy (ℝ → ℝ)} {f : K → K}
    (hu : Reads a u) (hv : Reads b v) (hg : ModelsOn f g (Set.uIcc a b))
    (hc : Ev (Continuous g)) :
    Reads (integralZ (boxZ a b) f) (∫ x in u..v, g x) := by
  rw [← boxZ_set_k] at hg
  refine ((measureRails_boxZ_k hu hv hg).reads ?_).congr (.of_forall (to_interval ..))
  exact hc.mono fun h => h.continuousOn.integrableOn_compact isCompact_uIcc

theorem boxZ_add_k (hf : LiftsOn f (Set.uIcc a b ∪ Set.uIcc b c)) :
    integralZ (boxZ a b) f + integralZ (boxZ b c) f = integralZ (boxZ a c) f := by
  refine coord.injective (funext fun i => ?_)
  rw [coord_add, Cart.coord_integralZ, Cart.coord_integralZ, Cart.coord_integralZ]
  obtain ⟨g,hg,hc⟩ := (hf.coord.apply i).exists_continuous
  have hr {x y} (h : Set.uIcc x y ⊆ Set.uIcc a b ∪ Set.uIcc b c) :=
    box_interval (.rep _) (.rep _) (hg.mono h) hc.left
  exact ((hr Set.subset_union_left).add (hr Set.subset_union_right)).eq
    (hr Set.uIcc_subset_uIcc_union_uIcc) (hc.left.mono fun h =>
      intervalIntegral.integral_add_adjacent_intervals
        (h.intervalIntegrable ..) (h.intervalIntegrable ..))

omit [GenericTheory] in
theorem intermediate_valueZ {f : K → K} {y}
    (hf : LiftsOn f (Set.uIcc a b)) (hy : y ∈ Set.uIcc (f a) (f b)) :
    ∃ x ∈ Set.uIcc a b, f x = y := by
  obtain ⟨g,hg,h⟩ := hf.exists_continuous
  have ha := hg Set.left_mem_uIcc (.rep _)
  have hb := hg Set.right_mem_uIcc (.rep _)
  have hr := reads_clamp ha hb (.rep _) hy
  obtain ⟨t,ht⟩ := ev_exists.mp (h.left.mono fun h =>
    intermediate_value_uIcc h.continuousOn (clamp_mem (g (rep a)) (g (rep b)) (rep y)))
  obtain ⟨x,hx,ht'⟩ := recover_uicc (.rep _) (.rep _) ht.left
  exact ⟨x,hx,(hg hx ht').eq hr ht.right⟩

end

/-! ## Positivity and support

If a model value is strictly positive at a symbolic point, on the raw side
we get a lower bound (also strictly positive when read back), on a whole
neighborhood of a representative, of radius also strictly positive when
read back. This follows by underspill.

Two applications:
* A positive value for a nonnegative integrand gives strictly positive
  integral over a box of positive content.
* To compare box integrals whenever the function is supported in both
  boxes: nonzero values then lie in both strict interiors. So one may take
  representatives vanishing off the intersection of the raw boxes.
-/

section
omit [FilterTheory] [GenericTheory]

theorem flat_underspill (P : Hy (ℝ → Prop)) (h : ∀ r : Hy ℝ, Flat r → Ev (P r)) :
    ∃ p : ℝ, Ev (P (stepR p)) := by
  by_contra! hn
  obtain ⟨r,hr,e⟩ := flat_overspill (fun r => ¬ P r) (fun _ => ev_not.mpr (hn _))
  exact (ev_not.mp e) (h r hr)

theorem radius {ι : Type} [Finite ι] {x : ι → K} {y : Hy (ι → ℝ)}
    (hy : Reads x y) (P : Hy ((ι → ℝ) → Prop))
    (h : ∀ z : Hy (ι → ℝ), Reads x z → Ev (P z)) :
    ∃ p : ℝ, Ev (∀ z, (∀ i, |z i - y i| ≤ stepR p) → P z) :=
  flat_underspill (fun r => ∀ z, (∀ i, |z i - y i| ≤ r) → P z)
    fun _ hf => ev_forall.mpr fun z => ev_imp.mpr fun he =>
    h z fun i => (hy i).of_flat (hf.of_bound (.of_abs_le (he.mono fun h =>
      (h i).trans (le_abs_self _))))

variable {g : Hy ((Index A → ℝ) → ℝ)} {f : A → K}
variable {a b : A} {u v : Hy (Index A → ℝ)}

/-- Support in a closed symbolic box implies that representatives of points
with nonzero values lie in the raw closed box. -/
theorem raw_support (hu : Reads (coord a) u) (hv : Reads (coord b) v)
    (hg : CModels f g Set.univ) (hs : ∀ x, f x ≠ 0 → Cart.LE a x ∧ Cart.LE x b)
    {x : A} {y : Hy (Index A → ℝ)} (hy : Reads (coord x) y) (hx : f x ≠ 0) :
    Ev (y ∈ Set.Icc u v) := by
  obtain ⟨t,ht,hlt⟩ := exists_between (abs_pos.mpr hx)
  obtain ⟨p,hp⟩ := radius hy (fun z => rep t < |g z|)
    (fun _ hz => (Reads.rep t).ev_lt (hg (Set.mem_univ _) hz).abs hlt)
  have H {w : A} {z : Hy (Index A → ℝ)} (hz : Reads (coord w) z)
      (h : Ev (∀ i, |z i - y i| ≤ stepR p)) : Cart.LE a w ∧ Cart.LE w b :=
    hs _ (abs_pos.mp (ht.trans_le ((Reads.rep t).le (hg (Set.mem_univ _) hz).abs
      ((hp.and h).mono fun h => (h.1 _ h.2).le))))
  have plus : Reads (coord (x + Cart.const (mon p))) (fun i => y i + stepR p) := by
    intro i; rw [coord_add, Cart.coord_const]; exact (hy i).add (.mon _)
  have minus : Reads (coord (x + Cart.const (-mon p))) (fun i => y i + -stepR p) := by
    intro i; rw [coord_add, Cart.coord_const]; exact (hy i).add (Reads.mon p).neg
  have hu' := (H minus (.of_forall (fun _ => by
    rw [add_sub_cancel_left, abs_neg, abs_of_pos (stepR_pos _)]))).1
  have hv' := (H plus (.of_forall (fun _ => by
    rw [add_sub_cancel_left, abs_of_pos (stepR_pos _)]))).2
  refine (ev_all (P:=fun i => u i ≤ y i) ?_).and (ev_all (P:=fun i => y i ≤ v i) ?_)
  · intro i
    refine ((hu i).ev_lt (hy i) ((hu' i).trans_lt ?_)).mono fun h => h.le
    rw [coord_add, Cart.coord_const, ← sub_eq_add_neg]
    exact sub_lt_self _ (mon_pos _)
  · intro i
    refine ((hy i).ev_lt (hv i) (lt_of_lt_of_le ?_ (hv' i))).mono fun h => h.le
    rw [coord_add, Cart.coord_const]
    exact lt_add_of_pos_right _ (mon_pos _)

theorem ordered_reps (h : Cart.LE a b) :
    ∃ u v : Hy (Index A → ℝ), Reads (coord a) u ∧ Reads (coord b) v ∧ Ev (u ≤ v) := by
  refine ⟨_,fun i => max (rep (coord a) i) (rep (coord b) i), .rep _, fun i => ?_,
    .of_forall (fun _ => le_max_left ..)⟩
  have := ((Reads.rep (coord a)) i).max ((Reads.rep (coord b)) i)
  rw [max_eq_right (h i)] at this
  exact this

theorem trimmed (hu : Reads (coord a) u) (hv : Reads (coord b) v) (hab : Cart.LE a b)
    (hg : CModels f g Set.univ) (hs : ∀ x, f x ≠ 0 → x ∈ (boxZ a b).set) (s : Set A) :
    CModels f ((Set.Icc u v).indicator g) s :=
  fun _ _ _ hy => reads_indicator (fun _ => hg (Set.mem_univ _) hy)
    (raw_support hu hv hg (fun _ hx => (Cart.mem_uIcc_of_le hab).mp (hs _ hx)) hy)

end

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem box_compare {f : A → K} {a b c d : A} (hf : Lifts f)
    (hab : Cart.LE a b) (ha : ∀ x, f x ≠ 0 → x ∈ (boxZ a b).set)
    (hcd : Cart.LE c d) (hc : ∀ x, f x ≠ 0 → x ∈ (boxZ c d).set) :
    integralZ (boxZ a b) f = integralZ (boxZ c d) f := by
  let := Fintype.ofFinite (Index A)
  obtain ⟨u,v,hu,hv,h₁⟩ := ordered_reps hab
  obtain ⟨w,z,hw,hz,h₂⟩ := ordered_reps hcd
  obtain ⟨g,hg,_,hi⟩ := continuous_model hf
  have hi' (u v : Hy (Index A → ℝ)) : Ev (Integrable ((Set.Icc u v).indicator g)) :=
    hi.mono fun h => h.indicator measurableSet_Icc
  refine (box_ordered hu hv h₁ (trimmed hw hz hcd hg hc _) (hi' w z)).eq
    (box_ordered hw hz h₂ (trimmed hu hv hab hg ha _) (hi' u v)) (.of_forall ?_)
  intro _
  rw [setIntegral_indicator measurableSet_Icc, setIntegral_indicator measurableSet_Icc, Set.inter_comm]

section
omit [Zoom] [FilterTheory] [GenericTheory]

theorem local_interval {a b x r : ℝ} (hx : x ∈ Set.uIcc a b) (hr : 0 ≤ r) :
    ∃ l u, |u-l| = min |b-a| r ∧ Set.uIcc l u ⊆ Set.uIcc a b ∧
      ∀ y ∈ Set.uIcc l u, |y-x| ≤ r := by
  let d := min |b-a| r
  let l := max (min a b) (x-d)
  have hd : 0 ≤ d := le_min (abs_nonneg _) hr
  have lu : l ≤ l + d := le_add_of_nonneg_right hd
  have hu : l + d ≤ max a b := by
    refine le_sub_iff_add_le.mp (max_le ?_ (sub_le_sub_right hx.2 _))
    rw [le_sub_comm, max_sub_min_eq_abs]
    exact min_le_left _ _
  have lx : x ∈ Set.uIcc l (l+d) := by
    rw [Set.uIcc_of_le lu]
    exact ⟨max_le hx.1 (sub_le_self _ hd), sub_le_iff_le_add.mp (le_max_right _ _)⟩
  have w : |l+d-l| = d := by rw [add_sub_cancel_left, abs_of_nonneg hd]
  refine ⟨_, _, w, Set.uIcc_subset_uIcc ⟨le_max_left .., lu.trans hu⟩
    ⟨(le_max_left ..).trans lu, hu⟩, fun _ hy => ?_⟩
  exact (Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc lx hy)).trans
    (w.le.trans (min_le_right _ _))

theorem box_lower {ι : Type} [Fintype ι] {a b x : ι → ℝ} {f : (ι → ℝ) → ℝ} {c r : ℝ}
    (hx : x ∈ Set.uIcc a b) (hw : 0 < width a b) (hf : Integrable f) (hn : ∀ y, 0 ≤ f y)
    (hr : 0 ≤ r) (h : ∀ y, (∀ i, |y i - x i| ≤ r) → c ≤ f y) :
    (∏ i, min |b i - a i| r) * c ≤ boxSign a b * ∫ y in Set.uIcc a b, f y := by
  have hs : boxSign a b = 1 :=
    (boxSign_cases ..).resolve_right fun e => hw.not_ge (by
      rw [← sign_vol, e, neg_one_mul]
      exact neg_nonpos.mpr measureReal_nonneg)
  rw [hs, one_mul]
  choose l u hw sub near using fun i => local_interval (raw_mem.mp hx i) hr
  have sub' : Set.uIcc l u ⊆ Set.uIcc a b :=
    fun _ hy => raw_mem.mpr fun i => sub i (raw_mem.mp hy i)
  have e : (∫ _ in Set.uIcc l u, c) = (∏ i, min |b i - a i| r) * c := by
    rw [setIntegral_const, vol_box, Finset.prod_congr rfl (fun i _ => hw i), smul_eq_mul]
  rw [← e]
  refine le_trans ?_ (setIntegral_mono_set hf.integrableOn (.of_forall hn) (.of_forall sub'))
  exact setIntegral_mono_on (integrableOn_const (box_compact ..).measure_lt_top.ne)
    hf.integrableOn (box_compact ..).measurableSet
    (fun y hy => h y (fun i => near i _ (raw_mem.mp hy i)))

end

theorem boxZ_pos {a b x : A} {f : A → K} (hf : LiftsOn f (boxZ a b).set)
    (hw : 0 < Cart.content a b) (hn : ∀ y ∈ (boxZ a b).set, 0 ≤ f y)
    (hx : x ∈ (boxZ a b).set) (hp : 0 < f x) :
    0 < integralZ (boxZ a b) f := by
  let := Fintype.ofFinite (Index A)
  obtain ⟨g,hg,_,hi⟩ := continuous_model hf
  let g' : Hy ((Index A → ℝ) → ℝ) := fun y => max (g y) 0
  have hg' : CModels f g' (boxZ a b).set := by
    intro y hy z hz
    rw [← max_eq_left (hn y hy)]
    exact (hg hy hz).max .zero
  have hi' : Ev (Integrable g') := hi.mono fun h => h.pos_part
  have hu := Reads.rep (coord a)
  have hv := Reads.rep (coord b)
  obtain ⟨z,hz,hr⟩ := (raw_model hu hv).complete
    (show coord.symm (coord x) ∈ Cart.uIcc a b by rw [LinearEquiv.symm_apply_apply]; exact hx)
  obtain ⟨t,ht,hlt⟩ := exists_between hp
  obtain ⟨p,h⟩ := radius hr (fun y => rep t < g' y) (fun _ hy =>
    (Reads.rep t).ev_lt (hg' hx hy) hlt)
  have hw' := Reads.zero.ev_lt (reads_width hu hv) hw
  refine lt_of_lt_of_le ?_ (((reads_prod
    (fun i => ((hv i).sub (hu i)).abs.min (.mon p)) Finset.univ).mul (.rep t)).le
    (box_reads hu hv hg' hi') ?_)
  · rw [Cart.content_def] at hw
    exact mul_pos (Finset.prod_pos fun i hi =>
      lt_min (abs_pos.mpr (Finset.prod_ne_zero_iff.mp hw.ne' i hi)) (mon_pos p)) ht
  · exact ((hz.and hw').and (hi'.and h)).mono fun h =>
      box_lower h.1.1 h.1.2 h.2.1 (fun _ => le_max_right ..) (stepR_pos _).le
        (fun y hy => (h.2.2 y hy).le)

end IntegrationProof
end

section
namespace IntegrationProof
open Ultra ZBox
open Cart (Index coord)

open Filter

/-! ## From boxes to full space -/

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

abbrev cb (r : K) : MeasureZ A := boxZ (Cart.const (-r)) (Cart.const r)
abbrev gb (r : K) : MeasureZ A := gridBoxZ (Cart.const (-r)) (Cart.const r)

variable {x a b : A} {r : K} {p q : ℝ}

theorem cb_le (hr : 0 ≤ r) : Cart.LE (Cart.const (-r) : A) (Cart.const r) := by
  intro i; rw [Cart.coord_const, Cart.coord_const]; exact (neg_nonpos.mpr hr).trans hr

theorem gb_sub : (gb r : MeasureZ A).set ⊆ gridZ.set := fun _ h => h.1

variable [GenericTheory]

theorem cb_mem (hr : 0 ≤ r) : x ∈ (cb r).set ↔ Cart.size x ≤ r := by
  rw [Cart.size_le_iff, and_iff_right hr]
  refine ((Cart.mem_uIcc_of_le (cb_le hr)).trans forall_and.symm).trans
    (forall_congr' fun i => ?_)
  rw [Cart.coord_const, Cart.coord_const, abs_le]

theorem gb_mem (hr : 0 ≤ r) : x ∈ (gb r).set ↔ CartInt x ∧ Cart.size x ≤ r :=
  and_congr_right' ((Cart.mem_uIcc_of_le (cb_le hr)).symm.trans (cb_mem hr))

theorem cb_of_size (h : Cart.size x ≤ r) : x ∈ (cb r).set :=
  (cb_mem ((Cart.size_nonneg _).trans h)).mpr h

theorem gb_of_size (hx : CartInt x) (h : Cart.size x ≤ r) : x ∈ (gb r).set :=
  (gb_mem ((Cart.size_nonneg _).trans h)).mpr ⟨hx,h⟩

theorem size_lt_mon (hx : Price p x) (h : q < p) : Cart.size x < mon q :=
  (le_abs_self _).trans_lt (((Cart.price_size.mpr hx).high h).abs_lt_mon)

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem exhaustion {s : Set A} (hs : CompactZ s) :
    ∃ n : ℕ, ∀ x ∈ s, Cart.size x < mon (-n) := by
  obtain ⟨p,h⟩ := hs.exists_price
  obtain ⟨n,hn⟩ := exists_nat_gt (-p)
  exact ⟨n,fun x hx => size_lt_mon (h x hx) (neg_lt.mp hn)⟩

section
variable {β : Type} [Zero β] {f : A → β}

theorem hasCompactSupportZ_iff_bound :
    HasCompactSupportZ f ↔ BoundSupportZ f := by
  constructor
  · rintro ⟨s,hs,_,h⟩
    obtain ⟨p,hp⟩ := hs.exists_price
    exact ⟨p,fun x hx => hp x (h x (Set.mem_univ _) hx)⟩
  · rintro ⟨p,h⟩
    obtain ⟨q,hq⟩ := exists_lt p
    exact ⟨_, (cb (mon q)).compact_set, Set.subset_univ _, fun _ _ hx =>
      cb_of_size (size_lt_mon (h _ hx) hq).le⟩

variable {T : Type} [Reps β T]

theorem integrableZ_volumeZ : IntegrableZ f volumeZ ↔ Lifts f ∧ BoundSupportZ f :=
  ⟨fun h => ⟨h.lifts,hasCompactSupportZ_iff_bound.mp h.support⟩,
    fun h => ⟨h.1,hasCompactSupportZ_iff_bound.mpr h.2⟩⟩

theorem integrableZ_gridZ : IntegrableZ f gridZ ↔ LiftsOn f gridZ.set ∧
      ∃ p, ∀ x, CartInt x → f x ≠ 0 → Price p x := by
  constructor
  · rintro ⟨hf,s,hs,_,h⟩
    obtain ⟨p,hp⟩ := hs.exists_price
    exact ⟨hf,p,fun x hi hx => hp x (h x hi hx)⟩
  · rintro ⟨hf,p,h⟩
    obtain ⟨q,hq⟩ := exists_lt p
    exact ⟨hf, _, (gb (mon q)).compact_set, gb_sub, fun _ hi hx =>
      gb_of_size hi (size_lt_mon (h _ hi hx) hq).le⟩

end

theorem exhaust_volumeZ : (volumeZ : MeasureZ A).Exhaust where
  witness :=
    ⟨fun n => (cb (mon (-n))).set, fun _ => ⟨MeasureZ.compact_set _, Set.subset_univ _⟩,
      fun _ hs _ => let ⟨n,h⟩ := exhaustion hs; ⟨n,fun _ hx => cb_of_size (h _ hx).le⟩⟩

theorem exhaust_gridZ : (gridZ : MeasureZ A).Exhaust where
  witness :=
    ⟨fun n => (gb (mon (-n))).set, fun _ => ⟨MeasureZ.compact_set _, gb_sub⟩,
      fun _ hs hi => let ⟨n,h⟩ := exhaustion hs; ⟨n,fun _ hx => gb_of_size (hi hx) (h _ hx).le⟩⟩

section Crop
variable {s : Set A}

theorem crop_volume [FilterTheory] (hab : Cart.LE a b) (hs : s ⊆ (boxZ a b).set) :
    volumeZ.Crop s (boxZ a b) where
  finite := finite_boxZ ..
  subset := Set.subset_univ _
  contains := hs
  integral_k hf h := by
    obtain ⟨n,hn⟩ := exhaustion (boxZ a b).compact_set
    have h x hx := hs (h x (Set.mem_univ _) hx)
    refine volumeZ_spec ((eventually_ge_atTop (mon (-n))).mono fun _ hr => ?_)
    exact box_compare hf (cb_le ((mon_pos _).le.trans hr))
      (fun x hx => cb_of_size ((hn x (h x hx)).le.trans hr)) hab h

theorem crop_grid (hs : s ⊆ (gridBoxZ a b).set) :
    gridZ.Crop s (gridBoxZ a b) where
  finite := finite_gridBoxZ ..
  subset _ h := h.1
  contains := hs
  integral_k hf h := by
    obtain ⟨n,hn⟩ := exhaustion (gridBoxZ a b).compact_set
    have h x hi hx := hs (h x hi hx)
    refine gridZ_spec ((eventually_ge_atTop (mon (-n))).mono fun _ hr => ?_)
    exact grid_compare hf (fun x hi hx => gb_of_size hi ((hn x (h x hi hx)).le.trans hr)) h

theorem local_volumeZ [FilterTheory] : (volumeZ : MeasureZ A).Local where
  crop hs _ :=
    let ⟨_,h⟩ := exhaustion hs
    ⟨_, crop_volume (cb_le (mon_pos _).le) (fun _ hx => cb_of_size (h _ hx).le)⟩

theorem local_gridZ : (gridZ : MeasureZ A).Local where
  crop hs hi :=
    let ⟨_,h⟩ := exhaustion hs
    ⟨_, crop_grid (fun _ hx => gb_of_size (hi hx) (h _ hx).le)⟩

end Crop

attribute [scoped instance high] local_volumeZ local_gridZ exhaust_volumeZ exhaust_gridZ

theorem bound_radius {β T : Type} [Zero β] [Reps β T] {μ : MeasureZ A} {f : A → β}
    (hf : IntegrableZ f μ) :
    ∃ r, 0 < r ∧ ∀ x ∈ μ.set, f x ≠ 0 → Cart.size x < r :=
  let ⟨_,hs,_,h⟩ := hf.support
  let ⟨_,hn⟩ := exhaustion hs
  ⟨_,mon_pos _,fun x hx hne => hn x (h x hx hne)⟩

variable {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

section
variable {f : A → B}

theorem volumeZ_eq_boxZ [FilterTheory] (hf : Lifts f) (hab : Cart.LE a b)
    (hs : ∀ x, f x ≠ 0 → x ∈ (boxZ a b).set) :
    integralZ volumeZ f = integralZ (boxZ a b) f :=
  (crop_volume hab .rfl).integral hf (fun x _ => hs x)

theorem gridZ_eq_gridBoxZ (hf : LiftsOn f gridZ.set)
    (hs : ∀ x, CartInt x → f x ≠ 0 → x ∈ (gridBoxZ a b).set) :
    integralZ gridZ f = integralZ (gridBoxZ a b) f :=
  (crop_grid .rfl).integral hf hs

theorem volume_cube [FilterTheory] (hf : Lifts f) (hr : 0 ≤ r)
    (hs : ∀ x, f x ≠ 0 → Cart.size x ≤ r) :
    integralZ volumeZ f = integralZ (cb r) f :=
  volumeZ_eq_boxZ hf (cb_le hr) (fun x hx => cb_of_size (hs x hx))

theorem grid_cube (hf : LiftsOn f gridZ.set) (hs : ∀ x, CartInt x → f x ≠ 0 → Cart.size x ≤ r) :
    integralZ gridZ f = integralZ (gb r) f :=
  gridZ_eq_gridBoxZ hf (fun x hi hx => gb_of_size hi (hs x hi hx))

include R S in
theorem gridZ_eq_single (hx : CartInt x) (h : ∀ y, CartInt y → y ≠ x → f y = 0) :
    integralZ gridZ f = f x := by
  rw [grid_cube (lifts_single .rfl hx h) (r:=Cart.size x)]
  · exact gridBoxZ_eq_single (gb_of_size hx le_rfl) (fun _ hy => h _ hy.1)
  · intro y hi hy
    exact (congrArg Cart.size (not_not.mp (mt (h y hi) hy))).le

end

omit [GenericTheory] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem cb_content (r : K) :
    Cart.content (Cart.const (-r) : A) (Cart.const r) = (r + r) ^ Nat.card (Index A) := by
  let := Fintype.ofFinite (Index A)
  simp only [Cart.content_def, Cart.coord_const, sub_neg_eq_add, Finset.prod_const,
    Finset.card_univ, Nat.card_eq_fintype_card]

omit [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem gb_mass (r : K) :
    (gb r : MeasureZ A).mass =
      (max 0 (r.floor + r.floor + 1)) ^ Nat.card (Index A) := by
  let := Fintype.ofFinite (Index A)
  simp only [gb, gridBoxZ_mass, Cart.coord_const, neg_neg, Finset.prod_const, Finset.card_univ,
    Nat.card_eq_fintype_card]

section
variable {f : A → K}

theorem volumeZ_nonneg [FilterTheory] (hf : IntegrableZ f volumeZ) (h : ∀ y, 0 ≤ f y) :
    0 ≤ integralZ volumeZ f := by
  obtain ⟨_,hr,hs⟩ := bound_radius hf
  rw [volume_cube hf.lifts hr.le (fun y hy => (hs y (Set.mem_univ _) hy).le)]
  have := pos_box (cb_le (A:=A) hr.le)
  exact MeasureZ.Pos.nonneg (hf.lifts.mono (Set.subset_univ _)).integrableZ (fun y _ => h y)

theorem volumeZ_pos [FilterTheory] (hf : IntegrableZ f volumeZ) (h : ∀ y, 0 ≤ f y) (hx : 0 < f x) :
    0 < integralZ volumeZ f := by
  obtain ⟨_,hr,hs⟩ := bound_radius hf
  rw [volume_cube hf.lifts hr.le (fun y hy => (hs y (Set.mem_univ _) hy).le)]
  refine boxZ_pos (hf.lifts.mono (Set.subset_univ _)) ?_ (fun y _ => h y)
    (cb_of_size (hs x (Set.mem_univ _) hx.ne').le) hx
  rw [cb_content]
  exact pow_pos (add_pos hr hr) _

theorem gridZ_nonneg (hf : IntegrableZ f gridZ) (h : ∀ y, CartInt y → 0 ≤ f y) :
    0 ≤ integralZ gridZ f := by
  obtain ⟨_,_,hs⟩ := bound_radius hf
  rw [grid_cube hf.lifts (fun y hi hy => (hs y hi hy).le)]
  exact MeasureZ.Pos.nonneg (hf.lifts.mono gb_sub).integrableZ (fun y hy => h y hy.1)

theorem le_gridZ (hf : IntegrableZ f gridZ) (h : ∀ y, CartInt y → 0 ≤ f y) (hx : CartInt x) :
    f x ≤ integralZ gridZ f := by
  obtain ⟨r,_,hs⟩ := bound_radius hf
  rw [grid_cube hf.lifts (r:=max r (Cart.size x))
    (fun y hi hy => le_max_of_le_left (hs y hi hy).le)]
  exact le_gridBoxZ (hf.lifts.mono gb_sub) (fun y hy => h y hy.1) (gb_of_size hx (le_max_right ..))

end

open scoped Topology

omit [Zoom] [GenericTheory] in
theorem price_pass {E : Type} [Prices E] {x : E} {g : ℝ → ℝ}
    (hc : Continuous g) (h : ∀ q, q < p → Price (g q) x) : Price (g p) x := by
  refine Price.close fun _ ha => ?_
  obtain ⟨q,hq,hg⟩ := Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin
    ((hc.continuousAt (x:=p)).continuousWithinAt (s:=Set.Iio p) (Ioi_mem_nhds ha)))
  exact (h q hq).mono (le_of_lt hg)

section
variable {f : A → B} {b : ℝ}

theorem price_volumeZ [FilterTheory] (hf : Lifts f)
    (h : ∀ x, Price b (f x)) (hs : ∀ x, f x ≠ 0 → Price p x) :
    Price (b + Nat.card (Index A) * p) (integralZ volumeZ f) := by
  rw [add_comm]
  refine price_pass (g := fun q => Nat.card (Index A) * q + b)
    ((continuous_const.mul continuous_id).add continuous_const) (fun q hq => ?_)
  rw [volume_cube hf (mon_pos q).le (fun x hx => (size_lt_mon (hs x hx) hq).le)]
  refine price_integralZ_finite ?_ (hf.mono (Set.subset_univ _)) (fun x _ => h x)
  rw [cb, boxZ_mass, cb_content]
  exact ((Price.mon q).add (.mon q)).pow _

theorem price_gridZ (hf : LiftsOn f gridZ.set)
    (h : ∀ x, CartInt x → Price b (f x)) (hs : ∀ x, CartInt x → f x ≠ 0 → Price p x) :
    Price (b + Nat.card (Index A) * min p 0) (integralZ gridZ f) := by
  rw [add_comm]
  refine price_pass (g := fun q => Nat.card (Index A) * q + b)
    ((continuous_const.mul continuous_id).add continuous_const) (fun q hq => ?_)
  obtain ⟨hq,hq'⟩ := lt_min_iff.mp hq
  rw [grid_cube hf (fun x hi hx => (size_lt_mon (hs x hi hx) hq).le)]
  refine price_integralZ_finite ?_ (hf.mono gb_sub) (fun x hx => h x hx.1)
  rw [gb_mass]
  refine Price.pow ((((Price.mon q).add (.mon q)).add (Price.one.mono hq'.le)).of_le
    (le_max_left ..) (max_le ?_ ?_)) _
  · exact add_nonneg (add_pos (mon_pos q) (mon_pos q)).le zero_le_one
  · exact add_le_add (add_le_add (K.floor_le _) (K.floor_le _)) le_rfl

end

end IntegrationProof
end

section
namespace IntegrationProof
open Ultra ZBox
open Cart (Index coord)

open MeasureTheory Filter Render

/-! ## The bridge to whole-space integrals -/

section
variable {U : Type} [MeasurableSpace U]

theorem sandwich_restrict {m : Measure U} {f l u : U → ℝ} {s : Set U}
    (hs : MeasurableSet s) (hf : ∀ x, f x ≠ 0 → x ∈ s) (h : Sandwich (m.restrict s) f l u) :
    Sandwich m f (s.indicator l) (s.indicator u) := by
  have hae : ∀ᵐ x ∂m, s.indicator l x ≤ f x ∧ f x ≤ s.indicator u x := by
    refine ((ae_restrict_iff' hs).mp (h.2.2.1.and h.2.2.2)).mono fun x hx => ?_
    by_cases e : x ∈ s
    · rw [Set.indicator_of_mem e, Set.indicator_of_mem e]; exact hx e
    · rw [Set.indicator_of_notMem e, Set.indicator_of_notMem e, not_not.mp (mt (hf x) e)]
      exact ⟨le_rfl, le_rfl⟩
  exact ⟨(integrable_indicator_iff hs).mpr h.1, (integrable_indicator_iff hs).mpr h.2.1,
    hae.mono fun _ h => h.1, hae.mono fun _ h => h.2⟩

theorem rails_restrict [Zoom] {m : Hy (Measure U)} {s : Hy (Set U)} {f : Hy (U → ℝ)} {a : K}
    (hs : Ev (MeasurableSet s)) (hf : Ev (∀ x, f x ≠ 0 → x ∈ s))
    (h : Rails a f (m.restrict s) 1) :
    Rails a f m 1 :=
  let ⟨_,_,h,hl,hu⟩ := h
  ⟨_, _, ((hs.and hf).and h).mono fun h => sandwich_restrict h.1.1 h.1.2 h.2,
    hl.congr (hs.mono fun hs => by rw [integral_indicator hs]),
    hu.congr (hs.mono fun hs => by rw [integral_indicator hs])⟩

end

variable [Zoom]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

variable [GenericTheory] [FilterTheory]

theorem volume_rails_of_box
    {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [MeasureSpace R]
    (h : ∀ p : ℝ, ∃ s : Hy (Set R), Ev (MeasurableSet s) ∧
       (∀ (x : A) (y : Hy R), Reads x y → Cart.size x < mon p → Ev (y ∈ s)) ∧
       MeasureRails (cb (mon p) : MeasureZ A) (volume.restrict s) 1) :
    VolumeRails (volumeZ : MeasureZ A) volume := by
  intro f g hg hs
  let t : Set A := {x | ∃ y : Hy R, Ev (g y ≠ 0) ∧ Reads x y}
  have ht : CompactZ t :=
    ⟨{y | g y ≠ 0},
      fun {_} hy => let ⟨_,h⟩ := hs _ hy; ⟨_,⟨_,hy,h⟩,h⟩,
      fun h => h⟩
  have hf (x) (hx : f x ≠ 0) : x ∈ t :=
    ⟨_, ev_not.mpr fun e => hx ((hg (Set.mem_univ _) (.rep _)).eq .zero e), .rep _⟩
  obtain ⟨n,hn⟩ := exhaustion ht
  obtain ⟨s,hm,hr,h⟩ := h (-n)
  rw [volume_cube ⟨_,hg⟩ (mon_pos _).le (fun x hx => (hn x (hf x hx)).le)]
  refine rails_restrict hm (ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_)
    (h (hg.mono (Set.subset_univ _)))
  obtain ⟨x,hx⟩ := hs y hy
  exact hr x y hx (hn x ⟨y,hy,hx⟩)

omit [GenericTheory] [FilterTheory] in
theorem ev_interval {p : ℝ} {x : K} {y : Hy ℝ}
    (hy : Reads x y) (hx : |x| < mon p) :
    Ev (y ∈ Set.uIcc (-stepR p) (stepR p)) :=
  (hy.abs.ev_lt (.mon p) hx).mono fun h =>
    Set.mem_uIcc.mpr (.inl (abs_le.mp h.le))

omit [GenericTheory] [FilterTheory] in
theorem step_le (p : ℝ) : ∀ [UIdx], -stepR p ≤ stepR p :=
  (neg_nonpos.mpr (stepR_pos _).le).trans (stepR_pos _).le

theorem volumeRails_pi {ι : Type} [Fintype ι] :
    VolumeRails (volumeZ : MeasureZ (ι → K)) volume := by
  refine volume_rails_of_box fun p => ⟨Set.uIcc (fun _ => -stepR p) (fun _ => stepR p),
    .of_forall (box_compact ..).measurableSet, ?_, ?_⟩
  · intro x y hy hx
    exact (ev_all fun i => ev_interval (hy i)
      ((Cart.abs_coord_le_size x ((ixPi ι).symm i)).trans_lt hx)).mono fun h => raw_mem.mpr h
  · have e : (fun [UIdx] => boxSign (fun _ : ι => -stepR p) (fun _ => stepR p)) =
        (fun [UIdx] => (1:ℝ)) :=
      funext fun _ => boxSign_of_le (fun _ => step_le p)
    rw [← e]
    exact measureRails_boxZ_pi (fun _ => (Reads.mon p).neg) (fun _ => Reads.mon p)

theorem volumeRails_k : VolumeRails (volumeZ : MeasureZ K) volume := by
  refine volume_rails_of_box fun p => ⟨Set.uIcc (-stepR p) (stepR p),
    .of_forall measurableSet_Icc, ?_, ?_⟩
  · intro x y hy hx
    exact ev_interval hy ((Cart.size_k _).symm.trans_lt hx)
  · have e : (fun [UIdx] => orientation (-stepR p) (stepR p)) = (fun [UIdx] => (1:ℝ)) :=
      funext fun _ => orientation_of_le (step_le p)
    rw [← e]
    exact measureRails_boxZ_k (Reads.mon p).neg (.mon p)

variable {R S : Type}
variable [Reps A R] [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
variable [Reps B S] [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]

theorem continuous_readableSupport {f : A → B} (hf : IntegrableZ f volumeZ) :
    ∃ g : Hy (R → S), ModelsOn f g Set.univ ∧ ReadableSupport A g ∧
      Ev (Continuous g ∧ HasCompactSupport g) := by
  obtain ⟨hl,p,hp⟩ := integrableZ_volumeZ.mp hf
  obtain ⟨q,hq⟩ := exists_lt p
  let d : Hy (R → ℝ) := fun x => min 1 (max 0 (1 + stepR q - ‖x‖))
  obtain ⟨g,hg,h⟩ := hl.exists_continuous
  refine ⟨d • g, ?_, ?_, h.mono (fun ⟨h,h'⟩ => ⟨Continuous.smul ?_ h, h'.smul_left⟩)⟩
  · intro x hx y hy
    obtain ⟨a,ha⟩ := hy.moderate_norm.exists_value
    have hr := (Reads.one.min (Reads.zero.max ((Reads.one.add (.mon q)).sub ha))).smul (hg hx hy)
    have he : min 1 (max 0 (1 + mon q - a)) • f x = f x := by
      by_cases e : f x = 0
      · rw [e, smul_zero]
      have ha' : a ≤ mon q := ha.le (.mon q)
        ((hy.price_norm_raw_iff.mp (hp x e) q hq).mono fun h => h.le)
      rw [min_eq_left (le_max_of_le_right (le_sub_iff_add_le.mpr (add_le_add le_rfl ha'))), one_smul]
    rw [he] at hr
    exact hr
  · intro y hy
    apply Moderate.exists_norm_value
    refine (Reads.one.add (.mon q)).moderate.of_bound (.of_abs_le (hy.mono ?_))
    intro _ hx
    rw [abs_norm]
    refine le_trans ?_ (le_abs_self _)
    refine le_of_not_ge fun h => hx ?_
    change min 1 (max 0 (1 + stepR q - ‖y‖)) • g y = 0
    rw [max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one, zero_smul]
  · exact continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))

end IntegrationProof
end

theorem makeRenderIntegrationTheory [GenericTheory] [FilterTheory] :
    RenderIntegrationTheory where
  measureRails_boxZ_pi := IntegrationProof.measureRails_boxZ_pi
  measureRails_boxZ_k := IntegrationProof.measureRails_boxZ_k
  volumeRails_pi hf := IntegrationProof.volumeRails_pi hf
  volumeRails_k hf := IntegrationProof.volumeRails_k hf
  continuous_readableSupport := IntegrationProof.continuous_readableSupport

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.makeRenderIntegrationTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
