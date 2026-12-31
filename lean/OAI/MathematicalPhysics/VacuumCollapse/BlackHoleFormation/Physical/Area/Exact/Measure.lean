module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Defs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Riemannian Hausdorff area on spacelike slices
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Set Filter MeasureTheory
open scoped Topology ENNReal Matrix

variable {M : Mfd 4}

/-! ## Euclidean cost -/

variable {m n : ℕ}

lemma euclidean_two : euclidean 2 = volume := by
  rw [euclidean, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact (PiLp.volume_preserving_ofLp _).map_eq

private lemma euclidean_apply (s : Set (V n)) :
    euclidean n s = μHE[2] (WithLp.toLp 2 '' s) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toHomeomorph.toMeasurableEquiv
  exact (e.map_apply s).trans (congrArg (⇑(μHE[2])) (e.image_symm_eq_preimage s).symm)

private lemma quad_sub (x y : V n) :
    quad (x - y) = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, quad, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.dist_eq, sq_abs, pow_two]; rfl

private lemma euclidean_contract {f : V m → V n} {s : Set (V m)}
    (hf : ∀ x ∈ s, ∀ y ∈ s, quad (f x - f y) ≤ quad (x - y)) :
    euclidean n (f '' s) ≤ euclidean m s := by
  let F := WithLp.toLp 2 ∘ f ∘ WithLp.ofLp (p := 2)
  have lip : LipschitzOnWith 1 F (WithLp.toLp 2 '' s) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [NNReal.coe_one, one_mul]
    apply le_of_sq_le_sq _ dist_nonneg
    have h := hf x hx y hy
    rwa [quad_sub, quad_sub] at h
  rw [euclidean_apply, euclidean_apply, image_image]
  have he : (fun x => WithLp.toLp 2 (f x)) '' s = F '' (WithLp.toLp 2 '' s) :=
    (image_image F (WithLp.toLp 2) s).symm
  rw [he, Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def,
    Measure.smul_apply, Measure.smul_apply]
  refine smul_le_smul' le_rfl ?_ zero_le zero_le
  have h := lip.hausdorffMeasure_image_le (d := (↑(2 : ℕ) : ℝ)) (Nat.cast_nonneg _)
  rwa [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h

open TopologicalSpace in
/-- Disjoint Borel refinement of an open cover. -/
lemma refine_cover {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : s.Nonempty)
    (P : Set X → Prop)
    (h : ∀ x ∈ s, ∃ u ∈ 𝓝 x, ∀ v ⊆ u, P v) :
    ∃ b : ℕ → Set X, Pairwise (Function.onFun Disjoint b) ∧
      (∀ i, MeasurableSet (b i)) ∧ s ⊆ ⋃ i, b i ∧ ∀ i, P (b i) := by
  choose! u hu hp using h
  obtain ⟨t, hts, ht, cov⟩ := countable_cover_nhdsWithin
    (fun x hx => mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (hu x hx)) :
      ∀ x ∈ s, interior (u x) ∈ 𝓝[s] x)
  have ht' : t.Nonempty := by
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (cov hs.choose_spec)
    exact ⟨i, hi⟩
  obtain ⟨f, rfl⟩ := ht.exists_eq_range ht'
  let a i := interior (u (f i))
  refine ⟨disjointed a, disjoint_disjointed _, MeasurableSet.disjointed
    (fun _ => isOpen_interior.measurableSet), ?_, fun i =>
      hp _ (hts (mem_range_self i)) _ ((disjointed_le a i).trans interior_subset)⟩
  rw [iUnion_disjointed]
  intro x hx
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_iUnion₂.mp (cov hx)
  exact mem_iUnion.mpr ⟨i, hi⟩

private lemma euclidean_local {f : V m → V n} {s : Set (V m)}
    (hf : ∀ x ∈ s, ∀ᶠ p in 𝓝 (x, x), p.1 ∈ s → p.2 ∈ s →
      quad (f p.1 - f p.2) ≤ quad (p.1 - p.2)) :
    euclidean n (f '' s) ≤ euclidean m s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  obtain ⟨b, disj, hb, cov, h⟩ := refine_cover hs
    (fun a => euclidean n (f '' (a ∩ s)) ≤ euclidean m (a ∩ s)) (by
      intro x hx
      obtain ⟨u, hu, v, hv, h⟩ := mem_nhds_prod_iff.mp (hf x hx)
      exact ⟨_, inter_mem hu hv, fun a ha => euclidean_contract fun y hy z hz =>
        h (a := (y, z)) ⟨(ha hy.1).1, (ha hz.1).2⟩ hy.2 hz.2⟩)
  have sub : f '' s ⊆ ⋃ i, f '' (b i ∩ s) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cov hx)
    exact mem_iUnion.mpr ⟨i, x, ⟨hi, hx⟩, rfl⟩
  rw [← Measure.restrict_apply_univ s]
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  refine le_trans ?_ (measure_mono (subset_univ (⋃ i, b i)))
  rw [measure_iUnion disj hb]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [Measure.restrict_apply (hb i)]
  exact h i

/-! ## Comparison inequalities -/

variable {g : Lor M} {f : V n → M} {D : Set (V n)}

lemma Short.mono (h : Short g f D) {E : Set (V n)} (he : E ⊆ D) : Short g f E :=
  ⟨h.cont.mono he, fun x hx => (h.bound x (he hx)).mono fun _ h a b => h (he a) (he b)⟩

lemma Short.cost_le (h : Short g f D) {A : Set M} (hA : A ⊆ f '' D) :
    cost g A ≤ euclidean n D :=
  iInf_le_of_le n (iInf_le_of_le D (iInf_le_of_le f (iInf_le_of_le h (iInf_le _ hA))))

lemma Short.upper (h : Short g f D) : area g (f '' D) ≤ euclidean n D :=
  (OuterMeasure.boundedBy_le _).trans (h.cost_le Subset.rfl)

/-- Secant bound on a test projection, in the opposite direction. -/
def Test (g : Lor M) (q : M → V m) (A : Set M) : Prop :=
  ∀ x ∈ A, ∀ᶠ p in 𝓝 (x, x), p.1 ∈ A → p.2 ∈ A →
    quad (q p.1 - q p.2) ≤ chord g x p.1 p.2

lemma Test.lower {q : M → V m} {A : Set M} (hq : Test g q A) :
    euclidean m (q '' A) ≤ area g A := by
  let μ := OuterMeasure.restrict A (OuterMeasure.comap q (euclidean m).toOuterMeasure)
  suffices μ ≤ area g by
    have h := this A
    rwa [OuterMeasure.restrict_apply, inter_self, OuterMeasure.comap_apply] at h
  refine OuterMeasure.le_boundedBy.mpr fun B =>
    le_iInf fun n => le_iInf fun D => le_iInf fun f => le_iInf fun hf => le_iInf fun hB => ?_
  let E := D ∩ f ⁻¹' A
  have sub : q '' (B ∩ A) ⊆ (q ∘ f) '' E := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hB hy.1
    exact ⟨x, ⟨hx, hy.2⟩, rfl⟩
  rw [OuterMeasure.restrict_apply, OuterMeasure.comap_apply]
  change euclidean m _ ≤ _
  refine (measure_mono sub).trans ((euclidean_local ?_).trans (measure_mono inter_subset_left))
  intro x hx
  have c := hf.cont x hx.1
  have h := (c.prodMap c).tendsto.eventually (hq (f x) hx.2)
  filter_upwards [eventually_nhdsWithin_iff.mp h, hf.bound x hx.1] with p h h' hy hz
  exact (h ⟨hy.1, hz.1⟩ hy.2 hz.2).trans (h' hy.1 hz.1)

/-- Area adds on disjoint Borel sets. -/
lemma borel_le_area (g : Lor M) : borel M ≤ (area g).caratheodory := by
  refine MeasurableSpace.generateFrom_le fun A (hA : IsOpen A) =>
    OuterMeasure.boundedBy_caratheodory fun B =>
      le_iInf fun n => le_iInf fun D => le_iInf fun f => le_iInf fun hf => le_iInf fun hB => ?_
  obtain ⟨u, hu, e⟩ := isOpen_induced_iff.mp
    (hA.preimage (continuousOn_iff_continuous_domRestrict.mp hf.cont))
  have iff (x) (hx : x ∈ D) : x ∈ u ↔ f x ∈ A := Set.ext_iff.mp e ⟨x, hx⟩
  have h₁ : B ∩ A ⊆ f '' (D ∩ u) := by
    rintro y ⟨hy, ha⟩
    obtain ⟨x, hx, rfl⟩ := hB hy
    exact ⟨x, ⟨hx, (iff x hx).mpr ha⟩, rfl⟩
  have h₂ : B \ A ⊆ f '' (D \ u) := by
    rintro y ⟨hy, ha⟩
    obtain ⟨x, hx, rfl⟩ := hB hy
    exact ⟨x, ⟨hx, mt (iff x hx).mp ha⟩, rfl⟩
  rw [← measure_inter_add_sdiff D hu.measurableSet]
  exact add_le_add ((hf.mono inter_subset_left).cost_le h₁)
    ((hf.mono sdiff_subset).cost_le h₂)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Exact
