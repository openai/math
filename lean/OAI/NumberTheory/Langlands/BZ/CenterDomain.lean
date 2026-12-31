module

public import OAI.NumberTheory.Langlands.BZ.TemperedTheory
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import OAI.NumberTheory.Langlands.Unimodular
import OAI.NumberTheory.Langlands.ModularCharacter

/-!
# A fundamental domain for powers of the scalar uniformizer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open _root_.MeasureTheory MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n : ℕ}

local notation "D" => centerDomain K n

/-- Order of determinant. -/
def detOrder (g : MGL n K) : ℤ := ordInt (det g : K)

lemma continuous_detOrder : Continuous (detOrder (n := n) (K := K)) :=
  ((ordHom K).comp detC).continuous

@[simp] lemma detOrder_one : detOrder (1 : MGL n K) = 0 := by simp [detOrder]

lemma detOrder_mul (g h : MGL n K) :
    detOrder (g * h) = detOrder g + detOrder h :=
  map_mul ((ordHom K).comp detC) g h

lemma detOrder_inv (g : MGL n K) : detOrder g⁻¹ = -detOrder g :=
  map_inv ((ordHom K).comp detC) g

lemma detOrder_scalar (u : Kˣ) :
    detOrder (scalar (Fin n) u) = n * ordInt (u : K) := by
  simpa [detOrder, Matrix.GeneralLinearGroup.det_scalar] using ordInt_zpow (u : K) (n : ℤ)

lemma mem_centerDomain (g : MGL n K) :
    g ∈ D ↔ detOrder g ∈ Set.Ico 0 (max (n : ℤ) 1) := Iff.rfl

lemma isClopen_centerDomain : IsClopen D :=
  (isClopen_discrete _).preimage continuous_detOrder

lemma one_mem_centerDomain : 1 ∈ D := by
  rw [mem_centerDomain, detOrder_one]
  exact ⟨le_rfl, by omega⟩

lemma mul_mem_centerDomain {g : MGL n K} (hg : detOrder g = 0) (x) :
    g * x ∈ D ↔ x ∈ D := by
  rw [mem_centerDomain, mem_centerDomain, detOrder_mul, hg, zero_add]

variable (K) in
def scalarPowers (n : ℕ) : Subgroup (MGL n K) :=
  Subgroup.zpowers (scalar (Fin n) (uniformizer K))

lemma detOrder_scalar_pow (j : ℤ) :
    detOrder ((scalar (Fin n) (uniformizer K)) ^ j) = n * j := by
  rw [← map_zpow, detOrder_scalar, Units.val_zpow_eq_zpow_val, ordInt_zpow,
    ordInt_uniformizer, mul_one]

lemma existsUnique_smul_mem_centerDomain (g : MGL n K) :
    ∃! z : scalarPowers K n, z • g ∈ D := by
  by_cases hn : n = 0
  · subst n
    obtain rfl : g = 1 := Subsingleton.elim ..
    exact ⟨1, by simpa using one_mem_centerDomain (K := K) (n := 0),
      fun _ _ => Subsingleton.elim ..⟩
  have hn' : (0 : ℤ) < n := by omega
  have iff (j : ℤ) :
      (scalar (Fin n) (uniformizer K)) ^ j * g ∈ D ↔
      j = -(detOrder g / (n : ℤ)) := by
    rw [mem_centerDomain, detOrder_mul, detOrder_scalar_pow, add_comm,
      max_eq_left (by omega), Set.mem_Ico]
    -- membership iff quotient zero
    have eq (k : ℤ) : (0 ≤ k ∧ k < n) ↔ k / n = (0 : ℤ) := by
      rw [show (k / n = (0 : ℤ)) ↔ (0 ≤ k / n ∧ k / n < 1) by omega,
        Int.le_ediv_iff_mul_le hn', Int.ediv_lt_iff_lt_mul hn']
      simp
    rw [eq, Int.add_mul_ediv_left _ _ hn'.ne']
    omega
  refine ⟨⟨_, ⟨_, rfl⟩⟩, (iff _).mpr rfl, ?_⟩
  rintro ⟨x, j, rfl⟩ hx
  cases (iff j).mp hx
  rfl

lemma isCompact_ordFiber (k : ℤ) :
    IsCompact {u : Kˣ | ordInt (u : K) = k} := by
  apply Units.isEmbedding_val₀.isInducing.isCompact_iff.mpr
  have he : (fun u : Kˣ => (u : K)) '' {u | ordInt (u : K) = k} =
      Metric.sphere 0 (ordRadius K k) := by
    ext x
    rw [Metric.mem_sphere, dist_zero_right, ← ordRadius_ord x,
      (ordRadius_strictAnti K).injective.eq_iff]
    constructor
    · rintro ⟨u, (hu : ordInt (u : K) = k), rfl⟩
      rw [← coe_ordInt u.ne_zero, hu]
    · intro hx
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      rw [← coe_ordInt hx0] at hx
      exact ⟨Units.mk0 x hx0, WithTop.coe_eq_coe.mp hx, rfl⟩
  rw [he]
  exact isCompact_sphere ..

lemma exists_compact_of_mod_center (S : Set (MGL n K)) {F : Set ℤ}
    (hf : F.Finite) (hs : ∃ C : Set (MGL n K), IsCompact C ∧
      ∀ g ∈ S, ∃ u : Kˣ, ∃ c ∈ C, g = scalar (Fin n) u * c) :
    ∃ T, IsCompact T ∧ S ∩ detOrder ⁻¹' F ⊆ T := by
  by_cases hn : n = 0
  · subst n
    exact ⟨{1}, isCompact_singleton, fun _ _ => Set.mem_singleton_iff.mpr (Subsingleton.elim ..)⟩
  obtain ⟨C, hc, hs⟩ := hs
  let E := (fun x : ℤ × ℤ => (x.1 - x.2) / n) '' (F ×ˢ (detOrder '' C))
  have he : E.Finite :=
    (hf.prod (hc.image continuous_detOrder).finite_of_discrete).image _
  let A := ⋃ k ∈ E, {u : Kˣ | ordInt (u : K) = k}
  have ha : IsCompact A := he.isCompact_biUnion (fun k _ => isCompact_ordFiber k)
  have hcont : Continuous (fun x : Kˣ × MGL n K => scalar (Fin n) x.1 * x.2) :=
    (continuous_scalar.comp continuous_fst).mul continuous_snd
  refine ⟨_, (ha.prod hc).image hcont, ?_⟩
  rintro g ⟨hg, hg'⟩
  obtain ⟨u, c, hc', rfl⟩ := hs g hg
  have hu : ordInt (u : K) ∈ E := by
    refine ⟨(_, _), ⟨hg', Set.mem_image_of_mem _ hc'⟩, ?_⟩
    change (detOrder (scalar (Fin n) u * c) - detOrder c) / n = _
    rw [detOrder_mul, detOrder_scalar, add_sub_cancel_right,
      Int.mul_ediv_cancel_left _ (by omega)]
  exact ⟨(u, c), ⟨Set.mem_biUnion hu (by rfl), hc'⟩, rfl⟩

variable [MeasurableSpace K] [BorelSpace K]

lemma fundamental_centerDomain (μ : Measure (MGL n K)) :
    IsFundamentalDomain (scalarPowers K n) D μ :=
  .mk' isClopen_centerDomain.isOpen.measurableSet.nullMeasurableSet
    existsUnique_smul_mem_centerDomain

lemma integral_centerDomain_mul_right (μ : Measure (MGL n K)) [μ.IsHaarMeasure]
    (g : MGL n K) (f : MGL n K → ℂ)
    (hf : ∀ (z : scalarPowers K n) (x), f (z • x) = f x) :
    ∫ x in D, f (x * g) ∂μ = ∫ x in D, f x ∂μ := by
  have : SigmaFinite μ := by infer_instance
  have := Unimodular.right μ
  let : Countable (scalarPowers K n) := by unfold scalarPowers; infer_instance
  have hd := fundamental_centerDomain μ
  have hd' : IsFundamentalDomain (scalarPowers K n) ((· * g) '' D) μ :=
    hd.image_of_equiv (Equiv.mulRight g)
      ((measurePreserving_mul_right μ (g⁻¹)).quasiMeasurePreserving)
      (Equiv.refl _) (fun z x => mul_assoc z.val x g)
  rw [← hd'.setIntegral_eq hd hf]
  symm
  exact (measurePreserving_mul_right μ g).setIntegral_image_emb
    (Homeomorph.mulRight g).measurableEmbedding f D

end OAI.NumberTheory.Langlands.BZ
