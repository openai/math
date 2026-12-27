module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.GlobalWave

/-!
# Ray finiteness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open Filter Topology
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K] [Places K]

open CFT

private lemma section_log :
    ∃ f : ℝ → Classes K, Continuous f ∧ ∀ t, logSize (f t) = t := by
  -- As in CFT.compact_slab
  let v : IPlace K := Classical.ofNonempty
  let d := (v.localDegree : ℝ)
  let g (t : ℝ) : v.Completionˣ :=
    Units.mk0 (algebraMap ℝ _ (Real.exp (t/d))) ((map_ne_zero _).mpr (Real.exp_pos _).ne')
  have cg : Continuous g :=
    Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
      ((continuous_algebraMap ℝ _).comp (continuous_id'.div_const d).rexp)
  refine ⟨q ∘ inject (.infinite v) ∘ g, open_q.continuous.comp ((continuous_inject _).comp cg),
    fun t => ?_⟩
  simp only [Function.comp_apply, logSize]
  rw [modulus_inject]
  change Real.log (‖algebraMap ℝ v.Completion (Real.exp (t/d))‖ ^ v.localDegree) = t
  rw [Real.log_pow, norm_algebraMap', Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
  exact mul_div_cancel₀ _ (by exact_mod_cast v.localDegree_pos.ne')

lemma compact_chars {X : Type*} [TopologicalSpace X] [TotallyDisconnectedSpace X]
    {f : Classes K → X} (hf : Continuous f) : IsCompact (Set.range f) := by
  obtain ⟨g, cg, eg⟩ := section_log (K := K)
  suffices Set.range f = f '' {x | logSize x = 0} from this ▸ compact_kernel.image hf
  refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
  rintro _ ⟨x, rfl⟩
  have cc : Continuous fun y => f ((x / g (logSize x)) * g y) :=
    hf.comp (continuous_const.mul cg)
  refine ⟨x / g (logSize x) * g 0, ?_, ?_⟩
  · have h := logSize_mul (x / g (logSize x)) (g (logSize x))
    rw [div_mul_cancel, eg] at h
    rw [_root_.Set.mem_ofPred, logSize_mul, eg]
    linarith
  · exact (isPreconnected_range cc).subsingleton ⟨0, rfl⟩ ⟨logSize x, by simp⟩

lemma finite_mod_open (B : Subgroup (Classes K)) (h : IsOpen (B : Set (Classes K))) :
    Finite (Classes K ⧸ B) := by
  have := QuotientGroup.discreteTopology_iff.mpr h
  have e := (compact_chars (QuotientGroup.continuous_mk (N := B))).finite_of_discrete
  rwa [QuotientGroup.mk_surjective.range_eq, Set.finite_univ_iff] at e

variable (B : Subgroup (Ide K)) (h : (B : Set (Ide K)) ∈ 𝓝 1)

private lemma decompose (x : Ide K) (hx : q x ∈ B.map q) :
    ∃ a : Kˣ, x / principal K a ∈ B := by
  obtain ⟨y, hy, e⟩ := hx
  obtain ⟨a, ha⟩ := QuotientGroup.eq_iff_div_mem.mp e.symm
  exact ⟨a, by rwa [ha, div_div_cancel]⟩

include h

private lemma finite_ray : Finite (Classes K ⧸ B.map q) :=
  finite_mod_open _ (open_q.isOpenMap _ (B.isOpen_of_mem_nhds h))

lemma ray_exponent :
    ∃ n : ℕ, 0 < n ∧ ∀ x : Ide K, ∃ a : Kˣ, x^n / principal K a ∈ B := by
  have := finite_ray B h
  refine ⟨(B.map q).index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun x =>
    decompose _ _ ?_⟩
  rw [map_pow]
  exact (B.map q).pow_index_mem _

lemma ray_reps :
    ∃ S : Set (Ide K), S.Finite ∧
      ∀ x : Ide K, ∃ y ∈ S, ∃ a : Kˣ, x / y / principal K a ∈ B := by
  have := finite_ray B h
  choose f hf using (QuotientGroup.mk_surjective (s := B.map q)).comp open_q.surjective
  refine ⟨Set.range f, Set.finite_range _, fun x =>
    ⟨f ↑(q x), Set.mem_range_self _, decompose _ _ ?_⟩⟩
  rw [map_div]
  exact QuotientGroup.eq_iff_div_mem.mp (hf ↑(q x)).symm

omit h

lemma ray_number_field (φ : Ide K →* ℂˣ) (hφ : ∀ᶠ x in 𝓝 1, φ x = 1)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (hp : ∀ a, (φ (principal K a) : ℂ) ∈ E) :
    ∃ F : IntermediateField ℚ ℂ,
      FiniteDimensional ℚ F ∧ E ≤ F ∧ ∀ x, (φ x : ℂ) ∈ F := by
  obtain ⟨n, hn, h⟩ := ray_exponent φ.ker hφ
  have hi (x) : IsIntegral ℚ (φ x : ℂ) := by
    obtain ⟨a, ha⟩ := h x
    rw [MonoidHom.mem_ker, map_div, map_pow, div_eq_one] at ha
    apply IsIntegral.of_pow hn
    rw [← Units.val_pow_eq_pow_val, ha]
    exact (Algebra.IsIntegral.isIntegral (R := ℚ) (⟨_, hp a⟩ : E)).map E.val
  obtain ⟨S, fs, hr⟩ := ray_reps φ.ker hφ
  let X := (fun x => (φ x : ℂ)) '' S
  let T := IntermediateField.adjoin ℚ X
  have : Finite X := (fs.image _).to_subtype
  have : FiniteDimensional ℚ T :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨x, _, rfl⟩; exact hi x)
  refine ⟨E ⊔ T, inferInstance, le_sup_left, fun x => ?_⟩
  obtain ⟨y, hy, a, ha⟩ := hr x
  rw [MonoidHom.mem_ker, map_div, map_div, div_eq_one, div_eq_iff_eq_mul] at ha
  rw [ha, Units.val_mul]
  apply IntermediateField.mul_mem
  · exact (le_sup_left : E ≤ E ⊔ T) (hp a)
  · exact (le_sup_right : T ≤ E ⊔ T)
      (IntermediateField.subset_adjoin _ _ ⟨y, hy, rfl⟩)

/-- Compute an idele character value and all finite-place valuations
of the idele, on a power, via a global element. -/
lemma ray_witness (φ : Ide K →* ℂˣ) (hφ : ∀ᶠ x in 𝓝 1, φ x = 1)
    (x : Ide K) :
    ∃ (n : ℕ) (a : Kˣ), 0 < n ∧ φ x ^ n = φ (principal K a) ∧
      ∀ v : FPlace K, ‖algebraMap K v.Completion (a : K)‖ =
        ‖(x (.finite v) : v.Completion)‖ ^ n := by
  let T : Subgroup (Ide K) := {
    carrier := {y | ∀ v, y v ∈ U v}
    one_mem' := fun v => (U v).one_mem
    mul_mem' := fun ha hb v => (U v).mul_mem (ha v) (hb v)
    inv_mem' := fun ha v => (U v).inv_mem (ha v)
  }
  have ht : (T : Set (Ide K)) ∈ 𝓝 1 :=
    RP.box_nhds U_open (fun v => (U_open v).mem_nhds (U v).one_mem)
      (Eventually.of_forall (fun _ => Set.Subset.rfl))
  obtain ⟨n, hn, h⟩ := ray_exponent (φ.ker ⊓ T) (inter_mem hφ ht)
  obtain ⟨a, ha, hva⟩ := h x
  change _ ∈ φ.ker at ha
  rw [MonoidHom.mem_ker, map_div, map_pow, div_eq_one] at ha
  refine ⟨n, a, hn, ha, fun v => ?_⟩
  have hv := (U_finite v _).mp (hva (.finite v))
  let y : v.Completionˣ := x (.finite v)
  let z : v.Completionˣ := atPlace (.finite v) a
  change ‖((y^n / z : _ˣ) : v.Completion)‖ = (1 : ℝ) at hv
  rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, norm_div, norm_pow,
    div_eq_one_iff_eq (norm_ne_zero_iff.mpr z.ne_zero)] at hv
  exact hv.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
