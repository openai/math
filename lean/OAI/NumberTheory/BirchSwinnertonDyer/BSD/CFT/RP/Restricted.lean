module
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integration over a restricted product

If the local Haar measures give volume 1 to almost all distinguished
subgroups, there is a compatible normalization on the restricted product.
It is characterized here by an integration formula on finite blocks.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.RP

open Topology Filter MeasureTheory RestrictedProduct
open scoped ENNReal

variable {I : Type} {M : I → Type}

abbrev Space (A : ∀ i, Set (M i)) := Πʳ i, [M i, A i]

variable {A : ∀ i, Set (M i)}

def box (B : ∀ i, Set (M i)) : Set (Space A) := {x | ∀ i, x i ∈ B i}

def block (A : ∀ i, Set (M i)) (S : Finset I) : Set (Space A) :=
  {x | ∀ i, i ∉ S → x i ∈ A i}

theorem all_blocks (x : Space A) : ∀ᶠ S in atTop, x ∈ block A S := by
  have h : {i | x i ∉ A i}.Finite := x.2
  filter_upwards [eventually_ge_atTop h.toFinset] with S hS i hi
  by_contra H
  exact hi (hS (h.mem_toFinset.mpr H))

variable [∀ i, TopologicalSpace (M i)]

theorem eventually_all_of_cofinite {X : Type*} {l : Filter X} {p : X → I → Prop} {q : I → Prop}
    (hp : ∀ i, ∀ᶠ x in l, p x i) (hq : ∀ᶠ i in cofinite, q i)
    (h : ∀ᶠ x in l, ∀ i, q i → p x i) : ∀ᶠ x in l, ∀ i, p x i := by
  have t : ∀ᶠ x in l, ∀ i ∈ {i | ¬q i}, p x i := (eventually_all_finite hq).mpr fun i _ => hp i
  filter_upwards [h,t] with x hx ht i
  exact (em (q i)).elim (hx i) (ht i)

variable (ha : ∀ i, IsOpen (A i))

include ha

theorem open_block (S : Finset I) : IsOpen (block A S) := isOpen_forall_imp_mem ha

theorem box_nhds {x : Space A} {B : ∀ i, Set (M i)}
    (h : ∀ i, B i ∈ 𝓝 (x i)) (e : ∀ᶠ i in cofinite, A i ⊆ B i) :
    box B ∈ 𝓝 x := by
  apply eventually_all_of_cofinite (fun i => (continuous_eval i).continuousAt.eventually (h i))
    (x.2.and e)
  let p := fun i => x i ∈ A i
  filter_upwards [(isOpen_forall_imp_mem ha (p := p)).mem_nhds
    (show ∀ i, p i → x i ∈ A i from fun _ => id)] with y hy i hi
  exact hi.2 (hy i hi.1)

theorem basis (x : Space A) :
    (𝓝 x).HasBasis (fun B => (∀ i, B i ∈ 𝓝 (x i)) ∧ (∀ᶠ i in cofinite, B i = A i)) box := by
  classical
  constructor
  intro U
  refine ⟨fun h => ?_, ?_⟩
  · let S := {i | x i ∈ A i}
    have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr x.2
    let z : Πʳ i, [M i, A i]_[𝓟 S] := ⟨x.1, eventually_principal.mpr (fun _ => id)⟩
    rw [show x = inclusion M A hS z from rfl, nhds_eq_map_inclusion ha, mem_map,
      isEmbedding_coe_of_principal.toIsInducing.nhds_eq_comap, mem_comap, nhds_pi] at h
    obtain ⟨V,hV,sub⟩ := h
    obtain ⟨T,hT,B,hB,hBV⟩ := mem_pi.mp hV
    let D := fun i => {u | (i ∈ S → u ∈ A i) ∧ (i ∈ T → u ∈ B i)}
    refine ⟨D, ⟨fun i => ?_, ?_⟩, ?_⟩
    · have t : ∀ᶠ u in 𝓝 (x i), i ∈ S → u ∈ A i :=
        eventually_all.mpr fun h => (ha i).mem_nhds h
      exact t.and (eventually_all.mpr fun _ => hB i)
    · filter_upwards [show S ∈ cofinite from x.2, hT.compl_mem_cofinite] with i hi ht
      simp [D, hi, show i ∉ T from ht]
    · intro y hy
      let w : Πʳ i, [M i, A i]_[𝓟 S] :=
        ⟨y.1, eventually_principal.mpr (fun i => (hy i).1)⟩
      exact sub (a := w) (hBV (fun i => (hy i).2))
  · rintro ⟨B, ⟨h,e⟩, s⟩
    exact mem_of_superset (box_nhds ha h (e.mono fun _ t => t.ge)) s

theorem tendsto {X : Type*} {f : X → Space A} {x : Space A} {l : Filter X}
    (h : ∀ i, Tendsto (fun y => f y i) l (𝓝 (x i)))
    {q : I → Prop} (hq : ∀ᶠ i in cofinite, q i)
    (hu : ∀ᶠ y in l, ∀ i, q i → f y i ∈ A i) : Tendsto f l (𝓝 x) := by
  refine (basis ha x).tendsto_right_iff.mpr ?_
  rintro B ⟨n,e⟩
  apply eventually_all_of_cofinite (fun i => (h i).eventually (n i)) (hq.and e)
  exact hu.mono fun _ hy i hi => hi.2.symm ▸ hy i hi.1

theorem isCompact_box {B : ∀ i, Set (M i)}
    (h : ∀ i, IsCompact (B i)) (e : ∀ᶠ i in cofinite, B i ⊆ A i) :
    IsCompact (box B : Set (Space A)) := by
  let f (x : ∀ i, B i) : Space A :=
    ⟨fun i => x i, e.mono fun i hi => hi (x i).2⟩
  have : box B = Set.range f := Set.ext fun x => ⟨fun hx => ⟨fun i => ⟨_, hx i⟩, rfl⟩,
    by rintro ⟨y,rfl⟩; exact fun i => (y i).2⟩
  rw [this]
  have := fun i => isCompact_iff_compactSpace.mp (h i)
  apply isCompact_range
  exact continuous_iff_continuousAt.mpr fun _ =>
    tendsto ha (fun i => (continuous_subtype_val.comp (continuous_apply i)).continuousAt)
      e (Eventually.of_forall fun y i hi => hi (y i).2)

theorem block_embedding (S : Finset I) :
    IsEmbedding (fun x : block A S => x.val.1) := by
  refine ⟨isInducing_iff_nhds.mpr (fun x => le_antisymm ?_ ?_),
    fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  · exact map_le_iff_le_comap.mp (continuous_coe.comp continuous_subtype_val).continuousAt
  · rw [nhds_subtype_eq_comap, ← map_le_iff_le_comap]
    exact tendsto ha
      (tendsto_pi_nhds.mp (tendsto_comap : Tendsto (fun x : block A S => x.val.1) _ _))
      (q := fun i => i ∉ S) S.finite_toSet.compl_mem_cofinite
      (Eventually.of_forall fun y => y.2)

theorem second_countable [Countable I] [∀ i, SecondCountableTopology (M i)] :
    SecondCountableTopology (Space A) := by
  have := fun S => (block_embedding ha S).secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (open_block ha)
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (all_blocks x).exists)

omit ha

theorem tail {p : I → Prop} (hp : ∀ᶠ i in cofinite, p i) :
    ∀ᶠ S : Finset I in atTop, ∀ i, i ∉ S → p i := by
  have h : {i | ¬p i}.Finite := hp
  filter_upwards [eventually_ge_atTop h.toFinset] with S hS i hi
  by_contra H
  exact hi (hS (h.mem_toFinset.mpr H))

omit [∀ i, TopologicalSpace (M i)] in
theorem eventually_block_eq {R : Type*} [CommMonoid R] {f : ∀ i, M i → R}
    (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1) :
    ∀ᶠ S in atTop, ∀ x ∈ block A S, ∏ᶠ i, f i (x i) = ∏ i ∈ S, f i (x i) := by
  filter_upwards [tail h] with S hs x hx
  apply finprod_eq_prod_of_mulSupport_subset
  exact fun i hi => by_contra fun H => hi (hs i H _ (hx i H))

include ha in
theorem continuous_finprod {R : Type*} [TopologicalSpace R] [CommMonoid R] [ContinuousMul R]
    {f : ∀ i, M i → R} (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1)
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x : Space A => ∏ᶠ i, f i (x i)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨S,hS,hx⟩ := ((eventually_block_eq h).and (all_blocks x)).exists
  exact (continuous_finsetProd S (fun i _ => (hf i).comp (continuous_eval i))).continuousAt.congr
    (Eventually.mono ((open_block ha S).mem_nhds hx) fun _ hy => (hS _ hy).symm)

def proj (S : Finset I) (x : Space A) := fun i : S => x i

theorem continuous_proj (S : Finset I) : Continuous (proj (A := A) S) :=
  continuous_pi fun _ => continuous_eval _

variable [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

/-- On sufficiently large finite coordinate sets, the projection of the block
measure agrees with the scaled product measure. The measurable space on the
restricted product is arbitrary here. A projection that fails to be a.e.
measurable for the block measure has zero pushforward. -/
def Compatible [MeasurableSpace (Space A)] (μ : Measure (Space A))
    (ν : ∀ i, Measure (M i)) (c : NNReal) : Prop :=
  open scoped Classical in
  ∀ᶠ S in atTop, (if h : AEMeasurable (proj S) (μ.restrict (block A S)) then
    Measure.mapₗ (h.mk (proj S)) (μ.restrict (block A S)) else 0) =
    c • Measure.pi (fun i : S => ν i)

variable [∀ i, SecondCountableTopology (M i)]

section
variable [MeasurableSpace (Space A)] [BorelSpace (Space A)]
  {μ : Measure (Space A)} {ν : ∀ i, Measure (M i)} [∀ i, SigmaFinite (ν i)]
  {c : NNReal}
include ha

private theorem blocks (hc : Compatible μ ν c) {R : Type} [RCLike R]
    (f : ∀ i, M i → R) {F : Space A → R}
    (he : ∀ᶠ S in atTop, ∀ x ∈ block A S, F x = ∏ i ∈ S, f i (x i))
    (hf : ∀ i, Integrable (f i) (ν i)) :
    (∀ S, IntegrableOn F (block A S) μ) ∧
    ∀ {z}, HasProd (fun i => ∫ x, f i x ∂(ν i)) z →
      Tendsto (fun S => ∫ x in block A S, F x ∂μ) atTop (𝓝 (c • z)) := by
  have aux : ∀ᶠ S in atTop, IntegrableOn F (block A S) μ ∧
      ∫ x in block A S, F x ∂μ = c • ∏ i ∈ S, ∫ x, f i x ∂(ν i) := by
    filter_upwards [he,hc] with S e H
    have hm : AEMeasurable (proj S) (μ.restrict (block A S)) :=
      (continuous_proj S).measurable.aemeasurable
    rw [dite_eq_left hm, Measure.mapₗ_mk_apply_of_aemeasurable hm] at H
    let g := fun x : ∀ i : S, M i => ∏ i : S, f i (x i)
    have hg : Integrable g ((μ.restrict (block A S)).map (proj S)) := by
      rw [H]
      exact (Integrable.fintype_prod_dep (fun i => hf _)).smul_measure_nnreal
    have ae : F =ᵐ[μ.restrict (block A S)] g ∘ proj S := by
      filter_upwards [ae_restrict_mem (open_block ha S).measurableSet] with x hx
      rw [e x hx, ← Finset.prod_attach]
      rfl
    refine ⟨(hg.comp_measurable (continuous_proj S).measurable).congr ae.symm, ?_⟩
    rw [integral_congr_ae ae, Function.comp_def, ← integral_map (continuous_proj S).measurable.aemeasurable
      hg.aestronglyMeasurable, H, integral_smul_nnreal_measure, integral_fintype_prod_eq_prod (fun i : S => f i)]
    exact congrArg _ (Finset.prod_attach S (fun i => ∫ x, f i x ∂(ν i)))
  constructor
  · intro S
    obtain ⟨T,⟨hT,_⟩,h⟩ := (aux.and (eventually_ge_atTop S)).exists
    exact hT.mono_set fun x hx i hi => hx i fun hi' => hi (h hi')
  intro z hz
  exact (hz.const_smul c).congr' (aux.mono fun _ h => h.2.symm)

/-- Integration of a restricted tensor product. -/
theorem Compatible.integral [Countable I] (hc : Compatible μ ν c)
    {R : Type} [RCLike R] (f : ∀ i, M i → R)
    (tail : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1)
    (hf : ∀ i, Integrable (f i) (ν i))
    (abs : Multipliable (fun i => ∫ x, ‖f i x‖ ∂(ν i))) {z}
    (hz : HasProd (fun i => ∫ x, f i x ∂(ν i)) z) :
    Integrable (fun x => ∏ᶠ i, f i (x i)) μ ∧
    ∫ x, ∏ᶠ i, f i (x i) ∂μ = c • z := by
  have e := eventually_block_eq tail
  have b := blocks ha hc f e hf
  have a : AECover μ atTop (block A) :=
    ⟨Eventually.of_forall all_blocks, fun i => (open_block ha i).measurableSet⟩
  have hi : Integrable (fun x => ∏ᶠ i, f i (x i)) μ :=
    a.integrable_of_integral_norm_tendsto _ b.1
      ((blocks ha hc (fun i x => ‖f i x‖)
        (e.mono (fun _ h x hx => by rw [h x hx, norm_prod])) (fun i => (hf i).norm)).2 abs.hasProd)
  exact ⟨hi, a.integral_eq_of_tendsto _ hi (b.2 hz)⟩

end

theorem left_unique {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {μ ν : Measure G} [μ.IsMulLeftInvariant] [ν.IsHaarMeasure]
    {S : Set G} (h : S ∈ 𝓝 1) (hν : ν S ≠ ∞)
    {c : NNReal} (e : μ S = c * (ν S : ENNReal)) : μ = c • ν := by
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun x => ⟨(x⁻¹ * ·) ⁻¹' S, (continuous_const.mul continuous_id').continuousAt
      (show S ∈ 𝓝 (x⁻¹ * x) by rwa [inv_mul_cancel]), by
        rw [measure_preimage_mul, e]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.mpr hν)⟩⟩
  have eq := μ.isMulLeftInvariant_eq_smul ν
  have eq' : μ S = (μ.haarScalarFactor ν : ENNReal) * ν S := by
    simpa using congrArg (· S) eq
  exact eq.trans (by rw [ENNReal.coe_injective
    (ENNReal.mul_left_inj (ν.measure_pos_of_mem_nhds h).ne' hν |>.mp (eq'.symm.trans e))])

section Group
variable [∀ i, Group (M i)] [∀ i, IsTopologicalGroup (M i)] (U : ∀ i, Subgroup (M i))
variable [MeasurableSpace (Πʳ i, [M i, U i])] [BorelSpace (Πʳ i, [M i, U i])]

private theorem proj_invariant (o : ∀ i, IsOpen (U i : Set (M i)))
    (μ : Measure (Πʳ i, [M i, U i])) [μ.IsMulLeftInvariant] (S : Finset I) :
    ((μ.restrict (block _ S)).map (proj S)).IsMulLeftInvariant := by
  classical
  have : Fact (∀ i, IsOpen (U i : Set (M i))) := ⟨o⟩
  constructor
  intro x
  let y : (Πʳ i, [M i, U i]) := ⟨(fun i => if h : i ∈ S then x ⟨i,h⟩ else 1), by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with i hi
    simp [show i ∉ S from hi]⟩
  have hp := (continuous_proj (A := fun i => (U i : Set (M i))) S).measurable
  have mx : Measurable (x * ·) := by fun_prop
  rw [Measure.map_map mx hp]
  ext s hs
  rw [Measure.map_apply ((mx.comp hp)) hs,
    Measure.map_apply hp hs,
    Measure.restrict_apply ((mx.comp hp) hs),
    Measure.restrict_apply (hp hs), ← measure_preimage_mul μ y (proj _ ⁻¹' s ∩ _)]
  congr 1
  ext z
  have h1 : proj S (y*z) = x * proj S z := funext (by
    intro i; simp [proj, y, i.property])
  have h2 (i) (h : i ∉ S) : (y*z) i = z i := by simp [y, h]
  simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, h1, block, _root_.Set.mem_ofPred]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun h => by rw [h2 i h]

variable [∀ i, LocallyCompactSpace (M i)] [∀ i, T2Space (M i)]

theorem compatible_mul
    (μ : Measure (Πʳ i, [M i, U i])) [μ.IsHaarMeasure]
    (ν : ∀ i, Measure (M i)) [∀ i, (ν i).IsHaarMeasure]
    (o : ∀ i, IsOpen (U i : Set (M i)))
    (v : ∀ᶠ i in cofinite, IsCompact (U i : Set (M i)) ∧ ν i (U i) = 1) :
    ∃ c, 0 < c ∧ Compatible μ ν c := by
  classical
  obtain ⟨T,hT⟩ := (tail v).exists
  obtain ⟨B,hB,hb,out⟩ : ∃ B : ∀ i, Set (M i), (∀ i, IsCompact (B i)) ∧
      (∀ i, B i ∈ 𝓝 1) ∧ ∀ i, i ∉ T → B i = U i := by
    choose C hC hc using fun i => exists_compact_mem_nhds (1 : M i)
    refine ⟨fun i => if i ∈ T then C i else U i, ?_, ?_, fun _ h => _root_.ite_eq_right h⟩
    · intro i; dsimp only; split
      · exact hC i
      · exact (hT i ‹_›).1
    · intro i; dsimp only; split
      · exact hc i
      · exact (o i).mem_nhds (U i).one_mem
  have e : ∀ᶠ i in cofinite, B i = U i :=
    mem_of_superset T.finite_toSet.compl_mem_cofinite out
  have m0 : μ (box B) ≠ 0 := (μ.measure_pos_of_mem_nhds
    (box_nhds o (x := (1 : Πʳ i, [M i, U i])) hb (e.mono fun _ h => h.ge))).ne'
  have mt : μ (box B) ≠ ∞ :=
    (isCompact_box o hB (e.mono fun _ h => h.le)).measure_lt_top.ne
  let d := ∏ i ∈ T, ν i (B i)
  have d0 : d ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => ((ν i).measure_pos_of_mem_nhds (hb i)).ne'
  have dt : d ≠ ∞ := (ENNReal.prod_lt_top fun i _ => (hB i).measure_lt_top).ne
  have q := ENNReal.div_ne_top mt d0
  refine ⟨_, ENNReal.toNNReal_pos (ENNReal.div_ne_zero.mpr ⟨m0,dt⟩) q, ?_⟩
  filter_upwards [eventually_ge_atTop T] with S hS
  have hm := (continuous_proj (A := fun i => (U i : Set (M i))) S).measurable
  rw [dite_eq_left hm.aemeasurable, Measure.mapₗ_mk_apply_of_aemeasurable hm.aemeasurable]
  have := proj_invariant U o μ S
  let K := Set.univ.pi (fun i : S => B i)
  have hK : IsCompact K := isCompact_univ_pi (fun i => hB _)
  have nK : K ∈ 𝓝 1 := by
    rw [nhds_pi, mem_pi]
    exact ⟨_, Set.finite_univ, _, fun i => hb i, le_rfl⟩
  have dK : Measure.pi (fun i : S => ν i) K = d := by
    rw [Measure.pi_pi]
    exact (Finset.prod_attach S (fun i => ν i (B i))).trans (Finset.prod_subset hS
      (fun i _ hi => by rw [out i hi]; exact (hT i hi).2)).symm
  apply left_unique nK hK.measure_lt_top.ne
  rw [Measure.map_apply (continuous_proj S).measurable hK.measurableSet,
    Measure.restrict_apply ((continuous_proj S).measurable hK.measurableSet), dK,
    ENNReal.coe_toNNReal q, ENNReal.div_mul_cancel d0 dt]
  congr 1
  ext x
  have e' (i) (h : i ∉ S) : x i ∈ B i ↔ x i ∈ (U i : Set (M i)) := by
    rw [out i (fun p => h (hS p))]
  constructor
  · rintro ⟨p,b⟩ i
    by_cases h : i ∈ S
    · exact p (i := ⟨i,h⟩) trivial
    · exact (e' i h).mpr (b i h)
  · exact fun p => ⟨fun _ _ => p _, fun i h => (e' i h).mp (p i)⟩

end Group

theorem compatible_add [∀ i, AddGroup (M i)] [∀ i, IsTopologicalAddGroup (M i)]
    [∀ i, LocallyCompactSpace (M i)] [∀ i, T2Space (M i)]
    (U : ∀ i, AddSubgroup (M i))
    [ms : MeasurableSpace (Πʳ i, [M i, U i])] [bs : BorelSpace (Πʳ i, [M i, U i])]
    (μ : Measure (Πʳ i, [M i, U i])) [hm : μ.IsAddHaarMeasure]
    (ν : ∀ i, Measure (M i)) [∀ i, (ν i).IsAddHaarMeasure]
    (o : ∀ i, IsOpen (U i : Set (M i)))
    (v : ∀ᶠ i in cofinite, IsCompact (U i : Set (M i)) ∧ ν i (U i) = 1) :
    ∃ c, 0 < c ∧ Compatible μ ν c := by
  let grp (i) : Group (M i) := inferInstanceAs (Group (Multiplicative (M i)))
  have top (i) : IsTopologicalGroup (M i) :=
    inferInstanceAs (IsTopologicalGroup (Multiplicative (M i)))
  let V : ∀ i, Subgroup (M i) := fun i => (U i).toSubgroup
  have haar (i) : (ν i).IsHaarMeasure := {
    map_mul_left_eq_self := Measure.IsAddLeftInvariant.map_add_left_eq_self }
  let ms' : MeasurableSpace (Πʳ i, [M i, V i]) := ms
  exact @compatible_mul I M _ _ _ _ grp top V ms bs _ _ μ {
    hm with
    map_mul_left_eq_self := Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := μ)
  } ν haar o v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.RP
