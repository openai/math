module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.HistorySpec
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Setup
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Detector
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Gaussian
import Mathlib.MeasureTheory.Measure.Portmanteau
import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric

noncomputable section

open MeasureTheory Set Filter Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open scoped FastNormed

/-!
## Position and velocity windows in the Newtonian specialization

Transfer of sharp classical tests in bounded windows between the compactified
quantum-coordinate paths and the physical configurations of ordinary motion.
-/

section

open scoped OnePoint

variable {N d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "Q" => Config (Fin N) d
local notation "Z" => Phase (Fin N) d

@[expose] public def Axis.read : Axis → Z → Q
  | .pos => Prod.fst
  | .mom => Prod.snd

namespace Gravity

variable (P : Gravity (Fin N) d E) {l : Level d}
  {μ : ProbabilityMeasure (Phase (Fin N) d)} {ψ : ℝ → State E}

@[expose] public section

def window (A : Set Q) : Set (OnePoint E) :=
  OnePoint.some '' (P.frame.pos ⁻¹' A)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma preimage_window (A : Set Q) :
    OnePoint.some ⁻¹' P.window A = P.frame.pos ⁻¹' A :=
  preimage_image_eq _ OnePoint.coe_injective

omit [FiniteDimensional ℝ E] in
lemma measurableSet_window {A : Set Q} (ma : MeasurableSet A) :
    MeasurableSet (P.window A) :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image'
    (P.frame.pos.continuous.measurable ma)

/-- Membership in bounded window `A` locally agrees with ideal test of `B`,
at almost all surviving classical observations. -/
def Regular (m : Mass (Fin N)) (μ : ProbabilityMeasure Z) (q : Axis) (t : ℝ)
    (A B : Set Q) : Prop :=
  (∃ C, IsCompact C ∧ A ⊆ C) ∧
  ∀ᵐ z ∂μ.toMeasure, z ∈ (m.vf d).source t →
    ∀ᶠ x in 𝓝 (q.read ((m.vf d).flow t z)), x ∈ A ↔ q.read ((m.vf d).flow t z) ∈ B

end

variable {P} {q : Axis} {t : ℝ} {A B : Set (Config (Fin N) d)}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma outside (P : Gravity (Fin N) d E) (hb : ∃ C, IsCompact C ∧ A ⊆ C) :
    ∀ᶠ y in 𝓝 ∞, y ∉ P.window A := by
  obtain ⟨C, hC, h⟩ := hb
  have he := Function.LeftInverse.isClosedEmbedding P.frame.embed_pos
    P.frame.embed.continuous P.frame.pos.continuous
  have hc : IsClosed (P.window C) :=
    ((he.isCompact_preimage hC).image OnePoint.continuous_coe).isClosed
  have hi : ∞ ∈ (P.window C)ᶜ := by rintro ⟨_, _, ⟨⟩⟩
  filter_upwards [hc.isOpen_compl.mem_nhds hi] with y hy
  exact fun hx => hy (image_mono (preimage_mono h) hx)

private lemma Regular.nearby (hr : Regular P.mass μ q t A B)
    (hs : P.Setup P.mass l μ ψ) (hG : P.G = 1) (hf : P.FiniteConclusion P.mass μ ψ) :
    ∀ᵐ z ∂μ.toMeasure, ∀ᶠ y in 𝓝 (q.proj (P.system.F t (P.embedPhase z))),
      y ∈ P.window A ↔
        z ∈ (P.mass.vf d).source t ∧ q.read ((P.mass.vf d).flow t z) ∈ B := by
  have e := P.speed_of_normalized hG hs.reference.total
  filter_upwards [hr.2, hf.path, hf.recovery] with z hz hpath hrec
  rw [hpath, observe, e, one_mul]
  split
  next ht =>
    have he := hrec t ht
    rw [P.readPhase_apply, e, inv_one, one_smul] at he
    obtain ⟨x, hx, hx'⟩ :
        ∃ x : E,
          q.proj (K.emb (P.embedPhase ((P.mass.vf d).flow t z))) = (x : OnePoint E) ∧
          P.frame.pos x = q.read ((P.mass.vf d).flow t z) := by
      cases q
      · exact ⟨_, rfl, congrArg Prod.fst he⟩
      · exact ⟨_, rfl, congrArg Prod.snd he⟩
    rw [hx, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq, eventually_map,
      and_iff_right (show z ∈ (P.mass.vf d).source t from ht)]
    have hx'' := P.frame.pos.continuous.tendsto x
    rw [hx'] at hx''
    filter_upwards [hx''.eventually (hz ht)] with y hy
    rw [← mem_preimage, preimage_window]; exact hy
  next ht =>
    rw [show q.proj K.star = (∞ : OnePoint E) from by cases q <;> rfl]
    exact (outside P hr.1).mono fun _ hy => iff_of_false hy (fun h => ht h.1)

public lemma Regular.transfer (hr : Regular P.mass μ q t A B)
    (hs : P.Setup P.mass l μ ψ) (hG : P.G = 1) (hf : P.FiniteConclusion P.mass μ ψ) :
    (∀ᵐ z ∂(P.embedLaw μ).toMeasure, q.proj (P.system.F t z) ∉ frontier (P.window A)) ∧
    (∀ᵐ z ∂μ.toMeasure, q.proj (P.system.F t (P.embedPhase z)) ∈ P.window A ↔
      z ∈ (P.mass.vf d).source t ∧ q.read ((P.mass.vf d).flow t z) ∈ B) := by
  have h := hr.nearby hs hG hf
  refine ⟨?_, h.mono fun _ hz => hz.self_of_nhds⟩
  rw [embedLaw, ProbabilityMeasure.toMeasure_map]
  have mq : Measurable (q.proj (E := E)) := by cases q; exact measurable_fst; exact measurable_snd
  apply (ae_map_iff P.embedPhase.continuous.measurable.aemeasurable
    ((mq.comp (P.system.measurable_F _)) isClosed_frontier.measurableSet).compl).mpr
  filter_upwards [h] with z hz hfr
  obtain ⟨y, hy, hmem⟩ := (mem_closure_iff_nhds.mp hfr.1) _ hz
  exact hfr.2 (mem_interior_iff_mem_nhds.mpr (hz.mono fun _ hx => hx.mpr (hy.mp hmem)))

public lemma Setup.four (hs : P.Setup P.mass l μ ψ) : Four.Setup P.mass d :=
  ⟨by simpa using P.count, hs.dim, hs.reference.positive, hs.reference.total⟩

open Four (openRect closedRect)

private lemma Setup.regular {x y : Q} (hs : P.Setup P.mass l μ ψ)
    (lo : openRect x y ⊆ A) (hi : A ⊆ closedRect x y)
    (hae : ∀ᵐ z ∂P.mass.vol l, z ∈ (P.mass.vf d).source t →
      let w := (P.mass.vf d).flow t z
      (w.1 ∈ closedRect x y → w.1 ∈ openRect x y) ∧
      (w.2 ∈ closedRect x y → w.2 ∈ openRect x y)) :
    Regular P.mass μ q t A (openRect x y) := by
  refine ⟨⟨_, Four.isCompact_closedRect x y, hi⟩, ?_⟩
  filter_upwards [hae.filter_mono hs.ac.ae_le] with z hz ht
  by_cases h : q.read ((P.mass.vf d).flow t z) ∈ openRect x y
  · filter_upwards [(Four.isOpen_openRect x y).mem_nhds h] with w hw
    exact iff_of_true (lo hw) h
  · have hc : q.read ((P.mass.vf d).flow t z) ∈ (closedRect x y)ᶜ := by
      cases q
      · exact mt (hz ht).1 h
      · exact mt (hz ht).2 h
    filter_upwards [(Four.isClosed_closedRect x y).isOpen_compl.mem_nhds hc] with w hw
    exact iff_of_false (fun h' => hw (hi h')) h

public lemma Setup.rect (hs : P.Setup P.mass .lab μ ψ) (q : Axis) (t : ℝ)
    {x y : Q} {A : Set Q} (lo : openRect x y ⊆ A) (hi : A ⊆ closedRect x y) :
    Regular P.mass μ q t A (openRect x y) :=
  hs.regular lo hi (Four.Faces.ae_rect hs.four t x y)

public lemma Setup.cube (hs : P.Setup P.mass l μ ψ) (q : Axis) (t r : ℝ) :
    Regular P.mass μ q t (Four.cube r) (Four.cube r) :=
  hs.regular Subset.rfl (Four.openRect_subset_closedRect _ _) (Four.Faces.ae_cube hs.four l t r)

end Gravity
end

/-! ## Limits from sharp histories -/

open scoped FastWave

namespace Detectors

section General

variable {ι : Type} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Packet Sharp

/-- Limits `a`, `b`, `c` of three detection probabilities: position test, momentum
test, joint success. Report joint success for successive sharp tests in both orders
and the coherent-state measurement. -/
public structure Readout (l : Filter ι) (h : ι → ℝ) (ψ : ι → State E) (A B : ι → Set E)
    (a b c : ℝ) : Prop where
  pos : Tendsto (fun i => (ψ i).weight (Axis.pos.projection (h i) (A i))) l (𝓝 a)
  mom : Tendsto (fun i => (ψ i).weight (Axis.mom.projection (h i) (B i))) l (𝓝 b)
  pos_mom : Tendsto (fun i => (ψ i).weight
    (Axis.mom.projection (h i) (B i) ∘L Axis.pos.projection (h i) (A i))) l (𝓝 c)
  mom_pos : Tendsto (fun i => (ψ i).weight
    (Axis.pos.projection (h i) (A i) ∘L Axis.mom.projection (h i) (B i))) l (𝓝 c)
  joint : Tendsto (fun i => (husimi (h i) (ψ i) : Measure _).real (A i ×ˢ B i)) l (𝓝 c)

/-- Exhausting at fixed Planck constant recovers the full probability. -/
public theorem readout_fixed [l.IsCountablyGenerated] (h : ℝ) (u : State E)
    {A B : ι → Set E} (mA : ∀ i, MeasurableSet (A i)) (mB : ∀ i, MeasurableSet (B i))
    (hA : ∀ x, ∀ᶠ i in l, x ∈ A i) (hB : ∀ y, ∀ᶠ i in l, y ∈ B i) :
    Readout l (fun _ => h) (fun _ => u) A B 1 1 1 := by
  have hP := exhausts_cut (.refl ..) mA hA
  have hQ := exhausts_cut (fourierH h) mB hB
  refine ⟨hP.tendsto _, hQ.tendsto _, (hQ.comp hP).tendsto _, (hP.comp hQ).tendsto _, ?_⟩
  have m i := (mA i).prod (mB i)
  have he : ∀ z, ∀ᶠ i in l, z ∈ A i ×ˢ B i := fun z => (hA _).and (hB _)
  exact ((exhausts_cut (.refl ..) m he).tendsto
    (u.map (Packet.isometry h _ (norm_gaussian h)))).congr fun i =>
    Ensemble.weight_onSet _ (m i)

/-! ### Sharp tests at a shared time -/

variable {S : System E} {μ : ProbabilityMeasure (E × E)} {t : ℝ}

/-- An operator on the wave at observation time corresponds to a sharp history
with the indicated event. -/
def Pass (S : System E) (μ : ProbabilityMeasure (E × E)) (t : ℝ)
    (P : ℝ → Wave E →L[ℂ] Wave E) (s : Set (E × E)) : Prop :=
  ∃ L : History E ℝ, L.Sharp ∧ t ∈ L.good S μ ∧ L.event S t = s ∧
    ∀ h t' v, Hamilton.evolution S.pot h t' (L.op S h t' v) =
      P h (Hamilton.evolution S.pot h t' v)

lemma Pass.nil : Pass S μ t (fun _ => .id ..) univ :=
  ⟨[], by simp [History.Sharp], by simp [History.good], by simp [History.event], fun _ _ _ => rfl⟩

variable {P : ℝ → Wave E →L[ℂ] Wave E} {s : Set (E × E)}

lemma Pass.tendsto {h τ : ι → ℝ} {ψ : ι → State E}
    (hP : Pass S μ t P s) (hp : Histories S ℝ l h ψ μ) (ht : Tendsto τ l (𝓝 t)) :
    Tendsto (fun i => (S.evolve (h i) (τ i) (ψ i)).weight (P (h i)))
      l (𝓝 (μ.toMeasure.real s)) := by
  obtain ⟨L, hl, hg, rfl, he⟩ := hP
  refine ((hp.probability L hl).tendsto hg ht).congr fun i => tsum_congr fun n => ?_
  simp only [System.evolve, Ensemble.vec_map, LinearIsometryEquiv.coe_toLinearIsometry,
    ← he, LinearIsometryEquiv.norm_map]

lemma Pass.cons (hP : Pass S μ t P s) (q : Axis)
    {A : Set (OnePoint E)} (m : MeasurableSet A) (hg : ∀ᵐ z ∂μ.toMeasure, z ∈ S.good t)
    (hc : ∀ᵐ z ∂μ.toMeasure, q.proj (S.F t z) ∉ frontier A) :
    Pass S μ t (fun h => q.projection h (OnePoint.some ⁻¹' A) ∘L P h)
      (s ∩ (q.proj ∘ S.F t) ⁻¹' A) := by
  obtain ⟨L, hl, ht, rfl, he⟩ := hP
  refine ⟨(.sharp q A m, .id _) :: L, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · trivial
    exact hl p hp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hg.and hc
    exact ht p hp
  · ext z
    simp only [History.event, mem_ofPred_eq, List.mem_cons, forall_eq_or_imp,
      Observation.symbol, ContinuousMap.id_apply, mem_inter_iff, mem_preimage,
      Function.comp_apply]
    rw [and_comm]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => indicator_of_mem h _⟩
    by_contra hn
    exact zero_ne_one ((indicator_of_notMem hn _).symm.trans h)
  · intro h t' v
    simp only [History.op, Observation.atTime, ContinuousMap.id_apply,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply, he]
    rfl

lemma readout_shared {h τ : ι → ℝ} {ψ : ι → State E}
    (hp : Histories S ℝ l h ψ μ) (ht : Tendsto τ l (𝓝 t))
    (hg : ∀ᵐ z ∂μ.toMeasure, z ∈ S.good t)
    (hj : Tendsto (fun i => S.joint (h i) (ψ i) (τ i)) l (𝓝 (S.classical t μ)))
    {A B : Set (OnePoint E)} (mA : MeasurableSet A) (mB : MeasurableSet B)
    (hA : ∀ᵐ z ∂μ.toMeasure, (S.F t z).1 ∉ frontier A)
    (hB : ∀ᵐ z ∂μ.toMeasure, (S.F t z).2 ∉ frontier B) :
    Readout l h (fun i => S.evolve (h i) (τ i) (ψ i))
      (fun _ => OnePoint.some ⁻¹' A) (fun _ => OnePoint.some ⁻¹' B)
      (μ.toMeasure.real ((Prod.fst ∘ S.F t) ⁻¹' A))
      (μ.toMeasure.real ((Prod.snd ∘ S.F t) ⁻¹' B))
      (μ.toMeasure.real ((Prod.fst ∘ S.F t) ⁻¹' A ∩ (Prod.snd ∘ S.F t) ⁻¹' B)) := by
  have a := Pass.nil.cons .pos mA hg hA
  have b := Pass.nil.cons .mom mB hg hB
  rw [univ_inter] at a b
  refine ⟨a.tendsto hp ht, b.tendsto hp ht, (a.cons .mom mB hg hB).tendsto hp ht, ?_, ?_⟩
  · rw [inter_comm]
    exact (b.cons .pos mA hg hA).tendsto hp ht
  · have hf : (S.classical t μ).toMeasure (frontier (A ×ˢ B)) = 0 := by
      rw [S.classical_def, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (S.measurable_F t) isClosed_frontier.measurableSet,
        measure_eq_zero_iff_ae_notMem, frontier_prod_eq]
      filter_upwards [hA, hB] with z ha hb hz
      exact hz.elim (fun hz => hb hz.2) (fun hz => ha hz.1)
    have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hj hf
    rw [S.classical_def, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (S.measurable_F t) (mA.prod mB)] at ht
    refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).congr fun i => ?_
    rw [Function.comp_apply, System.joint, K.push, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply K.continuous_emb.measurable (mA.prod mB)]
    rfl

end General

end Detectors

/-! ## Newtonian windows -/

open Four

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {n d : ℕ} (P : Gravity (Fin n) d E) (l : Level d)
  (μ : ProbabilityMeasure (Phase (Fin n) d)) (t : ℝ) (u : ℝ → State E)

namespace Detectors

@[expose] public section

/-- Three detector limits along the Planck parameter, on the indicated states.
Velocity is measured by the same map as position, applied to semiclassical momentum. -/
abbrev Limits (A B : Set (Config (Fin n) d)) (a b c : ℝ) : Prop :=
  Readout (𝓝[>] (0 : ℝ)) id u
    (fun _ => P.frame.pos ⁻¹' A) (fun _ => P.frame.pos ⁻¹' B) a b c

/-- A Cartesian box test, allowing any measurable convention on its faces. -/
def Box (x y : Config (Fin n) d) (A : Set (Config (Fin n) d)) : Prop :=
  MeasurableSet A ∧ openRect x y ⊆ A ∧ A ⊆ closedRect x y

/-- The states here are at observation time. Classical assertions at this time
are included; in particular, see `Four.Detector.Conclusion.law`.

The lab rectangles make explicit that in the Gaussian example the limits are
computable even for arbitrary bounded rational box windows. -/
structure Result : Prop where
  classical : Detector.Conclusion P.mass l μ t
  limit : Tendsto (fun h => K.push (husimi h (u h))) (𝓝[>] 0) (𝓝 (P.limitLaw μ t))
  star : (P.limitLaw μ t).toMeasure.real {K.star} = 1 - Detector.survival P.mass μ.toMeasure t
  cubes (r s : ℝ) :
    Limits P u (cube r) (cube s)
      (detectPos P.mass μ.toMeasure t r) (detectVel P.mass μ.toMeasure t s)
      (detectBoth P.mass μ.toMeasure t r s)
  rectangles (hl : l = .lab) {x y v w : Config (Fin n) d} {A B} (ha : Box x y A) (hb : Box v w B) :
    Limits P u A B
      (detectRectPos P.mass μ.toMeasure t x y) (detectRectVel P.mass μ.toMeasure t v w)
      (detectRectBoth P.mass μ.toMeasure t x y v w)

/-- In the reverse order of limits. At fixed Planck constant `h`, for cubes
(both tests with radius `r` going to infinity), each probability goes to 1,
regardless of state. -/
theorem cubes_fixed (h : ℝ) (v : State E) :
    Readout (atTop : Filter ℝ) (fun _ => h) (fun _ => v)
      (fun r => P.frame.pos ⁻¹' cube r) (fun r => P.frame.pos ⁻¹' cube r)
      1 1 1 := by
  have m (r : ℝ) := ((isOpen_cube r).preimage P.frame.pos.continuous).measurableSet
  have he (x : E) : ∀ᶠ r in atTop, x ∈ P.frame.pos ⁻¹' cube r :=
    (eventually_gt_atTop _).mono fun r => mem_cube_of_norm_lt r
  exact readout_fixed h v m m he he

end

variable (E) in
@[expose] public def DetectorTheory : Prop :=
  ∀ {n d} {P : Gravity (Fin n) d E} {l μ ψ},
    P.Setup P.mass l μ ψ → P.G = 1 →
    ∀ {τ : ℝ → ℝ} {t}, Tendsto τ (𝓝[>] 0) (𝓝 t) →
      Result P l μ t (fun h => P.system.evolve h (τ h) (ψ h))

section

variable {P l μ t} {ψ : ℝ → State E}
variable (hs : P.Setup P.mass l μ ψ) (hG : P.G = 1)
variable (hf : P.FiniteConclusion P.mass μ ψ)

include hs hG hf

lemma star :
    (P.limitLaw μ t).toMeasure.real {K.star} = 1 - Detector.survival P.mass μ.toMeasure t := by
  have he := P.speed_of_normalized hG hs.reference.total
  have ha : (P.observe P.mass t ⁻¹' {K.star})ᶜ = (P.mass.vf d).source t := by
    ext x
    rw [mem_compl_iff, mem_preimage, mem_singleton_iff, Gravity.observe, he, one_mul]
    split
    next h => exact iff_of_true (K.emb_ne_star _) h
    next h => exact iff_of_false (not_not.mpr rfl) h
  have m := hf.measurable_observe t
  rw [hf.law, map_measureReal_apply m (measurableSet_singleton _), Detector.survival,
    ← ha, ← probReal_compl_eq_one_sub (m (measurableSet_singleton _)).compl, compl_compl]

@[elab_without_expected_type]
lemma limits (hh : P.system.HistoryTheory) {τ : ℝ → ℝ} (ht : Tendsto τ (𝓝[>] 0) (𝓝 t))
    {A B A' B' : Set (Config (Fin n) d)} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ha : Gravity.Regular P.mass μ .pos t A A') (hb : Gravity.Regular P.mass μ .mom t B B') :
    let S := (P.mass.vf d).source t
    let f := (P.mass.vf d).flow t
    let x := (Prod.fst ∘ f) ⁻¹' A'
    let y := (Prod.snd ∘ f) ⁻¹' B'
    Limits P (fun h => P.system.evolve h (τ h) (ψ h)) A B
      (μ.toMeasure.real (S ∩ x)) (μ.toMeasure.real (S ∩ y)) (μ.toMeasure.real (S ∩ (x ∩ y))) := by
  intro S f x y
  obtain ⟨hA, ea⟩ := ha.transfer hs hG hf
  obtain ⟨hB, eb⟩ := hb.transfer hs hG hf
  have ma := P.measurableSet_window ma
  have mb := P.measurableSet_window mb
  have hi : Initial (𝓝[>] 0) id ψ (P.embedLaw μ) := ⟨tendsto_id, hs.launch⟩
  have limit := readout_shared (hh ℝ hi) ht (hf.good.mono fun _ h => h t)
    (hf.tendsto tendsto_id ht).1 ma mb hA hB
  have ma' := (measurable_fst.comp (P.system.measurable_F t)) ma
  have mb' := (measurable_snd.comp (P.system.measurable_F t)) mb
  have m := P.embedPhase.continuous.measurable
  rw [Gravity.preimage_window, Gravity.preimage_window, Gravity.embedLaw,
    ProbabilityMeasure.toMeasure_map, map_measureReal_apply m ma', map_measureReal_apply m mb',
    map_measureReal_apply m (ma'.inter mb')] at limit
  have ex : (P.embedPhase ⁻¹' ((Prod.fst ∘ P.system.F t) ⁻¹' P.window A))
      =ᵐ[μ.toMeasure] (S ∩ x : Set _) := ea.mono fun _ h => propext h
  have ey : (P.embedPhase ⁻¹' ((Prod.snd ∘ P.system.F t) ⁻¹' P.window B))
      =ᵐ[μ.toMeasure] (S ∩ y : Set _) := eb.mono fun _ h => propext h
  have eq : S ∩ (x ∩ y) = (S ∩ x) ∩ (S ∩ y) := by
    rw [inter_inter_inter_comm S x, inter_self]
  rw [eq, ← measureReal_congr ex, ← measureReal_congr ey, ← measureReal_congr (ex.inter ey)]
  exact limit

end

public theorem detectorTheory (hh : ∀ S : System E, S.HistoryTheory)
    (hd : Detector.AllDetectorLaw) (hf : Gravity.PhysicalFinite) : DetectorTheory E := by
  intro n d P l μ ψ hs hG τ t ht
  have h := hf hs
  refine ⟨hd hs.four hs.admissible hs.ac t, (h.tendsto tendsto_id ht).1,
    star hs hG h, ?_, ?_⟩
  · intro r s
    exact limits hs hG h (hh _) ht (isOpen_cube _).measurableSet (isOpen_cube _).measurableSet
      (hs.cube _ t r) (hs.cube _ t s)
  · rintro rfl x y v w A B ha hb
    exact limits hs hG h (hh _) ht ha.1 hb.1
      (hs.rect _ t ha.2.1 ha.2.2) (hs.rect _ t hb.2.1 hb.2.2)

end Detectors

/-! ## Six equal masses and Gaussian launches -/

namespace Example

@[expose] public section

abbrev Space := Lab (Fin 6) 3

def mass : Mass (Fin 6) := fun _ => 1 / 6

lemma experiment : Experiment mass (gaussianLaunch 6 3) :=
  Four.Results.equal_experiment (N := 6) (by decide) (.inr rfl)

lemma setup : Four.Setup mass 3 := experiment.toSetup

def gravity : Gravity (Fin 6) 3 Space where
  mass := mass
  frame := Frame.lab _ _ setup.pos
  G := 1
  G_pos := one_pos
  count := by rw [Fintype.card_fin]; decide
  dim := by decide

def launch : ProbabilityMeasure (Phase (Fin 6) 3) :=
  ⟨gaussianLaunch 6 3, inferInstance⟩

lemma lab : gravity.frame.centered = false := Frame.lab_centered ..

lemma pos_apply (x : Space) : gravity.frame.pos x = (√(1 / 6 : ℝ))⁻¹ • x.ofLp :=
  funext fun i => Frame.lab_pos_apply mass 3 setup.pos x i

lemma comp_pos : Comp 0 (fun x : Space => gravity.frame.pos x) := by
  simp only [pos_apply]
  effective <;> exact fun _ => by positivity

/-- Reading the rectangle results in mass coordinates as well. -/
lemma convert_box (x y : Space) (A : Set Space) (hm : MeasurableSet A)
    (lo : {z : Space | ∀ i k, z i k ∈ Ioo (x i k) (y i k)} ⊆ A)
    (hi : A ⊆ {z : Space | ∀ i k, z i k ∈ Icc (x i k) (y i k)}) :
    ∃ B, Detectors.Box (gravity.frame.pos x) (gravity.frame.pos y) B ∧
      gravity.frame.pos ⁻¹' B = A := by
  have e (z : Space) (i k) :
      gravity.frame.pos z i k = (√(1 / 6 : ℝ))⁻¹ * z i k := by
    rw [pos_apply]
    rfl
  have r (z) : gravity.frame.pos (gravity.frame.embed z) = z :=
    gravity.frame.pos_embed_fixed _ (by rw [lab]; intro h; cases h)
  have p : 0 < (√(1 / 6 : ℝ))⁻¹ := by positivity
  refine ⟨gravity.frame.embed ⁻¹' A,
    ⟨gravity.frame.embed.continuous.measurable hm, ?_, ?_⟩, ?_⟩
  · intro z hz
    apply lo
    intro i k
    have h := hz i k
    rw [← r z, e, e, e] at h
    exact ⟨(mul_lt_mul_iff_right₀ p).mp h.1, (mul_lt_mul_iff_right₀ p).mp h.2⟩
  · intro z hz i k
    have h := hi hz i k
    rw [← r z, e, e, e]
    exact ⟨(mul_le_mul_iff_right₀ p).mpr h.1, (mul_le_mul_iff_right₀ p).mpr h.2⟩
  · exact Set.ext fun z => by rw [mem_preimage, mem_preimage, Frame.embed_pos]

/-- Detection limits in the six-body Gaussian example, with oracle `0`, including
computability for arbitrary rectangular detectors. In particular `Large.cost` and
`Large.common` express the halting-problem equivalence of choosing a radius. -/
structure Detected (u : ℝ → State Space) : Prop
    extends Detectors.Result gravity .lab launch 1 u where
  law : Detector.DetectorLaw mass .lab (gaussianLaunch 6 3) 1 0
  rectPos : Comp 0 (detectRectPos mass (gaussianLaunch 6 3) 1)
  rectVel : Comp 0 (detectRectVel mass (gaussianLaunch 6 3) 1)
  rectBoth : Comp 0 (detectRectBoth mass (gaussianLaunch 6 3) 1)

theorem Detected.large {u} (h : Detected u) :
    Detector.Large 0 (Detector.survival mass (gaussianLaunch 6 3) 1)
      (detectPos mass (gaussianLaunch 6 3) 1) (detectVel mass (gaussianLaunch 6 3) 1)
      (Function.uncurry (detectBoth mass (gaussianLaunch 6 3) 1)) :=
  h.law.large le_rfl experiment.density

end

lemma detected_of_result {u} (hr : Detectors.Result gravity .lab launch 1 u) :
    Detected u := by
  have hp : Comp 0 (volumeOracle gravity.mass (.lab : Level 3)) := Four.Results.equal_comp 6
  have hμ := experiment.comp.mono hp
  have h1 : Comp 0 (1 : ℝ) := by effective
  obtain ⟨ca, cb, cc⟩ := hr.classical.rectangles rfl hp hμ
  exact ⟨hr, hr.classical.rebased hp Comp.orcl.lift one_ne_zero hμ h1,
    ca.app h1, cb.app h1, cc.app h1⟩

/-- Specialization at time one from a Gaussian launch law. Boxes in Cartesian coordinates;
in the mass-orthonormal lab coordinates used here the boxes are just rescaled by the
square root of the common mass. Thus computability in their endpoints covers rational
windows under either convention. As always `Packet.realization` guarantees that
families with the indicated initial convergence exist, even with pure states. -/
@[expose] public def DetectionExample : Prop :=
  ∀ ψ : ℝ → State Space,
    Tendsto (fun h => husimi h (ψ h)) (𝓝[>] 0) (𝓝 (gravity.embedLaw launch)) →
    Detected (fun h => gravity.system.evolve h 1 (ψ h))

public theorem detectionExample (h : Detectors.DetectorTheory Space) : DetectionExample := by
  intro ψ hψ
  have hs : gravity.Setup gravity.mass .lab launch ψ :=
    ⟨gravity.reference_self setup.total, setup.dim, by rw [lab]; rfl, trivial,
      experiment.density.ac, hψ⟩
  exact detected_of_result (h hs rfl tendsto_const_nhds)

end Example

end OAI.MathematicalPhysics.NewtonianGravity.Five
