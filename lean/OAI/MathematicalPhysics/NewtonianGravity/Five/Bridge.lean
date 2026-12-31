module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Direction
import OAI.MathematicalPhysics.NewtonianGravity.Five.Transport
import OAI.MathematicalPhysics.NewtonianGravity.Five.Coupling
import OAI.MathematicalPhysics.NewtonianGravity.Five.Free
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# The quantum coupling

The lens packet representations of the initial and final states are
related by a contraction (synthesis, Schrödinger evolution, analysis).
Thus we can couple the two limiting laws along possible transitions,
those not excluded by operator norm localization. Such pairs

* are edges: every transport test from that launch leaves room for that
  limit reading, by the transport estimate;
* for long times at regular final scaled positions, match energy, by
  localized energy lifts at both ends and conservation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open MeasureTheory Filter Topology Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Bridge

open Blocks Packet
open scoped ENNReal FastWave InnerProductSpace FastNormed

local notation "Z" => E × E

section

variable (S : System E) (s : Side) (h t : ℝ)

def T := transform h (lensWin (E := E) s h t)

def U := Hamilton.evolution S.pot h (s.time t)

def A : Wave (Z) →L[ℂ] Wave (Z) :=
  T s h t ∘L (U S s h t).toLinearIsometry.toContinuousLinearMap ∘L dag (T s h 0)

lemma apply (v) : A S s h t v = T s h t (U S s h t (dag (T s h 0) v)) := rfl

def iso := Packet.isometry h (lensWin (E := E) s h t) (norm_lensWin ..)

lemma norm_T (v : Wave E) : ‖T s h t v‖ = ‖v‖ := (iso s h t).norm_map v

lemma norm_syn (v : Wave (Z)) : ‖dag (T s h t) v‖ ≤ ‖v‖ := by
  rw [← one_mul ‖v‖]
  refine (dag (T s h t)).le_of_opNorm_le ?_ v
  exact (ContinuousLinearMap.adjoint.norm_map _).le.trans
    (iso (E := E) s h t).norm_toContinuousLinearMap_le

lemma norm_A (v) : ‖A S s h t v‖ ≤ ‖v‖ := by
  rw [apply, norm_T, LinearIsometryEquiv.norm_map]
  exact norm_syn ..

lemma send (ψ : State E) (n) :
    A S s h t ((ψ.map (iso s h 0)).vec n) =
      ((S.evolve h (s.time t) ψ).map (iso s h t)).vec n := by
  have he : dag (T s h 0) ((ψ.map (iso s h 0)).vec n) = ψ.vec n :=
    DFunLike.congr_fun (iso s h 0).adjoint_comp_self (ψ.vec n)
  rw [apply, he]
  rfl

end

/-- Pull back the first component of a coupling. -/
lemma pull {X Y : Type} [MeasurableSpace X] [Nonempty X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {r : X → Y} (hr : MeasurableEmbedding r)
    (p : ProbabilityMeasure (Y × Y))
    (hμ : p.toMeasure.map Prod.fst = μ.map r) (hν : p.toMeasure.map Prod.snd = ν)
    {P : Y → Y → Prop} (h : ∀ᵐ z ∂p.toMeasure, P z.1 z.2) :
    ∃ q : ProbabilityMeasure (X × Y),
      q.toMeasure.map Prod.fst = μ ∧ q.toMeasure.map Prod.snd = ν ∧
      (∀ᵐ z ∂q.toMeasure, P (r z.1) z.2) := by
  obtain ⟨g, hg, e⟩ := hr.exists_measurable_extend measurable_id (fun _ => ‹Nonempty X›)
  have hm : Measurable (fun z : Y × Y => (g z.1, z.2)) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  refine ⟨p.map (fun z => (g z.1, z.2)), ?_, ?_, ?_⟩ <;> rw [ProbabilityMeasure.toMeasure_map]
  · rw [Measure.map_map measurable_fst hm]
    change p.toMeasure.map (g ∘ Prod.fst) = μ
    rw [← Measure.map_map hg measurable_fst, hμ, Measure.map_map hg hr.measurable, e,
      Measure.map_id]
  · rw [Measure.map_map measurable_snd hm]
    exact hν
  · refine ae_of_ae_map (p := fun z => P z.1 z.2)
      ((hr.measurable.comp measurable_fst).prodMk measurable_snd).aemeasurable ?_
    rw [Measure.map_map ((hr.measurable.comp measurable_fst).prodMk measurable_snd) hm,
      Measure.map_congr (g := id) ?_, Measure.map_id]
    · exact h
    · have he : ∀ᵐ y ∂p.toMeasure.map Prod.fst, r (g y) = y := by
        rw [hμ, hr.ae_map_iff]
        exact .of_forall fun x => congrArg r (congrFun e x)
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable he] with z hz
      exact Prod.ext hz rfl

variable {S : System E} {s : Side} {ι : Type} {l : Filter ι} {h τ : ι → ℝ} {Y : Type}

section Coupling

variable [UniformSpace Y] [MeasurableSpace Y] [BorelSpace Y] {r : E × E → Y}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma scale_one (hr : UniformContinuous r) (μ : ProbabilityMeasure (Z)) :
    K.scaleRead r hr 1 μ = μ.map r := by
  unfold K.scaleRead; congr 1; ext; simp

variable [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]

lemma couple_linked [l.NeBot]
    {μ : ProbabilityMeasure (Z)} {ψ : ι → State E} (hi : Initial l h ψ μ)
    (hr : UniformContinuous r) (inj : Function.Injective r)
    {e : ι → Z → Y} (he : ∀ i, Measurable (e i))
    {Λ : ProbabilityMeasure Y}
    (hΛ : Tendsto (fun i => (lensLaw s (h i) (τ i)
      (S.evolve (h i) (s.time (τ i)) (ψ i))).map (e i)) l (𝓝 Λ)) :
    ∃ p : ProbabilityMeasure ((Z) × Y),
      p.toMeasure.map Prod.fst = μ.toMeasure ∧ p.toMeasure.map Prod.snd = Λ.toMeasure ∧
      (∀ᵐ z ∂p.toMeasure, Linked l (fun _ => r) e (fun i => A S s (h i) (τ i)) (r z.1) z.2) := by
  have m := hr.continuous.measurable
  have h0 := Compare.replace_uc (a := fun _ => 1) (τ := fun _ => 0) (ψ := ψ)
    (Λ := μ.map r) s hi.small (.of_forall fun _ => le_rfl)
    (.of_forall fun _ => le_rfl) 1 (.of_forall fun _ => by simp) r hr
  simp only [scale_one] at h0
  have h0' := h0.mp (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hi.init hr.continuous)
  obtain ⟨p, hp, hq, hk⟩ := couple (l := l) (fun _ => m) he
    (fun i => norm_A S s (h i) (τ i))
    (fun i => (ψ i).map (iso s (h i) 0))
    (fun i => (S.evolve (h i) (s.time (τ i)) (ψ i)).map (iso s (h i) (τ i)))
    (fun i n => send ..) (μ.map r) Λ h0' hΛ
  rw [ProbabilityMeasure.toMeasure_map] at hp
  exact pull (m.measurableEmbedding inj) p hp hq hk

end Coupling

lemma localized {X : Type} [MeasureSpace X] {a : Set X} {v : Wave X} (hv : On a v)
    {f : X → ℂ} (hf : MemLp f ∞) (he : ∀ x ∈ a, f x = 1) : mult f v = v := by
  refine Lp.ext ?_
  filter_upwards [mult_ae hf v, hv] with x hx hv
  rw [hx]
  by_cases h : v x = 0
  · rw [h, mul_zero]
  · rw [he x (hv h), one_mul]

section Transport

variable {b : ℝ × E × E → ℝ} (hb : IsTest S b)

def proj (s : Side) (h : ℝ) : Wave (Z) →L[ℂ] Wave (Z) :=
  T s h 0 ∘L dag (T s h 0)

lemma start (s : Side) (hh : Tendsto h l (𝓝[>] 0)) :
    Suitable l h (fun _ => 1) (fun _ => 1) (fun i => lensWin (E := E) s (h i) 0) :=
  Compare.suitable s hh (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl)
    1 (.of_forall fun _ => by simp)

include hb

lemma level (t c : ℝ) : MeasurableSet {x | b (t, x) = c} :=
  measurableSet_eq_fun
    (hb.smooth.continuous.measurable.comp (measurable_const.prodMk measurable_id))
    measurable_const

/-- For a phase-space input localized near z, first synthesize, then analyze again.
Vanishing mass off plateau: use asymptotic commutation with a continuous localizer. -/
lemma loss_init (s : Side) {z : Z} (hb0 : {x | b (0, x) = 1} ∈ 𝓝 z) :
    ∃ D ∈ 𝓝 z, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ v, On D v →
      ‖onSet {x | b (0, x) ≠ 1} (proj s h v)‖ ≤ ε * ‖v‖ := by
  obtain ⟨O, hbO, ho, hz⟩ := mem_nhds_iff.mp hb0
  obtain ⟨D, hc, hd, hsub⟩ := exists_compact_subset ho hz
  obtain ⟨f, h1, h0, hf, hn⟩ := exists_continuous_one_zero_of_isCompact
    hc ho.isClosed_compl (disjoint_compl_right_iff_subset.mpr hsub)
  let g (x) : ℂ := f x
  have hu : UniformContinuous g :=
    Complex.isometry_ofReal.uniformContinuous.comp
      (hf.uniformContinuous_of_continuous f.continuous)
  have bdd x : ‖g x‖ ≤ 1 :=
    (Complex.norm_real _).le.trans ((Real.norm_of_nonneg (hn x).1).le.trans (hn x).2)
  have gm : MemLp g ∞ :=
    memLp_top_of_bound hu.continuous.aestronglyMeasurable _ (.of_forall bdd)
  let C (h : ℝ) := mult g ∘L proj s h - proj s h ∘L mult g
  have hs := start (E := E) s tendsto_id
  have hC : Tendsto C (𝓝[>] 0) (𝓝 0) := by
    have ht := hs.pair hs (.ofNormedAddCommGroup g hu.continuous _ bdd) hu
    simp only [id_eq, inv_one, one_smul, Prod.mk.eta] at ht
    exact ht
  let B := {x | b (0, x) ≠ 1}
  have m : MeasurableSet B := (level hb 0 1).compl
  have zero (v : Wave (Z)) : onSet B (mult g v) = 0 := by
    rw [onSet, ← mult_mul (memLp_indicator_one m) gm, ← zero_smul ℂ v, ← mult_const]
    congr 2
    funext x
    by_cases e : x ∈ O
    · rw [indicator_of_notMem (show x ∉ B from fun h => h (hbO e)), zero_mul]
    · simp [g, show f x = 0 from h0 e]
  refine ⟨D, mem_interior_iff_mem_nhds.mp hd, fun ε hε => ?_⟩
  have hn := hC.norm; rw [norm_zero] at hn
  filter_upwards [hn.eventually (ge_mem_nhds hε)] with h hh v hv
  have he : ‖onSet B (C h v)‖ ≤ ε * ‖v‖ := by
    refine ((onSet B).le_of_opNorm_le (norm_onSet _) _).trans ?_
    rw [one_mul]
    exact (C h).le_of_opNorm_le hh v
  change ‖onSet B (mult g (proj s h v) - proj s h (mult g v))‖ ≤ _ at he
  rwa [map_sub, zero, localized hv gm (fun x hx => by simp [g, show f x = 1 from h1 hx]),
    zero_sub, norm_neg] at he

/-- From phase-space localization near z to vanishing output on the final zero set. -/
lemma near (s : Side) {z : Z} (hb0 : {x | b (0, x) = 1} ∈ 𝓝 z) :
    ∃ D ∈ 𝓝 z, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ t, 0 ≤ t → Subsolution S s b t →
      ∀ v w, On D v → On {x | b (t, x) = 0} w →
        ‖⟪w, A S s h t v⟫_ℂ‖ ≤ ε * (‖v‖ * ‖w‖) := by
  obtain ⟨D, hD, init⟩ := loss_init hb s hb0
  refine ⟨D, hD, fun ε hε => ?_⟩
  filter_upwards [init _ (half_pos hε), singleTransport S b hb s _ (pow_pos (half_pos hε) 2)]
    with h hi ht t hp hs v w hv hw
  have hm := level hb t 0
  let u := A S s h t v
  have ht := ht (dag (T s h 0) v) t hp hs
  change ‖onSet _ u‖ ^ 2 ≤
    ‖onSet _ (proj s h v)‖ ^ 2 + _ at ht
  have he := onSet_inner hm w u
  have eq : onSet {x | b (t, x) = 0} w = w :=
    localized hw (memLp_indicator_one hm) fun _ hx => indicator_of_mem hx _
  rw [eq] at he
  rw [show A S s h t v = u from rfl, he]
  refine (norm_inner_le_norm ..).trans ?_
  est [hi v hv, norm_syn s h 0 v, hε, ht]

end Transport

/-- For a linked pair, any such test must leave room for the terminal
reading. Otherwise a neighborhood gives a vanishing block by `near`. -/
lemma edge [TopologicalSpace Y]
    (hh : Tendsto h l (𝓝[>] 0)) (pos : ∀ᶠ i in l, 0 ≤ τ i)
    {lt : Filter ℝ} (ht : Tendsto τ l lt)
    {r : Z → Y} (hr : IsEmbedding r)
    {e : ℝ → Z → Y} {z y}
    (hk : Linked l (fun _ => r) (fun i => e (τ i)) (fun i => A S s (h i) (τ i)) (r z) y) :
    Edge S s lt e z y := by
  rintro target ⟨b, hb, h0, hend⟩
  obtain ⟨D, hd, hnear⟩ := near hb s
    (mem_interior_iff_mem_nhds.mp (h0 (mem_singleton z)))
  rw [hr.isInducing.nhds_eq_comap] at hd
  obtain ⟨W, hW, hD⟩ := mem_comap.mp hd
  refine ⟨comap Prod.fst lt ⊓ comap _ (𝓝 y) ⊓ 𝓟 {p | p.2 ∈ target p.1},
    inf_principal_neBot_iff.mpr ?_, tendsto_iff_comap.mpr (inf_le_left.trans inf_le_left),
    tendsto_iff_comap.mpr (inf_le_left.trans inf_le_right), le_principal_iff.mp inf_le_right⟩
  rintro R hR
  obtain ⟨_, ⟨I, hI, hI'⟩, _, ⟨V, hV, hV'⟩, hR⟩ := mem_inf_iff.mp hR
  by_contra hn
  refine hk W hW V hV fun ε hε => ?_
  filter_upwards [hh.eventually (hnear ε hε), pos, ht.eventually hend, ht.eventually hI]
    with i hi hp ht hI v w hv hw
  refine hi _ hp ht.1 v w (hv.mono hD) (hw.mono ?_)
  subst R
  intro q hq
  exact not_ne_iff.mp fun hne => hn ⟨(τ i, q), ⟨hI' hI, hV' hq⟩, ht.2 q hne⟩

/-! ## Energy relation

A localized conservation identity compares two matrix elements of the
contraction with multipliers on the left and right (the numerator and
denominator energy symbols). We want to conclude that the asymptotic
linked pairs have matching energy symbols. It would not do just to shrink
neighborhoods, if the block norm might be much smaller than their widths.
Instead we use a contraction argument: if conservation fails for the two
central values, take fixed neighborhoods on which variation is small.
Bound the block norm by half itself (up to a vanishing error).
-/

open Kinetic

lemma tolerance (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ δ * (a + 1) ≤ ε / 2 ∧ δ * b ≤ ε / 2 := by
  have h (c : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * c ≤ ε / 2 :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const c)).eventually
      (ge_mem_nhds (by simpa using half_pos hε))
  obtain ⟨δ, hδ, ha, hb⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT one_pos)).and ((h (a + 1)).and (h b))).exists
  exact ⟨δ, hδ.1, hδ.2, ha, hb⟩

/-- Matrix element estimate, also used with bounds only on local blocks. -/
lemma perturb {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {a b ε δ m V W : ℝ} (hm : 0 ≤ m) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hd : δ ≤ 1 ∧ δ * (a + 1) ≤ ε / 2 ∧ δ * b ≤ ε / 2) (hp : 0 < δ)
    {L : X →L[ℂ] X} {v v' w w' : X}
    (hv : ‖v‖ ≤ a * V) (hw : ‖w‖ ≤ b * W)
    (hv' : ‖v' - v‖ ≤ δ * V) (hw' : ‖w' - w‖ ≤ δ * W)
    (hl : ‖⟪w, L (v' - v)⟫_ℂ‖ ≤ m * (‖v' - v‖ * ‖w‖))
    (hr : ‖⟪w' - w, L v'⟫_ℂ‖ ≤ m * (‖v'‖ * ‖w' - w‖)) :
    ‖⟪w', L v'⟫_ℂ - ⟪w, L v⟫_ℂ‖ ≤ ε * m * (V * W) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ w (L v')) _).trans ?_
  rw [← inner_sub_left, ← inner_sub_right, ← map_sub]
  have hb : ‖v'‖ ≤ (a + 1) * V := by est [hv, hv', hd.1, hV]
  have h1 : ‖v' - v‖ * ‖w‖ ≤ ε / 2 * (V * W) := by est [hv', hw, hd.2.2, hV, hW, hp]
  have h2 : ‖v'‖ * ‖w' - w‖ ≤ ε / 2 * (V * W) := by est [hb, hw', hd.2.1, hV, hW, hp]
  est [hl, hr, hm, h1, h2]

section Local

def patch (k : K E) (f : C(K E, ℝ)) (δ : ℝ) :=
  {x | ‖(f x : ℂ) - (f k : ℂ)‖ ≤ δ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma patch_mem (k : K E) (f : C(K E, ℝ)) {δ : ℝ} (hd : 0 < δ) :
    patch k f δ ∈ 𝓝 k :=
  ((Complex.continuous_ofReal.comp f.continuous).sub
    (continuous_const (y := (f k : ℂ)))).norm.continuousAt (ge_mem_nhds (by simp [hd]))

lemma patch_est {k : K E} {f : C(K E, ℝ)} {δ r : ℝ} {v : Wave (Z)}
    {O : Set (K E)} (ho : O ⊆ patch k f δ)
    (hv : On (K.scaleEmb r ⁻¹' O) v) :
    On (K.scaleEmb r ⁻¹' O) ((f k : ℂ) • v) ∧
    On (K.scaleEmb r ⁻¹' O) (smbl r f v - (f k : ℂ) • v) ∧
    ‖smbl r f v - (f k : ℂ) • v‖ ≤ δ * ‖v‖ := by
  have hm := smbl_mem r f
  rw [smbl, ← mult_const, ← mult_sub hm (memLp_top_const _)]
  exact ⟨hv.mult_on (memLp_top_const _), hv.mult_on (hm.sub (memLp_top_const _)),
    hv.norm_mult_le (hm.sub (memLp_top_const _)) (fun _ hx => ho hx)⟩

def Bound (O V : Set (K E)) (r : ℝ) (L : Wave (Z) →L[ℂ] Wave (Z)) (m : ℝ) : Prop :=
  ∀ v w : Wave (Z), On (K.scaleEmb 1 ⁻¹' O) v → On (K.scaleEmb r ⁻¹' V) w →
    ‖⟪w, L v⟫_ℂ‖ ≤ m * (‖v‖ * ‖w‖)

lemma around (x y : K E) (f g : C(K E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ O ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ {X Y}, X ⊆ O → Y ⊆ V → ∀ {r L m}, 0 ≤ m →
    Bound X Y r L m → ∀ {v w}, On (K.scaleEmb 1 ⁻¹' X) v → On (K.scaleEmb r ⁻¹' Y) w →
      ‖⟪smbl r g w, L (smbl 1 f v)⟫_ℂ - (↑(g y * f x) : ℂ) * ⟪w, L v⟫_ℂ‖ ≤
        ε * m * (‖v‖ * ‖w‖) := by
  obtain ⟨δ, hδ, hd⟩ := tolerance ‖(f x : ℂ)‖ ‖(g y : ℂ)‖ hε
  refine ⟨_, patch_mem x f hδ, _, patch_mem y g hδ,
    fun {X Y} hX hY r L m hm h v w hv hw => ?_⟩
  obtain ⟨_, hv', hv0⟩ := patch_est hX hv
  obtain ⟨hc, hw', hw0⟩ := patch_est hY hw
  have e := perturb hm (norm_nonneg v) (norm_nonneg w) hd hδ
    (norm_smul ..).le (norm_smul ..).le hv0 hw0
    (h _ _ hv' hc) (h _ _ (hv.mult_on (smbl_mem _ _)) hw')
  rwa [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul] at e

lemma halve {a b z : ℂ} {c d m N : ℝ} (hne : c ≠ d)
    (ha : ‖a - c * z‖ ≤ (|c - d| / 6) * m * N)
    (hb : ‖b - d * z‖ ≤ (|c - d| / 6) * m * N)
    (hab : ‖a - b‖ ≤ (|c - d| / 6) * m * N) :
    ‖z‖ ≤ (m / 2) * N := by
  have hs := norm_sub_le_norm_sub_add_norm_sub (c * z) a (d * z)
  rw [norm_sub_rev _ a, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hs
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  est [ha, hb, hab, hs, hpos, norm_sub_le_norm_sub_add_norm_sub a b (d * z)]

lemma match_center {r : ι → ℝ} {L : ι → Wave (Z) →L[ℂ] Wave (Z)}
    (hc : ∀ i v, ‖L i v‖ ≤ ‖v‖) {x y : K E}
    (hk : Linked l (fun _ => K.scaleEmb 1) (fun i => K.scaleEmb (r i)) L x y)
    (f g f' g' : C(K E, ℝ))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ v w,
      ‖⟪smbl (r i) g w, L i (smbl 1 f v)⟫_ℂ -
        ⟪smbl (r i) g' w, L i (smbl 1 f' v)⟫_ℂ‖ ≤ ε * (‖v‖ * ‖w‖)) :
    g y * f x = g' y * f' x := by
  by_contra ne
  have hp : 0 < |g y * f x - g' y * f' x| / 6 :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) (by norm_num)
  obtain ⟨O, hO, V, hV, h⟩ := around x y f g hp
  obtain ⟨O', hO', V', hV', h'⟩ := around x y f' g' hp
  refine hk _ (inter_mem hO hO') _ (inter_mem hV hV') fun ε hε => ?_
  have step (n : ℕ) : ∀ᶠ i in l, Bound (O ∩ O') (V ∩ V') (r i) (L i) ((1 / 2) ^ n) := by
    induction n with
    | zero =>
      exact .of_forall fun i v w _ _ => by est [hc i v, norm_inner_le_norm (𝕜 := ℂ) w (L i v)]
    | succ n ih =>
      rw [pow_succ, mul_one_div]
      have hm : 0 < (1 / 2 : ℝ) ^ n := by positivity
      filter_upwards [ih, he _ (mul_pos hp hm)] with i hb he v w hv hw
      exact halve ne (h inter_subset_left inter_subset_left hm.le hb hv hw)
        (h' inter_subset_right inter_subset_right hm.le hb hv hw) (he v w)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  exact (step n).mono fun i h v w hv hw => (h _ _ hv hw).trans
    (mul_le_mul_of_nonneg_right hn.le (by positivity))

end Local

/-- Moving a matrix element to the graph lifts. -/
lemma move {r : ι → ℝ} {f g : C(K E, ℝ)}
    {D N : ι → Wave (Z) →L[ℂ] Wave E}
    (hD : Tendsto (fun i => D i - dag (T s (h i) 0) ∘L smbl 1 f) l (𝓝 0))
    (hN : Tendsto (fun i => N i - dag (T s (h i) (τ i)) ∘L smbl (r i) g) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ v w, ‖⟪N i w, U S s (h i) (τ i) (D i v)⟫_ℂ -
      ⟪smbl (r i) g w, A S s (h i) (τ i) (smbl 1 f v)⟫_ℂ‖ ≤ ε * (‖v‖ * ‖w‖) := by
  obtain ⟨δ, hδ, hd⟩ := tolerance ‖f‖ ‖g‖ hε
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hD).eventually (ge_mem_nhds hδ),
    (tendsto_zero_iff_norm_tendsto_zero.mp hN).eventually (ge_mem_nhds hδ)] with i hD hN v w
  let L := (U S s (h i) (τ i)).toLinearIsometry.toContinuousLinearMap
  have hb x y : ‖⟪y, L x⟫_ℂ‖ ≤ 1 * (‖x‖ * ‖y‖) :=
    (norm_inner_le_norm ..).trans (by
      have : ‖L x‖ = ‖x‖ := (U S s (h i) (τ i)).norm_map x
      rw [this, one_mul, mul_comm])
  rw [apply, ← ContinuousLinearMap.adjoint_inner_left (T s (h i) (τ i)), ← mul_one ε]
  refine perturb (L := L) zero_le_one (norm_nonneg v) (norm_nonneg w) hd hδ
    ?_ ?_ ?_ ?_ (hb _ _) (hb _ _)
  · exact (norm_syn ..).trans ((smbl ..).le_of_opNorm_le (smbl_norm ..) _)
  · exact (norm_syn ..).trans ((smbl ..).le_of_opNorm_le (smbl_norm ..) _)
  · exact ContinuousLinearMap.le_of_opNorm_le _ hD v
  · exact ContinuousLinearMap.le_of_opNorm_le _ hN w

lemma energy
    (hh : Tendsto h l (𝓝[>] 0)) (ht : Tendsto τ l atTop) {z k}
    (hk : Linked l (fun _ => K.emb) (fun i => K.scaleEmb (1 + τ i))
      (fun i => A S s (h i) (τ i)) (K.emb z) k) :
    Matches S s z k := by
  rcases z with ⟨x, p⟩
  rcases k with ⟨y, q⟩
  rintro (hx : x ∈ S.reg) ⟨y', hy, ey⟩
  change y = _ at ey
  subst y
  let r := fun i => 1 + τ i
  have hr : Tendsto r l atTop := tendsto_atTop_add_const_left _ _ ht
  have hs := Compare.suitable (E := E) s hh (hr.eventually (eventually_ge_atTop 1))
    (ht.eventually (eventually_ge_atTop 0)) 1 (.of_forall fun _ => by rw [one_mul])
  have hh' := hh.mono_right nhdsWithin_le_nhds
  obtain ⟨inL⟩ := exists_lift hx hh' (start s hh) (.inl ⟨rfl, rfl⟩)
  obtain ⟨outL⟩ := exists_lift hy hh' hs (.inr ⟨hr, rfl⟩)
  have eq : (fun _ : ι => @K.emb E) = fun _ => K.scaleEmb 1 := by
    funext i z; simp [K.scaleEmb]
  rw [eq] at hk
  have balance : outL.N (y', q) * inL.D (K.emb (x, p)) =
      outL.D (y', q) * inL.N (K.emb (x, p)) := by
    refine match_center (fun i => norm_A S s (h i) (τ i)) hk _ _ _ _ (fun ε hε => ?_)
    filter_upwards [move (S := S) (s := s) (h := h) (τ := τ) inL.approxD outL.approxN (half_pos hε),
      move (S := S) (s := s) (h := h) (τ := τ) inL.approxN outL.approxD (half_pos hε),
      inL.graph, outL.graph, hh.eventually self_mem_nhdsWithin] with i h1 h2 h3 h4 hp v w
    have e : ⟪outL.g i w, U S s (h i) (τ i) (inL.u i v)⟫_ℂ =
        ⟪outL.u i w, U S s (h i) (τ i) (inL.g i v)⟫_ℂ :=
      ((S.wellPosed hp).selfAdjoint.iff_adjoint _ _).mp
        ((S.wellPosed hp).isEvolution.comm (h3 v) _) _ _ (h4 w)
    specialize h1 v w
    rw [e, norm_sub_rev] at h1
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add h1 (h2 v w)).trans_eq (by rw [← add_mul, add_halves]))
  rw [inL.N_eq, inL.D_at] at balance
  have pos (u : E) : 0 < weight u := by unfold weight; positivity
  cases q with
  | infty =>
    rw [outL.N_infty, outL.D_infty, zero_mul, one_mul] at balance
    exact ((pos p).ne' balance).elim
  | coe q =>
    change outL.N (K.emb (y', q)) * _ = outL.D (K.emb (y', q)) * _ at balance
    rw [outL.N_eq, outL.D_at, Pi.zero_apply, sub_zero] at balance
    refine ⟨_, signed_coe s q, ?_⟩
    rw [show ‖s.time 1 • q‖ = ‖q‖ by cases s <;> simp]
    dsimp only
    est [balance, pos p, pos q]

end Bridge

open Bridge

/-- Coupling for finite times along edges; allows enriching the reading
(encapsulated as an embedding `r` that refines `K.emb`). -/
public theorem System.finiteBridge (S : System E)
    {Y : Type} [UniformSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {r : E × E → Y} (hr : UniformContinuous r)
    {k : Y → K E} (hk : Continuous k) (he : ∀ z, k (r z) = K.emb z)
    {ι : Type} {l : Filter ι} [l.NeBot]
    {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
    (hi : Initial l h ψ μ) (s : Side)
    {τ : ι → ℝ} {t : ℝ} (ht : Tendsto τ l (𝓝[Ici 0] t))
    {Λ : ProbabilityMeasure Y}
    (hΛ : Tendsto (fun i => (husimi (h i) (S.evolve (h i) (s.time (τ i)) (ψ i))).map
      r) l (𝓝 Λ)) :
    ∃ p : ProbabilityMeasure ((E × E) × Y),
      p.toMeasure.map Prod.fst = μ.toMeasure ∧ p.toMeasure.map Prod.snd = Λ.toMeasure ∧
      (∀ᵐ q ∂p.toMeasure, Edge S s (𝓝[Ici 0] t) (fun _ => r) q.1 q.2) := by
  have emb := IsEmbedding.of_comp hr.continuous hk
    ((show k ∘ r = K.emb by exact funext he).symm ▸ K.isOpenEmbedding_emb.isEmbedding)
  have pos := ht.eventually self_mem_nhdsWithin
  have bnd := (ht.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds (lt_add_one _))
  have c := Compare.replace_uc (a := fun _ => 1) (Λ := Λ)
    (ψ := fun i => S.evolve (h i) (s.time (τ i)) (ψ i))
    s hi.small (.of_forall fun _ => le_rfl) pos (1 + (t + 1))
    (bnd.mono fun _ h => by rw [mul_one]; exact add_le_add le_rfl h) r hr
  simp only [scale_one] at c
  obtain ⟨p, hp, hq, hl⟩ := couple_linked hi hr emb.injective
    (fun _ => hr.continuous.measurable) (c.mp hΛ)
  exact ⟨p, hp, hq, hl.mono fun _ h => edge (e := fun _ => r) hi.small pos ht emb h⟩

/-- Coupling for long times along edges, also matching energy. -/
public theorem System.longBridge (S : System E)
    {ι : Type} {l : Filter ι} [l.NeBot]
    {h : ι → ℝ} {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
    (hi : Initial l h ψ μ) (s : Side) {τ : ι → ℝ} (ht : Tendsto τ l atTop)
    {Λ : ProbabilityMeasure (K E)}
    (hΛ : Tendsto (fun i => S.scaled (h i) (ψ i) s (τ i)) l (𝓝 Λ)) :
    ∃ p : ProbabilityMeasure ((E × E) × K E),
      p.toMeasure.map Prod.fst = μ.toMeasure ∧ p.toMeasure.map Prod.snd = Λ.toMeasure ∧
      (∀ᵐ q ∂p.toMeasure, LongEdge S s q.1 q.2 ∧ Matches S s q.1 q.2) := by
  have pos := ht.eventually (eventually_ge_atTop 0)
  have c := (Compare.scaled_replace (ψ := fun i => S.evolve (h i) (s.time (τ i)) (ψ i))
    (Λ := Λ) s hi.small pos).mp hΛ
  have emb := K.isOpenEmbedding_emb (E := E)
  obtain ⟨p, hp, hq, hl⟩ := couple_linked hi K.uniformContinuous_emb emb.injective
    (fun i => (K.continuous_scaleEmb (1 + τ i)).measurable) (S := S) (s := s) (τ := τ) c
  refine ⟨p, hp, hq, hl.mono fun _ hk => ⟨?_, Bridge.energy hi.small ht hk⟩⟩
  exact edge (e := fun t => K.scaleEmb (1 + t)) hi.small pos ht emb.isEmbedding hk

end OAI.MathematicalPhysics.NewtonianGravity.Five
