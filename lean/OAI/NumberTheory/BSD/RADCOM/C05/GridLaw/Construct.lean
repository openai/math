module

public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Monotone
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Probability on point ultrafilters

We first obtain a regular Borel probability on the compact space of
ultrafilters. The argument via Riesz–Markov for arbitrary compact
Hausdorff spaces is similar to Mathlib's Prokhorov theorem; here we
retain regularity. On the support every L¹-infinitesimal observation
has pointwise zero ultralimit.
-/

noncomputable section
open Filter MeasureTheory OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM.C05.GridLaw

variable {X : Type} {l : Ultrafilter ℕ} {D : ℕ → Deck}

theorem exists_real_lim {α : Type} (u : Ultrafilter α) {f : α → ℝ}
    (hb : ∃ B, ∀ᶠ a in (u : Filter α), |f a| ≤ B) :
    ∃ r, Tendsto f u (𝓝 r) := by
  obtain ⟨B,h⟩ := hb
  obtain ⟨r,_,hr⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds'
    (u.map f) (show f ⁻¹' Icc (-B) B ∈ (u : Filter α) from h.mono fun _ ↦ abs_le.mp)
  exact ⟨r,hr⟩

section

variable [TopologicalSpace X] [MeasurableSpace X]


theorem regular_limit [CompactSpace X] [T2Space X] [BorelSpace X]
    (l : Ultrafilter ℕ) (r : (i : ℕ) → (D i).α → X) :
    ∃ μ : Measure X, μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∀ f : X → ℝ, Continuous f →
        Tendsto (fun i ↦ (D i).avg (f ∘ r i)) l (𝓝 (∫ x, f x ∂μ)) := by
  have lim (f : CompactlySupportedContinuousMap X ℝ) : ∃ c,
      Tendsto (fun i ↦ (D i).avg (f ∘ r i)) l (𝓝 c) := by
    let F := f.toBoundedContinuousFunction
    refine exists_real_lim l ⟨‖F‖, ?_⟩
    filter_upwards with i
    exact ((D i).abs_avg _).trans (((D i).avg_le
      (g := fun _ ↦ ‖F‖) (fun a ↦ F.norm_coe_le_norm (r i a))).trans_eq ((D i).avg_const _))
  choose A h using lim
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ := {
    toFun := A
    map_add' f g := tendsto_nhds_unique (h _) <| ((h f).add (h g)).congr
      (fun i ↦ ((D i).avg_add _ _).symm)
    map_smul' c f := tendsto_nhds_unique (h _) <| ((h f).const_mul c).congr
      (fun i ↦ ((D i).avg_const_mul _ _).symm)
    monotone' f g hfg := le_of_tendsto_of_tendsto' (h f) (h g)
      (fun i ↦ (D i).avg_le fun a ↦ hfg (r i a))
  }
  let μ := RealRMK.rieszMeasure Λ
  have test (f : X → ℝ) (hf : Continuous f) :
      Tendsto (fun i ↦ (D i).avg (f ∘ r i)) l (𝓝 (∫ x, f x ∂μ)) := by
    let F : CompactlySupportedContinuousMap X ℝ := ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace _⟩
    rw [show (∫ x, f x ∂μ) = Λ F from RealRMK.integral_rieszMeasure Λ F]
    exact h F
  refine ⟨μ, inferInstance, ⟨?_⟩, test⟩
  have h1 := test (fun _ ↦ 1) continuous_const
  simp only [Function.comp_def, Deck.avg_const, integral_const, smul_eq_mul, mul_one] at h1
  have e : μ.real univ = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [← ofReal_measureReal (μ := μ), e, ENNReal.ofReal_one]

theorem support_ae (μ : Measure X) [μ.Regular] : μ.support ∈ ae μ := by
  rw [mem_ae_iff]
  by_contra h
  obtain ⟨K,hK,hc,hpos⟩ := Measure.isOpen_compl_support.exists_lt_isCompact (pos_iff_ne_zero.mpr h)
  apply hpos.ne'
  rw [← compl_mem_ae_iff]
  apply hc.isLindelof.compl_mem_sets_of_nhdsWithin
  intro x hx
  obtain ⟨U,hU,e⟩ := Measure.notMem_support_iff_exists.mp (hK hx)
  exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, compl_mem_ae_iff.mpr e⟩

end

abbrev Draw (D : ℕ → Deck) := (i : ℕ) × (D i).α
abbrev Stone (D : ℕ → Deck) := Ultrafilter (Draw D)
local instance : MeasurableSpace (Stone D) := borel _
local instance : BorelSpace (Stone D) := ⟨rfl⟩

def evalDraw (f : View D) (x : Draw D) := f x.1 x.2
def obs (f : View D) (x : Stone D) := limUnder x (evalDraw f)

def bounded (f : View D) := ∃ B : ℝ, ∀ i a, |f i a| ≤ B

variable {f : View D}

theorem tendsto_obs (x : Stone D)
    (h : ∃ B : ℝ, ∀ᶠ d in (x : Filter (Draw D)), |evalDraw f d| ≤ B) :
    Tendsto (evalDraw f) x (𝓝 (obs f x)) := by
  obtain ⟨_,h⟩ := exists_real_lim x h
  rwa [obs,h.limUnder_eq]

theorem bounded.tendsto (h : bounded f) (x : Stone D) :
    Tendsto (evalDraw f) x (𝓝 (obs f x)) :=
  tendsto_obs x (h.imp fun _ h ↦ Eventually.of_forall fun _ ↦ h _ _)

theorem bounded.continuous (h : bounded f) : Continuous (obs f) := by
  obtain ⟨B,hB⟩ := id h
  let g (d : Draw D) : Icc (-B) B := ⟨evalDraw f d, abs_le.mp (hB _ _)⟩
  refine (continuous_ultrafilter_extend g).subtype_val.congr fun x ↦ ?_
  have hg : Tendsto g x (𝓝 (Ultrafilter.extend g x)) := ultrafilter_extend_eq_iff.mp rfl
  exact tendsto_nhds_unique ((continuous_subtype_val.tendsto _).comp hg) (h.tendsto x)

theorem bounded.int (h : bounded f) (μ : Measure (Stone D)) [IsFiniteMeasure μ] :
    Integrable (obs f) μ :=
  h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem obs_pure (d : Draw D) : obs f (pure d) = evalDraw f d := by
  have : Tendsto (evalDraw f) (pure d) (𝓝 (evalDraw f d)) := tendsto_pure_nhds _ _
  exact this.limUnder_eq

structure Model (l : Ultrafilter ℕ) (D : ℕ → Deck) where
  μ : Measure (Stone D)
  [prob : IsProbabilityMeasure μ]
  [reg : μ.Regular]
  avg {f : View D} : bounded f →
    Tendsto (fun i ↦ (D i).avg (f i)) l (𝓝 (∫ x, obs f x ∂μ))

attribute [instance] Model.prob Model.reg

namespace Model

variable (M : Model l D)

theorem exists_model (l : Ultrafilter ℕ) (D : ℕ → Deck) : Nonempty (Model l D) := by
  obtain ⟨μ,r,p,h⟩ := regular_limit (D := D) l (fun i a ↦ (pure ⟨i,a⟩ : Stone D))
  refine ⟨⟨μ, fun {f} b ↦ ?_⟩⟩
  simpa only [Function.comp_def, obs_pure, evalDraw] using h _ b.continuous

theorem infinitesimal {x : Stone D} (hx : x ∈ M.μ.support)
    (h : Tendsto (fun i ↦ (D i).avg (fun a ↦ |f i a|)) l (𝓝 0)) :
    Tendsto (evalDraw f) x (𝓝 0) := by
  let g i a := min 1 |f i a|
  have hn i a : 0 ≤ g i a := by unfold g; positivity
  have b : bounded g := ⟨1,fun i a ↦ (abs_of_nonneg (hn i a)).le.trans (min_le_left ..)⟩
  have e : ∫ x, obs g x ∂M.μ = 0 :=
    tendsto_nhds_unique (M.avg b) <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds h (fun i ↦ (D i).avg_nonneg (hn i))
      (fun i ↦ (D i).avg_le (fun _ ↦ min_le_right ..))
  have ez := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ ge_of_tendsto' (b.tendsto x) (fun d ↦ hn d.1 d.2)) (b.int M.μ)).mp e
  have ex : obs g x = 0 := Measure.support_subset_of_isClosed
    (isClosed_eq b.continuous continuous_const) ez hx
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [(b.tendsto x).eventually (gt_mem_nhds (show obs g x < min 1 ε by
    rw [ex]; positivity))] with d hd
  rw [Real.dist_eq, sub_zero]
  rcases min_lt_iff.mp hd with h'|h'
  · exact (lt_irrefl _ (h'.trans_le (min_le_left ..))).elim
  exact h'.trans_le (min_le_right ..)

theorem index {x : Stone D} (hx : x ∈ M.μ.support) :
    Tendsto Sigma.fst (x : Filter (Draw D)) (l : Filter ℕ) := by
  classical
  intro s hs
  let f : View D := fun i _ ↦ if i ∈ s then 0 else 1
  have h : Tendsto (evalDraw f) x (𝓝 0) := by
    apply M.infinitesimal hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs] with i hi
    simp [f,hi]
  rw [mem_map]
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with d hd
  simpa [evalDraw,f,apply_ite (· < (1 : ℝ))] using hd

theorem finite_ae {B : ℝ}
    (h : ∀ᶠ i in (l : Filter ℕ), (D i).avg (fun a ↦ |f i a|) ≤ B) :
    ∃ F, Integrable F M.μ ∧ ∀ᵐ x ∂M.μ,
      ∀ᶠ d in (x : Filter (Draw D)), |evalDraw f d| ≤ F x := by
  let g (n : ℕ) i a := min (n : ℝ) |f i a|
  have hn n i a : 0 ≤ g n i a := by unfold g; positivity
  have b n : bounded (g n) :=
    ⟨n,fun i a ↦ (abs_of_nonneg (hn n i a)).le.trans (min_le_left ..)⟩
  obtain ⟨F,hi,_,ha⟩ := integrable_majorant (fun n ↦ obs (g n))
    (fun n x ↦ ge_of_tendsto' ((b n).tendsto x) (fun _ ↦ hn ..))
    (fun n m h x ↦ le_of_tendsto_of_tendsto' ((b n).tendsto x) ((b m).tendsto x)
      (fun _ ↦ min_le_min (Nat.cast_le.mpr h) le_rfl))
    (fun n ↦ (b n).int M.μ)
    (fun n ↦ le_of_tendsto (M.avg (b n)) (h.mono fun i h ↦
      le_trans ((D i).avg_le fun _ ↦ min_le_right ..) h))
  refine ⟨_,hi.add (integrable_const 1),?_⟩
  filter_upwards [ha] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (F x + 1)
  filter_upwards [((b n).tendsto x).eventually (gt_mem_nhds
    ((hx n).trans_lt (lt_add_one _)))] with d hd
  exact ((min_lt_iff.mp hd).resolve_left hn.asymm).le

end Model

structure Points (M : Model l D) where
  u : Stone D → Stone D
  meas : Measurable u
  ae : ∀ᵐ x ∂M.μ, u x = x
  support x : u x ∈ M.μ.support

namespace Points

variable {M : Model l D} {P : Points M} {g : View D}

structure Good (P : Points M) (f : View D) : Prop where
  finite x : ∃ B : ℝ, ∀ᶠ d in (P.u x : Filter (Draw D)), |evalDraw f d| ≤ B
  tail ε : 0 < ε → ∃ R : ℝ, ∀ᶠ i in (l : Filter ℕ),
    (D i).avg (fun a ↦ max (|f i a| - R) 0) ≤ ε

theorem Good.tendsto (h : P.Good f) (x) :
    Tendsto (evalDraw f) (P.u x) (𝓝 (obs f (P.u x))) :=
  tendsto_obs _ (h.finite x)

theorem Good.add (h : P.Good f) (h' : P.Good g) :
    P.Good (fun i a ↦ f i a + g i a) where
  finite x := by
    obtain ⟨B,h⟩ := h.finite x
    obtain ⟨C,h'⟩ := h'.finite x
    use B + C
    filter_upwards [h,h'] with d h h' using (abs_add_le ..).trans (add_le_add h h')
  tail ε he := by
    obtain ⟨R,h⟩ := h.tail _ (half_pos he)
    obtain ⟨S,h'⟩ := h'.tail _ (half_pos he)
    use R + S
    filter_upwards [h,h'] with i h h'
    refine le_trans ?_ ((add_le_add h h').trans_eq (add_halves ε))
    rw [← Deck.avg_add]
    exact (D i).avg_le fun a ↦ by grind [abs_add_le (f i a) (g i a)]

theorem Good.mono (h : P.Good g)
    (h' : ∀ᶠ i in (l : Filter ℕ), ∀ a, |f i a| ≤ |g i a|) :
    P.Good f where
  finite x := by
    obtain ⟨B,h⟩ := h.finite x
    use B
    filter_upwards [h,(M.index (P.support x)).eventually h'] with d h h' using (h' d.2).trans h
  tail ε he := by
    obtain ⟨R,h⟩ := h.tail ε he
    use R
    filter_upwards [h,h'] with i h h'
    exact le_trans ((D i).avg_le fun a ↦ max_le_max (sub_le_sub (h' a) le_rfl) le_rfl) h

def clip (n : ℕ) (t : ℝ) := max (-(n : ℝ)) (min n t)

theorem clip_lim (t : ℝ) : Tendsto (fun n ↦ clip n t) atTop (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |t|)] with n hn
  obtain ⟨h,h'⟩ := abs_le.mp hn
  rw [clip, min_eq_right h', max_eq_right h]

theorem Good.properties (h : P.Good f) :
    Measurable (obs f ∘ P.u) ∧ Integrable (obs f ∘ P.u) M.μ ∧
      Tendsto (fun i ↦ (D i).avg (f i)) l (𝓝 (avg M.μ (obs f ∘ P.u))) := by
  let g (n : ℕ) i a := clip n (f i a)
  let F := obs f ∘ P.u
  let G n := clip n ∘ F
  have b n : bounded (g n) := by
    use n; intro i a; unfold g clip
    exact abs_le.mpr ⟨le_max_left .., max_le (by simp) (min_le_left ..)⟩
  have eq n : obs (g n) ∘ P.u = G n := by
    funext x
    exact tendsto_nhds_unique ((b n).tendsto _) <|
      tendsto_const_nhds.max (tendsto_const_nhds.min (h.tendsto x))
  have mg n : Measurable (G n) := eq n ▸ (b n).continuous.measurable.comp P.meas
  have lim x : Tendsto (fun n ↦ G n x) atTop (𝓝 (F x)) := clip_lim _
  have mf := measurable_of_tendsto_metrizable mg (tendsto_pi_nhds.mpr lim)
  have hi : Integrable F M.μ := by
    obtain ⟨R,hR⟩ := h.tail 1 one_pos
    obtain ⟨B,hi,hb⟩ := M.finite_ae (f := f) (B := 1 + R) (hR.mono fun i h ↦ by
      rw [← sub_le_iff_le_add, ← (D i).avg_const R, ← Deck.avg_sub]
      exact le_trans ((D i).avg_le fun _ ↦ le_max_left ..) h)
    apply hi.mono' mf.aestronglyMeasurable
    filter_upwards [P.ae,hb] with x hx hb
    exact le_of_tendsto (h.tendsto x).abs (by rw [hx]; exact hb)
  refine ⟨mf,hi,?_⟩
  rw [avg_eq hi]
  have dc := tendsto_integral_of_dominated_convergence _
    (fun n ↦ (mg n).aestronglyMeasurable) hi.abs (by
      intro n
      filter_upwards with x
      change |clip n (F x)| ≤ |F x|
      unfold clip
      grind [abs_eq_max_neg, Nat.cast_nonneg (α := ℝ) n])
    (Eventually.of_forall lim)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨R,hR⟩ := h.tail _ he'
  obtain ⟨n,hn,dc⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop R)).and (Metric.tendsto_nhds.mp dc _ he')).exists
  have hg := M.avg (b n)
  rw [show ∫ x, obs (g n) x ∂M.μ = ∫ x, G n x ∂M.μ from integral_congr_ae (by
    rw [← eq]; filter_upwards [P.ae] with x hx; rw [Function.comp_apply,hx])] at hg
  filter_upwards [hR,Metric.tendsto_nhds.mp hg _ he'] with i hR hg
  refine (dist_triangle4 _ ((D i).avg (g n i)) (∫ x, G n x ∂M.μ) _).trans_lt ?_
  nth_rw 1 [← add_thirds ε]
  refine add_lt_add (add_lt_add_of_le_of_lt ?_ hg) dc
  rw [Real.dist_eq, ← Deck.avg_sub]
  refine ((D i).abs_avg _).trans (le_trans ((D i).avg_le fun a ↦ ?_) hR)
  unfold g clip
  grind [abs_eq_max_neg]

noncomputable def cloud (P : Points M) (e : Draw D ≃ ℕ) : Cloud l D where
  Ω := Stone D
  μ := M.μ
  index k := (e.symm k).1
  draw k := (e.symm k).2
  u x := (P.u x).map e
  index_tendsto x := by
    simpa only [Ultrafilter.coe_map, tendsto_map'_iff, Function.comp_def, Equiv.symm_apply_apply]
      using M.index (P.support x)
  Good := P.Good
  lim f := obs f ∘ P.u
  good_const c := ⟨fun _ ↦ ⟨|c|, Eventually.of_forall (fun _ ↦ le_rfl)⟩, fun ε he ↦ by
    use |c|
    filter_upwards with i
    simpa using he.le⟩
  good_add := Good.add
  good_mono := Good.mono
  tends {f} h x := by
    change Tendsto (fun k => evalDraw f (e.symm k)) _ _
    simpa only [Ultrafilter.coe_map, tendsto_map'_iff, Function.comp_def, Equiv.symm_apply_apply]
      using h.tendsto x
  measurable h := h.properties.1
  integrable h := h.properties.2.1
  tends_avg h := h.properties.2.2
  infinitesimal f h := by
    have hx x := M.infinitesimal (P.support x) h
    refine ⟨⟨fun x ↦ ⟨1, ?_⟩, fun ε he ↦ ⟨0, ?_⟩⟩, fun x ↦ (hx x).limUnder_eq⟩
    · exact (hx x).abs.eventually (ge_mem_nhds (by simp))
    · simpa using h.eventually (ge_mem_nhds he)

theorem exists_points (M : Model l D) (Q : Stone D → Prop) (h : ∀ᵐ x ∂M.μ, Q x) :
    ∃ P : Points M, ∀ x, Q (P.u x) := by
  classical
  obtain ⟨s,hs,ms,h0⟩ := exists_measurable_superset_of_null
    (mem_ae_iff.mp (h.and (show ∀ᵐ x ∂M.μ, x ∈ M.μ.support from support_ae M.μ)))
  have hae : ∀ᵐ x ∂M.μ, x ∉ s := compl_mem_ae_iff.mpr h0
  obtain ⟨x₀,hx₀⟩ := hae.exists
  let u x := if x ∈ s then x₀ else x
  have hu x : Q (u x) ∧ u x ∈ M.μ.support := by
    have hx : u x ∉ s := by unfold u; split <;> assumption
    exact of_not_not (mt (@hs (u x)) hx)
  exact ⟨⟨u, measurable_const.ite ms measurable_id,
    hae.mono fun _ hx ↦ ite_eq_right hx, fun x ↦ (hu x).2⟩, fun x ↦ (hu x).1⟩

end Points

theorem draw_equiv (D : ℕ → Deck) : Nonempty (Draw D ≃ ℕ) := by
  have : Infinite (Draw D) := Infinite.of_surjective Sigma.fst fun i ↦ by
    have : Nonempty (D i).α := by
      by_contra! hh
      simpa using (D i).sum
    exact ⟨⟨i, this.some⟩, rfl⟩
  let := Encodable.ofCountable (Draw D)
  let := Denumerable.ofEncodableOfInfinite (Draw D)
  exact ⟨Denumerable.eqv _⟩

public theorem exists_cloud (z : View D)
    (h : ∀ j : ℕ, ∃ B, ∀ᶠ i in (l : Filter ℕ), (D i).avg (fun a ↦ |z i a| ^ j) ≤ B) :
    ∃ C : Cloud l D, ∀ j : ℕ, C.Good (fun i a ↦ z i a ^ j) := by
  obtain ⟨M⟩ := Model.exists_model l D
  obtain ⟨B,hB⟩ := h 1
  simp only [pow_one] at hB
  obtain ⟨F,_,hF⟩ := M.finite_ae hB
  obtain ⟨P,hP⟩ := Points.exists_points M _ hF
  obtain ⟨e⟩ := draw_equiv D
  refine ⟨P.cloud e, fun j ↦ ⟨fun x ↦ ⟨F (P.u x) ^ j, ?_⟩, fun ε he ↦ ?_⟩⟩
  · filter_upwards [hP x] with d hd
    unfold evalDraw
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hd _
  · obtain ⟨B,hB⟩ := h (j * 2)
    obtain ⟨R,hR,hR'⟩ : ∃ R : ℝ, 0 < R ∧ B ≤ R * ε :=
      ⟨max 1 (B/ε), by positivity, (div_le_iff₀ he).mp (le_max_right ..)⟩
    use R
    filter_upwards [hB] with i hi
    refine le_of_mul_le_mul_left ?_ hR
    rw [← Deck.avg_const_mul]
    refine le_trans ((D i).avg_le fun a ↦ ?_) (hi.trans hR')
    rw [pow_mul, abs_pow]
    rw [mul_max_of_nonneg _ _ hR.le]
    exact max_le (by nlinarith [sq_nonneg (R - |z i a| ^ j)]) (by rw [mul_zero]; positivity)

end OAI.NumberTheory.BSD.RADCOM.C05.GridLaw
