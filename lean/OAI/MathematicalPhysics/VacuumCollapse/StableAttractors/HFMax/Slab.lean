module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Slice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Tracks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPara
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleCut
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.WaveEvolutionTorusExtension

/-!
# Central slab estimates for the high frequency maximum principle

Extend through the past, lift to Fourier states, compare the para residual
slice-by-slice by locality, and use the block estimates of `Core`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

open scoped Accelerate FastAdditive

set_option autoImplicit false

noncomputable section

open scoped Price

open Wave Set

variable {ι : Type}
local notation "Zone" => (Set (X 4))

variable [Fintype ι]
variable {j k : ℕ}

/-- Cost per slice in the Duhamel estimate. -/
@[expose] public def cost (D : Zone) (A : LinearEq ι) (j : ℕ) (u f : Field ι) (t : ℝ) :=
  h D (j-1) f t + lowerTerm D A j u t

section
variable {D : Zone} {A : LinearEq ι} {u f : Field ι} {t : ℝ}
public lemma lowerTerm_nn : 0 ≤ lowerTerm D A j u t :=
  add_nonneg y_nn (mul_nonneg h_nn y_nn)
public lemma cost_nn : 0 ≤ cost D A j u f t :=
  add_nonneg h_nn lowerTerm_nn
lemma adjacent_le : y D (j-1) u t ≤ cost D A j u f t :=
  (le_add_of_nonneg_right (mul_nonneg h_nn y_nn)).trans
    (le_add_of_nonneg_left h_nn)
end

/-! ### Stable geometry and applying Core -/

section
variable [DecidableEq ι] {D : ℋ Zone} {A : ℋ (LinearEq ι)} {γ : ℋ ℝ}

public lemma Stable.gamma (hs : Stable D A j γ) : ordinary.Dom γ 1 := by
  obtain ⟨_, _, _, _, h, _⟩ := hs.ref
  exact h.dom

lemma Stable.bare (hs : Stable D A j γ) :
    ∃ M : ℝ, 0 < M ∧ Ev (BareAt D univ A M) := by
  obtain ⟨_, _, good, ht, _⟩ := hs.ref
  exact ht.to_bare good (hs.reg.mono Regular.domain)
    (Ev.all ⟨isClosed_univ, isLowerSet_univ⟩) (hs.reg.mono Regular.good)
    (hs.reg.mono fun h _ hx _ => h.barrier _ hx)

public lemma Stable.coeff5 (hs : Stable D A j γ) :
    ∃ C > (0 : ℝ), Ev (∀ t : ℝ, h D 5 A t ≤ C) := by
  obtain ⟨M, hm, hb⟩ := hs.bare
  refine ⟨max 1 (jetCost 5 * M), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  evt [hb, hs.reg] with hb ha
  intro t
  refine le_max_of_le_right (h_bound ha.domain.sub hm.le fun x hx _ =>
    ⟨(ha.smooth _ hx).lower le_top, fun w hw =>
      hb.bd x ⟨hx, trivial⟩ w (hw.trans (by decide))⟩)
end

/-- `B`: coefficient extension for Core. `c`: fixed cover.
`L`: slice geometry cost. `N`: bound at five derivatives. -/
structure Frame (c : Cover) (L N : ℝ) (D : Zone) (A B : LinearEq ι) : Prop where
  shape : Shape D L
  valid (t : ℝ) : c.Valid (cross D t)
  agree : EqOn B A D
  smooth : COn ⊤ A D
  bound (t : ℝ) : h D 5 A t ≤ N
  has (t : ℝ) : Torus.Has 5 (slice B t)

lemma Stable.frame [DecidableEq ι] {D : ℋ Zone} {A : ℋ (LinearEq ι)} {γ : ℋ ℝ}
    (hs : Stable D A j γ) :
    ∃ (c : Cover) (L N : ℝ) (B : ℋ (LinearEq ι)),
      Ev (Frame c L N D A B) ∧ Ready c D univ B ∧
      ∃ R : LinearEq ι, ∃ γ₀ : ℝ, Cv γ γ₀ ∧
        TracksThrough D univ B R ∧ UpperRate R j γ₀ := by
  obtain ⟨δ, hd, hc⟩ := hs.cones
  obtain ⟨_, _, hb⟩ := hs.bare
  obtain ⟨c, B, hr, he, ht⟩ := build hd hc hb
  obtain ⟨L, hL⟩ := hs.geom
  obtain ⟨N, _, hb5⟩ := hs.coeff5
  obtain ⟨R, γ₀, _, href, hcv, rate⟩ := hs.ref
  refine ⟨c, L, N, B, ?_, hr, R, γ₀, hcv, ht _ href.to_through, rate⟩
  obtain ⟨_, hr⟩ := hr
  evt [hr, he, hL, hb5, hs.reg] with hr he hL hb5 ha
  exact ⟨hL, hr.valid, fun _ hx => he ⟨hx, trivial⟩, ha.smooth, hb5,
    fun t => (hr.low.bd t trivial).1⟩

/-! ### Lifting and descending slice norms

We lift *anew at each slice*, even if we already have an extension
throughout the slab. The point is to do this efficiently in slice norms.
These lifts will be used in bounding Duhamel integrands but not as the
actual extended solution. -/

open Torus hiding D

abbrev Data (ι : Type) := YData (ι → ℂ)

section
variable {p q : Data ι}

-- Equality in the open spatial slice.

def Same (d : Set (X 3)) (p q : Data ι) :=
  EqOn p.1 q.1 (interior d) ∧ EqOn p.2 q.2 (interior d)

-- Continuous periodic data; used for the physical generator.

structure CP (p : Data ι) : Prop where
  c1 : Continuous p.1
  c2 : Continuous p.2
  p1 : Per p.1
  p2 : Per p.2

lemma cp (hp : YHas j p) : CP p :=
  ⟨hp.1.cont, hp.2.cont, hp.1.per, hp.2.per⟩

namespace CP
omit [Fintype ι]

lemma add (hp : CP p) (hq : CP q) : CP (p+q) :=
  ⟨hp.c1.add hq.c1, hp.c2.add hq.c2, hp.p1.add hq.p1, hp.p2.add hq.p2⟩

lemma state_add (hp : CP p) (hq : CP q) :
    (p+q).state = p.state + q.state :=
  Prod.ext
    (funext fun i => fc_add
      (integrable_μ (continuous_pi_iff.mp hp.c1 i))
      (integrable_μ (continuous_pi_iff.mp hq.c1 i)))
    (funext fun i => fc_add
      (integrable_μ (continuous_pi_iff.mp hp.c2 i))
      (integrable_μ (continuous_pi_iff.mp hq.c2 i)))

variable {d : Set (X 3)}

lemma eqIn_iff (hp : CP p) (hq : CP q) :
    p.state.EqIn q.state d ↔ Same d p q :=
  and_congr (eqIn_fc_pi_iff hp.p1 hp.c1 hq.p1 hq.c1) (eqIn_fc_pi_iff hp.p2 hp.c2 hq.p2 hq.c2)

end CP
end

abbrev emb := valMap ι Complex.ofRealCLM

def complexData (t : ℝ) (u v : Field ι) : Data ι :=
  (emb ∘ slice u t, emb ∘ slice v t)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def liftSlice (L : ℝ) (D : Zone) (t : ℝ) (f : X 4 → E) :=
  hExtend (cross D t) L (slice f t)

variable (E) in
lemma liftSlice_bound (L : ℝ) (hj : 2 ≤ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {D : Zone}, Shape D L → ∀ {f : X 4 → E} {t T : ℝ},
      COn ⊤ f (past D T) → t ≤ T →
      EqOn (liftSlice L D t f) (slice f t) (cross D t) ∧
      Torus.Bd j (liftSlice L D t f) (C * h D j f t) := by
  obtain ⟨C, hC, h⟩ := hExtend_bound E L (by omega : 3 < 2*j)
  exact ⟨C, hC, fun hd _ _ _ hf ht => h _ (hd.geom _) (cross_sub hd.domain.sub)
    _ (h_slice hd.domain hf ht)⟩
end

def liftData (L : ℝ) (D : Zone) (t : ℝ) (u v : Field ι) : Data ι :=
  (emb ∘ liftSlice L D t u, emb ∘ liftSlice L D t v)

variable (ι) in
lemma liftData_bound (L : ℝ) (hj : 3 ≤ j) :
    ∃ C > (0 : ℝ), ∀ {D : Zone}, Shape D L → ∀ {u v : Field ι} {t T : ℝ},
      COn ⊤ u (past D T) → COn ⊤ v (past D T) → t ≤ T →
      Same (cross D t) (liftData L D t u v) (complexData t u v) ∧
      YHas j (liftData L D t u v) ∧
      (Y ι).Bd j (liftData L D t u v).state (C * (h D j u t + h D (j-1) v t)) := by
  obtain ⟨a, ha, ha'⟩ := liftSlice_bound (ι → ℝ) L (j := j) (by omega)
  obtain ⟨b, hb, hb'⟩ := liftSlice_bound (ι → ℝ) L (j := j-1) (by omega)
  obtain ⟨c, hc, hc'⟩ := ynorm_comparison ι
  refine ⟨c * (1 + a + b), by positivity, ?_⟩
  intro D hd u v t T hu hv ht
  obtain ⟨eu, bu⟩ := ha' hd hu ht
  obtain ⟨ev, bv⟩ := hb' hd hv ht
  have small : ‖emb (ι := ι)‖ ≤ 1 :=
    (norm_valMap_le _).trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp)
  have b1 := bu.clm_unit emb small
  have b2 := bv.clm_unit emb small
  have hhas : YHas j (liftData L D t u v) := ⟨b1.1, b2.1⟩
  have hj' : 1 ≤ j := by omega
  refine ⟨⟨fun _ hx => congrArg emb (eu (interior_subset hx)),
      fun _ hx => congrArg emb (ev (interior_subset hx))⟩,
    hhas, (hhas.state hj').bd.mono ((hc' j hj' hhas).1.trans ?_)⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (max_le (b1.2.trans ?_) (b2.2.trans ?_)) hc.le
  · exact mul_le_mul (by price only [hb]) (le_add_of_nonneg_right h_nn) h_nn (by positivity)
  · exact mul_le_mul (by price only [ha]) (le_add_of_nonneg_left h_nn) h_nn (by positivity)

abbrev realPart := valMap ι Complex.reCLM

variable (ι) in
lemma read_part (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ {D : Zone}, Domain D → ∀ {t : ℝ} {u : Field ι}
      {f : X 3 → ι → ℂ} {R}, Torus.Bd j f R →
      EqOn (realPart ∘ f) (slice u t) (interior (cross D t)) →
      h D j u t ≤ C * R := by
  refine ⟨max 1 (Module.finrank ℝ (ι → ℝ) * readCost 3 j 1), by positivity, ?_⟩
  intro D hd t u f R hf he
  have b : Torus.Bd j (realPart ∘ f) R :=
    hf.clm_unit realPart ((norm_valMap_le _).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z =>
        (Complex.abs_re_le_norm z).trans (one_mul _).ge))
  have sub := cross_sub (t := t) hd.sub
  rw [h, ← norm_congr (b.1.hOn (Metric.isBounded_closedBall.subset sub)).mem he]
  exact (b.hNorm_le sub).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hf.nonneg)

variable (ι) in
lemma read_state (hj : 1 ≤ j) :
    ∃ C > (0 : ℝ), ∀ {D : Zone}, Domain D → ∀ {t : ℝ} {u : Field ι}
      {p : Data ι} {R}, YHas j p → (Y ι).Bd j p.state R →
      EqOn (realPart ∘ p.1) (slice u t) (interior (cross D t)) →
      EqOn (realPart ∘ p.2) (slice (pd 0 u) t) (interior (cross D t)) →
      y D j u t ≤ C * R := by
  obtain ⟨a, ha, ha'⟩ := read_part ι j
  obtain ⟨b, hb, hb'⟩ := read_part ι (j-1)
  obtain ⟨c, hc, hc'⟩ := ynorm_comparison ι
  refine ⟨(a+b)*c, by positivity, ?_⟩
  intro D hd t u p R hp bp h1 h2
  obtain ⟨e1, e2⟩ := max_le_iff.mp ((hc' j hj hp).2.trans
    (mul_le_mul_of_nonneg_left bp.norm_le hc.le))
  rw [mul_assoc, add_mul]
  exact add_le_add (ha' hd ⟨hp.1, e1⟩ h1) (hb' hd ⟨hp.2, e2⟩ h2)

/-! ### The block argument on smooth periodic solutions

We can assume our physical solution is smooth and periodic on the whole
cylinder: it solves the equation on D after extending it off D. -/

structure Global (u : Field ι) : Prop where
  smooth : COn ⊤ u univ
  per (t : ℝ) : Torus.Per (slice u t)

def data (u : Field ι) (t : ℝ) :=
  complexData t u (pd 0 u)

section
variable {u : Field ι}

lemma Global.pd (h : Global u) : Global (pd 0 u) :=
  ⟨h.smooth.pd 0 le_top, fun t => per_slice_pd uniqueDiffOn_univ
    (fun x _ => (h.smooth x trivial).lower le_top) (fun s _ => h.per s) 0 t trivial⟩

lemma Global.has_slice (h : Global u) (t : ℝ) (j : ℕ) :
    Torus.Has j (slice u t) :=
  (hPath_slice (fun x _ => (h.smooth x trivial).lower le_top)
    (I := univ) (fun s _ => h.per s)).has t trivial

lemma Global.has (h : Global u) (t : ℝ) (j : ℕ) : YHas j (data u t) :=
  ⟨(h.has_slice t j).clm emb, (h.pd.has_slice t _).clm emb⟩

lemma Global.past {D : Zone} {t : ℝ} (h : Global u) : COn ⊤ u (past D t) :=
  fun x _ => h.smooth x trivial
end

lemma Solves.extend {D : Zone} {A : LinearEq ι} {u f : Field ι} {T : ℝ}
    (hu : Solves (past D T) A u f)
    (hd : Domain D) (ha : COn ⊤ A D) :
    ∃ v : Field ι, Global v ∧ Solves (past D T) A v f ∧
      ∀ t ≤ T, ∀ j, y D j v t = y D j u t := by
  obtain ⟨v, cv, pv, he⟩ :=
    hd.extend isClosed_Iic (isLowerSet_Iic T) hu.smooth
  change EqOn v u (past D T) at he
  have hv : Global v := ⟨cv, pv⟩
  refine ⟨v, hv, ⟨hv.past, hu.source, ?_⟩, fun t ht _ =>
    y_congr hd hv.past hu.smooth he ht⟩
  have hs : COn ⊤ (Fourth.Twin.single A v) (past D T) :=
    fun _ hx => (ha _ hx.1).single ((cv _ trivial).lower le_top)
  refine EqOn.of_subset_closure ?_ hs.continuousOn hu.source.continuousOn
    interior_subset hd.dense_past
  intro x hx
  exact (Fourth.Twin.single_congr A
    (he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx))).trans
    (hu.eqn (interior_subset hx))

variable (ι) in
lemma start_bound (c : Cover) (L : ℝ) (hj : 3 ≤ j) :
    ∃ C > (0 : ℝ), ∀ {D : Zone}, Shape D L → ∀ t, c.Valid (cross D t) →
      ∀ {u : Field ι}, Global u →
      (Y ι).Bd j (projects c D t (state u t)) (C * y D j u t) := by
  obtain ⟨a, ha, hl⟩ := liftData_bound ι L hj
  obtain ⟨n, b, _, hb⟩ := Boundary.op_proj ι j
  refine ⟨max 1 (b * c.cost n ^ n * a), by positivity, ?_⟩
  intro D hd t hc u hu
  obtain ⟨he, hp, bp⟩ := hl hd hu.past hu.pd.past (le_refl t)
  have hs := hu.has t j
  have hproj :=
    (Boundary.out_eq_iff hc bp.has.reg (hs.state (by omega)).reg).mpr
      (((cp hp).eqIn_iff (cp hs)).mpr he)
  change (Y ι).Bd j (Boundary.out.proj c (cross D t) (data u t).state) _
  rw [← hproj]
  exact ((hb .out hc).bd bp).mono
    ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (le_max_right ..) y_nn))

variable (ι) in
lemma finish_bound (hj : 3 ≤ j) :
    ∃ C > (0 : ℝ), ∀ {D : Zone}, Domain D → ∀ {c : Cover} {t : ℝ}, c.Valid (cross D t) →
      ∀ {u : Field ι}, Global u →
      ∀ {R}, (Y ι).Bd j (projects c D t (state u t)) R → y D j u t ≤ C * R := by
  have hj' : 1 ≤ j := by omega
  obtain ⟨C, hC, hr⟩ := read_state ι hj'
  refine ⟨C, hC, ?_⟩
  intro D hd c t hc u hu R hb
  have hs := hu.has t j
  have hp := State.has_fields hb.has hj
  have hrtrip := State.state_fields hb.has hj
  obtain ⟨h1, h2⟩ := ((cp hp).eqIn_iff (cp hs)).mp (by
    rw [hrtrip]
    exact Boundary.eqIn_out hc (hs.state hj').reg)
  exact hr hd hp (hrtrip.symm ▸ hb)
    (fun _ hx => congrArg realPart (h1 hx))
    (fun _ hx => congrArg realPart (h2 hx))

/-! ### The para residual: physical equation and localization -/

-- Use a coefficient slice on its own as a time-independent wave.

def frozen (b : X 3 → Coeff ι) : LinearEq ι :=
  b ∘ X.tail

omit [Fintype ι] in
lemma frozen_slice (b : X 3 → Coeff ι) (t : ℝ) : slice (frozen b) t = b :=
  funext fun _ => congrArg b (X.tail_cons ..)

lemma cp_spatial {A : LinearEq ι} {t : ℝ} {p : Data ι}
    (ha : Torus.Has 5 (slice A t)) (hp : YHas 4 p) :
    CP (A.spatial t p) := by
  refine ⟨hp.2.cont, ?_, hp.2.per, ?_⟩
  · have cs := (YPath.const hp (I := univ)).spatial_coeff le_rfl
      (A := frozen (slice A t)) (ha.cont.comp X.continuous_tail).continuousOn
    have con : Continuous (X.cons t : X 3 → X 4) :=
      X.continuous_cons.comp (continuous_const.prodMk continuous_id)
    simpa only [LinearEq.spatial, frozen, Function.comp_def, X.tail_cons]
      using cs.comp_continuous con (fun _ => trivial)
  · intro x k
    simp only [LinearEq.spatial, ha.per x k, Coeff.spatial, WP.spatial,
      (hp.1.per.pds _) x k, (hp.2.per.pd _) x k, (hp.jet (by decide)).per x k]

section
variable {D : Zone} {A B : LinearEq ι} {u f : Field ι} {t T : ℝ}

lemma Same.spatial {d : Set (X 3)} {p q : Data ι}
    (h : Same d p q) (ha : EqOn (slice A t) (slice B t) d) :
    Same d (A.spatial t p) (B.spatial t q) := by
  refine ⟨h.2, fun x hx => ?_⟩
  have hn := isOpen_interior.mem_nhds hx
  have e := h.1.eventuallyEq_of_mem hn
  simp only [LinearEq.spatial, ha (interior_subset hx), Coeff.spatial,
    WP.spatial_congr _ e (h.2.eventuallyEq_of_mem hn), YData.jet_congr e (h.2 hx)]

lemma Solves.on_slice (h : Solves (past D T) A u f)
    (hu : Global u) (ht : t ≤ T) :
    Same (cross D t) (data (pd 0 u) t)
      (A.spatial t (data u t) + complexData t 0 f) := by
  constructor
  · intro x _
    change _ = _ + emb 0
    rw [map_zero, add_zero]
    rfl
  · intro x hx
    have he := h.eqn (through_mem (interior_subset hx) ht)
    have hs (z) : CAt 2 u z := (hu.smooth z trivial).lower le_top
    have hd : ydata (fun z => emb (u z)) t = data u t :=
      ydata_map emb fun _ => (hs _).diff (by decide)
    change emb (pds [0, 0] u _) = (A _).spatial (data u t) _ + emb (f _)
    rw [sub_eq_iff_eq_add'.mp he, ← hd, Coeff.spatial_ydata _ ((hs _).clm emb), map_add]
    exact congrArg (· + _) (Coeff.acc_clm _ Complex.ofRealCLM (hs _)).symm

lemma eqIn_sub {d : Set (X 3)} {x x' y y' : State ι}
    (ex : x.EqIn x' d) (ey : y.EqIn y' d)
    (hx : (Y ι).Reg x) (hx' : (Y ι).Reg x')
    (hy : (Y ι).Reg y) (hy' : (Y ι).Reg y') :
    (x - y).EqIn (x' - y') d :=
  ⟨fun i => (ex.1 i).sub (ey.1 i) (hx.y1 i).slow (hx'.y1 i).slow
      (hy.y1 i).slow (hy'.y1 i).slow,
   fun i => (ex.2 i).sub (ey.2 i) (hx.y2 i).slow (hx'.y2 i).slow
      (hy.y2 i).slow (hy'.y2 i).slow⟩

lemma gen_reg {m : Mode} (ha : Torus.Has 5 (slice A t))
    {x : State ι} (hx : (Y ι).Has (4 : ℕ) x) :
    (Y ι).Reg (A.gen m t x) := by
  obtain ⟨_, _, _, h⟩ := LinearEq.op_gen ι (4 : ℕ) 5 (by norm_num)
  exact ((h m (by norm_num) ⟨ha, le_rfl⟩).has hx).reg

-- Replace the para forcing by "true forcing + (raw − para)".
-- Use any slice representatives p, q of the state and true forcing,
-- and even a different slice representative of the coefficients
-- (the extension used to run the evolution might have limited smoothness).

lemma Frame.forcing_eqIn {c : Cover} {L N : ℝ}
    (fr : Frame c L N D A B) (hu : Global u) (hs : Solves (past D T) A u f)
    (ht : t ≤ T) {A' : LinearEq ι}
    (ha : Torus.Has 5 (slice A' t))
    (ea : EqOn (slice A' t) (slice A t) (cross D t))
    {p q : Data ι} (hp : YHas 4 p) (hq : YHas 4 q)
    (ep : Same (cross D t) p (data u t))
    (eq : Same (cross D t) q (complexData t 0 f)) :
    (forcing c B t u).EqIn
      (q.state + (A'.gen .raw t p.state - A'.gen (.para c 0) t p.state))
      (cross D t) := by
  have raw : (data (pd 0 u) t).state.EqIn
      (A'.gen .raw t p.state + q.state) (cross D t) := by
    have cp1 := cp_spatial ha hp
    rw [LinearEq.gen_state ha.cont ha.per hp, ← cp1.state_add (cp hq)]
    apply ((cp (hu.pd.has t 4)).eqIn_iff (cp1.add (cp hq))).mpr
    have e := hs.on_slice hu ht
    have eg := ep.spatial ea
    exact ⟨fun _ hx => (e.1 hx).trans (congrArg₂ (· + ·) (eg.1 hx) (eq.1 hx)).symm,
      fun _ hx => (e.2 hx).trans (congrArg₂ (· + ·) (eg.2 hx) (eq.2 hx)).symm⟩
  have z : (Y ι).Has (4 : ℕ) (state u t) := (hu.has t 4).state (by decide)
  have w := hp.state (by decide)
  have para : (B.gen (.para c 0) t (state u t)).EqIn
      (A'.gen (.para c 0) t p.state) (cross D t) := by
    refine LinearEq.local_gen (by norm_num) (fr.has t) ha ?_ z w
      (((cp hp).eqIn_iff (cp (hu.has t 4))).mpr ep).symm (fr.valid t).samples_self
    change cell (cross D t) ⊆ {x | slice B t x = slice A' t x}
    refine cell_subset ((fr.has t).per.map₂ ha.per Eq) (fun x hx => ?_)
    have hx' : x ∈ cross D t := interior_subset hx
    exact (fr.agree hx').trans (ea hx').symm
  rw [← add_sub_assoc, add_comm q.state]
  exact eqIn_sub raw para ((hu.pd.has t 4).state (by decide)).reg
    ((gen_reg ha w).add (hq.state (by decide)).reg)
    (gen_reg (fr.has t) z) (gen_reg ha w)
end

lemma forcing_const (a b e p q s : ℝ) :
    ∃ C > (0 : ℝ), ∀ f y z A : ℝ, 0 ≤ f → 0 ≤ y → 0 ≤ z → 0 ≤ A →
      s*f + e*(a*(p*y) + b*A*(q*z)) ≤ C * (f + (y + A*z)) := by
  let C := max 1 (max s (max (e*a*p) (e*b*q)))
  obtain ⟨h1, hs, hp, hq⟩ : 1 ≤ C ∧ s ≤ C ∧ e*a*p ≤ C ∧ e*b*q ≤ C := by
    rw [← max_le_iff, ← max_le_iff, ← max_le_iff]
  refine ⟨C, zero_lt_one.trans_le h1, fun f y z A hf hy hz hA => ?_⟩
  rw [show e*(a*(p*y) + b*A*(q*z)) = e*a*p*y + e*b*q*(A*z) by ring, mul_add C, mul_add C]
  exact add_le_add (mul_le_mul_of_nonneg_right hs hf) (add_le_add
    (mul_le_mul_of_nonneg_right hp hy)
    (mul_le_mul_of_nonneg_right hq (mul_nonneg hA hz)))

variable (ι) in
lemma forcing_bound (c : Cover) (L N : ℝ) (hj : 6 ≤ j) :
    ∃ C > (0 : ℝ), ∀ {D : Zone} {A B}, Frame c L N D A B →
      ∀ {T : ℝ} {u f : Field ι}, Global u → Solves (past D T) A u f →
      ∀ t ≤ T, ∃ p : State ι, (forcing c B t u).EqIn p (cross D t) ∧
        (Y ι).Bd j p (C * cost D A j u f t) := by
  obtain ⟨a, ha, a'⟩ := liftSlice_bound (Coeff ι) L (j := 5) (by decide)
  obtain ⟨b, _, b'⟩ := liftSlice_bound (Coeff ι) L (j := j-1) (by omega)
  obtain ⟨p, _, p'⟩ := liftData_bound ι L (j := j-1) (by omega)
  obtain ⟨q, _, q'⟩ := liftData_bound ι L (j := 5) (by decide)
  obtain ⟨s, _, s'⟩ := liftData_bound ι L (j := j) (by omega)
  obtain ⟨n, e, _, rem⟩ := LinearEq.bd_rem ι j (by exact_mod_cast hj)
  obtain ⟨C, hC, ch⟩ := forcing_const (a*N) b (e*c.cost n ^ n) p q s
  refine ⟨C, hC, ?_⟩
  intro D A B fr T u f hu hs t ht
  let A' := frozen (liftSlice L D t A)
  obtain ⟨ea, ba⟩ := a' fr.shape (c_past fr.smooth) ht
  have bb := (b' fr.shape (c_past fr.smooth) ht).2
  rw [← show slice A' t = _ from frozen_slice ..] at ea ba bb
  obtain ⟨ep, hp, bp⟩ := p' fr.shape hu.past hu.pd.past ht
  have bq := (q' fr.shape hu.past hu.pd.past ht).2.2
  obtain ⟨es, hs', bs⟩ := s' (u := 0) fr.shape (fun _ _ => CAt.const 0) hs.source ht
  rw [show h D j (0 : Field ι) t = 0 from h_vanish (fun _ _ _ => rfl), zero_add] at bs
  rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at bb bp
  norm_num only [Nat.cast_ofNat] at ba bq
  have ba' := ba.mono (mul_le_mul_of_nonneg_left (fr.bound t) ha)
  exact ⟨_, fr.forcing_eqIn hu hs ht ba.1 ea (hp.lower (by omega))
      (hs'.lower (by omega)) ep es,
    (bs.add (rem ba' bb bp bq c 0)).mono (ch _ _ _ _ h_nn y_nn y_nn h_nn)⟩

/-! ### Transfer of homogeneous block estimates to the physical equation

For a slab of width at most W we can pass to a representative z of
the initial data and estimate the projected defect, with cost proportional
to the duration times the sup cost per slice. This is Duhamel with para
evolution and the above efficient representatives for the integrand.

The loss is recorded separately for initial data (`i`), terminal data (`o`)
and Duhamel term (`d`). Crucial: i and o are independent of W. -/

open Filter

variable {D : ℋ Zone} {A B : ℋ (LinearEq ι)}

/-- Pick a point attaining at least half the supremum. -/
public lemma peak {I : Set ℝ} (hI : I.Nonempty) {u : ℝ → ℝ} (hu : ∀ t, 0 ≤ u t)
    (hb : ∃ C, ∀ t ∈ I, u t ≤ C) :
    ∃ p ∈ I, ∀ t ∈ I, u t ≤ 2 * u p := by
  have h : BddAbove (u '' I) := by
    obtain ⟨C, hc⟩ := hb
    exact ⟨C, by rintro _ ⟨t, ht, rfl⟩; exact hc t ht⟩
  rcases le_or_gt (sSup (u '' I)) 0 with le | gt
  · obtain ⟨p, hp⟩ := hI
    exact ⟨p, hp, fun t ht => (le_csSup h ⟨t, ht, rfl⟩).trans
      (le.trans (mul_nonneg (by norm_num) (hu p)))⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, lt⟩ := exists_lt_of_lt_csSup (hI.image u) (half_lt_self gt)
  exact ⟨p, hp, fun t ht => (le_csSup h ⟨t, ht, rfl⟩).trans
    ((div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mp lt.le)⟩

-- The slice cost need not be continuous; use twice one sample as a bound.

lemma cost_finite {D : Zone} {A : LinearEq ι} {u f : Field ι} {T s t : ℝ}
    (hd : Domain D) (ha : COn ⊤ A D) (hu : Solves (past D T) A u f) (ht : t ≤ T) (j : ℕ) :
    ∃ C, ∀ r ∈ Icc s t, cost D A j u f r ≤ C := by
  obtain ⟨_, hf⟩ := h_compact hd hu.source s (j-1)
  obtain ⟨_, hm⟩ := y_compact hd hu.smooth s (j-1)
  obtain ⟨_, hl⟩ := y_compact hd hu.smooth s 5
  obtain ⟨_, ha⟩ := h_compact (T := T) hd (c_past ha) s (j-1)
  have hsub := Icc_subset_Icc (le_refl s) ht
  exact ⟨_, fun r hr => add_le_add (hf r (hsub hr))
    (add_le_add (hm r (hsub hr)) (mul_le_mul (ha r (hsub hr)) (hl r (hsub hr)) y_nn
      (h_nn.trans (ha r (hsub hr)))))⟩

lemma transfer {c : Cover} {L N : ℝ} (fr : Ev (Frame c L N D A B))
    (hr : Ready c D univ B) (hj : 6 ≤ j) :
    ∃ i > (0 : ℝ), ∃ o > (0 : ℝ), ∃ l > (0 : ℝ),
      ∀ W, ∃ d > (0 : ℝ), Ev (
        ∀ (T : ℝ) (u f : Field ι), Solves (past D T) A u f →
        ∀ s t, s ≤ t → t ≤ T → t-s ≤ W →
        ∃ r ∈ Icc s t, ∃ z : State ι, (Y ι).Bd j z (i * y D j u s) ∧
          (Y ι).Bd (j-1) z (l * cost D A j u f r) ∧
          ∀ M, (Y ι).Bd j (block c D B t s z) M →
            y D j u t ≤ o * (M + d*(t-s)*cost D A j u f r)) := by
  have hj' : 3 ≤ j := by omega
  obtain ⟨i, hi, start⟩ := start_bound ι c L hj'
  obtain ⟨l, hl, low⟩ := start_bound ι c L (j := j-1) (by omega)
  obtain ⟨o, ho, finish⟩ := finish_bound ι hj'
  obtain ⟨a, ha, force⟩ := forcing_bound ι c L N hj
  refine ⟨i, hi, o, ho, l*2, by positivity, fun W => ?_⟩
  obtain ⟨b, hb, hd⟩ := hr.defect_bound W (j := j) (by exact_mod_cast hj')
  refine ⟨b*a*2, by positivity, ?_⟩
  evt [fr, hd]
  intro T u f hs s t hst ht hw
  obtain ⟨p, hp, hR⟩ := peak (nonempty_Icc.mpr hst) (fun _ => cost_nn)
    (cost_finite fr.shape.domain fr.smooth hs ht j)
  refine ⟨p, hp, ?_⟩
  generalize cost D A j u f p = R at hR ⊢
  obtain ⟨v, hv, hs, he⟩ := hs.extend fr.shape.domain fr.smooth
  have hcost (r) (hr : r ∈ Icc s t) : cost D A j v f r ≤ 2*R := by
    simpa only [cost, lowerTerm, he r (hr.2.trans ht)] using hR r hr
  rw [← he s (hst.trans ht), ← he t ht]
  refine ⟨_, start fr.shape s (fr.valid _) hv, ?_, fun M hM =>
    finish fr.shape.domain (fr.valid t) hv ?_⟩
  · have hlo := low fr.shape s (fr.valid _) hv
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at hlo
    rw [mul_assoc]
    exact hlo.mono (mul_le_mul_of_nonneg_left
      (adjacent_le.trans (hcost _ ⟨le_rfl, hst⟩)) hl.le)
  · have hdef := hd s t hst hw (subset_univ _) v (hv.smooth.lower le_top) hv.per (a*(2*R))
      (fun r hr => by
        obtain ⟨p, h1, h2⟩ := force fr hv hs r (hr.2.trans ht)
        exact ⟨p, h1, h2.mono (mul_le_mul_of_nonneg_left (hcost r hr) ha.le)⟩)
    have total := hM.add hdef
    rwa [defect, add_sub_cancel, show b*(t-s)*(a*(2*R)) = b*a*2*(t-s)*R by ring] at total

section
variable [DecidableEq ι] {γ : ℋ ℝ}

/-- The slab estimate (without high-frequency gain); j need not itself be
a favorable energy order. -/
public theorem Stable.short (hs : Stable D A k γ) (hj : 6 ≤ j) (W : ℝ) :
    ∃ C > (0 : ℝ), Ev (
      ∀ (T : ℝ) (u f : Field ι), Solves (past D T) A u f →
      ∀ s t, s ≤ t → t ≤ T → t-s ≤ W →
      ∃ r ∈ Icc s t, y D j u t ≤ C * (y D j u s + (t-s)*cost D A j u f r)) := by
  obtain ⟨c, L, N, B, fr, hr, _⟩ := hs.frame
  obtain ⟨i, hi, o, ho, _, _, ht⟩ := transfer fr hr hj
  obtain ⟨d, hd, ht⟩ := ht W
  obtain ⟨b, hb, blocks⟩ := hr.blocks W j
  refine ⟨o * max (b*i) d, by positivity, ?_⟩
  evt [ht, blocks]
  intro T u f hu s t hst hT hw
  have hts := sub_nonneg.mpr hst
  obtain ⟨r, hr, z, hz, _, hy⟩ := ht T u f hu s t hst hT hw
  refine ⟨r, hr, ?_⟩
  refine (hy _ ((blocks t s (by rwa [abs_of_nonneg hts])).bd hz)).trans ?_
  rw [mul_assoc o, ← mul_assoc b, mul_assoc d, mul_add (max _ _)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left ..) y_nn)
    (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg hts cost_nn))) ho.le

end

set_option backward.isDefEq.respectTransparency.types false in
local instance : (Y ι).Solid := by unfold Y; infer_instance

-- Separate high and low pass of the input.

lemma split_block {s b a M : ℝ} (hm : 0 < M) {U : State ι → State ι}
    (hb : (Y ι).Op s (Y ι) s U b)
    (ha : (Y ι).Op s (Y ι) s (U ∘ hi M) a)
    {z : State ι} {R S : ℝ}
    (hz : (Y ι).Bd s z R) (hl : (Y ι).Bd (s-1) z S) :
    (Y ι).Bd s (U z) (a * R + b * (M * S)) := by
  have hcut := ((Y ι).solid_op_cut_up hm.le (sub_le_self s zero_le_one)).bd hl
  rw [sub_sub_cancel, Real.rpow_one] at hcut
  have h := (ha.bd hz).add (hb.bd hcut)
  rwa [Function.comp_apply, hi, hb.sub hz.has hcut.has, sub_add_cancel] at h

lemma slack {γ : ℋ ℝ} {g o i ε : ℝ} (hc : Cv γ g)
    (ho : 0 < o) (hi : 0 < i) (he : 0 < ε) (W : ℝ) :
    Ev (o * (ε / (2*o*i) * Real.exp (g*W)) * i ≤ ε * Real.exp (γ*W)) := by
  have h : o * (ε / (2*o*i) * Real.exp (g*W)) * i < ε * Real.exp (g*W) := by
    calc
      _ = ε * Real.exp (g*W) / 2 := by field_simp
      _ < _ := half_lt_self (by positivity)
  exact ((hc.mul_const W).rexp.const_mul ε).eventually (eventually_ge_nhds h)

/-- Central slab estimate with high-frequency gain. -/
public theorem Stable.long [DecidableEq ι] {γ : ℋ ℝ} {ε : ℝ}
    (hs : Stable D A j γ) (he : 0 < ε) :
    ∀ᶠ W : ℝ in atTop, ∃ C > (0 : ℝ), Ev (
      ∀ (T : ℝ) (u f : Field ι), Solves (past D T) A u f →
      ∀ s t, t ≤ T → t-s = W →
      ∃ r ∈ Icc s t,
        y D j u t ≤ ε * Real.exp (γ*W) * y D j u s + C * cost D A j u f r) := by
  obtain ⟨c, L, N, B, fr, hr, _, _, hc, href, rate⟩ := hs.frame
  obtain ⟨i, hi, o, ho, l, hl, ht⟩ :=
    transfer fr hr ((by decide : 6 ≤ 10).trans hs.order)
  filter_upwards [eventually_gt_atTop 0,
    hr.block_hi href rate (by positivity : 0 < ε / (2*o*i))] with W hw high
  obtain ⟨M₀, high⟩ := high
  obtain ⟨M, hm, hm'⟩ : ∃ M > (0 : ℝ), M₀ ≤ M :=
    ⟨max M₀ 1, by positivity, le_max_left ..⟩
  obtain ⟨d, hd, ht⟩ := ht W
  obtain ⟨b, hb, blocks⟩ := hr.blocks W j
  refine ⟨o * (b*M*l + d*W), by positivity, ?_⟩
  evt [ht, blocks, high, slack hc ho hi he W] with ht blocks high slack
  intro T u f hu s t hT hlen
  have hst : s ≤ t := sub_nonneg.mp (hlen.symm ▸ hw.le)
  obtain ⟨r, hr, z, hz, hlo, hy⟩ := ht T u f hu s t hst hT hlen.le
  refine ⟨r, hr, ?_⟩
  have bound := split_block hm (blocks t s (by rw [hlen, abs_of_pos hw]))
    (high M hm' s t hlen (subset_univ _)) hz hlo
  refine (hy _ bound).trans (le_trans ?_
    (add_le_add (mul_le_mul_of_nonneg_right slack y_nn) le_rfl))
  rw [hlen]
  exact le_of_eq (by ring)

/-! ### Low-pass homogeneous solution

For the control argument we'll use, at the beginning of each slab, a
homogeneous wave from smoothed data. We record here how lifting gives
the initial norm bounds also for this operation.
-/

section

-- Generic real-part data from a rapidly decaying Fourier state.

lemma cauchy_fast {S : Zone} {P : LinearEq ι} (h : Regular S P)
    {z : State ι} (hz : (Y ι).Fast z) (t : ℝ) :
    ∃ v, Solves S P v 0 ∧
      slice v t = realPart ∘ z.fields.1 ∧
      slice (pd 0 v) t = realPart ∘ z.fields.2 := by
  have hy (n : ℕ) := State.has_fields (n := n+3) (hz _) (by omega)
  apply h.cauchy
  · intro x _
    apply ContDiff.contDiffAt
    exact contDiff_infty.mpr fun n =>
      ((hy n).1.clm realPart).contDiff (by push_cast; price only)
  · intro x _
    apply ContDiff.contDiffAt
    exact contDiff_infty.mpr fun n =>
      ((hy n).2.clm realPart).contDiff (by
        rw [show n+3-1 = n+2 by omega]
        push_cast
        price only)
  · exact (hy 0).1.per.comp _
  · exact (hy 0).2.per.comp _

/-- Smooth homogeneous wave with initial data a low pass.
Multipliers are on lifted spatial data on the torus. -/
public theorem Stable.lowpass [DecidableEq ι] {γ : ℋ ℝ} (hs : Stable D A j γ) :
    ∃ C > (0 : ℝ), Ev (
      ∀ (u : Field ι), COn ⊤ u D → ∀ t M : ℝ, 0 < M →
      ∃ v, Solves D A v 0 ∧
        y D j (u-v) t ≤ C * y D j u t ∧
        y D (j-1) (u-v) t ≤ M⁻¹ * (C * y D j u t) ∧
        y D (j+4) v t ≤ M ^ 4 * (C * y D j u t)) := by
  have hj := hs.order
  obtain ⟨L, hg⟩ := hs.geom
  obtain ⟨i, hi, start⟩ := liftData_bound ι L (j := j) (by omega)
  obtain ⟨a, ha, full⟩ := read_state ι (j := j) (by omega)
  obtain ⟨b, hb, lower⟩ := read_state ι (j := j-1) (by omega)
  obtain ⟨c, hc, high⟩ := read_state ι (j := j+4) (by omega)
  let r := max a (max b c)
  refine ⟨r*i, by unfold r; positivity, ?_⟩
  evt [hg, hs.reg] with hg ha'
  intro u hu t M hm
  let p := liftData L D t u (pd 0 u)
  obtain ⟨ep, (hp : YHas _ p), (bp : (Y ι).Bd _ _ (i * y D j u t))⟩ :=
    start hg (c_past hu) (c_past (hu.pd _ le_top)) (le_refl t)
  let z := (Y ι).cut M p.state
  have hz : (Y ι).Fast z := bp.has.reg.fast_cut M
  obtain ⟨v, hv, ev₀, ev₁⟩ := cauchy_fast ha' hz t
  -- Low-pass selection on lifted complex data. The output wave v
  -- starts with the real part of this; thus real part of the high-pass
  -- tail corresponds to initial data for u-v.
  have hq := State.has_fields (n := j+4) (hz _) (by omega)
  have hqj := hq.lower (Nat.le_add_right j _)
  have eq := State.state_fields (n := j) (hz _) (by omega)
  have hd := hp.sub hqj
  have ed : (p - z.fields).state = (Y ι).tail M p.state := by
    rw [hp.state_sub hqj, eq]
    exact sub_eq_iff_eq_add'.mpr (bp.has.cut_add_tail _).symm
  have e1 : EqOn (realPart ∘ (p - z.fields).1) (slice (u-v) t)
      (interior (cross D t)) := by
    intro x hx
    change realPart (p.1 x - _) = slice u t x - slice v t x
    rw [map_sub, ep.1 hx, ev₀]
    rfl
  have e2 : EqOn (realPart ∘ (p - z.fields).2) (slice (pd 0 (u-v)) t)
      (interior (cross D t)) := by
    intro x hx
    have hx' : X.cons t x ∈ D := show x ∈ cross D t from interior_subset hx
    refine Eq.trans ?_ (pd_sub 0 ((hu _ hx').diff le_top)
      ((hv.smooth _ hx').diff le_top)).symm
    change realPart (p.2 x - _) = slice (pd 0 u) t x - slice (pd 0 v) t x
    rw [map_sub, ep.2 hx, ev₁]
    rfl
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · have bd := ((Y ι).solid_op_tail j M).bd bp
    rw [← ed, one_mul] at bd
    rw [mul_assoc]
    exact (full hg.domain hd bd e1 e2).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) bp.nonneg)
  · have bd := ((Y ι).solid_op_tail_down hm
      (show ((j-1 : ℕ) : ℝ) ≤ j by exact_mod_cast Nat.sub_le j 1)).bd bp
    rw [← ed,
      show ((j-1 : ℕ) : ℝ) - j = -1 by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring,
      Real.rpow_neg_one] at bd
    rw [mul_assoc r, mul_left_comm _ r]
    exact (lower hg.domain (hd.lower (Nat.sub_le ..)) bd e1 e2).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) bd.nonneg)
  · have bd := ((Y ι).solid_op_cut_up hm.le
      (show (j : ℝ) ≤ (j+4 : ℕ) by exact_mod_cast Nat.le_add_right j 4)).bd bp
    rw [show ((j+4 : ℕ) : ℝ) - j = (4 : ℕ) by push_cast; ring, Real.rpow_natCast] at bd
    rw [mul_assoc r, mul_left_comm _ r]
    exact (high hg.domain hq (eq.symm ▸ bd) (fun x _ => congrFun ev₀.symm x)
      (fun x _ => congrFun ev₁.symm x)).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) bd.nonneg)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax
