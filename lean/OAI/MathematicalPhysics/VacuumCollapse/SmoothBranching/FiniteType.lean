module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.LinearCombination

/-!
# Transport for Killing fields and constraint adjoints

A shared finite type argument on a domain in coordinates. Our system for
a scalar and a covector has principal parts Hessian and symmetrized derivative,
respectively. It includes infinitesimal homotheties (constant scalar) and the
formal-adjoint kernel of the linearized constraints. We prolong to a connection
on the first-jet bundle. Solutions are determined by their first jet, bootstrap
in regularity, and subconverge given a normalization there.

* `Connection`: linear connections (with optional linear algebraic constraints).
  Radial transport and its regularity—including analytic dependence—by Volterra
  inversion. Uniqueness and compactness by continuation using this transport.
* `Solution`: the PDE at a point. On germs solving the PDE is equivalent to
  solving the prolonged system: `parallel_state`, `solution_of_parallel`.
* `boot`, `vanish`, `compact`: regularity gain, uniqueness from a zero jet,
  convergence (for an ultrafilter) given normalized jet.

Radial transport is also used to construct finite-jet obstructions to local
solution, for witness activation in Paper VI §21.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FiniteType

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions

open Function _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

variable {ι : Type*} {l : Filter ι}

/-! ## Linear systems -/

namespace Connection

open scoped unitInterval

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- At each point of the base E, coefficients of the connection and the constraints. -/
public abbrev System (E F G : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :=
  (F →L[ℝ] E →L[ℝ] F) × (F →L[ℝ] G)

local notation "Coeff" => E → System E F G

/-- Parallel section equation (including the constraints) at a point. -/
public abbrev Parallel (A : Coeff) (s : E → F) (x : E) : Prop :=
  HasFDerivAt s ((A x).1 (s x)) x ∧ (A x).2 (s x) = 0

/-! ### Radial transport and regularity -/

section Nem

variable {K : Type} [TopologicalSpace K] [CompactSpace K]

/-- Composition on continuous paths is analytic at constant paths. -/
lemma nem_const [CompleteSpace F] {n : ℕ∞ω} {f : E → F} {x : E}
    (h : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (nem f) (.const K x) := by
  by_cases hn : n ≠ ω
  · exact contDiffAt_nem (fun _ => h) hn
  push Not at hn
  subst n
  obtain ⟨p, r, hp⟩ := h.analyticAt
  -- Lift series coefficientwise, with no growth in operator norm.
  let q : FormalMultilinearSeries ℝ C(K, E) C(K, F) := fun n => {
    toFun := fun m => ⟨fun t => p n (fun i => m i t),
      (p n).cont.comp (continuous_pi fun i => (m i).continuous)⟩
    map_update_add' := fun m i a b => ContinuousMap.ext fun t =>
      ((p n).compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ t)).map_update_add ..
    map_update_smul' := fun m i a b => ContinuousMap.ext fun t =>
      ((p n).compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ t)).map_update_smul ..
    cont := ContinuousMap.continuous_of_continuous_uncurry _
      ((p n).cont.comp (continuous_pi fun i =>
        ((continuous_apply i).comp continuous_fst).eval continuous_snd))
  }
  have hr : r ≤ q.radius := by
    refine hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le fun n => ?_)
    refine (q n).opNorm_le_bound (norm_nonneg _) fun m => ?_
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    exact ((p n).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (m i).norm_coe_le_norm t))
      (norm_nonneg _))
  refine AnalyticAt.contDiffAt ⟨q, r, hr, hp.r_pos, fun {g} hg => ?_⟩
  obtain ⟨v, hv⟩ := q.summable (Metric.eball_subset_eball hr hg)
  have e (t : K) : v t = f (x + g t) :=
    ((ContinuousMap.evalCLM ℝ t).hasSum hv).unique (hp.hasSum (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right] at hg ⊢
      exact (ENNReal.ofReal_le_ofReal (g.norm_coe_le_norm t)).trans_lt hg))
  rw [nem, show (fun t => f ((.const K x + g) t)) = (v : K → F) from (funext e).symm,
    ContinuousMap.mkD_of_continuous v.continuous]
  exact hv

end Nem

variable [CompleteSpace F]

-- End-value map for a continuous coefficient path. We only need its necessary
-- property on solutions (see `recover`). Compare `terminal` in `Lor.Spin.Transport`.

def monodromy (a : C(I, F →L[ℝ] F)) : F →L[ℝ] F :=
  ContinuousMap.evalCLM ℝ (1 : I) ∘L (pathVolterra (nemCLM a)).inverse ∘L pathConstL I

lemma good (a : C(I, F →L[ℝ] F)) : (pathVolterra (nemCLM a)).IsInvertible :=
  (pathVolterra_inverse a.continuous (fun _ _ => rfl) a.norm_coe_le_norm).1

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma transfer {n : ℕ∞ω} (a : P)
    (R : F →L[ℝ] E) (L : E →L[ℝ] F)
    (V : F →L[ℝ] F) (N : P →L[ℝ] F →L[ℝ] F)
    (h : (ContinuousLinearMap.id ℝ F - V ∘L N a).IsInvertible) :
    ContDiffAt ℝ n (fun b =>
      R ∘L (ContinuousLinearMap.id ℝ F - V ∘L N b).inverse ∘L L) a := by
  refine contDiffAt_const.clm_comp (ContDiffAt.clm_comp (ContDiffAt.comp a
    (g := ContinuousLinearMap.inverse) ?_
    (contDiffAt_const.sub (contDiffAt_const.clm_comp N.contDiff.contDiffAt))) contDiffAt_const)
  obtain ⟨e, he⟩ := h
  rw [← he]
  exact contDiffAt_map_inverse e

lemma cd_monodromy {n : ℕ∞ω} (a : C(I, F →L[ℝ] F)) :
    ContDiffAt ℝ n monodromy a :=
  transfer (E := F) (F := C(I, F)) _ (ContinuousMap.evalCLM ℝ (1 : I)) (pathConstL I)
    pathPrimitive nemCLM (good _)

def line (x y : E) (t : I) : E := x + (t : ℝ) • (y - x)

open ContinuousLinearMap in
def rate : System E F G →L[ℝ] E →L[ℝ] F →L[ℝ] F :=
  (flipₗᵢ ℝ F E F : _ →L[ℝ] _) ∘L .fst ℝ _ _

def coeff (A : Coeff) (x y : E) : C(I, F →L[ℝ] F) :=
  .mkD (fun t => rate (A (line x y t)) (y - x)) 0

omit [CompleteSpace F] in
lemma coeff_same (A : Coeff) (x : E) : coeff A x x = 0 := by
  simp [coeff]
  exact ContinuousMap.mkD_of_continuous continuous_const

/-- Radial transport (ignores any algebraic constraints). -/
public def transport (A : Coeff) (x y : E) : F →L[ℝ] F :=
  monodromy (coeff A x y)

def track : (P × E) × E →L[ℝ] C(I, (P × E) × E) where
  toFun q := ⟨fun t => ((q.1.1, line q.1.2 q.2 t), q.2 - q.1.2),
    by unfold line; fun_prop⟩
  map_add' x y := ContinuousMap.ext fun t => Prod.ext (Prod.ext rfl (by
    simp [line, add_sub_add_comm, smul_add, add_add_add_comm])) (by simp [add_sub_add_comm])
  map_smul' c x := ContinuousMap.ext fun t => Prod.ext (Prod.ext rfl (by
    simp [line, ← smul_sub, smul_add, smul_comm c (t : ℝ)])) (by simp [smul_sub])
  cont := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun z : ((P × E) × E) × I ↦
      ((z.1.1.1, line z.1.1.2 z.1.2 z.2), z.1.2 - z.1.1.2))
    unfold line
    fun_prop)

/-- Parameter-dependent transport is jointly regular at the diagonal. -/
public lemma transportContDiffAt {n : ℕ∞ω} {p : P} {x : E} {A : P → Coeff}
    (h : ContDiffAt ℝ n (uncurry A) (p, x)) :
    ContDiffAt ℝ n (fun q => transport (A q.1.1) q.1.2 q.2) ((p, x), x) := by
  let B := fun z : (P × E) × E => rate (uncurry A z.1) z.2
  suffices ContDiffAt ℝ n (nem B) (track ((p, x), x)) from
    (cd_monodromy _).comp _ (this.comp _ (track (P := P) (E := E)).contDiff.contDiffAt)
  rw [show track ((p, x), x) = .const I ((p, x), 0) from
    ContinuousMap.ext fun t => by simp [track, line]]
  exact nem_const (((rate.contDiff.contDiffAt.comp _ h).comp
    (f := Prod.fst) ((p, x), 0) contDiffAt_fst).clm_apply contDiffAt_snd)

lemma recover (A : Coeff) (x y : E) (f : C(I, F)) {v : F} (init : f 0 = v)
    (h : PathDeriv f (fun t => coeff A x y t (f t))) :
    transport A x y v = f 1 :=
  DFunLike.congr_fun ((good (coeff A x y)).inverse_apply_eq.mpr
    (sub_eq_iff_eq_add.mpr (eq_pathPrimitive_iff.mpr ⟨h, init⟩)).symm) 1

public lemma transport_same (A : Coeff) (x : E) :
    transport A x x = ContinuousLinearMap.id ℝ F := by
  refine ContinuousLinearMap.ext fun v => recover _ _ _ (.const I v) rfl ?_
  rw [coeff_same]
  exact pathDeriv_const _

variable {A : E → System E F G} {s : E → F} {x y : E}

lemma recover_line (h : ∀ t, ContinuousAt A (line x y t) ∧ Parallel A s (line x y t)) :
    transport A x y (s x) = s y := by
  let g (t : ℝ) := x + t • (y - x)
  have c : Continuous (line x y) := by unfold line; fun_prop
  let f : C(I, F) := ⟨fun t => s (g t), continuous_iff_continuousAt.mpr fun t =>
    (h t).2.1.continuousAt.comp c.continuousAt⟩
  have e (t : I) : coeff A x y t = rate (A (g t)) (y - x) := by
    have ct : Continuous (fun t => A (line x y t)) :=
      continuous_iff_continuousAt.mpr fun t => (h t).1.comp c.continuousAt
    have cf : Continuous (fun t => rate (A (line x y t))) :=
      rate.continuous.comp ct
    rw [coeff, ContinuousMap.mkD_of_continuous (cf.clm_apply continuous_const)]
    rfl
  refine (recover _ _ _ f (by simp [f, g]) ?_).trans (by simp [f, g])
  refine pathDeriv_mk (g := s ∘ g) (fun t => ?_) (fun _ => rfl)
  change HasDerivWithinAt _ (coeff A x y t (f t)) _ _
  rw [e]
  have d : HasDerivAt g (y - x) t := by
    simpa only [one_smul] using (((hasDerivAt_id' (t : ℝ)).smul_const (y - x)).const_add x)
  exact ((h t).2.1.comp_hasDerivAt (f := g) _ d).hasDerivWithinAt

def route (x y : E) : C(I, E) := ⟨line x y, by unfold line; fun_prop⟩

lemma tendsto_route :
    Tendsto (uncurry route) (𝓝 (x, y)) (𝓝 (route x y)) :=
  (ContinuousMap.continuous_of_continuous_uncurry _ (by
    unfold uncurry; dsimp [route, line]; fun_prop)).tendsto _

/-- Any solution must be given locally by radial transport. -/
public lemma recover_local
    (h : ∀ᶠ z in 𝓝 x, ContinuousAt A z ∧ Parallel A s z) :
    ∀ᶠ p in 𝓝 (x, x), transport A p.1 p.2 (s p.1) = s p.2 :=
  (tendsto_route.eventually (eventually_all_path₀
    (p := fun z => ContinuousAt A z ∧ Parallel A s z)
    (fun _ => by simpa [route, line] using h))).mono
    fun _ => recover_line

/-! ### Consequences and compactness -/

variable {U : Set E} {B : ι → E → System E F G} {v : ι → E → F}

/-- Given convergence at one point, use transport to get convergence at another. -/
lemma continue_line
    (ha : ∀ t, TendsCAt 0 l B A (line x y t))
    (he : ∀ t, ∀ᶠ z in l ×ˢ 𝓝 (line x y t), Parallel (B z.1) (v z.1) z.2)
    {w : F} (h : Tendsto (fun i => v i x) l (𝓝 w)) :
    TendsCAt 0 l v (fun z => transport A x z w) y := by
  have hc : TendsCAt 0 l (fun i => coeff (B i) x) (coeff A x) y := by
    let sample (A : Coeff) (q : E × ℝ) := rate (A (x + q.2 • (q.1 - x))) (q.1 - x)
    refine TendsCAt.mkD (r := sample ∘ B) (r₀ := sample A)
      (γ := ⟨_, continuous_subtype_val⟩) (fun t => ?_) (by decide)
    have q := tendsCAt_id (n := 0) (l := l) (x := (y, (t : ℝ)))
    have c := (contDiffAt_const (c := x)).tendsCAt (n := 0) (l := l) (x := (y, (t : ℝ)))
    exact (((c.add (q.snd.smul (q.fst.sub c))).andThen (ha t)).clm rate).clm_apply (q.fst.sub c)
  refine ((hc.post (cd_monodromy _)).clm_apply (tendsCAt_const h)).congr ?_ .rfl
  have hline t : ∀ᶠ z in l ×ˢ 𝓝 (route x y t),
      ContinuousAt (B z.1) z.2 ∧ Parallel (B z.1) (v z.1) z.2 := by
    filter_upwards [he t, (ha t).eventually_contDiffAt le_rfl (by decide)] with z h1 h2
    exact ⟨h2.continuousAt, h1⟩
  exact ((tendsto_id.prodMap (tendsto_route.comp
    (tendsto_const_nhds.prodMk_nhds tendsto_id))).eventually
      (eventually_all_path hline)).mono fun z =>
        recover_line (A := B z.1) (s := v z.1) (x := x) (y := z.2)

lemma propagate {X : Type*} [TopologicalSpace X] {P : X → Prop} {U : Set X} {x : X}
    (hs : IsPreconnected U) (hx : x ∈ U) (h : P x)
    (w : ∀ z ∈ U, ∀ᶠ p in 𝓝 (z,z), P p.1 → P p.2) : ∀ y ∈ U, P y := by
  refine fun y hy => hs.induction₂' (fun z t => P z → P t) ?_ (fun _ _ _ _ _ _ i j => j ∘ i) hx hy h
  exact fun z hz => (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (w z hz)).and
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (w z hz))).filter_mono nhdsWithin_le_nhds

lemma zeros
    (h : ∀ z ∈ U, ∀ᶠ p in 𝓝 z, ContinuousAt A p ∧ Parallel A s p)
    (hs : IsPreconnected U) (hx : x ∈ U) (hz : s x = 0) : EqOn s 0 U :=
  fun y hy => propagate (P := fun p => s p = 0) hs hx hz
    (fun z hw => (recover_local (h z hw)).mono fun _ e h => by rw [← e, h, map_zero]) y hy

/-- Thus propagate convergence across a whole connected domain. -/
lemma propagate_limit [NeBot l]
    (ho : IsOpen U) (hs : IsPreconnected U) (hx : x ∈ U)
    (ha : TendsCOn 0 l B A U)
    (he : ∀ p ∈ U, ∀ᶠ z in l ×ˢ 𝓝 p, Parallel (B z.1) (v z.1) z.2)
    {w : F} (h : Tendsto (fun i => v i x) l (𝓝 w)) :
    ∃ s, TendsCOn 0 l v s U := by
  let P p := ∃ w, Tendsto (fun i => v i p) l (𝓝 w)
  have step p hp : ∀ᶠ q in 𝓝 (p, p), ∀ w, Tendsto (fun i => v i q.1) l (𝓝 w) →
      TendsCAt 0 l v (fun z => transport A q.1 z w) q.2 :=
    (tendsto_route.eventually (eventually_all_path₀ (p := (· ∈ U)) (fun t => by
      simpa [route, line] using ho.eventually_mem hp))).mono fun _ hq _ =>
        continue_line (fun t => ha _ (hq t)) (fun t => he _ (hq t))
  have hw : ∀ p ∈ U, P p := by
    refine propagate hs hx ⟨_, h⟩ (fun p hp => (step p hp).mono ?_)
    rintro q hq ⟨w, hw⟩
    exact ⟨_, (hq w hw).tendsto_apply tendsto_const_nhds⟩
  choose! s hs using hw
  refine ⟨s, fun p hp => ((step p hp).self_of_nhds _ (hs p hp)).congr (.of_forall fun _ => rfl) ?_⟩
  filter_upwards [ho.eventually_mem hp,
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (step p hp)] with q hq e
  exact tendsto_nhds_unique ((e _ (hs p hp)).tendsto_apply tendsto_const_nhds) (hs q hq)

open ContinuousLinearMap

omit [CompleteSpace F] in
lemma boot {k : ℕ} (ha : ContDiffAt ℝ k A x) (h : ∀ᶠ z in 𝓝 x, Parallel A s z) :
    ContDiffAt ℝ (k + 1) s x := by
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  suffices ContDiffAt ℝ k s x from ⟨_, ⟨_, h, fun _ hz => hz.1⟩, ha.fst.clm_apply this⟩
  cases k with
  | zero =>
    exact contDiffAt_zero.mpr ⟨_, h, fun _ hz => hz.1.continuousAt.continuousWithinAt⟩
  | succ k =>
    rw [Nat.cast_succ] at *
    exact boot (ha.of_le le_self_add) h

-- In fact C¹ convergence to a solution: derivatives converge too by the equation.

lemma convergence [NeBot l]
    (ho : IsOpen U) (hs : IsPreconnected U) (hx : x ∈ U)
    (ha : TendsCOn 0 l B A U)
    (he : ∀ p ∈ U, ∀ᶠ z in l ×ˢ 𝓝 p, Parallel (B z.1) (v z.1) z.2)
    {w : F} (h : Tendsto (fun i => v i x) l (𝓝 w)) :
    ∃ s, TendsCOn 1 l v s U ∧ ∀ p ∈ U, Parallel A s p := by
  obtain ⟨s, ht⟩ := propagate_limit ho hs hx ha he h
  have hd p hp := (ha p hp).fst.clm_apply (ht p hp)
  have d p hp := (he p hp).mono fun _ h => h.1
  have hp p (hp : p ∈ U) : HasFDerivAt s ((A p).1 (s p)) p := by
    refine hasFDerivAt_of_tendstoUniformlyOnFilter
      (f' := fun i z => (B i z).1 (v i z))
      (g' := fun p => (A p).1 (s p)) ?_ (d p hp)
      ((ho.eventually_mem hp).mono fun z hz => (ht z hz).tendsto_apply tendsto_const_nhds)
    rw [tendstoUniformlyOnFilter_iff_tendsto]
    exact (((hd p hp).contDiffAt.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds
      (hd p hp).tendsto).mono_right (nhds_le_uniformity _)
  exact ⟨s, fun p h => TendsCAt.succ_of_hasFDerivAt (ht p h).tendsto (d p h)
    ((ho.eventually_mem h).mono hp) (hd p h), fun p h => ⟨hp p h,
      tendsto_nhds_unique_of_eventuallyEq ((ha p h).snd.clm_apply (ht p h)).tendsto
        tendsto_const_nhds ((he p h).mono fun _ h => h.2)⟩⟩

end Connection

/-! ## Second-order system

The Hessian equation allows both order-zero and divergence terms;
the vector equation allows an order-zero term. This suits the formal
adjoint of the linearized constraints. The `Mode` index selects which
lower-order coefficient (respectively `a`, `b`, `c`).
-/

variable {n : ℕ} {x : V n}

@[expose] public section

abbrev Fields (n : ℕ) := V n → ℝ × V n
abbrev Index (n : ℕ) := Option (Fin n)

def field (y : Fields n) : Index n → V n → ℝ
  | none => fun z => (y z).1
  | some i => fun z => (y z).2 i

def pair (y w : Fields n) (x : V n) : ℝ :=
  field y none x * field w none x +
    ∑ i, field y (some i) x * field w (some i) x

inductive Mode (n : ℕ)
  | a
  | b (k : Fin n)
  | c
deriving Fintype

abbrev Coeff (n : ℕ) := Fin n → Fin n → Mode n → Fields n

def lower (A : Coeff n) (y : Fields n) (i j : Fin n) (x : V n) : ℝ :=
  pair y (A i j .a) x + ∑ k, -pd k (pair y (A i j (.b k))) x

structure Solution (A : Coeff n) (y : Fields n) (x : V n) : Prop where
  cd : ContDiffAt ℝ 2 y x
  sc (i j : Fin n) :
    pd j (pd i (field y none)) x + pd i (pd j (field y none)) x + lower A y i j x = 0
  vec (i j : Fin n) :
    -pd j (field y (some i)) x + -pd i (field y (some j)) x + pair y (A i j .c) x = 0

/-- First jet as an array (column `none` = value). -/
def state (y : Fields n) (x : V n) : Index n × Index n → ℝ
  | (a, none) => field y a x
  | (a, some i) => pd i (field y a) x

end

variable {y : Fields n} {A : Coeff n} {U S : Set (V n)}

lemma pair_eq (y w : Fields n) :
    pair y w = fun z => ∑ a, field y a z * field w a z := by
  funext z
  rw [Fintype.sum_option]
  rfl

lemma field_smul (c : ℝ) (a : Index n) : field (c • y) a = c • field y a := by
  cases a <;> rfl

lemma pair_smul (c : ℝ) (w : Fields n) : pair (c • y) w = c • pair y w := by
  rw [pair_eq, pair_eq]
  funext z
  simp only [field_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma pd_smul' (c : ℝ) (f : V n → ℝ) (i : Fin n) : pd i (c • f) = c • pd i f :=
  funext fun _ => pd_const_smul _

public lemma Solution.smul (h : Solution A y x) (c : ℝ) : Solution A (c • y) x := by
  refine ⟨h.cd.const_smul c, fun i j => ?_, fun i j => ?_⟩
  · have hl : lower A (c • y) i j x = c * lower A y i j x := by
      simp only [lower, pair_smul, pd_const_smul, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.mul_sum, mul_neg]
    simp only [hl, field_smul, pd_smul', Pi.smul_apply, smul_eq_mul, ← mul_add, h.sc, mul_zero]
  · simp only [pair_smul, field_smul, pd_smul', Pi.smul_apply, smul_eq_mul,
      ← mul_neg, ← mul_add, h.vec, mul_zero]

lemma state_smul (c : ℝ) : state (c • y) x = c • state y x := by
  funext ⟨a, b⟩
  cases b <;> simp only [state, Pi.smul_apply, field_smul, pd_const_smul]

public lemma state_zero (h : y =ᶠ[𝓝 x] 0) : state y x = 0 := by
  have he (a : Index n) : field y a =ᶠ[𝓝 x] 0 := by
    filter_upwards [h] with z hz
    cases a <;> simp [field, hz]
  funext p
  rcases p with ⟨a, _ | i⟩
  · exact (he a).self_of_nhds
  · simp only [state, (he a).pd_eq, pd_zero, Pi.zero_apply]

lemma field_cd {m : ℕ∞ω} (h : ContDiffAt ℝ m y x) :
    ∀ a, ContDiffAt ℝ m (field y a) x
  | none => h.fst
  | some i => contDiffAt_pi.mp h.snd i

lemma pd_diff (h : Solution A y x) (a : Index n) (i : Fin n) :
    DifferentiableAt ℝ (pd i (field y a)) x :=
  ((field_cd h.cd a).pd (m := 1) i (by decide)).differentiableAt (by decide)

public theorem momentum_deriv (h : ∀ᶠ z in 𝓝 x, Solution A y z) (i j k : Fin n) :
    pd k (pair y (A i j .c)) x =
      pd k (pd j (field y (some i))) x + pd k (pd i (field y (some j))) x := by
  have e : pair y (A i j .c) =ᶠ[𝓝 x]
      pd j (field y (some i)) + pd i (field y (some j)) := by
    filter_upwards [h] with z hz
    rw [Pi.add_apply]
    linear_combination hz.vec i j
  rw [e.pd_eq]
  exact pd_add (pd_diff h.self_of_nhds _ _) (pd_diff h.self_of_nhds _ _)

/-! ## Prolongation

Use the scalar equation and cyclically differentiated vector equations to
express all Hessians. Write these directly as rows acting on the first jet;
`derivR` differentiates a lower pairing by product rule. For equivalence
with the original PDE, retain the vector equation as an algebraic constraint.
-/

open ContinuousLinearMap Connection

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def columns : (Fin n → E) →L[ℝ] (V n →L[ℝ] E) :=
  ∑ i, smulRightL ℝ (V n) E (.proj i) ∘L .proj i

lemma columns_single (c : Fin n → E) (i : Fin n) :
    columns c (Pi.single i 1) = c i := by
  simp [columns, Pi.single_apply]

lemma ext_single (L M : V n →L[ℝ] E)
    (h : ∀ i, L (Pi.single i 1) = M (Pi.single i 1)) : L = M :=
  ContinuousLinearMap.ext fun v => by rw [clm_apply_eq_sum L, clm_apply_eq_sum M]; simp only [h]

def rows {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : Type} [Fintype α]
    (f : α → E →L[ℝ] F) : E →L[ℝ] (α → F) := pi f

end

local notation "J" => Index n × Index n → ℝ
local notation "Row" => J →L[ℝ] ℝ

def valR (a b : Index n) : Row := .proj (a, b)

def pairR (w : J) : Row :=
  ∑ a, w (a, none) • valR a none

def derivR (w : J) (i : Fin n) : Row :=
  ∑ a, (w (a, none) • valR a (some i) + w (a, some i) • valR a none)

abbrev Table (n : ℕ) := Fin n → Fin n → Mode n → Index n × Index n → ℝ

def table (A : Coeff n) (x : V n) : Table n :=
  fun i j q => state (A i j q) x

def lowerR (A : Table n) (i j : Fin n) : Row :=
  pairR (A i j .a) + ∑ k, -derivR (A i j (.b k)) k

def hessR (A : Table n) (i j : Fin n) : Index n → Row
  | none => (-1 / 2 : ℝ) • lowerR A i j
  | some k => (1 / 2 : ℝ) •
      (derivR (A k j .c) i + derivR (A k i .c) j - derivR (A i j .c) k)

def coeffR (A : Table n) (i : Fin n) : Index n × Index n → Row
  | (a, none) => valR a (some i)
  | (a, some j) => hessR A i j a

def vecR (A : Table n) (ij : Fin n × Fin n) : Row :=
  let (i, j) := ij;
  -(valR (some i) (some j)) + -(valR (some j) (some i)) + pairR (A i j .c)

def matrix (A : Table n) : System (V n) J (Fin n × Fin n → ℝ) :=
  (columns ∘L rows (fun i => rows (coeffR A i)),
   rows (vecR A))

public def prolong (A : Coeff n) (x : V n) : System (V n) J (Fin n × Fin n → ℝ) :=
  matrix (table A x)

lemma prolong_single (u : J) (i) :
    (prolong A x).1 u (Pi.single i 1) = rows (coeffR (table A x) i) u :=
  columns_single _ i

variable {w : Fields n}

lemma pair_state :
    pairR (state w x) (state y x) = pair y w x := by
  rw [pairR, sum_apply, pair_eq]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma deriv_state (hy : ContDiffAt ℝ 2 y x) (hw : ContDiffAt ℝ 1 w x) (i : Fin n) :
    derivR (state w x) i (state y x) = pd i (pair y w) x := by
  have dy a := (field_cd hy a).differentiableAt (by decide)
  have dw a := (field_cd hw a).differentiableAt (by decide)
  rw [derivR, sum_apply, pair_eq,
    pd_fun_sum (fun a _ => (dy a).fun_mul (dw a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_fun_mul (dy a) (dw a)]
  exact congrArg₂ (fun r s : ℝ => r + s) (mul_comm _ _) (mul_comm _ _)

lemma vec_state (i j : Fin n) :
    (prolong A x).2 (state y x) (i, j) =
      -pd j (field y (some i)) x + -pd i (field y (some j)) x + pair y (A i j .c) x := by
  rw [← pair_state]; rfl

public abbrev Regular (A : Coeff n) (x : V n) : Prop :=
  ∀ i j q, ContDiffAt ℝ 1 (A i j q) x

lemma hess_none (hr : Regular A x) (hy : ContDiffAt ℝ 2 y x) (i j : Fin n) :
    hessR (table A x) i j none (state y x) = (-1 / 2) * lower A y i j x := by
  simp only [hessR, lowerR, table, smul_apply, add_apply, sum_apply, neg_apply, smul_eq_mul,
    deriv_state hy (hr _ _ _), pair_state, lower]

lemma transport_hess (hr : Regular A x) (h : ∀ᶠ z in 𝓝 x, Solution A y z)
    (a : Index n) (i j : Fin n) :
    pd i (pd j (field y a)) x = hessR (table A x) i j a (state y x) := by
  have hy := h.self_of_nhds.cd
  have e a := pd_comm (field_cd hy a)
  cases a with
  | none =>
    rw [hess_none hr hy]
    linear_combination h.self_of_nhds.sc i j / 2 - e none j i / 2
  | some k =>
    -- Cyclic combination of differentiated vector equations
    simp only [hessR, table, smul_apply, add_apply, sub_apply, smul_eq_mul,
      deriv_state hy (hr _ _ _), momentum_deriv h]
    rw [e (some k) j i, e (some j) i k, e (some i) j k]
    ring

lemma state_cd (h : Solution A y x) : ContDiffAt ℝ 1 (state y) x := by
  rw [contDiffAt_pi]
  rintro ⟨a, _ | i⟩
  · exact (field_cd h.cd a).of_le (by decide)
  · exact (field_cd h.cd a).pd i (by decide)

public lemma parallel_state (hr : Regular A x) (h : ∀ᶠ z in 𝓝 x, Solution A y z) :
    Parallel (prolong A) (state y) x := by
  have dy := (state_cd h.self_of_nhds).differentiableAt (by decide)
  refine ⟨dy.hasFDerivAt.congr_fderiv (ext_single _ _ fun i => ?_), funext ?_⟩
  · rw [← pd, prolong_single]
    apply funext
    rintro ⟨a, _ | j⟩ <;> rw [← pd_apply dy]
    · rfl
    · exact transport_hess hr h a i j
  · rintro ⟨i, j⟩
    exact (vec_state i j).trans (h.self_of_nhds.vec i j)

/-! ### Reading off the section -/

variable {f : V n → Index n × Index n → ℝ}

def project (b : Index n) : J →L[ℝ] ℝ × V n :=
  (valR none b).prod (rows (fun i => valR (some i) b))

public def sectionOf (f : V n → J) : Fields n :=
  project none ∘ f

def slope : J →L[ℝ] (V n →L[ℝ] ℝ × V n) :=
  columns ∘L rows (fun i => project (some i))

lemma column (h : Parallel (prolong A) f x) (i : Fin n) :
    pd i f x = rows (coeffR (table A x) i) (f x) := by
  rw [pd, h.1.fderiv, prolong_single]

lemma slope_eq (h : Parallel (prolong A) f x) :
    HasFDerivAt (sectionOf f) (slope (f x)) x := by
  refine ((project none).hasFDerivAt.comp x h.1).congr_fderiv (ext_single _ _ fun i => ?_)
  rw [ContinuousLinearMap.comp_apply, prolong_single, slope, ContinuousLinearMap.comp_apply, columns_single]
  rfl

lemma field_section (a) :
    field (sectionOf f) a = fun z => f z (a, none) := by cases a <;> rfl

lemma pd_parallel (h : Parallel (prolong A) f x) (i : Fin n) (j) :
    pd i (fun z => f z j) x = coeffR (table A x) i j (f x) := by
  rw [pd_apply h.1.differentiableAt, column h]
  rfl

public lemma state_section (h : Parallel (prolong A) f x) : state (sectionOf f) x = f x := by
  funext ⟨a, b⟩
  cases b <;> simp only [state, field_section, pd_parallel h]
  rfl

/-! ### Coefficient regularity -/

variable {m : ℕ∞ω}

lemma cd_rows {P E F : Type} {α : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype α] {L : P → α → E →L[ℝ] F}
    (h : ∀ i, ContDiff ℝ m (fun z => L z i)) :
    ContDiff ℝ m (fun z => rows (L z)) :=
  (piEquivL ℝ E (fun _ : α => F)).contDiff.comp (contDiff_pi.mpr h)

lemma cd_matrix : ContDiff ℝ m (matrix (n := n)) := by
  have cv i j q k : ContDiff ℝ m (fun z : Table n => z i j q k) := by fun_prop
  have cp i j q : ContDiff ℝ m (fun z : Table n => pairR (z i j q)) :=
    .sum fun _ _ => (cv _ _ _ _).smul contDiff_const
  have cd i j q k : ContDiff ℝ m (fun z : Table n => derivR (z i j q) k) :=
    .sum fun _ _ => ((cv _ _ _ _).smul contDiff_const).add ((cv _ _ _ _).smul contDiff_const)
  unfold matrix
  refine ContDiff.prodMk (contDiff_const.clm_comp (cd_rows fun i => cd_rows ?_))
    (cd_rows fun ⟨i, j⟩ => contDiff_const.add (cp i j .c))
  rintro ⟨a, _ | j⟩
  · exact contDiff_const
  cases a with
  | none => exact ((cp i j .a).add (.sum fun k _ => (cd i j (.b k) k).neg)).const_smul _
  | some k => exact (((cd k j .c i).add (cd k i .c j)).sub (cd i j .c k)).const_smul _

section

variable {X E P : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

public lemma cd_der {f : P → X → E} {q : P × X}
    (hf : ContDiffAt ℝ m (uncurry f) q) (hm : m + 1 ≤ m) :
    ContDiffAt ℝ m (uncurry (fun p => fderiv ℝ (f p))) q :=
  ContDiffAt.fderiv (f := fun z : P × X => f z.1)
    (hf.comp (f := fun z => (z.1.1, z.2)) (q, q.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    contDiffAt_snd hm

public lemma cd_pd {g : P → V n → E} {p : P} (h : ContDiffAt ℝ m (uncurry g) (p, x))
    (hm : m + 1 ≤ m) (i : Fin n) :
    ContDiffAt ℝ m (fun z => pd i (g z.1) z.2) (p, x) :=
  (cd_der h hm).clm_apply contDiffAt_const

public lemma cd_prolong {B : P → Coeff n} {p : P}
    (h : ∀ i j q, ContDiffAt ℝ m (uncurry (fun z => B z i j q)) (p, x)) (hm : m + 1 ≤ m) :
    ContDiffAt ℝ m (uncurry (fun z => prolong (B z))) (p, x) := by
  refine cd_matrix.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    contDiffAt_pi.mpr fun q => contDiffAt_pi.mpr ?_)
  have hf a : ContDiffAt ℝ m (uncurry (fun z => field (B z i j q) a)) (p, x) := by
    cases a with
    | none => exact (h i j q).fst
    | some k => exact contDiffAt_pi.mp (h i j q).snd k
  rintro ⟨a, _ | k⟩
  · exact hf a
  · exact cd_pd (hf a) hm k

end

variable {Y : ι → Fields n} {B : ι → Coeff n}

public lemma t_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → V n → E} {g : V n → E}
    (h : TendsCAt (m + 1) l f g x) (i : Fin n) :
    TendsCAt m l (fun t => pd i (f t)) (pd i g) x :=
  (h.fderiv_right le_rfl).clm (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

lemma tends_prolong (h : ∀ i j q, TendsCAt (m + 1) l (fun t => B t i j q) (A i j q) x) :
    TendsCAt m l (fun t => prolong (B t)) (prolong A) x := by
  refine TendsCAt.post (.pi fun i => .pi fun j => .pi fun q => .pi ?_) cd_matrix.contDiffAt
  have hf a : TendsCAt (m + 1) l (fun t => field (B t i j q) a) (field (A i j q) a) x := by
    cases a with
    | none => exact (h i j q).fst
    | some k => exact (h i j q).snd.apply k
  rintro ⟨a, _ | k⟩
  · exact (hf a).of_le le_self_add
  · exact t_pd (hf a) k

lemma cd_prolong_one
    (d : ∀ i j q, ContDiffAt ℝ (m + 1) (A i j q) x) : ContDiffAt ℝ m (prolong A) x :=
  (tends_prolong (l := pure ()) (B := fun _ => A) (A := A)
    (fun i j q => (d i j q).tendsCAt)).contDiffAt

/-! ## Consequences -/

-- Parallel section bootstraps; value column gains one derivative further.

lemma gain {k : ℕ} (d : ∀ i j q, ContDiffAt ℝ (k + 1) (A i j q) x)
    (h : ∀ᶠ z in 𝓝 x, Parallel (prolong A) f z) : ContDiffAt ℝ ((k + 1 : ℕ) + 1) (sectionOf f) x := by
  refine contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨slope ∘ f, ⟨_, h, fun _ hz => slope_eq hz⟩, ?_⟩
  rw [Nat.cast_add_one]
  exact slope.contDiff.contDiffAt.comp _ (Connection.boot (cd_prolong_one d) h)

/-- Converse to `parallel_state`. -/
public lemma solution_of_parallel (hr : Regular A x)
    (h : ∀ᶠ z in 𝓝 x, Parallel (prolong A) f z) :
    Solution A (sectionOf f) x := by
  have hx := h.self_of_nhds
  have cy : ContDiffAt ℝ 2 (sectionOf f) x := gain (k := 0) hr h
  refine ⟨cy, fun i j => ?_, fun i j => ?_⟩
  · have e : pd j (field (sectionOf f) none) =ᶠ[𝓝 x]
        fun z => f z (none, some j) :=
      h.mono fun _ hz => congrFun (state_section hz) (none, some j)
    have eq : pd i (pd j (field (sectionOf f) none)) x =
        (-1 / 2 : ℝ) * lower A (sectionOf f) i j x := by
      rw [e.pd_eq, pd_parallel hx]
      exact (state_section hx) ▸ hess_none hr cy i j
    rw [pd_comm (field_cd cy none) j i, eq]
    ring
  · rw [← vec_state, state_section hx, hx.2]
    rfl

lemma par_germ (hr : Regular A x) (h : ∀ᶠ z in 𝓝 x, Solution A y z) :
    ∀ᶠ z in 𝓝 x, Parallel (prolong A) (state y) z := by
  have hw : ∀ᶠ z in 𝓝 x, Regular A z := by
    simp only [Regular, eventually_all]
    exact fun i j q => (hr i j q).eventually (by decide)
  exact (hw.and h.eventually_nhds).mono fun _ e => parallel_state e.1 e.2

public theorem boot {k : ℕ} (h : ∀ᶠ z in 𝓝 x, Solution A y z)
    (d : ∀ i j q, ContDiffAt ℝ k (A i j q) x) :
    ContDiffAt ℝ (k + 1) y x := by
  cases k with
  | zero => exact h.self_of_nhds.cd.of_le (by decide)
  | succ k =>
    exact gain (by simpa only [Nat.cast_succ] using d)
      (par_germ (fun i j q => (d i j q).of_le (by simp)) h)

public theorem vanish
    (h : ∀ p ∈ S, ∀ᶠ z in 𝓝 p, Solution A y z)
    (d : ∀ p ∈ S, ∀ i j q, ContDiffAt ℝ 1 (A i j q) p)
    (hs : IsPreconnected S) (hx : x ∈ S) (hz : state y x = 0) :
    EqOn y 0 S := by
  intro p hp
  have he := Connection.zeros (A := prolong A) (s := state y) ?_ hs hx hz hp
  · exact congrArg (project none) he
  · intro z hw
    exact (((cd_prolong_one (m := 0) (d z hw)).eventually (by decide)).mono
      fun _ h => h.continuousAt).and (par_germ (d z hw) (h z hw))

theorem convergence [NeBot l] (ho : IsOpen U) (hs : IsPreconnected U) (hx : x ∈ U)
    (he : ∀ p ∈ U, ∀ᶠ z in l ×ˢ 𝓝 p, Solution (B z.1) (Y z.1) z.2)
    (d : ∀ p ∈ U, ∀ i j q, TendsCAt 1 l (fun t => B t i j q) (A i j q) p)
    {s : J} (h : Tendsto (fun t => state (Y t) x) l (𝓝 s)) :
    ∃ y, TendsCOn 2 l Y y U ∧ state y x = s ∧ ∀ p ∈ U, Solution A y p := by
  have ha p hp := tends_prolong (m := 0) (d p hp)
  have he' p (hp : p ∈ U) :
      ∀ᶠ z in l ×ˢ 𝓝 p, Parallel (prolong (B z.1)) (state (Y z.1)) z.2 := by
    have hr : ∀ᶠ z in l ×ˢ 𝓝 p, Regular (B z.1) z.2 := by
      simp only [Regular, eventually_all]
      exact fun i j q => (d p hp i j q).eventually_contDiffAt le_rfl (by decide)
    exact (hr.and (he p hp).eventually_snd).mono fun _ h => parallel_state h.1 h.2
  obtain ⟨f, ht, hall⟩ := Connection.convergence ho hs hx ha he' h
  have hg p (hp : p ∈ U) := (ho.eventually_mem hp).mono hall
  refine ⟨sectionOf f, fun p hp => ?_, (state_section (hall x hx)).trans
    (tendsto_nhds_unique ((ht x hx).tendsto_apply tendsto_const_nhds) h),
    fun p hp => solution_of_parallel (fun i j q => (d p hp i j q).contDiffAt) (hg p hp)⟩
  exact TendsCAt.succ_of_hasFDerivAt ((ht p hp).clm (project none)).tendsto
    ((he' p hp).mono fun _ => slope_eq) ((hg p hp).mono fun _ => slope_eq) ((ht p hp).clm slope)

variable {u : Ultrafilter ι}

/-- Compactness given normalization of the first jet at one point. -/
public theorem compact (ho : IsOpen U) (hs : IsPreconnected U) (hx : x ∈ U)
    (he : ∀ p ∈ U, ∀ᶠ z in (u : Filter ι) ×ˢ 𝓝 p, Solution (B z.1) (Y z.1) z.2)
    (d : ∀ p ∈ U, ∀ i j q, TendsCAt 1 u (fun t => B t i j q) (A i j q) p)
    (h1 : ∀ᶠ t in (u : Filter ι), ‖state (Y t) x‖ = 1) :
    ∃ y, TendsCOn 2 u Y y U ∧ ‖state y x‖ = 1 ∧ ∀ p ∈ U, Solution A y p := by
  obtain ⟨s, hn, h⟩ := (isCompact_sphere 0 1).ultrafilter_le_nhds
    (u.map fun t => state (Y t) x) (le_principal_iff.mpr
     ((eventually_map.mpr h1).mono fun _ h => by simpa))
  obtain ⟨y, ht, hy, he⟩ := convergence ho hs hx he d h
  exact ⟨y, ht, by simpa [hy] using hn, he⟩

public lemma normalization (h : state y x ≠ 0) :
    ‖state (‖state y x‖⁻¹ • y) x‖ = 1 := by
  rw [state_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
  exact norm_ne_zero_iff.mpr h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FiniteType
