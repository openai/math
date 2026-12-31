module

public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.RadialHomotopy
public import OAI.Analysis.HeatKernel.Positive
public import OAI.Analysis.Calculus.JetBounds.BoundedUniformContinuity
public import OAI.Analysis.Calculus.RightDerivative.Calculus
public import OAI.Analysis.VectorCalculus.Identities
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SmoothPayloads

/-!
# Passive shots

The real parabolic problem for a single packet journey. Unknown is a closed
two-form in moving affine coordinates. Pose, bookings and climate enter only
via two coefficients: vector drift and (time varying) diffusion matrix.

Spatial domain is **all** of ℝ³ (no periodization). All fields are smooth to
every order; the estimates are at each finite grade, measured by the global
`bcNorm` (unit-radius jets). A point important to regularity of the game is
that we also estimate first variation **through this same grade**.

Here we set up tools for calculus of time paths (`Moves`) and spatial
operators, culminating in the generator `gen` and solution interfaces.
See [ExistenceOfParabolicSolve.lean](ParabolicEvolution/ExistenceOfParabolicSolve.lean) for the existence proof.
-/

open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ParabolicEvolution

open Set Filter
open scoped Topology FastVector FastNormed

abbrev grade := 1000000
abbrev Sheet := Sm grade
abbrev Lane := Breeze grade
abbrev Mat3 := Mat 3 3
abbrev Wire := Lane × Cad Mat3

/-- Diffusion matrix used by the solver. -/
def G (w : Wire) (t : ℝ) : Mat3 := (2 : ℝ)⁻¹ • (w.2 t + transp (w.2 t))

def rhs (w : Wire) (t : ℝ) (f : Sheet) : R3 → R3 :=
  matrixLap (G w t) f + curl (fun x => cross (w.1 t x) (f x))

/-- Solenoidal. -/
abbrev Sol (f : Sheet) := coordDivergence f = 0

/-! ## Paths of smooth fields -/

-- Cache instances in the PDE development.
namespace FastSheet

variable {m : ℕ}

cached_group high (Sm m)
cached_action high ℝ (Sm m)

end FastSheet

open scoped FastSheet

section Paths

variable {a b c d : ℝ}

/-- Right continuous, sitting in a compact set. -/
structure Stage (a b : ℝ) {E : Type} [TopologicalSpace E] (f : ℝ → E) : Prop where
  right : ContinuousOnR f (Icc a b)
  range : ∃ s, IsCompact s ∧ MapsTo f (Icc a b) s

namespace Stage

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {f : ℝ → E} {g : ℝ → F}

lemma cont (h : ContinuousOn f (Icc a b)) : Stage a b f :=
  ⟨continuousOnR_of_continuousOn h, _, isCompact_Icc.image_of_continuousOn h, mapsTo_image ..⟩

lemma const (x : E) : Stage a b (fun _ => x) := cont continuousOn_const

lemma cad [RegularSpace E] (h : IsCad f) : Stage a b f :=
  ⟨fun _ _ => (h.right _).mono_left (nhdsWithin_mono _ inter_subset_right), _,
    h.compact, fun _ _ => subset_closure (mem_range_self _)⟩

lemma mono (h : Stage a b f) (i : Icc c d ⊆ Icc a b) : Stage c d f :=
  let ⟨s, hs, e⟩ := h.range
  ⟨h.right.mono i, s, hs, fun _ ht => e (i ht)⟩

lemma prod (hf : Stage a b f) (hg : Stage a b g) :
    Stage a b (fun t => (f t, g t)) :=
  let ⟨_, hs, e⟩ := hf.range
  let ⟨_, hr, d⟩ := hg.range
  ⟨hf.right.prodMk hg.right, _, hs.prod hr, fun _ ht => ⟨e ht, d ht⟩⟩

lemma map (hf : Stage a b f) {L : E → F} (h : Continuous L) :
    Stage a b (fun t => L (f t)) :=
  let ⟨_, hs, e⟩ := hf.range
  ⟨continuous_comp_continuousOnR h hf.right, _, hs.image h, fun _ ht => mem_image_of_mem _ (e ht)⟩

lemma mapTime (hf : Stage a b f) (L : ℝ × E → F)
    (h : ContinuousOn L (Icc a b ×ˢ univ)) :
    Stage a b (fun t => L (t, f t)) := by
  obtain ⟨s, hs, e⟩ := hf.range
  have h' := h.mono (prod_mono_right (subset_univ s))
  refine ⟨fun t ht => ?_, _, (isCompact_Icc.prod hs).image_of_continuousOn h',
    fun _ ht => mem_image_of_mem _ ⟨ht, e ht⟩⟩
  exact (h (t, f t) ⟨ht, trivial⟩).comp (f := fun t => (t, f t))
    (continuousWithinAt_id.prodMk (hf.right t ht)) (fun _ p => ⟨p.1, trivial⟩)

end

variable {E : Type} [NormedAddCommGroup E] {f g : ℝ → E}

lemma add (hf : Stage a b f) (hg : Stage a b g) : Stage a b (fun t => f t + g t) :=
  (hf.prod hg).map continuous_add

lemma bound (h : Stage a b f) : ∃ C, ∀ t ∈ Icc a b, ‖f t‖ ≤ C :=
  let ⟨_, hs, e⟩ := h.range
  let ⟨_, k⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  ⟨_, fun _ ht => k _ (e ht)⟩

lemma int (h : Stage a b f) (ab : a ≤ b) : IntervalIntegrable f MeasureTheory.volume a b :=
  let ⟨_, k⟩ := h.bound
  h.right.intervalIntegrable ab k

lemma prim [NormedSpace ℝ E] [CompleteSpace E] (h : Stage a b f) (ab : a ≤ b) :
    HasDerivR (fun t => ∫ s in a..t, f s) f (Icc a b) :=
  h.right.hasDerivR_integral (h.int ab)

end Stage

/-! ## Moving in every grade -/

/-- Identify any other grade. -/
def pr (k : ℕ) : Sheet ≃ₗ[ℝ] Sm k where
  toFun := Sm.atOrder k
  invFun := Sm.atOrder grade
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k : ℕ) (x y : Sheet)

/-- Norm of a field through grade `k`. -/
abbrev mass (k : ℕ) (x : Sheet) := ‖pr k x‖

@[simp] lemma mass_zero : mass k 0 = 0 := norm_zero
@[simp] lemma mass_smul (r : ℝ) : mass k (r • x) = |r| * mass k x :=
  norm_smul r (pr k x)

lemma mass_nonneg : 0 ≤ mass k x := norm_nonneg _

lemma mass_sum {ι : Type*} (s : Finset ι) (f : ι → Sheet) :
    mass k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass k (f i) := by
  simp only [mass, map_sum]
  exact norm_sum_le ..

variable {k x y} {f g u v : ℝ → Sheet}

lemma mass_add {A B} (hx : mass k x ≤ A) (hy : mass k y ≤ B) : mass k (x + y) ≤ A + B :=
  (norm_add_le (pr k x) (pr k y)).trans (add_le_add hx hy)

lemma mass_sub {A B} (hx : mass k x ≤ A) (hy : mass k y ≤ B) : mass k (x - y) ≤ A + B :=
  (norm_sub_le (pr k x) (pr k y)).trans (add_le_add hx hy)

/-- Regularity to ask of velocities (and forcing terms) on [a, b]. -/
def Calm (a b : ℝ) (f : ℝ → Sheet) : Prop :=
  ∀ k, Stage a b (fun t => pr k (f t))

/-- Continuity in every grade. -/
def Steady (a b : ℝ) (f : ℝ → Sheet) : Prop :=
  ∀ k, ContinuousOn (fun t => pr k (f t)) (Icc a b)

/-- `Moves a b f u`: `f` is a trajectory with velocity `u` on [a, b]. -/
def Moves (a b : ℝ) (f u : ℝ → Sheet) : Prop :=
  ∀ k, HasDerivR (fun t => pr k (f t)) (fun t => pr k (u t)) (Icc a b)

lemma Steady.calm (h : Steady a b f) : Calm a b f := fun k => .cont (h k)

lemma Calm.lane (f : Lane) : Calm a b f := fun k => .cad (f.isCad_all k)
lemma Calm.const (x : Sheet) : Calm a b (fun _ => x) := fun _ => .const _

lemma Calm.mono (h : Calm a b f) (i : Icc c d ⊆ Icc a b) : Calm c d f :=
  fun k => (h k).mono i

lemma Calm.add (hf : Calm a b f) (hg : Calm a b g) : Calm a b (fun t => f t + g t) :=
  fun k => (hf k).add (hg k)

namespace Moves

lemma steady (h : Moves a b f u) : Steady a b f := fun k => (h k).cont

lemma const (x : Sheet) : Moves a b (fun _ => x) (fun _ => 0) :=
  fun k => HasDerivR.const (pr k x) _

lemma add (hf : Moves a b f u) (hg : Moves a b g v) :
    Moves a b (fun t => f t + g t) (fun t => u t + v t) :=
  fun k => (hf k).add (hg k)

lemma sub (hf : Moves a b f u) (hg : Moves a b g v) :
    Moves a b (fun t => f t - g t) (fun t => u t - v t) :=
  fun k => (hf k).sub (hg k)

lemma smul (hf : Moves a b f u) (r : ℝ) :
    Moves a b (fun t => r • f t) (fun t => r • u t) :=
  fun k => (hf k).map (r • ContinuousLinearMap.id ℝ _)

lemma mono (h : Moves a b f u) (i : Icc c d ⊆ Icc a b) : Moves c d f u :=
  fun k => (h k).mono i

lemma congr (h : Moves a b f u) (e : EqOn g f (Icc a b)) (e' : EqOn v u (Ico a b)) :
    Moves a b g v := by
  intro k
  apply HasDerivR.congr (f := fun t => pr k (f t)) _ (fun _ ht => congrArg _ (e ht))
    (fun _ _ => rfl)
  refine .of_right (h k).cont fun t ht => ?_
  rw [e' ht]
  exact (h k).right ht

lemma vel (h : Moves a b f u) (e : ∀ t ∈ Ico a b, u t = v t) : Moves a b f v :=
  h.congr (fun _ _ => rfl) (fun _ ht => (e _ ht).symm)

lemma eval (h : Moves a b f u) (x : R3) :
    HasDerivR (fun t => f t x) (fun t => u t x) (Icc a b) :=
  (h 0).map (Sm.eval x)

lemma bound (h : Moves a b f u) (ab : a ≤ b)
    {g d : ℝ → ℝ} (hg : HasDerivR g d (Icc a b))
    (hu : ∀ t ∈ Ico a b, mass k (u t) ≤ d t) :
    mass k (f b) ≤ mass k (f a) + (g b - g a) := by
  have hg' : HasDerivR (fun t => mass k (f a) + (g t - g a)) d (Icc a b) :=
    ((HasDerivR.const _ _).add (hg.sub (.const (g a) _))).congr
      (fun _ _ => rfl) (fun _ _ => by simp)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (h k).cont
    (fun _ => (h k).right) (by simp [mass]) hg'.cont (fun _ => hg'.right) hu ⟨ab, le_rfl⟩

lemma linear (h : Moves a b f u) (ab : a ≤ b) {C : ℝ}
    (hu : ∀ t ∈ Ico a b, mass k (u t) ≤ C) :
    mass k (f b - f a) ≤ C * (b - a) :=
  norm_image_sub_le_of_norm_deriv_right_le_segment (h k).cont (fun _ => (h k).right)
    hu b ⟨ab, le_rfl⟩

end Moves

/-! ### Completeness and primitives -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x y d : ℝ → E}

lemma lineR (v : E) (I : Set ℝ) : HasDerivR (· • v) (fun _ => v) I :=
  ⟨(continuous_id.smul continuous_const).continuousOn, fun t _ => by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).hasDerivWithinAt
      (s := I ∩ Ici t)⟩

lemma uniqueR (hx : HasDerivR x d (Icc a b)) (hy : HasDerivR y d (Icc a b)) (ha : x a = y a) :
    EqOn x y (Icc a b) :=
  fun _ => eq_of_has_deriv_right_eq (fun _ => hx.right) (fun _ => hy.right) hx.cont hy.cont ha _

lemma reflectR (L : E →ₗᵢ[ℝ] F) (h : HasDerivR (L ∘ x) (L ∘ d) (Icc a b)) :
    HasDerivR x d (Icc a b) := by
  have i := L.isometry.isEmbedding
  refine ⟨i.continuousOn_iff.mpr h.cont, fun t ht => ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, i.tendsto_nhds_iff,
    show L ∘ slope x t = slope (L ∘ x) t from
      funext fun s => (L.toLinearMap.slope_comp x t s).symm]
  exact hasDerivWithinAt_iff_tendsto_slope.mp (h.deriv _ ht)
end

lemma Moves.unique (hf : Moves a b f u) (hg : Moves a b g u) (ha : f a = g a) :
    EqOn f g (Icc a b) :=
  uniqueR (hf grade) (hg grade) ha

abbrev Tower (k : ℕ) := BUC k R3 R3

lemma assemble (z : ∀ k, Tower k) (e : ∀ k, ⇑(z k) = z 0) :
    ∃ x : Sheet, ∀ k, Sm.buc (pr k x) = z k :=
  ⟨Sm.mk (z 0) (fun k => e k ▸ (z k).bc), fun k => DFunLike.coe_injective (e k).symm⟩

/-- Assemble a trajectory for a given velocity and initial datum. -/
lemma Calm.primitive (h : Calm a b u) (ab : a ≤ b) (x : Sheet) :
    ∃ f, Moves a b f u ∧ f a = x := by
  have ex (k) : ∃ z, HasDerivR z (fun t => Sm.buc (pr k (u t))) (Icc a b) ∧
      z a = Sm.buc (pr k x) :=
    have hh := (((h k).map Sm.buc.continuous).prim ab).add (.const (Sm.buc (pr k x)) _)
    ⟨_, hh.congr (fun _ _ => rfl) (fun _ _ => (add_zero _).symm), by simp⟩
  choose z hz za using ex
  -- All the `z` coincide on the interval, by evaluating.
  have ef t (ht : t ∈ Icc a b) :=
    assemble (fun k => z k t) fun k => funext fun p =>
      uniqueR ((hz k).map (BUC.evalCLM ℝ p)) ((hz 0).map (BUC.evalCLM ℝ p))
        (by rw [za, za]; rfl) ht
  choose! f e using ef
  refine ⟨f, fun k => reflectR Sm.buc
    ((hz k).congr (fun _ ht => e _ ht k) (fun _ _ => rfl)), ?_⟩
  exact Sm.buc.injective ((e a ⟨le_rfl, ab⟩ grade).trans (za grade))

/-- Sufficient to test a velocity on point evaluations (using a primitive). -/
lemma Moves.of_eval (ab : a ≤ b) (hu : Calm a b u)
    (he : ∀ p, HasDerivR (fun t => f t p) (fun t => u t p) (Icc a b)) : Moves a b f u := by
  obtain ⟨g, hg, ga⟩ := hu.primitive ab (f a)
  exact hg.congr (fun _ ht => Sm.ext fun p => uniqueR (he p) (hg.eval p) (by rw [ga]) ht)
    (fun _ _ => rfl)

lemma complete (z : ℕ → Sheet) (hc : ∀ k, CauchySeq fun n => pr k (z n)) :
    ∃ x : Sheet, ∀ k, Tendsto (fun n => pr k (z n)) atTop (𝓝 (pr k x)) := by
  choose w hw using fun k => cauchySeq_tendsto_of_complete
    (Sm.buc.isometry.uniformContinuous.comp_cauchySeq (hc k))
  have he (p) (k) : Tendsto (fun n => z n p) atTop (𝓝 (w k p)) :=
    without_expected_type ((BUC.evalCLM ℝ p).continuous.tendsto (w k)).comp (hw k)
  obtain ⟨x, hx⟩ := assemble w fun _ => funext fun p =>
    tendsto_nhds_unique (he p _) (he p _)
  refine ⟨x, fun k => Sm.buc.isometry.isEmbedding.tendsto_nhds_iff.mpr ?_⟩
  rw [hx]
  exact hw k

/-! ## Mapping paths

Compare these tools for applying operators to a trajectory `f`:

* `Moves.map` is for an operator fixed in time.
* `Moves.family` handles linear dependence on a parameter.
* `Moves.run` is for varying contractions with known strong derivative
  (but no need for their operator-norm continuity within a grade).

Similarly for `Calm`. The first two allow for grade losses in the
operator bounds; the third will serve for translation and heat.
-/

abbrev Op := Sheet →ₗ[ℝ] Sheet

def BoundedOp (L : Op) : Prop :=
  ∀ k, ∃ l C, ∀ x, mass k (L x) ≤ C * mass l x

def regrade (k l : ℕ) : Op ≃ₗ[ℝ] (Sm l →ₗ[ℝ] Sm k) :=
  (pr l).arrowCongr (pr k)

lemma BoundedOp.find {L : Op} (h : BoundedOp L) (k) :
    ∃ l, Continuous (regrade k l L) := by
  obtain ⟨l, _, b⟩ := h k
  exact ⟨l, ((regrade k l L).mkContinuous _ (fun x => b ((pr l).symm x))).continuous⟩

lemma Calm.map (hf : Calm a b f) {L} (h : BoundedOp L) : Calm a b (fun t => L (f t)) :=
  fun k =>
    let ⟨l, c⟩ := h.find k
    (hf l).map c

lemma Moves.map (hf : Moves a b f u) {L} (h : BoundedOp L) :
    Moves a b (fun t => L (f t)) (fun t => L (u t)) :=
  fun k =>
    let ⟨l, c⟩ := h.find k
    (hf l).map ⟨_, c⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A A' : ℝ → E}

def BoundedFamily (L : E →ₗ[ℝ] Op) : Prop :=
  ∀ k, ∃ l C, ∀ s x, mass k (L s x) ≤ C * ‖s‖ * mass l x

def bundle {k l : ℕ} {C : ℝ} {L : E →ₗ[ℝ] Op}
    (h : ∀ s x, mass k (L s x) ≤ C * ‖s‖ * mass l x) :
    E →L[ℝ] Sm l →L[ℝ] Sm k :=
  ((regrade k l).toLinearMap.comp L).mkContinuous₂ C (fun s x => h s ((pr l).symm x))

lemma Calm.family (hf : Calm a b f) {L} (h : BoundedFamily L) (ha : Stage a b A) :
    Calm a b (fun t => L (A t) (f t)) := fun k =>
  let ⟨l, _, c⟩ := h k
  (ha.prod (hf l)).map (((bundle c).continuous.comp continuous_fst).clm_apply continuous_snd)

lemma clmR {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L L' : ℝ → E →L[ℝ] F} {I : Set ℝ}
    (h : HasDerivR L L' I) (ha : HasDerivR A A' I) :
    HasDerivR (fun t => L t (A t)) (fun t => L' t (A t) + L t (A' t)) I :=
  ⟨h.cont.clm_apply ha.cont, fun t ht => (h.deriv t ht).clm_apply (ha.deriv t ht)⟩

lemma Moves.family (hf : Moves a b f u) {L} (h : BoundedFamily L)
    (ha : HasDerivR A A' (Icc a b)) :
    Moves a b (fun t => L (A t) (f t)) (fun t => L (A' t) (f t) + L (A t) (u t)) := by
  intro k
  obtain ⟨l, _, c⟩ := h k
  exact without_expected_type clmR (ha.map (bundle c)) (hf l)

end

section
variable {L : ℝ → Op}

def Contract (L : Op) : Prop := ∀ k x, mass k (L x) ≤ mass k x

lemma Contract.bounded {L : Op} (h : Contract L) : BoundedOp L :=
  fun k => ⟨k, 1, fun x => (h k x).trans_eq (one_mul _).symm⟩

lemma joint (hn : ∀ t, Contract (L t)) (hc : ∀ x, Steady a b (fun t => L t x)) (k) :
    ContinuousOn (fun p : ℝ × Sm k => regrade k k (L p.1) p.2) (Icc a b ×ˢ univ) :=
  continuousOn_prod_of_continuousOn_lipschitzOnWith' _ 1
    (fun t _ => lipschitzOnWith_iff_norm_sub_le.mpr fun x _ y _ => by
      rw [← map_sub, NNReal.coe_one, one_mul]
      exact hn t k ((pr k).symm _))
    (fun x _ => hc ((pr k).symm x) k)

/-- Product rule in the strong sense: a slope argument. -/
lemma chainR {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : ℝ → E →ₗ[ℝ] E}
    (hj : ContinuousOn (fun p : ℝ × E => J p.1 p.2) (Icc a b ×ˢ univ))
    {K : ℝ → E → E} (hd : ∀ x, HasDerivR (fun t => J t x) (fun t => K t x) (Icc a b))
    {z d : ℝ → E} (hz : HasDerivR z d (Icc a b)) :
    HasDerivR (fun t => J t (z t)) (fun t => J t (d t) + K t (z t)) (Icc a b) := by
  refine ⟨hj.comp (continuousOn_id.prodMk hz.cont) (fun _ h => ⟨h, trivial⟩), fun t ht => ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hz' := hasDerivWithinAt_iff_tendsto_slope.mp (hz.deriv t ht)
  have hc := hj (t, d t) ⟨ht, trivial⟩
  have h := hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨continuousWithinAt_id.tendsto.prodMk_nhds hz',
      eventually_mem_nhdsWithin.mono fun _ h => ⟨h.1.1, trivial⟩⟩)
  refine (h.add (hasDerivWithinAt_iff_tendsto_slope.mp ((hd (z t)).deriv t ht))).congr fun s => ?_
  simp only [Function.comp_apply, slope_def_module, map_smul, map_sub, ← smul_add,
    id_eq, sub_add_sub_cancel]

lemma Calm.run (hf : Calm a b f) (hn : ∀ t, Contract (L t))
    (hc : ∀ x, Steady a b (fun t => L t x)) :
    Calm a b (fun t => L t (f t)) :=
  fun k => (hf k).mapTime _ (joint hn hc k)

lemma Moves.run (hf : Moves a b f u) (hn : ∀ t, Contract (L t)) {K : ℝ → Sheet → Sheet}
    (hd : ∀ x, Moves a b (fun t => L t x) (fun t => K t x)) :
    Moves a b (fun t => L t (f t)) (fun t => L t (u t) + K t (f t)) :=
  fun k => chainR (J := fun t => regrade k k (L t))
    (K := fun t x => pr k (K t ((pr k).symm x)))
    (joint hn (fun x => (hd x).steady) k) (fun x => hd ((pr k).symm x) k) (hf k)

end

end Paths

section
/-! ## Spatial operators -/

variable (i j : Fin 3) (A B : Mat3) (p : R3) (x y : Sheet) (k : ℕ)

def D (i : Fin 3) : Op where
  toFun x := Sm.mk (partialDeriv i x) fun _ => (x.bc _).partialDeriv i
  map_add' x y := Sm.ext fun _ => partialDeriv_add i (x.differentiable _) (y.differentiable _)
  map_smul' r x := Sm.ext fun z => partialDeriv_const_smul i r x z

@[simp] lemma coe_D : ⇑(D i x) = partialDeriv i x := rfl

lemma D_D : D i (D j x) = D j (D i x) :=
  Sm.ext fun _ => partialDeriv_comm _ _ (x.bc 2).contDiff.contDiffAt

lemma mass_iff {C : ℝ} : mass k x ≤ C ↔ JetBoundOn k 1 1 x univ C :=
  (pr k x).norm_le_iff

lemma mass_jet : JetBoundOn k 1 1 x univ (mass k x) := (mass_iff _ _).mp le_rfl

lemma mass_D : mass k (D i x) ≤ (k + 1 : ℝ) * mass (k + 1) x := by
  rw [mass_iff, coe_D, ← pdCost_unit]
  exact (mass_jet _ _).partialDeriv i zero_lt_one

/-- Matrix Laplacian on fields. -/
def K : Mat3 →ₗ[ℝ] Op :=
  ∑ i, ∑ j, (mentryCLM ℝ i j).toLinearMap.smulRight (D i ∘ₗ D j)

lemma K_eq : K A x = ∑ i, ∑ j, mentry A i j • D i (D j x) := by
  simp only [K, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rfl

lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Sheet) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p :=
  map_sum (Sm.eval p) f s

@[simp] lemma coe_K : ⇑(K A x) = matrixLap A x := by
  funext z
  simp only [K_eq, sum_apply, Sm.smul_apply, coe_D, matrixLap]

lemma mass_triple {f : Fin 3 → Sheet} {C : ℝ} (h : ∀ i, mass k (f i) ≤ C) :
    mass k (∑ i, f i) ≤ 3 * C :=
  (mass_sum ..).trans ((Finset.sum_le_sum (fun i _ => h i)).trans (by simp))

lemma mass_factor {r C B : ℝ} (hr : |r| ≤ C) (hx : mass k x ≤ B) :
    mass k (r • x) ≤ C * B := by
  rw [mass_smul]
  exact mul_le_mul hr hx (mass_nonneg ..) ((abs_nonneg _).trans hr)

lemma mass_K_basic {C : ℝ} (h : ∀ i j, mass k (D i (D j x)) ≤ C) :
    mass k (K A x) ≤ 9 * ‖A‖ * C := by
  rw [K_eq, show 9 * ‖A‖ * C = 3 * (3 * (‖A‖ * C)) from by ring]
  exact mass_triple _ (fun i => mass_triple _ fun j =>
    mass_factor _ _ (norm_mentry_le A i j) (h i j))

def kFee (k : ℕ) : ℝ := 9 * ((k : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 1)

lemma mass_K : mass k (K A x) ≤ kFee k * ‖A‖ * mass (k + 2) x :=
  (mass_K_basic A x k fun i j => (mass_D i _ k).trans (mul_le_mul_of_nonneg_left
    (mass_D j x (k + 1)) (by positivity))).trans_eq (by unfold kFee; ring)

lemma bounded_K : BoundedFamily K := fun k => ⟨_, _, fun A x => mass_K A x k⟩

/-- Directional derivative. -/
def T : R3 →ₗ[ℝ] Op :=
  ∑ i, (EuclideanSpace.proj i).toLinearMap.smulRight (D i)

lemma T_eq : T p x = ∑ i, p i • D i x := by
  simp only [T, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rfl

lemma coe_T : ⇑(T p x) = advect (fun _ => p) x := by
  funext z
  simp only [T_eq, sum_apply, Sm.smul_apply, coe_D, advect]

lemma T_apply (z) : T p x z = fderiv ℝ x z p :=
  (congrFun (coe_T ..) z).trans (advect_eq_fderiv ..)

lemma bounded_T : BoundedFamily T := by
  intro k
  refine ⟨k + 1, ((3 : ℕ) : ℝ) * pdCost k 1 1, fun p x => ?_⟩
  rw [mass_iff, coe_T]
  exact (JetBoundOn.const p).advect (mass_jet x _) zero_lt_one

def ConstantCoeff (L : Op) : Prop := ∀ i x, D i (L x) = L (D i x)

lemma ConstantCoeff.K_comm {L : Op} (h : ConstantCoeff L) (A : Mat3) (x : Sheet) :
    K A (L x) = L (K A x) := by
  simp only [K_eq, h _ _, map_sum, map_smul]

lemma ConstantCoeff.T_comm {L : Op} (h : ConstantCoeff L) (p : R3) (x : Sheet) :
    T p (L x) = L (T p x) := by
  simp only [T_eq, h _ _, map_sum, map_smul]

lemma cc_D : ConstantCoeff (D i) := fun _ _ => D_D ..
lemma cc_K : ConstantCoeff (K A) := fun i _ => ((cc_D i).K_comm ..).symm

/-! ### Drift and its divergence structure -/

/-- Cross product. -/
def twist : Sheet →ₗ[ℝ] Op :=
  LinearMap.mk₂ ℝ (fun x y => Sm.mk _ fun _ => (x.bc _).cross (y.bc _))
    (fun x y z => Sm.ext fun p => cross_add_left (x p) (y p) (z p))
    (fun c x y => Sm.ext fun p => cross_smul_left c (x p) (y p))
    (fun x y z => Sm.ext fun p => cross_add_right (x p) (y p) (z p))
    (fun c x y => Sm.ext fun p => cross_smul_right c (x p) (y p))

lemma mass_twist : mass k (twist x y) ≤ mass k x * mass k y :=
  (mass_iff _ _).mpr ((mass_jet x k).cross (mass_jet y k))

def rot : Op where
  toFun x := Sm.mk (curl x) (fun _ => (x.bc _).curl)
  map_add' x y := Sm.ext fun _ => curl_op.add (x.differentiable _) (y.differentiable _)
  map_smul' r x := Sm.ext fun p => curl_op.const_smul r x p

lemma rot_eq : rot x = ∑ i, D i (twist (Sm.const (unitVec i)) x) := by
  refine Sm.ext fun p => ?_
  change curl x p = _
  rw [sum_apply, curl_op.eq, diffOp]
  exact Finset.sum_congr rfl fun i _ => (partialDeriv_clm i (curlCoeff i) (x.differentiable p)).symm

lemma mass_rot : mass k (rot x) ≤ 3 * (k + 1 : ℝ) * mass (k + 1) x := by
  rw [mass_iff, ← pdCost_unit]
  exact (mass_jet x _).curl zero_lt_one

lemma bounded_rot : BoundedOp rot := fun k => ⟨_, _, fun x => mass_rot x k⟩

lemma mass_const : mass k (Sm.const p) = ‖p‖ := Sm.norm_const (m := k) p

/-- Flux through axis `i`; see `eddy_eq`. -/
def flux (i : Fin 3) (x y : Sheet) := twist (Sm.const (unitVec i)) (twist x y)

lemma mass_flux : mass k (flux i x y) ≤ mass k x * mass k y :=
  (mass_twist (Sm.const (unitVec i)) (twist x y) k).trans (by
    rw [mass_const, norm_unitVec, one_mul]; exact mass_twist ..)

/-- Drift operator: curl of the cross product. -/
def eddy := twist.compr₂ rot

lemma eddy_eq : eddy x y = ∑ i, D i (flux i x y) := rot_eq (twist x y)

lemma mass_eddy :
    mass k (eddy x y) ≤ 3 * (k + 1 : ℝ) * (mass (k + 1) x * mass (k + 1) y) :=
  (mass_rot (twist x y) k).trans (mul_le_mul_of_nonneg_left (mass_twist x y _) (by positivity))

lemma Sol.eddy_const {x : Sheet} (hx : Sol x) (p : R3) :
    eddy (Sm.const p) x = -T p x := by
  refine Sm.ext fun z => ?_
  rw [Sm.neg_apply, coe_T]
  exact (curl_cross (differentiableAt_const p) (x.differentiable z)).trans
    (by rw [advect_const, coordDivergence_op.const, hx]; simp)

variable {a b : ℝ} {f g : ℝ → Sheet}

lemma Calm.twisted (hf : Calm a b f) (hg : Calm a b g) :
    Calm a b (fun t => twist (f t) (g t)) := by
  intro k
  let L := twist ∘ₗ (pr k).symm.toLinearMap
  let B := bundle (k := k) (l := k) (L := L) (C := 1) (fun x y =>
    (mass_twist ((pr k).symm x) y k).trans_eq (by rw [one_mul]; rfl))
  exact ((hf k).prod (hg k)).map ((B.continuous.comp continuous_fst).clm_apply continuous_snd)

lemma Calm.drift (hf : Calm a b f) (hg : Calm a b g) :
    Calm a b (fun t => eddy (f t) (g t)) :=
  (hf.twisted hg).map bounded_rot

lemma Calm.diffuse {A} (hf : Calm a b f) (ha : Stage a b A) :
    Calm a b (fun t => K (A t) (f t)) :=
  hf.family bounded_K ha

/-! ### Closure of the fields -/

def divergence (m : ℕ) : Sm m →ₗ[ℝ] R3 → ℝ where
  toFun x := coordDivergence x
  map_add' x y := funext fun p => coordDivergence_op.add (x.differentiable p) (y.differentiable p)
  map_smul' c x := funext fun p => coordDivergence_op.const_smul c x p

def solenoidal (m : ℕ) := (divergence m).ker

def divEval (p : R3) : Sm 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous ((LinearMap.proj p).comp (divergence 1))
    _ (fun x => ((x.bound.coordDivergence (k := 0) zero_lt_one) p trivial).norm_le)

lemma sol_iff : Sol x ↔ ∀ p, divEval p (pr 1 x) = 0 :=
  funext_iff

lemma sol_zero : Sol 0 := (solenoidal grade).zero_mem

lemma Sol.add {x y} (hx : Sol x) (hy : Sol y) : Sol (x + y) :=
  (solenoidal grade).add_mem hx hy

lemma Sol.sub {x y} (hx : Sol x) (hy : Sol y) : Sol (x - y) :=
  (solenoidal grade).sub_mem hx hy

lemma Sol.smul {x} (hx : Sol x) (r : ℝ) : Sol (r • x) :=
  (solenoidal grade).smul_mem r hx

lemma sol_triple {f : Fin 3 → Sheet} (h : ∀ i, Sol (f i)) : Sol (∑ i, f i) :=
  (solenoidal grade).sum_mem fun i _ => h i

lemma Sol.spatial {x} (hx : Sol x) (i) : Sol (D i x) :=
  funext fun p => (coordDivergence_op.partialDeriv_comm i
    (x.bc 2).contDiff.contDiffAt).symm.trans (by simp [hx])

lemma Sol.diffuse {x} (hx : Sol x) (A) : Sol (K A x) := by
  rw [K_eq]
  exact sol_triple fun i => sol_triple fun _ => .smul ((hx.spatial _).spatial i) _

lemma sol_eddy : Sol (eddy x y) :=
  funext fun _ => coordDivergence_curl ((twist x y).bc 2).contDiff.contDiffAt

lemma Moves.closed (h : Moves a b f g) (hx : Sol (f a)) (hg : ∀ t ∈ Ico a b, Sol (g t))
    {t} (ht : t ∈ Icc a b) : Sol (f t) := by
  refine (sol_iff _).mpr fun p => ?_
  have d := (h 1).map (divEval p)
  rw [constant_of_has_deriv_right_zero d.cont _ t ht]
  · exact (sol_iff _).mp hx p
  · intro s hs
    rw [← (sol_iff _).mp (hg _ hs) p]
    exact d.right hs

/-! ### Translation -/

def shift (p : R3) : Op where
  toFun x := Sm.mk _ fun _ => (x.bc _).shift p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shift_apply (z) : shift p x z = x (p + z) := rfl

lemma contract_shift : Contract (shift p) :=
  fun k x => ((Sm.buc (pr k x)).norm_shift p).le

lemma continuous_shift : Continuous (fun p => pr k (shift p x)) :=
  Sm.buc.isometry.isEmbedding.continuous_iff.mpr (Sm.buc (pr k x)).continuous_shift

@[simp] lemma shift_zero : shift 0 x = x :=
  Sm.ext fun _ => by rw [shift_apply, zero_add]

lemma steady_shift {p} (hc : ContinuousOn p (Icc a b)) (x : Sheet) :
    Steady a b (fun t => shift (p t) x) :=
  fun k => (continuous_shift x k).comp_continuousOn hc

lemma moves_shift {p q} (ab : a ≤ b) (hd : HasDerivR p q (Icc a b)) (hq : Stage a b q) (x) :
    Moves a b (fun t => shift (p t) x) (fun t => shift (p t) (T (q t) x)) := by
  refine .of_eval ab (((Calm.const x).family bounded_T hq).run
    (fun _ => contract_shift _) (steady_shift hd.cont)) fun z => ?_
  exact ⟨x.continuous.comp_continuousOn (hd.cont.add continuousOn_const),
    fun t ht => by
      rw [shift_apply, T_apply]
      exact (x.differentiable _).hasFDerivAt.comp_hasDerivWithinAt t ((hd.deriv t ht).add_const z)⟩

lemma Moves.shifted {p q} (hf : Moves a b f g) (ab : a ≤ b)
    (hd : HasDerivR p q (Icc a b)) (hq : Stage a b q) :
    Moves a b (fun t => shift (p t) (f t))
      (fun t => shift (p t) (g t + T (q t) (f t))) :=
  (hf.run (fun _ => contract_shift _) (moves_shift ab hd hq)).vel fun _ _ => (map_add ..).symm

lemma T_unitVec : T (unitVec i) x = D i x :=
  Sm.ext fun z => T_apply (unitVec i) x z

/-- Get commutation with derivatives by differentiating commutation with shifts. -/
lemma cc_of_shift (L : Op) (hb : BoundedOp L)
    (h : ∀ p x, shift p (L x) = L (shift p x)) : ConstantCoeff L := by
  intro i x
  let p (t : ℝ) : R3 := t • unitVec i
  have hp : HasDerivR p (fun _ => unitVec i) (Icc 0 1) := lineR ..
  have s := moves_shift zero_le_one hp (.const _)
  have g := (s x).map hb
  simp_rw [← h _ x] at g
  have ht : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have e := (uniqueDiffWithinAt_Ici _).eq_deriv _ ((s (L x) 0).right ht) ((g 0).right ht)
  simpa only [p, zero_smul, shift_zero, T_unitVec] using (pr 0).injective e

/-! ### Equation generator -/

def symPart : Mat3 →L[ℝ] Mat3 :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ + transpCLM ℝ)

lemma norm_symPart : ‖symPart A‖ ≤ ‖A‖ := by
  change ‖(2 : ℝ)⁻¹ • (A + transp A)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans_eq
    (by rw [norm_transp]; ring)

variable (w v : Wire) (t : ℝ)

lemma cad_G : IsCad (G w) := w.2.isCad.map symPart.continuous

lemma stage_G : Stage a b (G w) := .cad (cad_G w)

lemma norm_G_le : ‖G w t‖ ≤ ‖w.2‖ :=
  (norm_symPart (w.2 t)).trans (w.2.norm_apply_le t)

lemma G_add : G (w + v) t = G w t + G v t :=
  map_add symPart (w.2 t) (v.2 t)

lemma G_sub : G (w - v) t = G w t - G v t :=
  map_sub symPart (w.2 t) (v.2 t)

lemma G_smul (s : ℝ) : G (s • w) t = s • G w t :=
  map_smul symPart s (w.2 t)

/-- PDE generator, linear in the wire. -/
def gen (t : ℝ) : Wire →ₗ[ℝ] Op where
  toFun w := K (G w t) + eddy (w.1 t)
  map_add' w v := by
    simp only [G_add, Prod.fst_add, Breeze.add_apply, map_add]
    exact add_add_add_comm ..
  map_smul' s w := by
    simp only [G_smul, Prod.smul_fst, Breeze.smul_apply, map_smul,
      RingHom.id_apply, smul_add]

lemma gen_eq : gen t w x = K (G w t) x + eddy (w.1 t) x := rfl

lemma coe_gen : ⇑(gen t w x) = rhs w t x := by
  funext p
  rw [gen_eq, Sm.add_apply, coe_K]
  rfl

lemma Sol.generate {x} (hx : Sol x) (w t) : Sol (gen t w x) :=
  (hx.diffuse _).add (sol_eddy _ _)

lemma Calm.generate (h : Calm a b f) (w : Wire) :
    Calm a b (fun s => gen s w (f s)) :=
  (h.diffuse (stage_G w)).add ((Calm.lane w.1).drift h)

lemma Sol.recenter {x} (hx : Sol x) (w t p) :
    gen t w x = K (G w t) x - T p x + eddy (w.1 t - Sm.const p) x := by
  rw [gen_eq, map_sub, LinearMap.sub_apply, hx.eddy_const]
  abel

end

/-! ## Solution interface -/

structure Padded (a b : ℝ) (x : Lane) : Prop where
  before {t} : t < a → x t = 0
  after {t} : b ≤ t → x t = x b

/-- A trajectory on the whole line, evolving on `[a, b]`. -/
structure Report (a b : ℝ) (z : Sheet) (x : Lane) (d : ℝ → Sheet) : Prop where
  pad : Padded a b x
  start : x a = z
  closed (t) : Sol (x t)
  motion : Moves a b x d

abbrev Solves (a b : ℝ) (w : Wire) (z : Sheet) (x : Lane) : Prop :=
  Report a b z x (fun t => gen t w (x t))

/-- Solve for one cradle. -/
def flow (a b : ℝ) (w : Wire) (z : Sheet) : Lane :=
  Classical.epsilon fun x => Solves a b w z x

/-- With forcing `F`. -/
abbrev IVP (a b : ℝ) (w : Wire) (p : Sheet) (F : ℝ → Sheet) (x : Lane) :=
  Report a b p x (fun t => gen t w (x t) + F t)

abbrev Linearized (a b : ℝ) (w : Wire) (z : Sheet) (dw : Wire) (dz : Sheet) (y : Lane) :=
  IVP a b w dz (fun t => gen t dw (flow a b w z t)) y

def tangent (a b : ℝ) (w : Wire) (z : Sheet) (dw : Wire) (dz : Sheet) : Lane :=
  Classical.epsilon fun y => Linearized a b w z dw dz y

/-- Trim a solenoidal report to the given packet radius. -/
def cut (R : ℝ) (x : Lane) : PktStream grade R :=
  Classical.epsilon fun y => ∀ t, ⇑(y t) = trim 0 (R / 2) R (x t)

structure Span (a b : ℝ) : Prop where
  le : a ≤ b
  length : b - a ≤ 1

structure Elliptic (a b : ℝ) (w : Wire) (σ : ℝ) : Prop where
  span : Span a b
  pos : 0 < σ
  lower (t) : t ∈ Ico a b → σ ^ 2 • 1 ≤ G w t

end StableCascade.ParabolicEvolution

end

end OAI.MathematicalPhysics.NavierStokes
