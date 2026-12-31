module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Play
public import OAI.NumberTheory.Langlands.Expanded
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.Jensen.Integrate
import OAI.NumberTheory.Langlands.JensenMarks

/-!
Ordinary generators work inside the full larger FB system.

As in JointAt.formal, pull sample tests to all rows, then integrate.
Here we must match sections along restriction of evaluations; we only
need an a.e. identity separately at each classical point.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands


open Filter _root_.MeasureTheory Arith
open scoped Topology

lemma _root_.OAI.NumberTheory.Langlands.LMS.Disintegration.ae_subseq {C : Ac} [Tensor C] [Rows C] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : LMS C} {L : Ω → LMS C} (d : S.Disintegration μ L)
    {A y} {x : ℕ → S A} (hx : Tendsto x atTop (𝓝 y)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ t ∂μ, Tendsto (fun n => d.rep (x (φ n)) t)
      atTop (𝓝 (d.rep y t)) := by
  have h : TendstoInMeasure μ (fun n t => dist (d.rep (x n) t) (d.rep y t) ^ 2) atTop
      (fun _ => 0) := by
    apply tendstoInMeasure_iff_measureReal_norm.mpr
    intro ε he
    have lim : Tendsto (fun n => dist (x n) y ^ 2 / ε) atTop (𝓝 0) := by
      simpa using ((tendsto_iff_dist_tendsto_zero.mp hx).pow 2).div_const ε
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) lim
    rw [le_div_iff₀' he, ← d.integral_dist_sq]
    simp only [sub_zero, Real.norm_eq_abs, abs_pow, abs_dist]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
      (d.integrable_dist_sq ..) ε
  obtain ⟨φ, k, hφ⟩ := h.exists_seq_tendsto_ae
  exact ⟨φ, k, hφ.mono fun t ht => tendsto_iff_dist_tendsto_zero.mpr (by simpa using ht.sqrt)⟩

variable [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]
  [LMS.HaveSections.{0,0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]

variable [EvalSimplex]

omit [LMS.HaveSections] in
lemma Mic.preserves {R : Arith} {v : R.Place} (m : Mic v C) :
    MeasurePreserving m.π (evalLaw C) v.law := by
  let f e := (m.π e).len
  have ct : Continuous f := by
    refine continuous_pi fun X => ?_
    by_cases h : v.IsLocal X
    · obtain ⟨Y, _, k⟩ := m.lengths X h
      exact (continuous_evlen Y).congr k
    · exact (continuous_const (y := (0 : ℝ))).congr fun e => ((m.π e).isState.off h).symm
  have bary X (h : v.IsLocal X) : (∫ e, f e X ∂evalLaw C) = v.len X := by
    obtain ⟨Y, len, eq⟩ := m.lengths X h
    simp_rw [show ∀ e, f e X = evlen e Y from fun e => (eq e).symm]
    rw [integral_evlen, len]
  obtain ⟨q, _, mp, eq⟩ := EvalSimplex.unique v _ f ct (fun _ => EvalExtreme.isExtreme _) bary
  rwa [show m.π = q from funext fun e => v.evalData.inj (eq e).symm]

lemma Mic.rel {R : Arith} {v : R.Place} (m : Mic v C) (s : SampleArray C)
    {A} (x : v.system A) :
    s.sections.Rel (m.emb x) (fun e => m.probe s e (v.sections.rep x (m.π e))) := by
  obtain ⟨y, pt, l⟩ := mem_closure_iff_seq_limit.mp (v.denseRange_pt A x)
  obtain ⟨φ, hφ, a⟩ := v.sections.ae_subseq l
  obtain ⟨ψ, hψ, b⟩ := s.sections.ae_subseq
    ((m.emb.isometry A).continuous.continuousAt.tendsto.comp (l.comp hφ.tendsto_atTop))
  filter_upwards [m.preserves.quasiMeasurePreserving.ae a, b] with e he ke
  apply tendsto_nhds_unique ke
  apply (((m.probe s e).isometry A).continuous.continuousAt.tendsto.comp
    (he.comp hψ.tendsto_atTop)).congr
  intro n
  obtain ⟨z,hz⟩ := pt (φ (ψ n))
  simp only [Function.comp_apply]
  rw [← hz, Place.Lat.rep_pt, m.probe_pt s e ⟨z⟩, m.emb_pt ⟨z⟩, s.rep_point]
  rfl

open Jensen BLine

omit [EvalSimplex] [LMS.CompletionTheory] [LMS.RevalueAPI] [LMS.HaveSections] in
private lemma spread_reindex {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {E D : Type} {U : Set (BLine K)}
    {X : E → Type} [∀ e, MetricSpace (X e)]
    {x : ∀ e, K → X e} (hx : Spread U x) (π : D → E) :
    Spread U (fun e => x (π e)) where
  range q hq := (hx.range q hq).imp fun _ h => h.mono fun _ k e => k (π e)
  small z hz ε he := (hx.small z hz ε he).mono fun _ k e => k (π e)

variable {B : Base} {p : Nat.Primes}
  {S : Study (Tilt p (Cp p))} {U : Set (BLine (Tilt p (Cp p)))}
  {m : Marking B}

theorem Mic.live [IsAlgClosed (Tilt p (Cp p))] [GraphedAPI]
    (M : Mic (B.prime p) C)
    (h : m.JointAt p) (a : m.SoundAt p)
    (s : SampleArray C)
    (c : ∀ e, (FB.system (s e).D).Convolution) (d : S.Domain U) :
    On (FB.system C) U (graphed M.emb U (m.ordinary p S U)) := by
  let g (e) : Rack.Gens (s.system e) (Tilt p (Cp p)) :=
    fun A => graphed (M.probe s e) U (m.expanded p (M.π e) S U) ((s.rows e).row A)
  have hg (e) : On (s.system e) U (g e) :=
    (GraphedAPI.preserve (M.probe s e) (c e) d.isOpen (h.expanded _ d)
      (a.expanded.tame _ d)).pull_rows (s.rows e)
  apply On.of_printedGens _ d.isOpen
  apply On.of_disintegrated d.isOpen s.sections.toDisintegration hg
  intro _ _ hy
  cases hy with
  | put hx =>
    refine ⟨_, (spread_reindex hx.1.spread M.π).of_le (fun e _ _ => ((M.probe s e).dist_map ..).le),
      fun e => (hg e).markOn ?_, fun z => M.rel s _⟩
    exact mem_graphed (M.probe s e) (g := m.expanded p (M.π e) S U) (.inr ⟨_, hx, rfl⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
