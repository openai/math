module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatToneAux
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.WW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

/-!
# A cone abstraction for estimating sums and integrals

Unifies adding white and deterministic estimates for fields. The estimates are
joint in a parameter set P, while integrability is per-param. We use convex
separation after retaining finitely many params. To pass back to a joint WW bound
(with arbitrarily small loss) we use finite dimensionality of the tests.

For use within the pricing proofs (`ToneBasic`). Also other technical
lemmas later in the file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter

section
open Torus

variable {P A B : Type} [Fintype A] [Fintype B]
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section WW

lemma WW.real_smul {m : P → A → B → ℂ} {c : ℝ} (h : WW c m) (r : ℝ) :
    WW (|r| * c) (r • m) := by
  simpa using! h.smul (r : ℂ)

private lemma tiny {c d : ℝ} (hcd : c < d) {f : ℝ → ℝ} (hf : Continuous f)
    (h : f 0 = c) : ∃ ε > 0, f ε ≤ d := by
  have ht := (hf.tendsto 0).mono_left (@nhdsWithin_le_nhds ℝ _ 0 (Set.Ioi 0))
  obtain ⟨ε, hε, he⟩ := (eventually_mem_nhdsWithin.and <|
    ht.eventually (gt_mem_nhds (h.trans_lt hcd))).exists
  exact ⟨ε, hε, le_of_lt he⟩

/-- Reduce to finitely many parameters: net in a finite-dimensional matrix space;
then crude cost on the approximation error. -/
lemma ww_of_approx {c d : ℝ} (hcd : c < d) {m : P → A → B → ℂ}
    (h : ∀ (F : Finset P), ∀ ε > 0, ∃ n : P → A → B → ℂ,
      WW (c+ε) n ∧ ∀ p ∈ F, ∀ a b, ‖m p a b - n p a b‖ ≤ ε) :
    WW d m := by
  have hk : IsCompact (closure (Set.range m)) := by
    refine (isCompact_closedBall 0 (1 + (c+1))).closure_of_subset ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨n, hn, he⟩ := h {p} 1 zero_lt_one
    have hz := add_nonneg zero_le_one hn.nonneg
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hz).mpr fun a =>
      (pi_norm_le_iff_of_nonneg hz).mpr fun b => ?_
    exact (norm_le_norm_sub_add _ _).trans (add_le_add
      (he p (Finset.mem_singleton_self _) a b)
      ((norm_entry _ _ _).trans (hn.op_le p)))

  obtain ⟨ε, hε, hd⟩ := tiny (f := fun e =>
    c+e + Fintype.card A * (√(Fintype.card B) * (e+e)))
    hcd (by fun_prop) (by simp only [add_zero, mul_zero])
  have hcov : closure (Set.range m) ⊆ ⋃ p, Metric.ball (m p) ε := by
    intro z hz
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp hz ε hε
    exact Set.mem_iUnion.mpr ⟨p, hp⟩
  obtain ⟨F, hF⟩ := hk.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcov
  have hr (p : P) : ∃ p' ∈ F, ‖m p - m p'‖ < ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using hF (subset_closure (Set.mem_range_self p))
  choose r hr he using hr
  obtain ⟨n, hn, hn'⟩ := h F ε hε
  rw [← add_sub_cancel (fun p => n (r p)) m]
  refine ((hn.compParam r).add (ww_coarse (by positivity) ?_)).mono hd
  intro p a
  refine rss_le_const (by positivity) fun b =>
    (norm_sub_le_norm_sub_add_norm_sub _ (m (r p) a b) _).trans ?_
  exact add_le_add
    ((norm_le_pi_norm ((m p - m (r p)) a) b).trans ((norm_le_pi_norm _ a).trans (he p).le))
    (hn' _ (hr p) a b)

end WW

abbrev Checks (P A B : Type) (d : ℕ) (E : Type) :=
  ℝ → (P → A → B → X d → E) → Prop

-- Include CPer in every check.

omit [Fintype A] [Fintype B] [NormedSpace ℝ E] in
def CP (f : P → A → B → X d → E) : Prop := ∀ p a b, CPer (f p a b)

/-- Convex-cone properties of a cost check. The last condition is a
closure condition, relative to fields satisfying continuity/periodicity
itself; product topology in parameters, uniform topology on the torus;
allow a small loss in the cost. -/
structure ConeCheck (q : Checks P A B d E) : Prop where
  cp {c f} : q c f → CP f
  zero : q 0 0
  add {c f c' g} : q c f → q c' g → q (c+c') (f+g)
  smul {c f} (r : ℝ) : q c f → q (|r| * c) (r • f)
  mono {c c' f} : q c f → c ≤ c' → q c' f
  approx {c c' : ℝ} {f} (hf : CP f) (hcc : c < c') :
    (∀ (F : Finset P), ∀ ε > 0, ∃ g, q (c+ε) g ∧
      ∀ p ∈ F, ∀ a b x, ‖f p a b x - g p a b x‖ ≤ ε) → q c' f

namespace ConeCheck

variable {q : Checks P A B d E}

omit [Fintype A] [Fintype B] in
lemma sum (hq : ConeCheck q) {ι : Type} {s : Finset ι}
    {f : ι → P → A → B → X d → E} {c : ι → ℝ} (hf : ∀ i ∈ s, q (c i) (f i)) :
    q (∑ i ∈ s, c i) (fun p a b x => ∑ i ∈ s, f i p a b x) := by
  simpa only [Finset.sum_fn] using sum_induction₂ q hq.add hq.zero hf

omit [Fintype A] [Fintype B] in
lemma first : ConeCheck (fun _ f => CP f : Checks P A B d E) where
  cp h := h
  zero _ _ _ := CPer.zero
  add h g _ _ _ := (h ..).add (g ..)
  smul r h _ _ _ := (h ..).smul r
  mono h _ := h
  approx h _ _ := h

omit [Fintype A] [Fintype B] [NormedSpace ℝ E] in
private lemma rms_add {ι : Type} [Fintype ι] {f g : ι → X d → E}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    rss (fun i => mass (f i + g i)) ≤ rss (fun i => mass (f i)) + rss (fun i => mass (g i)) :=
  le_trans (rss_mono fun i =>
    (Real.norm_of_nonneg (mass_nonneg _)).trans_le
      ((mass_add (hf i) (hg i)).trans (le_abs_self _))) (rss_add ..)

/-- Deterministic checks: take `τ = id` for L², constant for pointwise. -/
lemma rms (p : P) {τ : X d → X d} (hτ : Continuous τ) :
    ConeCheck (fun c f => CP f ∧ rss (fun i : A × B => mass (f p i.1 i.2 ∘ τ)) ≤ c :
      Checks P A B d E) where
  cp := And.left
  zero := ⟨fun _ _ _ => CPer.zero, by
    change rss (fun _ : A × B => mass (0 : X d → E)) ≤ _
    rw [mass_zero]
    exact rss_zero.le⟩
  mono h hc := ⟨h.1, h.2.trans hc⟩
  add h k := ⟨fun _ _ _ => (h.1 ..).add (k.1 ..),
    (rms_add (fun i : A × B => (h.1 p i.1 i.2).1.comp hτ)
      (fun i => (k.1 p i.1 i.2).1.comp hτ)).trans (add_le_add h.2 k.2)⟩
  smul {c f} r h := ⟨fun _ _ _ => (h.1 ..).smul r, by
    change rss (fun i : A × B => mass (r • (f p i.1 i.2 ∘ τ))) ≤ _
    simp only [mass_smul, rss_mul, Real.norm_eq_abs, abs_abs]
    exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)⟩
  approx {c c' f} hf hcc h := by
    obtain ⟨ε, hε, hd⟩ := tiny (f := fun e => c+e + √(Fintype.card (A×B)) * e)
      hcc (by fun_prop) (by simp only [add_zero, mul_zero])
    obtain ⟨g, hg, he⟩ := h {p} ε hε
    have hsub (i : A × B) := ((hf p i.1 i.2).sub (hg.1 p i.1 i.2)).1.comp hτ
    refine ⟨hf, ?_⟩
    rw [← add_sub_cancel g f]
    refine (rms_add (fun i : A × B => (hg.1 p i.1 i.2).1.comp hτ) hsub).trans
      ((add_le_add hg.2 (rss_le_const hε.le ?_)).trans hd)
    exact fun i => (Real.norm_of_nonneg (mass_nonneg _)).trans_le
      (mass_le (hsub i) (fun x => he p (by simp) _ _ (τ x)))

lemma point (p : P) (x : X d) :
    ConeCheck (fun c f => CP f ∧ rss (fun i : A × B => f p i.1 i.2 x) ≤ c :
      Checks P A B d E) := by
  simpa only [Function.comp_def, mass_const, rss_norm] using
    (rms (A := A) (B := B) (E := E) p (τ := fun _ => x) continuous_const)

omit [Fintype A] [Fintype B] in
lemma white {J K I : Type} [Fintype J] [Fintype K] [Fintype I]
    {s : (X d → E) → I → ℂ} (hs : Sample s)
    (a : J → K → A) (b : J → K → B) (i : J → K → I) :
    ConeCheck fun c f => CP f ∧ WW c (fun (p : P) j k =>
      s (f p (a j k) (b j k)) (i j k)) := by
  let L (f : P → A → B → X d → E) (p : P) (j : J) (k : K) :=
    s (f p (a j k) (b j k)) (i j k)
  change ConeCheck fun c f => CP f ∧ WW c (L f)
  refine ⟨fun h => h.1, ⟨fun _ _ _ => CPer.zero, ?_⟩, ?_, ?_,
    fun h hc => ⟨h.1, h.2.mono hc⟩, ?_⟩
  · simp only [L, Pi.zero_apply, hs.zero]
    exact ww_zero
  · intro c f c' g hf hg
    have e : L (f+g) = L f + L g := by
      funext p j k
      exact congrFun (hs.add (hf.1 ..) (hg.1 ..)) (i j k)
    exact ⟨fun _ _ _ => (hf.1 ..).add (hg.1 ..), e.symm ▸ hf.2.add hg.2⟩
  · intro c f r hf
    have e : L (r • f) = r • L f := by
      funext p j k
      exact congrFun (hs.smul r (hf.1 ..)) (i j k)
    exact ⟨fun _ _ _ => (hf.1 ..).smul r, e.symm ▸ hf.2.real_smul r⟩
  · intro c c' f hf hcc h
    refine ⟨hf, ww_of_approx hcc (fun F ε hε => ?_)⟩
    obtain ⟨g, hg, he⟩ := h F ε hε
    refine ⟨_, hg.2, fun p hp j k => ?_⟩
    have hc := (hf p (a j k) (b j k)).sub (hg.1 p (a j k) (b j k))
    have hd := (hs.bound hc).trans (mass_le hc.1 (he p hp _ _))
    rw [hs.sub (hf ..) (hg.1 ..)] at hd
    exact (le_rss _ (i j k)).trans hd

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y}

private lemma cone_integral [CompleteSpace E] {s : Set E} (hz : 0 ∈ s)
    (hadd : ∀ x ∈ s, ∀ y ∈ s, x+y ∈ s)
    (hsm : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ s, t • x ∈ s)
    {f : Y → E} (hf : Integrable f ν) (h : ∀ᵐ y ∂ν, f y ∈ s) :
    (∫ y, f y ∂ν) ∈ closure s := by
  have hc : Convex ℝ s := fun _ hx _ hy _ _ ha hb _ =>
    hadd _ (hsm _ ha _ hx) _ (hsm _ hb _ hy)
  by_contra hn
  obtain ⟨L, u, hl, hr⟩ := geometric_hahn_banach_point_closed hc.closure isClosed_closure hn
  have hu : u < 0 := by simpa using hr _ (subset_closure hz)
  rw [← L.integral_comp_comm hf] at hl
  refine (hl.trans hu).not_ge (integral_nonneg_of_ae (h.mono fun y hy => ?_))
  change 0 ≤ L (f y)
  by_contra! hn
  have := hr _ (subset_closure <| hsm _ (div_nonneg_of_nonpos hu.le hn.le) _ hy)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne] at this
  exact this.false

variable [FiniteDimensional ℝ E]

open TopologicalSpace in
private lemma cont_asm {Z : Type} [MetricSpace Z] [Nonempty Z] [CompactSpace Z]
    {f : Y → C(Z, E)} (hf : ∀ z, AEStronglyMeasurable (fun y => f y z) ν) :
    AEStronglyMeasurable f ν := by
  borelize E C(Z, E)
  let g : C(Z, E) → ℕ → E := fun F i => F (denseSeq Z i)
  have hc : Continuous g := continuous_pi fun _ => by fun_prop
  have he : MeasurableEmbedding g := hc.measurableEmbedding fun F G h =>
    DFunLike.coe_injective <| (denseRange_denseSeq Z).equalizer F.continuous G.continuous h
  exact (he.aemeasurable_comp_iff.mp
    (AEMeasurable.of_eval fun _ => (hf _).aemeasurable)).aestronglyMeasurable

structure Dom (ν : Measure Y) (f : Y → X d → E) : Prop where
  cp : ∀ᵐ y ∂ν, CPer (f y)
  asm : ∀ x, AEStronglyMeasurable (fun y => f y x) ν
  bd : ∃ c, Integrable c ν ∧ ∀ᵐ y ∂ν, ∀ x, ‖f y x‖ ≤ c y

omit [FiniteDimensional ℝ E] in
lemma Dom.integral_cper {f : Y → X d → E} (h : Dom ν f) :
    CPer (fun x => ∫ y, f y x ∂ν) := by
  obtain ⟨c, hc, hb⟩ := h.bd
  exact ⟨continuous_of_dominated h.asm (fun x => hb.mono fun _ hy => hy x)
    hc (h.cp.mono fun _ hy => hy.1),
    fun x k => integral_congr_ae (h.cp.mono fun _ hy => hy.2 x k)⟩

private abbrev Box (d : ℕ) := Metric.closedBall (0 : X d) Real.pi

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private def restrict (f : X d → E) : C(↥(Box d), E) :=
  ContinuousMap.mkD (fun x => f x) 0

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private lemma restrict_app {f : X d → E} (h : CPer f) (x) : restrict f x = f x :=
  ContinuousMap.mkD_apply_of_continuous (h.1.comp continuous_subtype_val)

private lemma Dom.box {f : Y → X d → E} (h : Dom ν f) :
    Integrable (fun y => restrict (f y)) ν := by
  have : Nonempty ↥(Box d) := ⟨0, Metric.mem_closedBall_self Real.pi_pos.le⟩
  obtain ⟨c, hc, hb⟩ := h.bd
  refine hc.mono' (cont_asm fun x => (h.asm x).congr
    (h.cp.mono fun _ hy => (restrict_app hy x).symm)) ?_
  filter_upwards [h.cp, hb] with y hy hby
  apply (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hby 0))).mpr
  exact fun x => by rw [restrict_app hy]; exact hby x

private abbrev TestSpace (F : Finset P) (A B : Type) (d : ℕ) (E : Type) [TopologicalSpace E] :=
  ℝ × ((F × A × B) → C(↥(Box d), E))

/-- Passing a check through an integral. We take the integral over a
finite parameter test set in the space of continuous functions;
done via convex separation with the cost bound itself included as
one of the coordinates. Thus the closure hypothesis in exactly the
needed topology (including cost). -/
lemma integral (hq : ConeCheck q) {c : Y → ℝ} (hc : Integrable c ν)
    {f : Y → P → A → B → X d → E}
    (hf : ∀ p a b, Dom ν (fun y => f y p a b))
    (h : ∀ᵐ y ∂ν, q (c y) (f y)) {r : ℝ} (hr : ∫ y, c y ∂ν < r) :
    q r (fun p a b x => ∫ y, f y p a b x ∂ν) := by
  apply hq.approx (fun p a b => (hf p a b).integral_cper) hr
  intro F ε hε
  let s : Set (TestSpace F A B d E) := {z | ∃ g, q z.1 g ∧
    ∀ i x, z.2 i x = g i.1 i.2.1 i.2.2 x}
  let w (y : Y) : TestSpace F A B d E :=
    (c y, fun i => restrict (f y i.1 i.2.1 i.2.2))
  have hw : Integrable w ν := hc.prodMk (Integrable.of_eval fun i =>
    (hf i.1 i.2.1 i.2.2).box)
  have hcl : (∫ y, w y ∂ν) ∈ closure s := by
    refine cone_integral (s := s) ⟨_, hq.zero, fun _ _ => rfl⟩ ?_ ?_ hw ?_
    · rintro _ ⟨_, hg, eg⟩ _ ⟨_, hk, ek⟩
      exact ⟨_, hq.add hg hk, fun i x => congrArg₂ (· + ·) (eg i x) (ek i x)⟩
    · rintro t ht z ⟨g, hg, eg⟩
      exact ⟨t • g, by simpa only [abs_of_nonneg ht] using! hq.smul t hg,
        fun i x => congrArg (t • ·) (eg i x)⟩
    · exact h.mono fun y hy => ⟨_, hy, fun _ _ => restrict_app (hq.cp hy ..) _⟩
  obtain ⟨z, ⟨g, hg, eg⟩, hz⟩ := Metric.mem_closure_iff.mp hcl ε hε
  rw [Prod.dist_eq, max_lt_iff, fst_integral hw, Real.dist_eq, abs_lt,
    snd_integral hw, dist_eq_norm] at hz
  refine ⟨g, hq.mono hg ?_, fun p hp a b => ?_⟩
  · have : -ε < (∫ y, c y ∂ν) - z.1 := hz.1.1
    linarith only [this]
  apply (((hf p a b).integral_cper.2.sub (hq.cp hg p a b).2).comp (fun x => ‖x‖ ≤ ε)).of_cube
  intro x hx
  let i : F × A × B := (⟨p, hp⟩, a, b)
  let x' : Box d := ⟨x, cube_subset_ball d hx⟩
  have hh := (norm_le_pi_norm _ i).trans hz.2.le
  rw [Pi.sub_apply, eval_integral (hw.snd.eval)] at hh
  have he : (∫ y, (w y).2 i ∂ν) x' = ∫ y, f y p a b x ∂ν :=
    (ContinuousMap.integral_apply (hw.snd.eval i) _).trans
      (integral_congr_ae <| (hf p a b).cp.mono fun _ h => restrict_app h x')
  have hd := (ContinuousMap.norm_coe_le_norm _ x').trans hh
  rw [ContinuousMap.sub_apply, eg, he] at hd
  exact hd

end ConeCheck

end

/-! ## Uniform estimates on scale -/
section
open scoped Dominance

variable {N : Scale} {e e' : ℝ}

/-- Internalize arbitrarily-close estimates. -/
lemma tighten {p : ℋ (ℝ → Prop)} (h : ∀ a, e < a → Ev (p (N.val ^ a))) :
    ∃ c : ℋ ℝ, N.Bd e c ∧ Ev (0 < c) ∧ Ev (p c) := by
  let S : ℋ (Set ℝ) := {x | 0 < x ∧ p x}
  have hp (a) (ha : e < a) : Ev (N.val ^ a ∈ S) :=
    (h a ha).mono fun hx => ⟨Real.rpow_pos_of_pos N.pos _, hx⟩
  obtain ⟨a, ha⟩ := exists_gt e
  have hc : Ev (∃ c ∈ S, c < sInf S + N.val ^ e) :=
    (hp a ha).mono fun hx => exists_lt_of_csInf_lt ⟨_, hx⟩
      (lt_add_of_pos_right _ (Real.rpow_pos_of_pos N.pos _))
  obtain ⟨c, hc⟩ := Ev.exists_iff.mp hc
  refine ⟨c, ?_, hc.mono (fun h => h.1.1), hc.mono (fun h => h.1.2)⟩
  intro b hb
  obtain ⟨d, hd, hdb⟩ := exists_between hb
  have hl : Ev (N.val ^ d + N.val ^ e ≤ N.val ^ b) := by dominance only [hd, hdb]
  evt [hc, hp d hd, hl] with hc hx hl
  exact (Real.norm_of_nonneg hc.1.1.le).trans_le
    (hc.2.le.trans ((add_le_add (csInf_le ⟨0, fun _ h => h.1.le⟩ hx) le_rfl).trans hl))

lemma bd_le {x : ℋ ℝ} (h : N.Bd e x) (he : e < e') :
    Ev (x ≤ N.val ^ e') :=
  (h _ he).mono fun hx => (le_abs_self _).trans hx

lemma smaller {x y : ℋ ℝ} (hy : N.Bd e y) (hx : Ev (0 ≤ x))
    (h : Ev (x ≤ y)) : N.Bd e x := by dominance

lemma tighten_all {ι : ℋ Type} [∀ [Cur], Nonempty ι] {x : ℋ (ι → ℝ)}
    (h : ∀ i : ℋ ι, N.Bd e (x i)) :
    ∃ c : ℋ ℝ, N.Bd e c ∧ Ev (0 < c) ∧ Ev (∀ i, x i ≤ c) :=
  tighten (p := fun c => ∀ i, x i ≤ c) fun _ ha =>
    Ev.forall_dep.mpr fun i => bd_le (h i) ha

variable {P A B C : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B] [∀ [Cur], Fintype C]
variable {m : ℋ (P → A → B → ℂ)}

lemma white_of {c : ℋ ℝ} (hc : N.Bd e c) (h : Ev (WW c m)) : White N e m := by
  intro a ha
  evt [h, bd_le hc ha] with h hc
  exact h.mono hc

lemma white_const (P : ℋ Type) {m : ℋ (A → B → ℂ)} (h : N.Bd e (op m)) :
    White N e (fun _ : P => m) := white_of h (Ev.all (ww_const ..))

namespace White

lemma get (h : White N e m) : ∃ c : ℋ ℝ, N.Bd e c ∧ Ev (WW c m) := by
  obtain ⟨c, hc, _, hw⟩ := tighten (p := fun c => WW c m) h
  exact ⟨_, hc, hw⟩

lemma congr (h : White N e m) {n : ℋ (P → A → B → ℂ)} (he : Ev (m = n)) :
    White N e n := by
  intro a ha
  evt [h a ha, he] with h he
  rwa [← he]

lemma mono (h : White N e m) (he : e ≤ e') : White N e' m :=
  fun _ ha => h _ (he.trans_lt ha)

lemma close (h : ∀ a, e < a → White N a m) : White N e m := by
  intro b hb
  obtain ⟨a, ha, hab⟩ := exists_between hb
  exact h a ha b hab

lemma add (h : White N e m) {n : ℋ (P → A → B → ℂ)} (k : White N e n) :
    White N e (m+n) := by
  obtain ⟨c, hc, hw⟩ := h.get
  obtain ⟨d, hd, kw⟩ := k.get
  refine white_of (hc.add hd) ?_
  evt [hw, kw]
  exact hw.add kw

lemma smul (h : White N e m) {z : ℋ ℂ} (hz : N.Bd e' z) :
    White N (e'+e) (z • m) := by
  obtain ⟨c, hc, hw⟩ := h.get
  exact white_of (hz.norm.mul hc) (hw.mono fun h => h.smul _)

open scoped ComplexConjugate in
lemma «conj» (h : White N e m) : White N e (fun p a b => conj (m p a b)) :=
  fun _ ha => (h _ ha).mono fun h => h.conj

lemma restrict_in (h : White N e m) {f : ℋ (C → A)} (hf : Ev (Function.Injective f)) :
    White N e (fun p i b => m p (f i) b) := by
  intro a ha
  evt [h a ha, hf] with h hf
  exact h.restrict_in hf

lemma restrict_out (h : White N e m) {f : ℋ (C → B)} (hf : Ev (Function.Injective f)) :
    White N e (fun p a i => m p a (f i)) := by
  intro a ha
  evt [h a ha, hf] with h hf
  exact h.restrict_out hf

lemma amp (h : White N e m) (C : ℋ Type) [∀ [Cur], Fintype C] [∀ [Cur], DecidableEq C] :
    White N e (fun p (a : A × C) (b : B × C) =>
      if a.2 = b.2 then m p a.1 b.1 else 0) :=
  fun _ ha => (h _ ha).mono fun h => h.amp _

lemma thenMat (h : White N e m) {n : ℋ (P → B → C → ℂ)} (k : White N e' n) :
    White N (e+e') (fun p => thenM (m p) (n p)) := by
  obtain ⟨_, hc, h⟩ := h.get
  obtain ⟨_, hd, k⟩ := k.get
  exact white_of (hc.mul hd) ((h.and k).mono fun h => h.1.thenMat h.2)

end White

lemma Few.sqrt (h : Few N A) : N.Modt (Real.sqrt (Fintype.card A)) := by
  unfold Few at h
  have : Ev (0 ≤ (Fintype.card A : ℝ)) := Ev.all (Nat.cast_nonneg _)
  dominance

lemma Few.couple (h : Few N A) (k : Few N B) : Few N (A × B) := by
  unfold Few at *
  simpa only [Fintype.card_prod, Nat.cast_mul] using h.mul k

lemma white_coarse (hA : Few N A) (hB : Few N B)
    (h : ∀ d : ℝ, Ev (∀ p a b, ‖m p a b‖ ≤ N.val ^ d)) :
    White N e m := by
  obtain ⟨q, hq⟩ := hA
  obtain ⟨r, hr⟩ := hB.sqrt
  let d := e - q - r
  refine white_of ((hq.mul (hr.mul (N.pow_mag d).bd)).mono (by dsimp [d]; ring_nf; exact le_rfl)) ?_
  evt [h d] with h
  have hz := Real.rpow_nonneg N.pos.le d
  exact ww_coarse (mul_nonneg (Real.sqrt_nonneg _) hz)
    (fun p a => rss_le_const hz (h p a))

variable {E : Type} [SeminormedAddCommGroup E]

lemma bd_rss_coarse (hA : Few N A) {f : ℋ (A → E)}
    (h : ∀ d : ℝ, Ev (∀ a, ‖f a‖ ≤ N.val ^ d)) : N.Bd e (rss f) := by
  obtain ⟨r, hr⟩ := hA.sqrt
  refine smaller ((hr.mul (N.pow_mag (e-r)).bd).mono (by linarith only)) (Ev.all (rss_nonneg _))
    ((h _).mono fun h => rss_le_const (Real.rpow_nonneg N.pos.le _) h)

end

/-! ## Deterministic estimates for sample matrices and tone maps -/

open Torus

variable {A B : Type} [Fintype A] [Fintype B]

lemma op_le_real_ball {m : A → B → ℂ} {c : ℝ}
    (h : ∀ x : A → ℝ, rss x ≤ 1 → rss (act m fun i => x i) ≤ c) :
    op m ≤ c+c := by
  refine op_le_ball fun x hx => ?_
  let y := act m fun i => (x i).re
  let z := act m fun i => (x i).im
  have e : act m x = y + (fun j => z j * Complex.I) := by
    funext j
    simp only [act, y, z, Pi.add_apply, Finset.sum_mul,
      mul_right_comm _ (m _ _) Complex.I, ← Finset.sum_add_distrib,
      ← add_mul, Complex.re_add_im]
  rw [e]
  refine (rss_add _ _).trans (add_le_add (h _ ?_) ?_)
  · exact (rss_mono fun i => Complex.abs_re_le_norm (x i)).trans hx
  · rw [rss_mul_right, Complex.norm_I, mul_one]
    exact h _ ((rss_mono fun i => Complex.abs_im_le_norm (x i)).trans hx)

variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Sample.matrix {s : (X d → E) → B → ℂ} (hs : Sample s)
    {f : A → X d → E} (hf : ∀ i, CPer (f i)) {c : ℝ}
    (h : ∀ x : A → ℝ, rss x ≤ 1 → mass (fun y => ∑ i, x i • f i y) ≤ c) :
    op (fun i => s (f i)) ≤ c+c := by
  refine op_le_real_ball fun x hx => ?_
  have he : act (fun i => s (f i)) (fun i => (x i : ℂ)) = s (fun y => ∑ i, x i • f i y) := by
    change _ = s (fun y => ∑ i, (x i • f i) y)
    rw [hs.sum (u := fun i => x i • f i) (fun i _ => (hf i).smul _)]
    funext j
    simp only [act, Finset.sum_apply, hs.smul _ (hf _), Pi.smul_apply, Complex.real_smul]
  rw [he]
  exact (hs.bound (CPer.sum fun i _ => (hf i).smul (x i))).trans (h x hx)

lemma rss_le_dual_real {v : A → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖∑ i, x i * v i‖ ≤ c * rss x) : rss v ≤ c := by
  rcases (rss_nonneg v).eq_or_lt with hv | hv
  · exact hv ▸ hc
  apply le_of_mul_le_mul_right _ hv
  rw [← sq, rss_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq]
  exact (le_abs_self _).trans (h v)

lemma rss_of_act [FiniteDimensional ℝ E] {v : A → E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : A → ℝ, ‖∑ i, x i • v i‖ ≤ c * rss x) :
    rss v ≤ Module.finrank ℝ E * c := by
  have hi (j) : rss (fun i => Auer.proj E j (v i)) ≤ c := by
    refine rss_le_dual_real hc fun x => ?_
    have := (Auer.norm_proj_le j (∑ i, x i • v i)).trans (h x)
    simpa only [map_sum, map_smul, smul_eq_mul] using this
  calc
    _ ≤ rss (fun i => ∑ j, ‖Auer.proj E j (v i)‖) :=
      rss_mono fun i => (Auer.norm_le_sum _).trans (le_abs_self _)
    _ ≤ ∑ _j : Fin (Module.finrank ℝ E), c :=
      (rss_sum ..).trans (Finset.sum_le_sum fun j _ => (rss_norm _).trans_le (hi j))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma norm_sum_smul_le (x : A → ℝ) (v : A → E) :
    ‖∑ i, x i • v i‖ ≤ rss x * rss v := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  exact sum_norm_mul_le x v

variable {m : Mode} {L : (X d → E) → X d → F} {c : ℝ}

lemma ToneMap.sum (h : ToneMap m c L) {ι : Type*} {s : Finset ι} {f : ι → X d → E}
    (hf : ∀ i ∈ s, CPer (f i)) :
    L (fun y => ∑ i ∈ s, f i y) = fun x => ∑ i ∈ s, L (f i) x := by
  rw [← Finset.sum_fn, ← Finset.sum_fn]
  exact map_sum_on CPer L CPer.add CPer.zero h.add hf

lemma ToneMap.sup_rss [FiniteDimensional ℝ F] (h : ToneMap .sup c L)
    {f : A → X d → E} (hf : ∀ i, CPer (f i))
    {r : ℝ} (hr : ∀ y, rss (fun i => f i y) ≤ r) (x : X d) :
    rss (fun i => L (f i) x) ≤ Module.finrank ℝ F * (c*r) := by
  refine rss_of_act (mul_nonneg h.nonneg ((rss_nonneg _).trans (hr 0))) (fun a => ?_)
  have ha (i) (_ : i ∈ Finset.univ) := (hf i).smul (a i)
  have he := h.sup rfl (CPer.sum ha) (fun y =>
    (norm_sum_smul_le a (fun i => f i y)).trans
      (mul_le_mul_of_nonneg_left (hr y) (rss_nonneg _))) x
  rw [h.sum ha, mul_comm (rss a), ← mul_assoc] at he
  simpa only [h.smul _ (hf _), Pi.smul_apply] using he

lemma ToneMap.sample (h : ToneMap m c L) (hm : m ≠ .sup)
    {s : (X d → F) → B → ℂ} (hs : Sample s) {r : ℝ} (hr : 0 < r) (hcr : c ≤ r) :
    Sample (fun f => r⁻¹ • s (L f)) := by
  constructor
  · intro f g hf hg
    rw [h.add hf hg, hs.add (h.cper hf) (h.cper hg), smul_add]
  · intro f a hf
    rw [h.smul _ hf, hs.smul _ (h.cper hf), smul_comm]
  · intro f hf
    change rss (fun i => r⁻¹ • s (L f) i) ≤ _
    rw [rss_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    exact (hs.bound (h.cper hf)).trans ((h.mass hm hf).trans
      (mul_le_mul_of_nonneg_right hcr (mass_nonneg _)))

lemma toneMap_clm {L : X d → E →L[ℝ] F} (hL : CPer L) (hc : ∀ x, ‖L x‖ ≤ c) :
    ToneMap m c (fun f x => L x (f x)) := by
  have hn : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  have he x v := ((L x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _))
  exact ⟨hn, hL.apply, fun _ _ => funext fun _ => map_add ..,
    fun _ _ => funext fun _ => map_smul ..,
    fun _ hf => mass_le_mul (hL.apply hf).1 hf.1 hn fun x => he x _,
    fun _ _ hr x => (he x _).trans (mul_le_mul_of_nonneg_left (hr x) hn)⟩

lemma toneMap_translate (y : X d) :
    ToneMap m 1 (fun (f : X d → E) x => f (x+y)) where
  nonneg := zero_le_one
  cper h := h.translate y
  add _ _ := rfl
  smul _ _ := rfl
  mass _ h := by rw [one_mul]; exact (h.mass_translate y).le
  sup _ _ h x := by rw [one_mul]; exact h _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
