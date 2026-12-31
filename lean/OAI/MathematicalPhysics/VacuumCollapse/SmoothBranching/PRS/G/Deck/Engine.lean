module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.AxisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Evolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-!
# Evolving through two prescribed lips

Quiet-cap construction for the independence result (counterpart of
PRS V.E and VI.A).

We treat one of the two legs, perturbed from a quiet reference cap.
Assume given new vacuum Cauchy data (agreeing with old toward
spatial infinity), and an inner chamber matching those data.
We build new quiet caps that match, with static shelf agreement.
As in Quiet.Evolve we use a threaded reduction of Cartan CEFE;
here the chamber and shelf metrics themselves are lifted to prescribe
drivers through two collars. The result is `Request.solve`, with `Script` recording the reduced solution
for the study of variations in `Deck.Make`.

Solve families with two levels of continuity: control in a high
finite number of derivatives across all families; smooth dependence
*within* each family (here always meaning continuity in all orders). The key is
to re-solve for comparisons within a family and use uniqueness to
compare arbitrary choices of solution, on fixed lenses in the buffer
where solutions are valid. We begin with the relevant PDE stability
and linearization tools (the latter for later use).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Deck

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

/-!
## Re-solving to compare arbitrary choices

Two continuity principles for solutions of symmetrizable systems;
through compact sets, with enough lenses of dependence.

* If smooth inputs vary continuously within each row, so do smooth solutions.
* Secant continuity: if pairs of smooth solutions converge smoothly
  and the inputs have converging difference quotients, so do the solutions.

Here the solutions need not have any specific global extension.
The idea is always to re-solve, choosing solutions with sufficiently
many derivatives by stability and invoking uniqueness.
-/

section

open PDE

variable {ι X : Type} {l : Filter ι}

/-- Events hold near every sufficiently late parameter. -/
def OpenLimit [TopologicalSpace ι] (l : Filter ι) :=
  ∀ {P : ι → Prop}, (∀ᶠ i in l, P i) → ∀ᶠ i in l, ∀ᶠ j in 𝓝 i, P j

section
variable [TopologicalSpace X]

lemma OpenLimit.pair [TopologicalSpace ι] (ho : OpenLimit l)
    {x : X} {P : ι × X → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 z.1 ×ˢ 𝓝 z.2, P y := by
  obtain ⟨A, a, B, b, e⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr
    ⟨_, ho a, _, eventually_eventually_nhds.mpr b, fun {_} ha {_} hb =>
      eventually_prod_iff.mpr ⟨A, ha, B, hb, e⟩⟩

public lemma buffer {K : Set X} [LocallyCompactSpace X] (hK : IsCompact K)
    {P : ι × X → Prop} (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∃ M ∈ 𝓝ˢ K, IsCompact M ∧ ∀ᶠ i in l, ∀ x ∈ M, ∀ᶠ y in 𝓝 x, P (i, y) := by
  have h : ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z := hK.mem_prod_nhdsSet_of_forall h
  obtain ⟨A, a, B, b, e⟩ := eventually_prod_iff.mp h
  obtain ⟨M, c, s, t⟩ := exists_compact_between hK isOpen_interior
    (subset_interior_iff_mem_nhdsSet.mpr b)
  exact ⟨M, subset_interior_iff_mem_nhdsSet.mp s, c, a.mono fun i hi _ hx =>
    mem_of_superset (mem_interior_iff_mem_nhds.mp (t hx)) (fun _ hy => e hi hy)⟩
end

section
variable {Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : ι → X → Y} {x : X}

public lemma tends_map {α : Type} {a : α → ι} {m : Filter α} {n} {g : X → Y}
    (h : TendsCAt n m (fun i => f (a i)) g x) :
    TendsCAt n (map a m) f g x := by
  have e : map a m ×ˢ 𝓝 x = map (fun z => (a z.1, z.2)) (m ×ˢ 𝓝 x) :=
    (congrArg (map a m ×ˢ ·) map_id.symm).trans prod_map_map_eq
  refine ⟨h.contDiffAt, fun hk hfin => ?_, fun k hk => ?_⟩
  · rw [e, eventually_map]
    exact h.eventually_contDiffAt hk hfin
  · rw [e, tendsto_map'_iff]
    exact h.tendsto_jet k hk

variable [TopologicalSpace ι]

/-- Uniform region through which we have continuity in smooth topology *within* families. -/
@[expose] public def Fine (l : Filter ι) (f : ι → X → Y) (x : X) :=
  ∀ᶠ z in l ×ˢ 𝓝 x, TendsCAt ∞ (𝓝 z.1) f (f z.1) z.2

lemma Fine.smooth (hf : Fine l f x) : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ ∞ (f z.1) z.2 :=
  hf.mono fun _ h => h.contDiffAt

lemma Fine.congr (hf : Fine l f x) (ho : OpenLimit l)
    {g : ι → X → Y} (e : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = g z.1 z.2) :
    Fine l g x :=
  ((hf.and (ho.pair e)).and e.eventually_snd).mono fun _ h => h.1.1.congr h.1.2 h.2

lemma Fine.prodMk (hf : Fine l f x) {g : ι → X → Z} (hg : Fine l g x) :
    Fine l (fun i y => (f i y, g i y)) x :=
  (hf.and hg).mono fun _ h => h.1.prodMk h.2

lemma Fine.post (hf : Fine l f x) {g : Y → Z} (d : ContDiff ℝ ∞ g) :
    Fine l (fun i y => g (f i y)) x :=
  hf.mono fun _ h => h.andThen d.contDiffAt.tendsCAt

end

/-! ## Local solutions -/

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

public structure Field (S : VarSymSystem P E)
    (p : V 4 → P) (d : V 3 → E) (u : V 4 → E) (x : V 4) : Prop where
  dom : (p x, u x) ∈ S.dom
  zero : S.resid p u x = 0
  cd : ContDiffAt ℝ 1 u x
  data : x 0 = 0 → u x = d (sp x)

/-- Valid smooth solution point, with causal cones to use for uniqueness. -/
public structure Valid (S : VarSymSystem P E)
    (p : V 4 → P) (d : V 3 → E) (u : V 4 → E)
    (g : V 4 → Mat 4 4) (x : V 4) : Prop extends Field S p d u x where
  param : ContDiffAt ℝ 1 p x
  sliced : Sliced (g x)
  causal : CausalSymbol (g x) (S.B (p x, u x)) (fun i => S.A i (p x, u x))
  smooth : ContDiffAt ℝ ∞ u x

variable {S : VarSymSystem P E}

lemma unique [FiniteDimensional ℝ E] {p d u v g}
    {L : Set (V 4)} (h : Depends g L {x | x 0 = 0})
    (hu : ∀ x ∈ L, Valid S p d u g x)
    (hv : ∀ x ∈ L, Field S p d v x) : EqOn u v L :=
  fun _ hx => S.unique h (fun _ a => (hu _ a).sliced) (fun _ a => (hu _ a).param)
    (fun _ a => (hu _ a).cd) (fun _ a => (hv _ a).cd)
    (fun _ a => (hu _ a).dom) (fun _ a => (hv _ a).dom) (fun _ a => (hu _ a).causal)
    (fun _ a => (hu _ a).zero.trans (hv _ a).zero.symm)
    (fun _ a => ((hu _ a.1).data a.2).trans ((hv _ a.1).data a.2).symm) _ hx

lemma bottom {x : V 4} {Q : ι × V 4 → Prop}
    (h : x 0 = 0 → ∀ᶠ z in l ×ˢ 𝓝 (sp x), Q (z.1, tx 0 z.2)) :
    ∀ᶠ z in l ×ˢ 𝓝 x, z.2 0 = 0 → Q z := by
  by_cases hx : x 0 = 0
  · have t : Tendsto (fun z => (z.1, sp z.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (sp x)) :=
      tendsto_fst.prodMk ((continuous_id.sp.tendsto x).comp tendsto_snd)
    exact (t.eventually (h hx)).mono fun _ a b => by simpa only [← b, tx_sp] using a
  · have e : ∀ᶠ y in 𝓝 x, y 0 ≠ 0 := (continuous_apply 0).continuousAt.eventually_ne hx
    exact (tendsto_snd.eventually e).mono fun _ a b => (a b).elim

variable {p : ι → V 4 → P} {d : ι → V 3 → E} {u : ι → V 4 → E}
  {g : ι → V 4 → Mat 4 4}

lemma field_out {k : ℕ} (hk : 1 ≤ k) {M u₀} {flag : Prop}
    (h : S.LocalOutput flag k l M 0 u₀ p d (fun _ _ => 0) u)
    (x) (hx : x ∈ M) :
    ∀ᶠ z in l ×ˢ 𝓝 x, Field S (p z.1) (d z.1) (u z.1) z.2 := by
  have a : ∀ᶠ z in l ×ˢ 𝓝 x, z.2 0 = 0 → u z.1 z.2 = d z.1 (sp z.2) := by
    apply bottom
    intro e
    simpa only [sp_tx] using h.data (sp x) (by rwa [← e, tx_sp])
  filter_upwards [h.solves x hx, (h.conv x hx).reg, a] with z hz c a
  exact ⟨hz.1, hz.2, c.of_le (by exact_mod_cast hk), a⟩

lemma uniform {M : Set (V 4)} (c : IsCompact M)
    {A : ι × V 4 → Prop} (h : ∀ x ∈ M, ∀ᶠ z in l ×ˢ 𝓝 x, A z) :
    ∀ᶠ i in l, ∀ x ∈ M, ∀ᶠ y in 𝓝 x, A (i, y) :=
  (show ∀ᶠ z in l ×ˢ 𝓝ˢ M, A z from c.mem_prod_nhdsSet_of_forall h).curry.mono
    fun _ t _ hx => nhds_le_nhdsSet hx t

/-! ### Re-solving -/

section
structure Ref (S : VarSymSystem P E) (l : Filter ι)
    (p₀ : V 4 → P) (d₀ : V 3 → E) (u₀ : V 4 → E)
    (p : ι → V 4 → P) (d : ι → V 3 → E)
    (x : V 4) : Prop extends Field S p₀ d₀ u₀ x where
  smooth : ContDiffAt ℝ ∞ u₀ x
  param : TendsCAt ∞ l p p₀ x
  trace : x 0 = 0 → TendsCAt ∞ l d d₀ (sp x)

lemma nat_le_inf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

variable {M L : Set (V 4)} {p₀ : V 4 → P} {d₀ : V 3 → E} {u₀ : V 4 → E}

/-- Inputs to re-solve around reference, in every order. -/
lemma inputs (c : IsCompact M)
    (r : ∀ x ∈ M, ∀ᶠ y in 𝓝 x, Ref S l p₀ d₀ u₀ p d y) (k : ℕ) :
    S.LocalInputs False k (l ×ˢ (atTop : Filter ℕ)) M 0 p₀ u₀
      (fun j => p j.1) (fun j => d j.1) (fun _ _ => 0) := by
  have v x hx := (r x hx).self_of_nhds
  refine ⟨c, fun x hx => (v x hx).dom, fun x hx => (v x hx).smooth.of_le (nat_le_inf _),
    fun x hx => ⟨(r x hx).mono fun _ t => (t.param.of_le (nat_le_inf _)).reindex tendsto_fst,
      False.elim⟩, ?_, ?_⟩
  · intro x hx
    have near : ∀ᶠ y in 𝓝 x, Ref S l p₀ d₀ u₀ p d (tx 0 y) :=
      ((continuous_const.tx continuous_id).tendsto x).eventually (r _ hx)
    have e : d₀ =ᶠ[𝓝 x] slice u₀ 0 :=
      near.mono fun _ t => by simpa only [slice, sp_tx] using (t.data rfl).symm
    refine StrongAt.congr_limit ⟨near.mono fun y t => ?_, False.elim⟩ e
    have td := t.trace rfl
    rw [sp_tx] at td
    exact (td.of_le (nat_le_inf _)).reindex tendsto_fst
  · intro x hx
    exact (StrongAt.fixed (.of_forall fun _ => contDiffAt_const)).congr_limit
      ((r x hx).mono fun _ t => t.zero.symm)

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]

/-- Re-solve through L by local stability,
comparing the new choices with the old ones by uniqueness on L.
Here L has interior and inputs converge in all derivatives.
The extra index ℕ just supplies a smoothing scale for local theory. -/
lemma re_solve (c : IsCompact M) (sub : L ⊆ M)
    (r : ∀ x ∈ M, ∀ᶠ y in 𝓝 x, Ref S l p₀ d₀ u₀ p d y)
    (a : ∀ᶠ j in l, Depends (g j) L {x | x 0 = 0} ∧
      ∀ x ∈ M, Valid S (p j) (d j) (u j) (g j) x)
    {x} (hx : L ∈ 𝓝 x) :
    TendsCAt ∞ l u u₀ x := by
  apply TendsCAt.infty
  intro k
  obtain ⟨v, out⟩ := S.local_solve (le_max_left 6 k) ⟨_, tendsto_snd⟩
    (inputs c r _)
  let m := l ×ˢ (atTop : Filter ℕ)
  have e : ∀ᶠ t in m, EqOn (u t.1) (v t) L := by
    filter_upwards [tendsto_fst.eventually a, uniform c (field_out (by omega) out)] with t h f
    exact unique h.1 (fun _ hy => h.2 _ (sub hy))
      (fun _ hy => (f _ (sub hy)).self_of_nhds)
  have vu := (out.conv x (sub (mem_of_mem_nhds hx))).tends
  rw [← map_fst_prod l (atTop : Filter ℕ)]
  refine tends_map ((vu.of_le (Nat.cast_le.mpr (le_max_right 6 k))).congr ?_ .rfl)
  filter_upwards [tendsto_fst.eventually e, tendsto_snd.eventually hx] with z h hz using (h hz).symm

variable [TopologicalSpace ι]

/-- Main re-solving argument: assumed smoothness and fine inputs
through a compactum, fixed lenses inside arbitrary buffers.
Then fine continuity of the solution. -/
theorem fine (ho : OpenLimit l) {K : Set (V 4)} (c : IsCompact K)
    (hu : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x,
      Valid S (p z.1) (d z.1) (u z.1) (g z.1) z.2)
    (hp : ∀ x ∈ K, Fine l p x)
    (hd : ∀ x, tx 0 x ∈ K → Fine l d x)
    {x : V 4}
    (lens : ∀ M ∈ 𝓝ˢ K, ∃ L ∈ 𝓝 x, L ⊆ M ∧ ∀ᶠ i in l, Depends (g i) L {y | y 0 = 0}) :
    Fine l u x := by
  have r x (hx : x ∈ K) :
      ∀ᶠ z in l ×ˢ 𝓝 x,
        Ref S (𝓝 z.1) (p z.1) (d z.1) (u z.1) p d z.2 ∧
        Valid S (p z.1) (d z.1) (u z.1) (g z.1) z.2 := by
    have tr : ∀ᶠ z in l ×ˢ 𝓝 x, z.2 0 = 0 →
        TendsCAt ∞ (𝓝 z.1) d (d z.1) (sp z.2) := by
      apply bottom
      intro e
      simpa only [Fine, sp_tx] using hd (sp x) (by rwa [← e, tx_sp])
    filter_upwards [hu x hx, hp x hx, tr] with _ a b c using ⟨⟨a.toField, a.smooth, b, c⟩, a⟩
  obtain ⟨M, m, c, r⟩ := buffer c r
  obtain ⟨L, h, s, f⟩ := lens M m
  exact eventually_prod_iff.mpr ⟨_, ho (f.and r), _, eventually_eventually_nhds.mpr h,
    fun {i} a {_} b => re_solve (p₀ := p i) (d₀ := d i) c s
      (fun y hy => (a.self_of_nhds.2 y hy).mono fun _ => And.left)
      (a.mono fun _ t => ⟨t.1, fun y hy => (t.2 y hy).self_of_nhds.2⟩) b⟩

end

section
/-! ## Fixed lenses through the bottom -/

/-- Widen slightly, still sliced. This lets us use a single lens
in a limiting problem. -/
lemma widen {a : Mat 4 4} (ha : Sliced a) :
    ∃ b, Sliced b ∧ ∀ᶠ c in 𝓝 a, ∀ v, bil b v v ≤ bil c v v := by
  have t : Tendsto (fun r : ℝ => a - r • 1) (𝓝[>] 0) (𝓝 a) := by
    simpa using! ((continuous_const.sub (continuous_id.smul continuous_const) :
      Continuous (fun r : ℝ => a - r • 1)).tendsto 0).mono_left
      (show 𝓝[>] 0 ≤ _ from nhdsWithin_le_nhds)
  have s := t.eventually_sliced ha (.of_forall fun _ => ha.isSymm.sub (Matrix.isSymm_one.smul _))
  obtain ⟨r, hr, hs⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and s).exists
  let b := a - r • 1
  have h : (a - b).PosDef := by
    rw [show a - b = r • 1 from sub_sub_cancel _ _]
    exact Matrix.PosDef.one.smul hr
  obtain ⟨m, hm, f⟩ := h.eventually_coercive
  refine ⟨b, hs, ((tendsto_id.sub tendsto_const_nhds).eventually f).mono fun c hc v => ?_⟩
  rw [← sub_nonneg, ← sub_bil]
  exact (mul_nonneg hm.le (sq_nonneg _)).trans (hc v)

lemma narrow {a b K D} (h : Depends a K D)
    (t : ∀ x ∈ K, ∀ v, bil (a x) v v ≤ bil (b x) v v) :
    Depends b K D := by
  intro x hx
  obtain ⟨k, c, hx, s, τ, f⟩ := h x hx
  refine ⟨k, c, hx, s, τ, fun y hy => (f y hy).imp_left ?_⟩
  exact Or.imp (fun p => ⟨p.1, fun v hv w => p.2 v hv ((t _ (s hy) v).trans_lt w)⟩)
    (fun p => ⟨p.1, fun v hv w => p.2 v hv ((t _ (s hy) v).trans_lt w)⟩)

variable [FinitePropagation] {x : V 4} {a : Mat 4 4}

lemma bottom_lens (hx : x 0 = 0) (ha : Sliced a)
    (t : Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 a))
    {U : Set (V 4)} (hU : U ∈ 𝓝 x) :
    ∃ L ∈ 𝓝 x, L ⊆ U ∧ ∀ᶠ i in l, Depends (g i) L {y | y 0 = 0} := by
  obtain ⟨b, s, f⟩ := widen ha
  obtain ⟨A, hA, B, hB, w⟩ := eventually_prod_iff.mp (t.eventually f)
  obtain ⟨L, hL, r, d⟩ := Depends.germ continuousAt_const s (inter_mem hU hB)
  rw [hx] at d
  exact ⟨L, hL, fun _ hy => (r hy).1,
    hA.mono fun _ hi => narrow d (fun _ hy => w hi (r hy).2)⟩

lemma bottom_unique [FiniteDimensional ℝ E] (hx : x 0 = 0) (ha : Sliced a)
    (t : Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 a))
    (hu : ∀ᶠ z in l ×ˢ 𝓝 x, Valid S (p z.1) (d z.1) (u z.1) (g z.1) z.2)
    {v : ι → V 4 → E}
    (hv : ∀ᶠ z in l ×ˢ 𝓝 x, Field S (p z.1) (d z.1) (v z.1) z.2) :
    ∀ᶠ z in l ×ˢ 𝓝 x, u z.1 z.2 = v z.1 z.2 := by
  obtain ⟨A, hA, B, hB, h⟩ := eventually_prod_iff.mp (hu.and hv)
  obtain ⟨L, hL, s, f⟩ := bottom_lens hx ha t hB
  filter_upwards [tendsto_fst.eventually hA, tendsto_fst.eventually f,
    tendsto_snd.eventually hL] with z hz dep hz'
  exact unique (S := S) (p := p z.1) (d := d z.1) dep
    (fun _ hy => (h hz (s hy)).1) (fun _ hy => (h hz (s hy)).2) hz'

end

/-! ## A second application of re-solving -/

variable {K : Set (V 4)}

/-- Fixed lenses through an old compact set, in arbitrary buffers. -/
@[expose] public def Lenses (l : Filter ι) (g : ι → V 4 → Mat 4 4) (K : Set (V 4)) :=
  ∀ x ∈ K, ∀ M ∈ 𝓝ˢ K, ∃ L ∈ 𝓝 x, L ⊆ M ∧ ∀ᶠ i in l, Depends (g i) L {y | y 0 = 0}

lemma stability [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]
    [l.NeBot] {p₀ d₀ u₀} (c : IsCompact K)
    (r : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Ref S l p₀ d₀ u₀ p d y)
    (a : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, Valid S (p z.1) (d z.1) (u z.1) (g z.1) z.2)
    (b : Lenses l g K)
    (x) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, TendsCAt ∞ l u u₀ y := by
  obtain ⟨M, h, k, t⟩ := buffer c (fun y hy => (tendsto_snd.eventually (r y hy)).and (a y hy))
  obtain ⟨_, step⟩ := t.exists
  obtain ⟨L, hl, s, f⟩ := b x hx _ h
  exact (eventually_eventually_nhds.mpr hl).mono fun _ hy =>
    re_solve k s (fun y h => (step y h).mono fun _ => And.left)
      ((f.and t).mono fun _ i => ⟨i.1, fun y h => (i.2 y h).self_of_nhds.2⟩) hy

/-! ### Secants

Subtract two equations, holding the differentiated factor (for coefficients)
or holding coefficients (for differentiated term). Difference quotients then
solve **exactly** a linear system with the principal part from the second
solution. Its coefficients converge smoothly thanks to smooth secant
factorization applied to the equation RHS at common value of the derivative.
-/

namespace Sec

section
variable (P E)
abbrev Point := (P × E) × (Fin 3 → E)
abbrev Param := (P × E) × ((Point P E →L[ℝ] E) × P)
end

/-- The exact linear system.
Parameters: (parameter, solution) at which to evaluate principal coefficients;
a secant matrix for the equation RHS; drive (difference quotient of parameter). -/
def lin (S : VarSymSystem P E) : VarSymSystem (Param P E) E where
  dom := (fun z => z.1.1) ⁻¹' S.dom
  A i z := S.A i z.1.1
  F z := z.1.2.1 ((z.1.2.2, z.2), 0)
  B z := S.B z.1.1
  open_dom := S.open_dom.preimage continuous_fst.fst
  smooth_A i := (S.smooth_A i).comp contDiff_fst.fst.contDiffOn fun _ h => h
  smooth_F := (contDiff_fst.snd.fst.clm_apply
    ((contDiff_fst.snd.snd.prodMk contDiff_snd).prodMk contDiff_const)).contDiffOn
  smooth_B := S.smooth_B.comp contDiff_fst.fst.contDiffOn fun _ h => h
  energy _ := S.energy _
  sym i _ := S.sym i _

/-! First produce a smooth solution of this linear system on any compactum,
for given smooth parameters and data. Scale drive and data together and apply
local existence around zero. -/

def shrink (r : ℝ) (π : V 4 → Param P E) (x : V 4) : Param P E :=
  ((π x).1, (π x).2.1, r • (π x).2.2)

lemma resid_smul (S : VarSymSystem P E) (r : ℝ) (π : V 4 → Param P E) (w x) :
    (lin S).resid (shrink r π) (r • w) x = r • (lin S).resid π w x := by
  simp only [VarSymSystem.resid, lin, shrink, pd_const_smul, Pi.smul_apply, map_smul,
    smul_sub, Finset.smul_sum]
  rw [← map_smul, Prod.smul_mk, Prod.smul_mk, smul_zero]

section

def scale (n : ℕ) : ℝ := 1 / (n + 1)

lemma scale_tends [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) (k : ℕ) :
    StrongAt True k atTop (fun n _ => scale n) (fun _ => 0) x :=
  ⟨.of_forall fun _ => tendsCAt_const tendsto_one_div_add_atTop_nhds_zero_nat,
    fun _ => .of_forall fun _ => contDiffAt_const⟩

variable {π : V 4 → Param P E} {data : V 3 → E}

lemma restore {r : ℝ} (hr : r ≠ 0) {w : V 4 → E} {x : V 4}
    (h : Field (lin S) (shrink r π) (r • data) w x) :
    Field (lin S) π data (r⁻¹ • w) x := by
  refine ⟨h.dom, ?_, contDiffAt_const.smul h.cd, fun e => ?_⟩
  · apply (smul_eq_zero_iff_right hr).mp
    rw [← resid_smul, smul_inv_smul₀ hr, h.zero]
  · rw [Pi.smul_apply, h.data e, Pi.smul_apply, inv_smul_smul₀ hr]

lemma solve [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI] (c : IsCompact K)
    (dom : ∀ x ∈ K, (π x).1 ∈ S.dom)
    (reg : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ π y)
    (bot : ∀ x, tx 0 x ∈ K → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ data y) :
    ∃ w, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Field (lin S) π data w y ∧ ContDiffAt ℝ ∞ w y := by
  have h : (lin S).LocalInputs True 6 atTop K 0 (shrink 0 π) 0
      (fun n => shrink (scale n) π) (fun n => scale n • data) (fun _ _ => 0) := by
    refine ⟨c, dom, fun _ _ => contDiffAt_const, ?_, ?_, ?_⟩
    · have t : ContDiff ℝ ∞ (fun z : ℝ × Param P E => (z.2.1, z.2.2.1, z.1 • z.2.2.2)) :=
        contDiff_snd.fst.prodMk
          (contDiff_snd.snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd.snd))
      exact fun x hx => ((scale_tends x _).prodMk (.fixed (reg x hx))).post t
    · intro x hx
      exact (((scale_tends x _).prodMk (.fixed (bot x hx))).post
        (contDiff_fst.smul contDiff_snd)).congr_limit (.of_forall fun _ => zero_smul ..)
    · intro _ _
      apply (StrongAt.fixed (.of_forall fun _ => contDiffAt_const)).congr_limit
      exact .of_forall fun y => by simpa using (resid_smul S 0 π 0 y).symm
  obtain ⟨w, hw⟩ := (lin S).local_solve le_rfl ⟨id, tendsto_id⟩ h
  obtain ⟨n, a⟩ := (uniform c fun x hx => (field_out (by decide) hw x hx).and
    ((hw.conv x hx).smooth trivial)).exists
  have ne : scale n ≠ 0 := by unfold scale; positivity
  exact ⟨(scale n)⁻¹ • w n, fun x hx =>
    (a x hx).mono fun _ b => ⟨restore ne b.1, contDiffAt_const.smul b.2⟩⟩

end

lemma stable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI] [l.NeBot]
    {π : ι → V 4 → Param P E} {π₀ d₀}
    (c : IsCompact K)
    (param : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, TendsCAt ∞ l π π₀ y)
    (bot : ∀ x, tx 0 x ∈ K → ∀ᶠ y in 𝓝 x, TendsCAt ∞ l d d₀ y)
    (dom : ∀ x ∈ K, (π₀ x).1 ∈ S.dom)
    (a : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, Valid (lin S) (π z.1) (d z.1) (u z.1) (g z.1) z.2)
    (b : Lenses l g K) :
    ∃ w, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, TendsCAt ∞ l u w y := by
  obtain ⟨w, hw⟩ := solve c dom
    (fun x hx => (param x hx).mono fun _ => TendsCAt.contDiffAt)
    (fun x hx => (bot x hx).mono fun _ => TendsCAt.contDiffAt)
  refine ⟨w, stability (p₀ := π₀) (d₀ := d₀) c (fun x hx => ?_) a b⟩
  filter_upwards [param x hx, hw x hx, Quiet.Evolve.bottom_near
    fun e => bot (sp x) (by rwa [← e, tx_sp])]
    with _ p h d using ⟨h.1, h.2, p, d⟩

/-! Forming the linear equation for weighted differences -/

def Dx (w : V 4 → E) (x : V 4) (i : Fin 3) := pd i.succ w x

def rhs (S : VarSymSystem P E) (z : Point P E) :=
  (∑ i, S.A i z.1 (z.2 i)) + S.F z.1

lemma cd_rhs (S : VarSymSystem P E) : ContDiffOn ℝ ∞ (rhs S) (Prod.fst ⁻¹' S.dom) := by
  refine (ContDiffOn.sum (fun i _ => ?_)).add
    (S.smooth_F.comp contDiff_fst.contDiffOn fun _ h => h)
  exact ((S.smooth_A i).comp contDiff_fst.contDiffOn (fun _ h => h)).clm_apply
    (((contDiff_apply ℝ _ i).comp contDiff_snd).contDiffOn)

lemma eqn {p d w x} (h : Field S p d w x) : pd 0 w x = rhs S ((p x, w x), Dx w x) :=
  sub_eq_zero.mp ((sub_add_eq_sub_sub ..).trans h.zero)

lemma frozen (S : VarSymSystem P E) (z) (a b : Fin 3 → E) :
    rhs S (z, b) - rhs S (z, a) = ∑ i, S.A i z (b i - a i) := by
  simp [rhs, map_sub, Finset.sum_sub_distrib]

lemma linearize {p d u g q e v h x}
    (hu : Valid S p d u g x) (hv : Valid S q e v h x)
    {π : V 4 → Param P E} {s : ℝ}
    (reg : ContDiffAt ℝ 1 π x) {L}
    (key : π x = ((q x, v x), L, s • (q x - p x)))
    (sec : rhs S ((q x, v x), Dx u x) - rhs S ((p x, u x), Dx u x) =
      L (((q x, v x), Dx u x) - ((p x, u x), Dx u x))) :
    Valid (lin S) π (s • (e - d)) (s • (v - u)) h x := by
  have r : ContDiffAt ℝ ∞ (s • (v - u)) x := contDiffAt_const.smul (hv.smooth.sub hu.smooth)
  refine ⟨⟨by rw [key]; exact hv.dom, ?_, r.of_le (by decide), ?_⟩, reg, hv.sliced,
    by rw [key]; exact hv.causal, r⟩
  · have diff i : pd i (s • (v - u)) x = s • (pd i v x - pd i u x) := by
      rw [pd_const_smul, pd_sub (hv.cd.differentiableAt one_ne_zero)
        (hu.cd.differentiableAt one_ne_zero)]
    unfold VarSymSystem.resid
    rw [key, diff, eqn hv.toField, eqn hu.toField,
      ← sub_add_sub_cancel (rhs S _) (rhs S ((q x, v x), Dx u x)), sec, frozen]
    simp only [smul_add, Finset.smul_sum, lin, Pi.smul_apply, Pi.sub_apply, diff, map_smul,
      Dx, add_sub_cancel_left]
    rw [← map_smul, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self, Prod.smul_mk,
      Prod.smul_mk, smul_zero, sub_self]
  · intro he
    simp only [Pi.smul_apply, Pi.sub_apply, hv.data he, hu.data he]

lemma tends_Dx {u₀ x} (hu : TendsCAt ∞ l u u₀ x) :
    TendsCAt ∞ l (fun i => Dx (u i)) (Dx u₀) x :=
  .pi fun _ => (hu.fderiv_right le_rfl).clm_apply contDiffAt_const.tendsCAt

end Sec

/-- One branch: solution and parameters converge smoothly; the metric
controls the equations pointwise (via the causal symbol). -/
public structure Stream (S : VarSymSystem P E) (l : Filter ι) (K : Set (V 4))
    (p₀ : V 4 → P) (u₀ : V 4 → E)
    (p : ι → V 4 → P) (d : ι → V 3 → E) (u : ι → V 4 → E)
    (g : ι → V 4 → Mat 4 4) : Prop where
  param (x) : x ∈ K → ∀ᶠ y in 𝓝 x, TendsCAt ∞ l p p₀ y
  conv (x) : x ∈ K → ∀ᶠ y in 𝓝 x, TendsCAt ∞ l u u₀ y
  valid (x) : x ∈ K → ∀ᶠ z in l ×ˢ 𝓝 x, Valid S (p z.1) (d z.1) (u z.1) (g z.1) z.2

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [VarSymAPI]

open Sec in
/-- Secant continuity through a compactum admitting fixed lenses.
The compact set is common to both families. We require lenses
in arbitrary buffers only for the second family (the sets are fixed in the
limit process; each must finally be a dependence set for the corresponding
metric). Weighted differences (e.g., difference quotients); in particular
the weight need not be everywhere nonzero. -/
public theorem secant [l.NeBot] {p₀ u₀ q e v h dp dd} {s : ι → ℝ}
    (c : IsCompact K)
    (a : Stream S l K p₀ u₀ p d u g)
    (b : Stream S l K p₀ u₀ q e v h)
    (dom : ∀ x ∈ K, (p₀ x, u₀ x) ∈ S.dom)
    (hp : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, TendsCAt ∞ l (fun i => s i • (q i - p i)) dp y)
    (hd : ∀ x, tx 0 x ∈ K → ∀ᶠ y in 𝓝 x, TendsCAt ∞ l (fun i => s i • (e i - d i)) dd y)
    (lens : Lenses l h K) :
    ∃ w, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, TendsCAt ∞ l (fun i => s i • (v i - u i)) w y := by
  let z₁ i x := ((p i x, u i x), Dx (u i) x)
  let z₂ i x := ((q i x, v i x), Dx (u i) x)
  let z x := ((p₀ x, u₀ x), Dx u₀ x)
  have pts x (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, TendsCAt ∞ l z₁ z y ∧ TendsCAt ∞ l z₂ z y := by
    filter_upwards [a.param x hx, a.conv x hx, b.param x hx, b.conv x hx]
      with _ p' u' q' v'
    exact ⟨(p'.prodMk u').prodMk (tends_Dx u'), (q'.prodMk v').prodMk (tends_Dx u')⟩
  have im := c.image_of_continuousOn (f := z)
    (fun x hx => (pts x hx).self_of_nhds.1.contDiffAt.continuousAt.continuousWithinAt)
  obtain ⟨M, compact, interior, sub⟩ := exists_compact_between im
    (S.open_dom.preimage continuous_fst) (image_subset_iff.mpr fun _ hx => dom _ hx)
  obtain ⟨L, reg, chord, _⟩ := exists_smooth_secant compact
    (S.open_dom.preimage continuous_fst) sub (cd_rhs S)
  let π i x : Param P E := ((q i x, v i x), L (z₂ i x, z₁ i x), s i • (q i x - p i x))
  let π₀ x : Param P E := ((p₀ x, u₀ x), L (z x, z x), dp x)
  have t x (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, TendsCAt ∞ l π π₀ y := by
    filter_upwards [b.param x hx, b.conv x hx, pts x hx, hp x hx] with _ q' v' zz drive
    exact (q'.prodMk v').prodMk (((zz.2.prodMk zz.1).post reg.contDiffAt).prodMk drive)
  refine stable c t hd dom (fun x hx => ?_) lens
  have pts := (pts x hx).self_of_nhds
  have close : M ∈ 𝓝 (z x) := mem_interior_iff_mem_nhds.mp (interior ⟨x, hx, rfl⟩)
  have cd := (t x hx).self_of_nhds.eventually_contDiffAt
    (show (1 : ℕ∞ω) ≤ ∞ by decide) (by decide)
  filter_upwards [cd, a.valid x hx, b.valid x hx,
    pts.1.tendsto.eventually close, pts.2.tendsto.eventually close] with _ cd old new first second
  exact linearize old new cd rfl (chord _ second _ first)

end

section
open PDE

/-! ## Smooth interpolation matching lip gauges -/

variable {ι X Y Z : Type} {l : Filter ι}

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {k : ℕ} {f : ι → X → Y} {f₀ : X → Y} {x : X}

lemma reindex {flag : Prop} {α : Type} {m : Filter α} {a : α → ι}
    (h : StrongAt flag k l f f₀ x) (t : Tendsto a m l) :
    StrongAt flag k m (fun i => f (a i)) f₀ x :=
  ⟨h.conv.mono fun _ c => c.reindex t, fun s => (t.prodMap tendsto_id).eventually (h.smooth s)⟩

variable [TopologicalSpace ι]

lemma Fine.fixed (d : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f₀ y) : Fine l (fun _ => f₀) x :=
  (tendsto_snd.eventually d).mono fun _ c => c.tendsCAt

/-- Control through both levels. -/
public structure Polished (k : ℕ) (l : Filter ι) (f : ι → X → Y) (f₀ : X → Y) (x : X) : Prop where
  strong : StrongAt True k l f f₀ x
  fine : Fine l f x

namespace Polished

lemma fixed (d : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f₀ y) :
    Polished k l (fun _ => f₀) f₀ x := ⟨.fixed d, .fixed d⟩

variable (h : Polished k l f f₀ x)
include h

lemma congr (ho : OpenLimit l)
    {g} (e : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = g z.1 z.2) :
    Polished k l g f₀ x :=
  ⟨h.strong.congr e .rfl, h.fine.congr ho e⟩

lemma limit {g₀} (e : f₀ =ᶠ[𝓝 x] g₀) :
    Polished k l f g₀ x :=
  ⟨h.strong.congr_limit e, h.fine⟩

lemma near : ∀ᶠ y in 𝓝 x, Polished k l f f₀ y := by
  filter_upwards [eventually_eventually_nhds.mpr h.strong.conv, Quiet.Buffer.through h.fine] with y c a
  exact ⟨⟨c, fun _ => Fine.smooth a⟩, a⟩

lemma prodMk {g : ι → X → Z} {g₀} (hg : Polished k l g g₀ x) :
    Polished k l (fun i y => (f i y, g i y)) (fun y => (f₀ y, g₀ y)) x :=
  ⟨h.strong.prodMk hg.strong, h.fine.prodMk hg.fine⟩

lemma post {g : Y → Z} (d : ContDiff ℝ ∞ g) :
    Polished k l (fun i y => g (f i y)) (fun y => g (f₀ y)) x :=
  ⟨h.strong.post d, h.fine.post d⟩

lemma blend {b : X → ℝ} (c : ContDiff ℝ ∞ b) {g} (hg : Polished k l g f₀ x) :
    Polished k l (fun i y => f i y + b y • (g i y - f i y)) f₀ x := by
  have a : Polished k l (fun _ => b) b x := fixed (.of_forall fun _ => c.contDiffAt)
  have d : ContDiff ℝ ∞ (fun z : ℝ × Y × Y => z.2.1 + z.1 • (z.2.2 - z.2.1)) :=
    contDiff_snd.fst.add (contDiff_fst.smul (contDiff_snd.snd.sub contDiff_snd.fst))
  exact ((a.prodMk (h.prodMk hg)).post d).limit (.of_forall fun _ => by simp)

end Polished

/-- Row-wise limit; R is the requested one-sided matching of labels. -/
public structure Index (l : Filter ι) (row : ι → ℕ) (R : ι → ι → Prop) : Prop where
  shape : l = comap row atTop
  continuous : Continuous row
  pair : ∀ {i j}, R i j → row i = row j

variable {row : ι → ℕ} {R : ι → ι → Prop}
namespace Index
variable (h : Index l row R)
include h

lemma tendsto : Tendsto row l atTop := h.shape ▸ tendsto_comap

lemma local_row (i) : ∀ᶠ j in 𝓝 i, row j = row i :=
  (h.continuous.tendsto i).eventually ((isOpen_discrete {row i}).mem_nhds rfl)

lemma limit : OpenLimit l := by
  intro P t
  rw [h.shape, eventually_comap] at t
  exact (h.tendsto.eventually t).mono fun i a => (h.local_row i).mono fun _ => a _

lemma select {α : Type} (a : ι → α) :
    ∃ q : ι → ι, Tendsto q l l ∧ (∀ i, a (q i) = a i) ∧
      ∀ i j, R i j → a i = a j → q i = q j := by
  let key i := (row i, a i)
  choose u b using show ∀ x : range key, ∃ i, key i = x.1 from fun x => x.2
  let lift i : range key := ⟨key i, i, rfl⟩
  have e i : key (u (lift i)) = key i := b _
  refine ⟨_, ?_, fun i => congrArg Prod.snd (e i), ?_⟩
  · conv_rhs => rw [h.shape]
    exact tendsto_comap_iff.mpr (h.tendsto.congr fun i => congrArg Prod.fst (e i).symm)
  · intro i j r eq
    exact congrArg u (Subtype.ext (Prod.ext (h.pair r) eq))

end Index

/-- Through a lip we want to prescribe the exact driver. -/
structure Target (k : ℕ) (l : Filter ι) (R : ι → ι → Prop) (f : ι → X → Y) (f₀ : X → Y)
    (C : Set X) : Prop where
  compact : IsCompact C
  polished : ∀ x ∈ C, Polished k l f f₀ x
  pair : ∀ x ∈ C, ∀ᶠ z in l ×ˢ 𝓝 x, ∀ j, R z.1 j → f z.1 z.2 = f j z.2

structure Fill (k : ℕ) (l : Filter ι) (R : ι → ι → Prop) (f : ι → X → Y) (f₀ : X → Y)
    (K : Set X) : Prop where
  polished : ∀ x ∈ K, Polished k l f f₀ x
  pair : ∀ᶠ i in l, ∀ j, R i j → f i = f j

variable [FiniteDimensional ℝ X] {K C D : Set X}

/-- All differences between members of a row are via one target,
modulated by a fixed cutoff supported in N. -/
public structure Via (row : ι → ℕ) (N : Set X) (b g : ι → X → Y) (χ : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  support (x : X) : x ∉ N → ∀ᶠ y in 𝓝 x, χ y = 0
  law (i j) : row i = row j → ∀ x, b i x - b j x = χ x • (g i x - g j x)

lemma Fill.start [CompleteSpace Y] (h : Index l row R) (c : IsCompact K)
    (d : ∀ x ∈ K, ContDiffAt ℝ k f₀ x) :
    ∃ f, Fill k l R f f₀ K ∧ ∀ i j, row i = row j → f i = f j := by
  obtain ⟨g, a⟩ := exists_strong_smooth (flag := True) ⟨id, tendsto_id⟩ c d
  let f i := g (row i)
  refine ⟨f, ⟨fun x hx => ?_, .of_forall fun _ _ r => congrArg g (h.pair r)⟩,
    fun _ _ => congrArg g⟩
  have s := reindex (a x hx) h.tendsto
  refine ⟨s, (s.smooth trivial).mono fun z dz => dz.tendsCAt.congr ?_ .rfl⟩
  filter_upwards [tendsto_fst.eventually (h.local_row z.1)] with y e
  exact congrArg (fun n => g n y.2) e.symm

lemma Fill.patch (ho : OpenLimit l) (hf : Fill k l R f f₀ K)
    {g} (hg : Target k l R g f₀ C) (c : IsClosed D) (dis : Disjoint C D)
    (same : ∀ i j, row i = row j → f i = f j) :
    ∃ b χ, Via row Dᶜ b g χ ∧ Fill k l R b f₀ K ∧
      (∀ x ∈ C, ∀ᶠ y in 𝓝 x, ∀ i, b i y = g i y) ∧
      (∀ x ∈ D, ∀ᶠ y in 𝓝 x, ∀ i, b i y = f i y) := by
  obtain ⟨U, hU, _, hp⟩ := buffer hg.compact hg.pair
  let M := interior U ∩ Dᶜ ∩ interior {x | Polished k l g f₀ x}
  have sub : C ⊆ M := fun _ hx => ⟨⟨subset_interior_iff_mem_nhdsSet.mpr hU hx,
    disjoint_left.mp dis hx⟩, mem_interior_iff_mem_nhds.mpr (hg.polished _ hx).near⟩
  have hm : IsOpen M := (isOpen_interior.inter c.isOpen_compl).inter isOpen_interior
  obtain ⟨a, d, _, one, zero⟩ := exists_contDiff_cutoff_of_isClosed hg.compact.isClosed
    hm.isClosed_compl (disjoint_compl_right_iff_subset.mpr sub)
  let b i x := f i x + a x • (g i x - f i x)
  have outside x (hx : x ∉ M) : ∀ᶠ y in 𝓝 x, ∀ i, b i y = f i y := by
    filter_upwards [mem_nhdsSet_iff_forall.mp zero x hx] with y e i using by simp [b, e]
  have v : Via row Dᶜ b g a := by
    refine ⟨d, ?_, ?_⟩
    · exact fun x hx => mem_nhdsSet_iff_forall.mp zero x (fun t => hx t.1.2)
    · intro i j h x
      simp only [b, same i j h, smul_sub]
      abel
  refine ⟨b, a, v, ⟨?_, ?_⟩, ?_, fun x hx => outside x (fun t => t.1.2 hx)⟩
  · intro x hx
    by_cases h : x ∈ M
    · exact (hf.polished x hx).blend d (interior_subset h.2)
    · exact (hf.polished x hx).congr ho
        ((tendsto_snd.eventually (outside x h)).mono fun _ e => (e _).symm)
  · filter_upwards [hf.pair, hp] with i ef eg j r
    funext x
    by_cases h : x ∈ M
    · simp only [b, ef j r, (eg x (interior_subset h.1.1)).self_of_nhds j r]
    · have e := (outside x h).self_of_nhds
      rw [e i, e j, ef j r]
  · intro x hx
    filter_upwards [mem_nhdsSet_iff_forall.mp one x hx] with y e i using by simp [b, e]

/-- Interpolate between two lip targets; off both lips use
a smooth approximation of the old driver (before cutoff blends).
The second target is fixed. -/
lemma interpolate [CompleteSpace Y] (h : Index l row R) (c : IsCompact K)
    (d : ∀ x ∈ K, ContDiffAt ℝ k f₀ x)
    {g : X → Y} (hf : Target k l R f f₀ C) (hg : Target k l R (fun _ => g) f₀ D)
    (dis : Disjoint C D) {N} (n : N ∈ 𝓝ˢ C) :
    ∃ b χ, Via row N b f χ ∧ Fill k l R b f₀ K ∧
      (∀ x ∈ C, ∀ᶠ y in 𝓝 x, ∀ i, b i y = f i y) ∧
      (∀ x ∈ D, ∀ᶠ y in 𝓝 x, ∀ i, b i y = g y) := by
  obtain ⟨a, ha, same⟩ := Fill.start h c d
  obtain ⟨p, _, v, hp, eg, _⟩ := ha.patch h.limit hg hf.compact.isClosed dis.symm same
  have same' i j (e : row i = row j) : p i = p j :=
    funext fun x => sub_eq_zero.mp ((v.law i j e x).trans (by simp))
  let D' := D ∪ (interior N)ᶜ
  have dis' : Disjoint C D' := dis.union_right
    (disjoint_compl_right_iff_subset.mpr (subset_interior_iff_mem_nhdsSet.mpr n))
  obtain ⟨b, χ, w, hb, ef, ep⟩ := hp.patch h.limit hf
    (hg.compact.isClosed.union isOpen_interior.isClosed_compl) dis' same'
  have sub : D'ᶜ ⊆ N := fun _ hx => interior_subset (by_contra fun hn => hx (.inr hn))
  exact ⟨b, χ, ⟨w.smooth, fun x hx => w.support x (fun t => hx (sub t)), w.law⟩, hb, ef,
    fun x hx => ((ep x (.inl hx)).and (eg x hx)).mono fun _ e i => (e.1 i).trans (e.2 i)⟩

end

section
open scoped VacuumCollapse.Extensions.Matrix

open CEFE Cartan Coord
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-! ## Lifting metric convergence to canonical CEFE fields -/

public abbrev Slots := Mat 4 4 × T3 4 × T4 4 × (Fin 4 → Mat 4 4) × T4 4

def ric (z : Slots) : Mat 4 4 := Matrix.of fun i j => ∑ l, z.2.2.1 l i l j

def sch (z : Slots) : Mat 4 4 :=
  (1/2 : ℝ) • (ric z - (metricTrace z.1 (ric z) / 6) • z.1)

public def readout (z : Slots) : CEFE.Raw :=
  pack (buildSlot z.1 (sliceCoframe z.1) (sch z) z.2.1 z.2.2.2.1)
    (buildISlot z.1 (sliceCoframe z.1) (sch z) 1 0 0) z.2.2.2.2

@[expose] public def slots (g : V 4 → Mat 4 4) (x : V 4) : Slots :=
  (g x, christ g x, riemannUp g x, (fun i => pd i (sliceCoframe ∘ g) x), riemann g x)

variable {k : ℕ∞ω}

lemma cd_ric (x) : ContDiffAt ℝ k ric x := by
  refine contDiffAt_matrix.mpr fun i j => ?_
  simp only [ric, Matrix.of_apply]
  refine ContDiffAt.sum fun l _ => ?_
  have h : ContDiffAt ℝ k (fun z : Slots => z.2.2.1) x := contDiffAt_snd.snd.fst
  simp only [contDiffAt_pi] at h
  exact h l i l j

lemma cof (g m p : Mat 4 4) (Γ : T3 4) (dm : Fin 4 → Mat 4 4) (d : m.det ≠ 0) :
    coframe (buildSlot g m p Γ dm) = m := by
  ext i j
  simp [coframe, buildSlot_e _ _ _ _ _ d, frameMid]

/-- Smooth dependency on slots entering the tractor lift when
the scale is identically one and we specify the divided-field slot. -/
public lemma cd_readout {x : Slots} (s : Sliced x.1) : ContDiffAt ℝ k readout x := by
  have a : ContDiffAt ℝ k (fun z : Slots => z.1) x := contDiffAt_fst
  have p : ContDiffAt ℝ k sch x := (contDiffAt_const (c := (1/2 : ℝ))).smul
    ((cd_ric _).sub
    (((cd_metricTrace a s.det_ne (cd_ric _)).div_const 6).smul a))
  have m := s.contDiffAt_sliceCoframe.comp x a
  have d := s.det_sliceCoframe_pos.ne'
  refine cd_pack (cd_buildSlot a s.det_ne m d p contDiffAt_snd.fst
    contDiffAt_snd.snd.snd.fst) ?_
    (cd_buildISlot a s.det_ne m p contDiffAt_const contDiffAt_const contDiffAt_const)
    contDiffAt_snd.snd.snd.snd
  rwa [cof _ _ _ _ _ d]

public lemma as_readout (g : V 4 → Mat 4 4) :
    makeVac ⟨g, fun _ => 1, riemann g⟩ = fun x => readout (slots g x) := by
  funext x
  have dp (i : Fin 4) : pd i (fun _ => (1 : ℝ)) = fun _ => 0 :=
    funext fun _ => pd_const _
  have e : gradUp g (fun _ => 1) x = 0 := by
    simp only [gradUp, pd_const]; exact Matrix.mulVec_zero _
  have b : hessian g (fun _ => 1) x = 0 := by
    ext i j; simp [hessian, dp, pd_const]
  simp only [makeVac, make_zero, canonI, buildI, e, b]
  rfl

variable {ι : Type} {l : Filter ι} {g : ι → V 4 → Mat 4 4} {g₀ : V 4 → Mat 4 4} {x : V 4}

lemma tends_slots (s : Sliced (g₀ x)) (h : TendsCAt (k+2) l g g₀ x) :
    TendsCAt k l (fun i => slots (g i)) (slots g₀) x := by
  have a : k+1 ≤ k+2 := add_le_add_right (by decide) _
  refine (h.of_le le_self_add).prodMk ((h.christ a s.det_ne).prodMk
    ((h.riemannUp le_rfl s.det_ne).prodMk (TendsCAt.prodMk ?_ (h.riemann le_rfl s.det_ne))))
  have m := h.andThen s.contDiffAt_sliceCoframe.tendsCAt
  exact TendsCAt.pi fun _ => (m.fderiv_right a).clm_apply tendsCAt_fixed

lemma tends_make (s : Sliced (g₀ x)) (h : TendsCAt (k+2) l g g₀ x) :
    TendsCAt k l (fun i => makeVac ⟨g i, fun _ => 1, riemann (g i)⟩)
      (makeVac ⟨g₀, fun _ => 1, riemann g₀⟩) x := by
  simp only [as_readout]
  exact (tends_slots s h).andThen (cd_readout s).tendsCAt

end

section

open Cartan CEFE PDE Quiet Quiet.Buffer Quiet.Evolve Quiet.Perturb
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

variable {ι : Type} [TopologicalSpace ι]

/-! ## The cap problem between two lips -/

/-- Prepared quiet reference (`c` with domain `K`, pole `v`,
coordinates held fixed, chamber metric `g₀`). Perturb the Cauchy data
to `f` and chamber metric to `g`, preserving label equality (`rel`).
Here a family is a row of the index space. -/
public structure Request (l : Filter ι) (n : ι → ℕ) (rel : ι → ι → Prop)
    (m R : ℝ) (d : Data) (c : Cap) (K : Set (V 4)) (v : V 4) (C : Set (V 3))
    (f : ι → Data) (g₀ : V 4 → Mat 4 4) (g : ι → V 4 → Mat 4 4) : Prop where
  index : Index l n rel
  past : Past (70 : ℕ) m R d c K v
  star : AxisStar R c K v
  normal : Normalized m R c K
  chamber : Chamber (70 : ℕ) R d K C g₀
  inner : Matches C g₀ c
  polish (x) : Polished 80 l f d x
  pair : ∀ᶠ i in l, ∀ j, rel i j → f i = f j
  static (x) : rad x = R → ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = d z.2
  valid : ∀ᶠ i in l, (f i).SmoothVac
  disk (x) : x ∈ C → Polished 70 l g g₀ (tx 0 x)
  field (x) : x ∈ C → ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x),
    Sliced (g z.1 z.2) ∧ Coord.ricci (g z.1) z.2 = 0 ∧
      ∀ j, rel z.1 j → g z.1 z.2 = g j z.2
  agree (x) : x ∈ C → ∀ᶠ z in l ×ˢ 𝓝 x, Coord.sliceData (g z.1) 0 z.2 = f z.1 z.2

/-- Perturbed caps `a` (domains `L`, poles `w`), through fixed buffer,
respecting label equality, with metric matching through both collars.
Uniform carving will let us obtain continuous families of regions too. -/
public structure Reply (l : Filter ι) (rel : ι → ι → Prop)
    (m R : ℝ) (K : Set (V 4)) (v : V 4) (C : Set (V 3))
    (f : ι → Data) (g : ι → V 4 → Mat 4 4)
    (a : ι → Cap) (L : ι → Set (V 4)) (w : ι → V 4) : Prop where
  carve : PoleProof.Carving l K v a L w
  past : ∀ᶠ i in l, Past ∞ m R (f i) (a i) (L i) (w i)
  star : ∀ᶠ i in l, AxisStar R (a i) (L i) (w i)
  pair : ∀ᶠ i in l, ∀ j, rel i j → a i = a j
  metric : ∀ p ∈ K, Fine l (fun i => (a i).g) p
  scale : ∀ p ∈ K, Fine l (fun i => (a i).Ω) p
  divided : ∀ p ∈ K, Fine l (fun i => (a i).d) p
  vacuum : ∀ p ∈ K, ∀ᶠ z in l ×ˢ 𝓝 p, (a z.1).Vacuum ∞ z.2
  disk : ∀ x ∈ C, ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x),
    (a z.1).g z.2 = g z.1 z.2 ∧ (a z.1).Ω z.2 = 1
  shelf : ∀ x ∈ shelf R, ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x),
    (a z.1).g z.2 = (edge m R).g z.2 ∧ (a z.1).Ω z.2 = (edge m R).Ω z.2

variable {l : Filter ι} {p : V 4} {x : V 3}

/-! ### Constructing PDE input data -/

lemma Fine.strong {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u : ι → X → Y} {q : X} (h : Fine l u q) :
    ∀ᶠ z in l ×ˢ 𝓝 q, ∀ k, StrongAt False k (𝓝 z.1) u (u z.1) z.2 :=
  h.eventually_snd.mono fun _ d _ => ⟨d.mono fun _ t => t.of_le (nat_le_inf _), False.elim⟩

lemma Fine.param {A : ι → V 4 → Driver} (h : Fine l A p) : Fine l (fun i => param (A i)) p :=
  h.strong.mono fun _ t => TendsCAt.infty fun _ => (strong_param (t _)).tends

variable {n : ι → ℕ} {rel : ι → ι → Prop}
  {m R : ℝ} {d : Data} {c : Cap} {K : Set (V 4)} {v : V 4} {C : Set (V 3)}
  {f : ι → Data} {g₀ : V 4 → Mat 4 4} {g : ι → V 4 → Mat 4 4}

@[expose] public def lipGauge (a : ι → Cap) (i : ι) := gauge (makeVac (a i))

/-- Through one lip, exact matching Cauchy data with lifted solutions.
Regularity through the shelf lip here only asks 33; its metric/gauge
is separately smooth there by static agreement. -/
structure Lip (l : Filter ι) (c : Cap) (D : ι → V 3 → RawSp)
    (rel : ι → ι → Prop) (C : Set (V 3)) (a : ι → Cap) : Prop where
  gauge : Target 33 l rel (lipGauge a) (gauge (makeVac c)) (tx 0 '' C)
  lift : ∀ x ∈ C, ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x), Lift (33 : ℕ) (a z.1) z.2
  data : ∀ x ∈ C, ∀ᶠ z in l ×ˢ 𝓝 x, trace0 (a z.1) z.2 = D z.1 z.2

@[expose] public def readGauge (z : Raw) : Driver := z.toSplit.driver (-sliceShift z.metric)

public lemma read_germ [BridgeAPI] {g h : V 4 → Mat 4 4} (eq : g =ᶠ[𝓝 p] h) :
    gauge (makeVac (Match.unitCap g)) p = gauge (makeVac (Match.unitCap h)) p :=
  congrArg readGauge (make_congr eq .rfl (Coord.riemann_congr eq)
    (eq.fun_comp sliceCoframe) rfl)

public lemma cd_readGauge [EvolutionAPI] (z : Raw) (s : TimeFrame z.cof) {k} :
    ContDiffAt ℝ k readGauge z :=
  (EvolutionAPI.cd_driver _).comp_contDiffAt _
    (Raw.toSplitCL.contDiff.contDiffAt.prodMk
      (((cd_rawmetric contDiffAt_id).sliceShift s.sliced).neg))

namespace Request

variable (r : Request l n rel m R d c K v C f g₀ g)
include r

lemma input : Input True 20 l m R d c K f (fun _ _ => True) :=
  ⟨le_rfl, r.past.toLeg, r.past.compact, r.normal, fun _ => r.past.bottom.mp,
    fun _ _ => (r.polish _).strong, r.static _, r.valid.mono fun _ h _ _ _ => .of_forall h.vac⟩

lemma old_disk (hx : x ∈ C) :
    ∀ᶠ q in 𝓝 (tx 0 x), (Match.unitCap g₀).Vacuum (35 : ℕ) q :=
  (r.chamber.vacuum hx).eventually_nhds.mono fun _ h => Match.unit_vacuum h (by decide)

lemma new_disk (hx : x ∈ C) :
    ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x), (Match.unitCap (g z.1)).Vacuum (35 : ℕ) z.2 := by
  filter_upwards [((r.disk x hx).fine.smooth.and (r.field _ hx)).eventually_snd] with z h
  exact Match.unit_vacuum (h.mono fun _ a => ⟨a.1, a.2.1, a.2.2.1⟩) (by decide)

variable [BridgeAPI]

lemma disk_lift (hx : x ∈ C) :
    ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x), Lift (33 : ℕ) (Match.unitCap (g z.1)) z.2 :=
  (r.new_disk hx).eventually_snd.mono fun _ a => make_lift (by decide) a

lemma disk_pair (hx : x ∈ C) :
    ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x), ∀ j, rel z.1 j →
      gauge (makeVac (Match.unitCap (g z.1))) z.2 = gauge (makeVac (Match.unitCap (g j))) z.2 := by
  filter_upwards [(r.field _ hx).eventually_snd] with z h j e
  exact read_germ (h.mono fun _ a => a.2.2 j e)

lemma disk_data [InitialAPI] [SecondAPI] (hx : x ∈ C) :
    ∀ᶠ z in l ×ˢ 𝓝 x, trace0 (Match.unitCap (g z.1)) z.2 = data c R f z.1 z.2 := by
  have t := (tendsto_id (α := ι) (x := l)).prodMap (t0 x)
  obtain ⟨hx', h⟩ := r.chamber.inner hx
  filter_upwards [t.eventually (r.disk_lift hx).eventually_snd, (r.agree _ hx).eventually_snd,
    r.input.in_data hx' h.le] with z a e w
  exact (trace_adm a .rfl (by rwa [Match.unit_phys])).1.trans w.symm

lemma disk_gauge [EvolutionAPI] [WeylAPI] (hx : x ∈ C) :
    Polished 33 l (fun i => gauge (makeVac (Match.unitCap (g i))))
      (gauge (makeVac c)) (tx 0 x) := by
  have old := r.old_disk hx
  have e := make_agree (r.past.vacuum (r.chamber.inner hx).1).self_of_nhds
    old.self_of_nhds (r.inner x hx)
  have new := r.disk x hx
  have fine : Fine l (fun i => gauge (makeVac (Match.unitCap (g i)))) (tx 0 x) := by
    filter_upwards [r.disk_lift hx, r.field _ hx, new.fine] with z u w t
    exact (tends_make w.1 (t.of_le (by decide))).post (cd_readGauge _ u.time)
  apply Polished.limit _ (e.symm.fun_comp readGauge)
  refine ⟨⟨?_, fun _ => fine.smooth⟩, fine⟩
  filter_upwards [old, new.strong.conv] with q v t
  have s : Sliced (g₀ q) := v.sliced.self_of_nhds
  exact (tends_make s (t.of_le (by decide))).post (cd_readGauge _ (makeVac_timeFrame s))

variable [InitialAPI] [SecondAPI] [WeylAPI]

lemma inside [EvolutionAPI] :
    Lip l c (data c R f) rel C (fun i => Match.unitCap (g i)) := by
  refine ⟨⟨r.chamber.compact.image (continuous_const.tx continuous_id), ?_, ?_⟩,
    fun _ => r.disk_lift, fun _ => r.disk_data⟩
  · rintro _ ⟨_, hx, rfl⟩; exact r.disk_gauge hx
  · rintro _ ⟨_, hx, rfl⟩; exact r.disk_pair hx

variable [EdgeAPI]

lemma outside [EvolutionAPI] : Lip l c (data c R f) rel (shelf R) (fun _ => c) := by
  refine ⟨⟨(compact_shelf R).image (continuous_const.tx continuous_id), ?_,
    fun _ _ => .of_forall fun _ _ _ => rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := r.past.shelf_mem hx
    refine .fixed ?_
    filter_upwards [r.input.smooth_outer h hx.1, r.input.lift h] with q d w
    exact (cd_readGauge _ w.time).comp _ d
  · intro x hx
    exact tendsto_snd.eventually (r.input.lift (r.past.shelf_mem hx))
  · intro x hx
    exact (r.input.out_data (r.past.shelf_mem hx) hx.1).mono fun _ => Eq.symm

lemma fine_data (hx : tx 0 x ∈ K) : Fine l (data c R f) x := by
  rcases le_total (rad x) R with h | h
  · refine Fine.congr (f := fun i => adm 0 (f i)) ?_ r.index.limit
      ((r.input.in_data hx h).mono fun _ => Eq.symm)
    filter_upwards [(r.polish x).fine.strong, tendsto_fst.eventually r.valid] with z t v
    exact TendsCAt.infty fun _ => (strong_adm (t _) (v.vac _).pos).tends
  · exact (Fine.fixed (r.input.trace_smooth hx h)).congr r.index.limit
      ((r.input.out_data hx h).mono fun _ => Eq.symm)

end Request

/-! ### Through a compact perturbed cap -/

variable {S : VarSymSystem EParam SplitSp} {D : ι → V 3 → RawSp}
  {A : ι → V 4 → Driver} {u : ι → V 4 → SplitSp}

@[expose] public def solutionCap (A : ι → V 4 → Driver) (u : ι → V 4 → SplitSp) (i : ι) :=
  cap (raw (decode (u i) (A i)))

def bottomData (D : ι → V 3 → RawSp) (i : ι) (x : V 3) := (D i x).toSplit

abbrev Evolution (l : Filter ι) (S : VarSymSystem EParam SplitSp) (K : Set (V 4)) (c : Cap)
    (D : ι → V 3 → RawSp) (A : ι → V 4 → Driver) (u : ι → V 4 → SplitSp) :=
  Family True 21 l S K (makeVac c) D A (fun _ _ => 0) u

omit [TopologicalSpace ι] in
lemma Evolution.reindex (e : Evolution l S K c D A u) {b : ι → ι} (t : Tendsto b l l) :
    Evolution l S K c (D ∘ b) (A ∘ b) (u ∘ b) where
  state _ h := (Deck.reindex (e.state _ h) t :)
  strong _ h := (Deck.reindex (e.strong _ h) t :)
  solved _ h := (t.prodMap tendsto_id).eventually (e.solved _ h)
  data _ h := (t.prodMap tendsto_id).eventually (e.data _ h)

structure Hit (l : Filter ι) (A : ι → V 4 → Driver) (a : ι → Cap)
    (D : ι → V 3 → RawSp) (x : V 3) : Prop where
  lift : ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x), Lift (33 : ℕ) (a z.1) z.2
  data : ∀ᶠ z in l ×ˢ 𝓝 x, trace0 (a z.1) z.2 = D z.1 z.2
  gauge : ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x), A z.1 z.2 = lipGauge a z.1 z.2

lemma Lip.hit {a : ι → Cap} (h : Lip l c D rel C a)
    (e : ∀ p ∈ tx 0 '' C, ∀ᶠ q in 𝓝 p, ∀ i, A i q = lipGauge a i q)
    (hx : x ∈ C) :
    Hit l A a D x :=
  ⟨h.lift x hx, h.data x hx, (tendsto_snd.eventually (e _ ⟨x, hx, rfl⟩)).mono fun _ t => t _⟩

lemma param_congr {B B' : V 4 → Driver} (e : B =ᶠ[𝓝 p] B') :
    param B p = param B' p :=
  Prod.ext e.eq_of_nhds (Prod.ext (funext fun _ => e.pd_eq) rfl)

omit [TopologicalSpace ι] in
lemma Hit.field [EvolutionAPI] [DivAPI] (hs : IsReduction S)
    {a : ι → Cap} (h : Hit l A a D x) :
    ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x), Field S (param (A z.1)) (bottomData D z.1)
      (state (makeVac (a z.1))) z.2 := by
  have data : ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x), z.2 0 = 0 →
      state (makeVac (a z.1)) z.2 = bottomData D z.1 (sp z.2) := by
    apply bottom; intro _
    rw [sp_tx]
    filter_upwards [h.data] with z e
    rw [sp_tx]
    exact congrArg RawSp.toSplit e
  filter_upwards [h.lift, h.gauge.eventually_snd, data] with z t e d
  have e : param (A z.1) z.2 = param (Evolve.gauge (makeVac (a z.1))) z.2 := param_congr e
  have r : Evolve.Reg 21 (makeVac (a z.1)) z.2 := ⟨t.cd, t.time⟩
  refine ⟨by rw [e]; exact r.dom hs, ?_, r.cd_state.of_le (by decide), d⟩
  unfold VarSymSystem.resid; rw [e]
  exact r.zero hs t.exact

/-- The hypotheses for upgrade and matching. -/
structure Trial (l : Filter ι) (S : VarSymSystem EParam SplitSp)
    (K : Set (V 4)) (c : Cap) (D : ι → V 3 → RawSp)
    (A : ι → V 4 → Driver) (u : ι → V 4 → SplitSp) : Prop where
  limit : OpenLimit l
  safe : Safe c.g K
  old : ∀ p ∈ K, Sliced (c.g p)
  reduction : IsReduction S
  trace : ∀ x, tx 0 x ∈ K → Fine l D x
  gauge : ∀ p ∈ K, Fine l A p
  evolution : Evolution l S K c D A u
  approx : Approx (20 + 1) l c K (solutionCap A u)

lemma safe_depends {G : V 4 → Mat 4 4} (s : Safe G K) : Depends G K {p | p 0 = 0} :=
  .forward s.compact fun _ h => (s.time h).eq_or_lt.elim
    (fun e => .inr e.symm) (fun t => .inl (s.step h t))

/-- Certificate of evolution, for studying variations. -/
public structure Script (ι : Type) where
  S : VarSymSystem EParam SplitSp
  D : ι → V 3 → SplitSp
  A : ι → V 4 → Driver
  u : ι → V 4 → SplitSp
  χ : V 4 → ℝ

namespace Script

public structure Keeps (t : Script ι) (n : ι → ℕ) (N : Set (V 4)) (f : ι → Data)
    (g : ι → V 4 → Mat 4 4) (a : ι → Cap) : Prop where
  cap : a = solutionCap t.A t.u
  driver : Via n N t.A (lipGauge (fun i => Match.unitCap (g i))) t.χ
  locality (i j) (y) : f i =ᶠ[𝓝 y] f j → t.D i y = t.D j y

@[expose] public def LipTrace (t : Script ι) (C : Set (V 3)) (g : ι → V 4 → Mat 4 4) (i : ι) :=
  ∀ x ∈ C, t.D i x = (trace0 (Match.unitCap (g i)) x).toSplit

public structure Works (t : Script ι) (a : ι → Cap) (i : ι) (z : V 4) : Prop where
  valid : Valid t.S (param (t.A i)) (t.D i) (t.u i) (a i).g z
  driver : TendsCAt ∞ (𝓝 i) t.A (t.A i) z
  state : TendsCAt ∞ (𝓝 i) t.u (t.u i) z

public structure Record (t : Script ι) (l : Filter ι) (K : Set (V 4)) (C : Set (V 3))
    (n : ι → ℕ) (N : Set (V 4)) (f : ι → Data) (g : ι → V 4 → Mat 4 4) (a : ι → Cap) : Prop where
  keeps : t.Keeps n N f g a
  hit : ∀ᶠ i in l, t.LipTrace C g i
  works : ∀ p ∈ K, ∀ᶠ z in l ×ˢ 𝓝 p, t.Works a z.1 z.2

end Script

omit [TopologicalSpace ι] in
public lemma lenses [FinitePropagation] {g : V 4 → Mat 4 4} {G : ι → V 4 → Mat 4 4}
    {j : ℕ∞ω} (hj : 1 ≤ j) (s : Safe g K) (old : ∀ p ∈ K, Sliced (g p))
    (t : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, TendsCAt j l G g q) : Lenses l G K := by
  intro p hp M hm
  rcases (s.time hp).eq_or_lt with h | h
  · exact bottom_lens h.symm (old p hp) (t p hp).self_of_nhds.tendsto (nhds_le_nhdsSet hp hm)
  · obtain ⟨L, s, n, a⟩ := s.guard hj t old hm
    refine ⟨_, ?_, s, a.mono fun _ => safe_depends⟩
    filter_upwards [n p hp, (continuous_apply 0).tendsto p (le_mem_nhds h)]
      with q n h using n h

namespace Trial

variable (t : Trial l S K c D A u)
include t

lemma tends (h : p ∈ K) :
    Tendsto (fun z => (solutionCap A u z.1).g z.2) (l ×ˢ 𝓝 p) (𝓝 (c.g p)) :=
  (t.approx.metric h).self_of_nhds.tendsto

lemma valid (p) (hp : p ∈ K) :
    ∀ᶠ z in l ×ˢ 𝓝 p, Valid S (param (A z.1)) (bottomData D z.1)
      (u z.1) (solutionCap A u z.1).g z.2 := by
  have d : ∀ᶠ z in l ×ˢ 𝓝 p, z.2 0 = 0 → u z.1 z.2 = bottomData D z.1 (sp z.2) := by
    apply bottom
    intro e
    simpa only [sp_tx, bottomData] using t.evolution.data (sp p) (by rwa [← e, tx_sp])
  filter_upwards [t.evolution.solved p hp, (t.evolution.state p hp).smooth trivial,
    t.approx.sliced hp, (t.gauge p hp).param.smooth, d] with z h s g a d
  refine ⟨⟨h.dom, h.eqn, s.of_le (by decide), d⟩, a.of_le (by decide), g, ?_, s⟩
  unfold solutionCap
  rw [raw_metric]
  exact fun w => t.reduction.causal _ _ h.dom w

variable [FinitePropagation]

lemma lenses : Lenses l (fun i => (solutionCap A u i).g) K :=
  Deck.lenses t.approx.order t.safe t.old (fun _ => t.approx.metric)

variable [EvolutionAPI]

lemma match_lip [DivAPI] (hx : tx 0 x ∈ K) {a} (h : Hit l A a D x) :
    ∀ᶠ z in l ×ˢ 𝓝 (tx 0 x),
      (solutionCap A u z.1).g z.2 = (a z.1).g z.2 ∧
      (solutionCap A u z.1).Ω z.2 = (a z.1).Ω z.2 := by
  have e := bottom_unique (x := tx 0 x)
    (p := fun i => param (A i)) (g := fun i => (solutionCap A u i).g)
    (v := fun i => state (makeVac (a i))) rfl (t.old _ hx) (t.tends hx) (t.valid _ hx)
    (h.field t.reduction)
  filter_upwards [e, h.lift, h.gauge] with z e b g
  have w : decode (u z.1) (A z.1) z.2 = (makeVac (a z.1) z.2).toSplit :=
    (congrArg₂ SplitSp.decode e g).trans (congrFun reference z.2)
  unfold solutionCap
  rw [raw_metric]
  exact ⟨(congrArg Split.metric w).trans b.made.metric,
    (congrArg (fun y : Split => y.I.Ω) w).trans b.made.omega⟩

/-- Restore the lifted equations through *fixed* buffers as well:
again work inside fixed lenses. -/
lemma vacuum [DivAPI] [BridgeAPI] [InitialAPI] [SecondAPI]
    (run : Run True 20 l m R d c K f (fun _ _ => True)
      (fun i => raw (decode (u i) (A i)))) (hp : p ∈ K) :
    ∀ᶠ z in l ×ˢ 𝓝 p, (solutionCap A u z.1).Vacuum ∞ z.2 := by
  let Y i := raw (decode (u i) (A i))
  obtain ⟨U, hU, _, red⟩ := buffer (l := l)
    (P := fun z => Reduced (decode (u z.1) (A z.1)) (fun q => (A z.1 q).v) z.2)
    t.safe.compact (fun _ h => (t.evolution.solved _ h).mono fun _ e =>
      e.reduced (by decide) t.reduction rfl)
  obtain ⟨V, hV, bot⟩ := select_bottom (l := l)
    (P := fun i x => ExactSp (cutSp (Y i) 0) 0 x 0)
    t.safe.compact (fun _ h => (run.both h).mono fun _ w =>
      (w (fun _ => trivial)).exact.self_of_nhds)
  obtain ⟨L, hL, sub, dep⟩ := t.lenses p hp _ (inter_mem hU hV)
  have clean : ∀ᶠ z in l ×ˢ 𝓝 p, Clean ∞ (Y z.1) z.2 := by
    filter_upwards [run.ready (.inr ⟨trivial, rfl⟩) hp,
      tendsto_fst.eventually ((red.and bot).and dep), tendsto_snd.eventually hL]
      with _ a ⟨⟨r, b⟩, d⟩ h
    exact ⟨a, restore_lens d (fun _ h => r _ (sub h).1) (fun _ h => b _ (sub h).2) _ h⟩
  exact clean.eventually_snd.mono fun z h => Perturb.vacuum (X := Y z.1) h

variable [VarSymAPI]

omit [EvolutionAPI] in
lemma state (hp : p ∈ K) : Fine l u p :=
  fine t.limit t.safe.compact t.valid (fun _ h => (t.gauge _ h).param)
    (fun _ h => (t.trace _ h).post RawSp.toSplitCL.contDiff)
    (t.lenses p hp)

lemma decoded (hp : p ∈ K) : Fine l (fun i => raw (decode (u i) (A i))) p := by
  have g := ((t.state hp).prodMk (t.gauge _ hp)).post (EvolutionAPI.cd_decode _)
  exact g.strong.mono fun _ s => TendsCAt.infty fun _ => (strong_raw (s _)).tends

end Trial

namespace Request

variable (r : Request l n rel m R d c K v C f g₀ g)
include r

lemma apart : Disjoint (tx 0 '' C) (tx 0 '' shelf R) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  have : y = x := by simpa using congrArg sp e
  exact (r.chamber.inner hx).2.not_ge (this ▸ hy.1)

lemma pair_data : ∀ᶠ i in l, ∀ j, rel i j → data c R f i = data c R f j := by
  refine r.pair.mono fun i e j h => funext fun y => ?_
  rw [data, data, e j h]

lemma low : Past 2 m R d c K v := r.past.of_le (by decide)

lemma old (p) (h : p ∈ K) : Sliced (c.g p) :=
  (r.past.vacuum h).self_of_nhds.sliced.self_of_nhds

variable [BridgeAPI] [InitialAPI] [SecondAPI] [EdgeAPI] [WeylAPI]
  [EvolutionAPI] [DivAPI] [VarSymAPI]

/-- We ensure literal equality for paired labels by selecting
one representative per key (row, data, gauge), using its evaluation
of the whole reduced solution (even off domain).
This reindexing need not be continuous in a row; stability and
uniqueness will still give continuity of the solutions where needed. -/
lemma evolve (hs : IsReduction S) (ha : Fill 33 l rel A (gauge (makeVac c)) K) :
    ∃ u, Evolution l S K c (data c R f) A u ∧
      ∀ᶠ i in l, ∀ j, rel i j → solutionCap A u i = solutionCap A u j := by
  have h := r.input
  have reg p (hp : p ∈ K) := h.reg hp
  obtain ⟨u, e⟩ := solve_family (by decide) ⟨_, r.index.tendsto⟩ hs h.compact reg
    (fun _ => h.strong_data) (fun _ hp => (ha.polished _ hp).strong)
    (strong_zero hs reg (fun _ hp => (h.lift hp).mono fun _ a => a.exact))
  obtain ⟨b, t, eq, pair⟩ := r.index.select fun i => (data c R f i, A i)
  have ed : data c R f ∘ b = data c R f := funext fun i => congrArg Prod.fst (eq i)
  have ea : A ∘ b = A := funext fun i => congrArg Prod.snd (eq i)
  have e' := Evolution.reindex e t
  rw [ed, ea] at e'
  refine ⟨_, e', ?_⟩
  filter_upwards [r.pair_data, ha.pair] with i d a j p
  unfold solutionCap; rw [Function.comp_apply, Function.comp_apply, a j p,
    pair i j p (Prod.ext (d j p) (a j p))]

/-- Matching quiet evolutions with driver variations confined through
a chosen neighborhood of the inner aperture. -/
public theorem solve [FinitePropagation] [AxisStarAPI] {N} (hn : N ∈ 𝓝ˢ (tx 0 '' C)) :
    ∃ a L w t, Reply l rel m R K v C f g a L w ∧ Script.Record t l K C n N f g a := by
  have h := r.input
  obtain ⟨A, χ, via, fill, ea, eb⟩ := interpolate r.index h.compact
    (fun _ hp => (h.reg hp).cd_gauge) r.inside.gauge r.outside.gauge r.apart hn
  obtain ⟨S, hs⟩ := EvolutionAPI.reduction
  obtain ⟨u, e, pair⟩ := r.evolve hs fill
  have run := Perturb.Run.mk h (e.solution (by decide) hs h.compact)
  have t : Trial l S K c (data c R f) A u :=
    ⟨r.index.limit, safe_past r.low, r.old, hs, fun _ => r.fine_data,
      fun _ hp => (fill.polished _ hp).fine, e, run.approx⟩
  obtain ⟨L, w, carve, past⟩ := past_carved r.low t.approx
    (run.restores (.inr ⟨trivial, rfl⟩)) run.framed
  let record : Script ι := ⟨S, bottomData (data c R f), A, u, χ⟩
  refine ⟨_, _, _, record, ⟨carve, past, ?_, pair, ?_, ?_, ?_, fun _ => t.vacuum run, ?_, ?_⟩,
    ⟨rfl, via, ?_⟩, ?_, ?_⟩
  · refine AxisStarAPI.strong r.past.toPastShape r.star (r.old _ r.past.vertex)
      ?_ (past.mono fun _ p => p.toPastShape)
      (fun p hp => (t.approx.metric hp).self_of_nhds.of_le (by decide)) ?_
    · obtain ⟨_, c, _⟩ := carve
      intro U h
      exact (c.tight (q := fun _ p => p ∈ U)
        (fun _ hp => tendsto_snd (nhds_le_nhdsSet hp h))).mono fun _ s _ => s _
    · intro p hp
      exact (((run.strong p hp).tends.of_le (by decide : (2 : ℕ∞ω) ≤ _)).post
        (cd_rawIΩ contDiffAt_id)).congr (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => omega ..)
  · exact fun _ hp => (t.decoded hp).mono fun _ d => d.post (cd_rawmetric contDiffAt_id)
  · exact fun _ hp => (t.decoded hp).mono fun _ d => d.post (cd_rawIΩ contDiffAt_id)
  · exact fun _ hp => (t.decoded hp).mono fun _ d => d.post (cd_rawd contDiffAt_id)
  · exact fun _ hx => t.match_lip (r.chamber.inner hx).1 (r.inside.hit ea hx)
  · intro x hx
    filter_upwards [t.match_lip (r.past.shelf_mem hx) (r.outside.hit eb hx),
      tendsto_snd.eventually (r.normal.1 hx.1 hx.2)] with _ a b using ⟨a.1.trans b.1, a.2.trans b.2⟩
  · intro i j y eq
    change bottomData _ _ _ = bottomData _ _ _
    rw [bottomData, bottomData, data, data, adm_congr eq]
  · obtain ⟨_, larger, _, event⟩ := buffer r.chamber.compact r.inside.data
    exact event.mono fun i he x hx => congrArg RawSp.toSplit
      (he x (subset_of_mem_nhdsSet larger hx)).self_of_nhds.symm
  · intro p hp
    filter_upwards [t.valid p hp, t.gauge p hp, t.state hp] with _ v g w using ⟨v, g, w⟩

end Request
end

/-! ## Using a script -/

namespace Script

open CEFE Cartan PDE Quiet.Evolve
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

variable {ι α : Type} {t : Script ι}
  {n : ι → ℕ} {N : Set (V 4)} {f : ι → Data} {g : ι → V 4 → Mat 4 4}
  {a : ι → Cap}

@[expose] public def pre (t : Script ι) (r : α → ι) : Script α :=
  ⟨t.S, t.D ∘ r, t.A ∘ r, t.u ∘ r, t.χ⟩

public lemma Keeps.pre (h : t.Keeps n N f g a) (r : α → ι) :
    (t.pre r).Keeps (n ∘ r) N (f ∘ r) (g ∘ r) (a ∘ r) :=
  ⟨by rw [h.cap]; rfl, ⟨h.driver.smooth, h.driver.support, fun _ _ => h.driver.law _ _⟩,
    fun _ _ => h.locality _ _⟩

public lemma Works.pre [TopologicalSpace ι] [TopologicalSpace α] {r : α → ι}
    {i : α} {p} (h : t.Works a (r i) p) (d : ContinuousAt r i) :
    (t.pre r).Works (a ∘ r) i p :=
  ⟨h.valid, h.driver.reindex d, h.state.reindex d⟩

/-- Read metric and scale from reduced state and driver. -/
public def display (z : SplitSp × Driver) : Mat 4 4 × ℝ :=
  ((z.1.decode z.2).metric, (z.1.decode z.2).I.Ω)

public lemma cd_display [EvolutionAPI] : ContDiff ℝ ∞ display := by
  apply ContDiff.comp (f := fun z : SplitSp × Driver => z.1.decode z.2)
    (g := fun x => (x.metric, x.I.Ω)) _ (EvolutionAPI.cd_decode _)
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have h : ContDiffAt ℝ ∞ (fun x : Split => ((x.I, x.U, x.b) : CEFE.Raw)) x :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.fst)
  exact (cd_rawmetric h).prodMk (cd_rawIΩ h)

public lemma Keeps.read (k : t.Keeps n N f g a) (i p) :
    display (t.u i p, t.A i p) = ((a i).g p, (a i).Ω p) := by
  rw [k.cap, solutionCap, raw_metric]
  rfl

/-- Germ comparison through a bottom point. -/
public lemma Keeps.agree [TopologicalSpace ι] [FinitePropagation]
    (k : t.Keeps n N f g a) {i j : ι} {x : V 3}
    (c : ContinuousAt (a i).g (tx 0 x))
    (left : ∀ᶠ p in 𝓝 (tx 0 x), t.Works a i p)
    (right : ∀ᶠ p in 𝓝 (tx 0 x), t.Works a j p)
    (e : t.A i =ᶠ[𝓝 (tx 0 x)] t.A j)
    (d : f i =ᶠ[𝓝 x] f j) :
    ∀ᶠ p in 𝓝 (tx 0 x), (a i).g p = (a j).g p ∧ (a i).Ω p = (a j).Ω p := by
  have r : ∀ᶠ p in 𝓝 (tx 0 x), Field t.S (param (t.A i)) (t.D i) (t.u j) p := by
    have s : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by simpa using continuous_id.sp.tendsto (tx 0 x)
    filter_upwards [s.eventually d.eventuallyEq_nhds, e.eventuallyEq_nhds, right]
      with p d e h
    refine ⟨by rw [param_congr e]; exact h.valid.dom, ?_, h.valid.cd, fun b => ?_⟩
    · unfold VarSymSystem.resid; rw [param_congr e]
      exact h.valid.zero
    · exact (h.valid.data b).trans (k.locality _ _ _ d).symm
  obtain ⟨L, l, s, b⟩ := Depends.germ c left.self_of_nhds.valid.sliced (left.and r)
  have same := unique b (fun _ hp => (s hp).1.valid) (fun _ hp => (s hp).2)
  filter_upwards [l, e] with p hp h
  have w := k.read i p
  rw [same hp, h, k.read] at w
  exact Prod.mk.inj w.symm

end Script

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Deck
