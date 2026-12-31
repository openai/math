module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Upgrade.RawAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Evolve

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs

/-!
# Buffer granting in sliced coordinates

Proves `RawAPI` (starting from Cartan constraint data in a margin)
and `API` (both bent shapes, given physical matching and outer
vacuum). This provides the through-vacuum needed by the `Quiet`
machinery without assuming any one coherent solution germ at
Scri.

## Reduced evolution

In first-order CEFE variables the cap is regular but assumed to solve
only on the compactum. Re-solve through, in the very same gauge,
after pushing any reduced residual a little away. Similarly get
the desired data in a bottom margin which may also be very small.
Domain of dependence provides coincidence on the closed region.
Restore the full equations through some margin (no quantitative
width needed).

Cf. `Quiet.Evolve`, in particular extension there across a bottom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Upgrade

set_option autoImplicit false

noncomputable section
section
open SmoothBranching SmoothBranching.Extensions
open SmoothBranching.Cartan SmoothBranching.Quiet _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open SmoothBranching.PDE SmoothBranching.CEFE SmoothBranching.Quiet.Evolve SmoothBranching.Quiet.Buffer
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-! ## Inward deformation

The `Opens` cone is convex: take two successive short steps.
Select a smooth section to perturb residuals with. -/

section BufferGranting

section
variable {n : ℕ} {K : Set (V n)}

lemma Thick.frequent (h : Thick K) {p} (hp : p ∈ K) :
    ∃ᶠ q in 𝓝 p, q ∈ interior K := by
  obtain ⟨v, hv⟩ := h p hp
  have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have g : Tendsto (fun r => p - r • v) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa using! tendsto_const_nhds (x := p) |>.sub (t.smul (tendsto_const_nhds (x := v)))
  apply g.frequently
  apply Eventually.frequently
  filter_upwards [(t.prodMk_nhds tendsto_const_nhds).eventually hv, self_mem_nhdsWithin]
    using fun _ a b => a b hp

lemma convex_opens (p : V n) : Convex ℝ {v | Opens K p v} := by
  rw [convex_iff_forall_pos]
  intro v hv w hw a b ha hb ab
  let u := a • v + b • w
  let l := 𝓝 ((0 : ℝ), (p, u))
  have t (a : ℝ) : Tendsto (fun z => z.1 * a) l (𝓝 0) := by
    simpa using (continuous_fst.tendsto ((0 : ℝ), (p, u))).mul_const a
  have q : Tendsto (fun z => z.2.1) l (𝓝 p) := continuous_snd.fst.continuousAt
  have d (v) : Tendsto (fun z => v + (z.2.2 - u)) l (𝓝 v) := by
    simpa using ((continuous_snd.snd.tendsto ((0 : ℝ), (p, u))).sub_const u).const_add v
  have y : Tendsto (fun z => z.2.1 - (z.1 * a) • (v + (z.2.2 - u))) l (𝓝 p) := by
    simpa using! q.sub ((t a).smul (d v))
  change Opens K p u
  unfold Opens
  filter_upwards [((t a).prodMk_nhds (q.prodMk_nhds (d v))).eventually hv,
    ((t b).prodMk_nhds (y.prodMk_nhds (d w))).eventually hw] with z f g pos h
  have step := g (mul_pos pos hb) (interior_subset (f (mul_pos pos ha) h))
  rwa [mul_smul, mul_smul, sub_sub, ← smul_add, smul_add a, smul_add b,
    add_add_add_comm, ← add_smul, ab, one_smul, show a • v + b • w = u from rfl,
    add_sub_cancel] at step

lemma deform (th : Thick K) (hc : IsCompact K) (flag : Prop) (k : ℕ) :
    ∃ J : ℕ → V n → V n, (∀ p, StrongAt flag k atTop J id p) ∧
      ∀ᶠ i in atTop, ∀ p ∈ K, ∀ᶠ q in 𝓝 p, J i q ∈ K := by
  have loc p : ∃ v, ∀ᶠ q in 𝓝 p, Opens K q v := by
    obtain ⟨v, hv⟩ : ∃ v, Opens K p v := by
      by_cases hp : p ∈ K
      · exact th p hp
      · exact ⟨0, ((continuous_snd.fst.tendsto ((0 : ℝ), (p, 0))).eventually
          (hc.isClosed.isOpen_compl.mem_nhds hp)).mono fun _ h _ m => (h m).elim⟩
    refine ⟨v, ?_⟩
    exact (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      (eventually_eventually_nhds.mpr hv)
  obtain ⟨w, hw⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤)
    (modelWithCornersSelf ℝ (V n)) convex_opens loc
  have cw := contMDiff_iff_contDiff.mp w.contMDiff
  obtain ⟨ε, _, pos, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let J i p := p - ε i • w p
  have cd i : ContDiff ℝ ∞ (J i) := contDiff_id.sub ((contDiff_const (c := ε i)).smul cw)
  have ev : ∀ᶠ i in atTop, ∀ p ∈ K, p ∈ K → J i p ∈ interior K := by
    apply tube hc
    intro p _
    exact (((t.comp tendsto_fst).prodMk_nhds
      (tendsto_snd.prodMk_nhds ((cw.continuous.tendsto p).comp tendsto_snd))).eventually
        (hw p)).mono fun _ h => h (pos _)
  refine ⟨J, fun p => ⟨Eventually.of_forall fun q => ?_,
    fun _ => Eventually.of_forall fun z => (cd z.1).contDiffAt⟩, ev.mono fun i h p hp =>
      (cd i).continuous.tendsto p (mem_interior_iff_mem_nhds.mp (h p hp hp))⟩
  have c : ContDiffAt ℝ k w q := cw.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  simpa using! tendsCAt_id.sub ((tendsCAt_const t).smul c.tendsCAt)

end

/-! ## Exact fields through the closed region

On K we get pointwise CEFE for the canonical lift by density.
This gives `Ready` on the base as well as the evolution to compare
to. -/

variable {k : ℕ∞ω} {c : Cap} {K : Set (V 4)} {p : V 4} {x : V 3}

structure Ref (k : ℕ∞ω) (c : Cap) (K : Set (V 4)) : Prop
    extends Fields (k+14) c K where
  order : 6 ≤ k
  room : Room c.g K

namespace Ref
variable (r : Ref k c K)
include r

lemma framed (hp : p ∈ K) :
    ∀ᶠ q in 𝓝 p, Framed c.g (fun z => sliceCoframe (c.g z)) 1 q :=
  let k₁ := ((by decide : (1 : ℕ∞ω) ≤ 6).trans r.order).trans (le_self_add (b := 14))
  (r.reg hp).eventually_nhds.mono fun _ h =>
    Framed.slice (h.self_of_nhds.cd_g.of_le k₁) (h.mono fun _ a => a.slice)

lemma metric (hp : p ∈ K) : (cap (makeVac c)).g =ᶠ[𝓝 p] c.g := by
  filter_upwards [r.framed hp] with q h
  change (makeVac c q).metric = _
  rw [Raw.metric, makeVac, make_cof (m := fun z => sliceCoframe (c.g z)) (x := q) h.det]
  exact h.pull.self_of_nhds

variable [BridgeAPI]

lemma exact (hp : p ∈ K) : Made (makeVac c) c p ∧ Exact (makeVac c) 0 p 0 := by
  have h := r.reg hp
  have a := h.self_of_nhds.of_le (((by decide : (4 : ℕ∞ω) ≤ 6).trans r.order).trans le_self_add)
  apply makeVac_exact a.cd_g a.cd_Ω (a.cd_d.of_le (by decide)) (h.mono fun _ b => b.slice)
  exact isClosed_closure.mem_of_frequently_of_tendsto
    ((r.room.thick.frequent hp).mono fun _ h =>
      vacuum_physEqClosure ((r.inside h).of_le (by decide)))
    tendsto_id

lemma cd (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ (k+12) (makeVac c) q := by
  have e : k+14 = k+12+2 := (add_assoc k 12 2).symm
  filter_upwards [(r.reg hp).eventually_nhds] with q h
  rw [e] at h
  have a := h.self_of_nhds
  exact cd_makeVac a.cd_g a.cd_Ω (a.cd_d.of_le le_self_add) (h.mono fun _ b => b.slice)

lemma regular (hp : p ∈ K) :
    ∀ᶠ q in 𝓝 p, ∀ n : ℕ, n ≤ k → Evolve.Reg n (makeVac c) q := by
  filter_upwards [r.cd hp, r.reg hp] with q a b n d
  exact ⟨a.of_le (by push_cast; exact add_le_add_left d _), makeVac_timeFrame b.slice⟩

lemma here (hp : p ∈ K) : Evolve.Reg 6 (makeVac c) p :=
  (r.regular hp).self_of_nhds 6 r.order

lemma ready : Ready k c K := by
  intro y hy
  have h := r.here hy
  exact ⟨((Perturb.t0 y).eventually (r.cd hy)).mono fun _ d =>
    cd_cutSp (d.of_le (add_le_add_right (by decide) k)),
    h.frame.spacelike, (r.exact hy).2.cut h.diff⟩

end Ref

/-! ## Perturbing data and residual -/

variable {n : ℕ}

section
variable {d : ℕ} {A : Set (V d)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma still {f : V d → E} {p : V d} (j : ℕ) (h : n ≤ k)
    (reg : ∀ᶠ q in 𝓝 p, ∀ m : ℕ, m ≤ k → ContDiffAt ℝ (m + j : ℕ) f q) :
    StrongAt (k = ∞) (n+j) (atTop (α := ℕ)) (fun _ => f) f p :=
  ⟨reg.mono fun _ a => (a n h).tendsCAt,
    fun e => tendsto_snd.eventually (reg.mono fun _ a => contDiffAt_infty.mpr fun m =>
      (a m (by rw [e]; exact WithTop.coe_le_coe.mpr le_top)).of_le
        (by exact_mod_cast (show m ≤ m+j by omega)))⟩

/-- Approximants agreeing on neighborhoods of a thick compactum.
No uniformity in the agreement width. -/
lemma blend (flag : Prop) {f g : V d → E}
    (hc : IsCompact A) (th : Thick A) (eq : EqOn g f A)
    (a : ∀ p ∈ A, StrongAt flag n (atTop (α := ℕ)) (fun _ => f) f p)
    (b : ∀ p ∈ A, StrongAt flag n (atTop (α := ℕ)) (fun _ => g) g p) :
    ∃ F : ℕ → V d → E, (∀ p ∈ A, StrongAt flag n atTop F f p) ∧
      ∀ᶠ i in atTop, ∀ p ∈ A, F i =ᶠ[𝓝 p] g := by
  obtain ⟨J, t, ev⟩ := deform th hc flag n
  refine ⟨fun i p => g p + (f (J i p) - g (J i p)), fun p hp => ?_,
    ev.mono fun i h p hp => (h p hp).mono fun _ m => by dsimp only; rw [eq m, sub_self, add_zero]⟩
  have c : ContDiff ℝ ∞ (fun z : E × E × E => z.1 + (z.2.1 - z.2.2)) :=
    contDiff_fst.add (contDiff_snd.fst.sub contDiff_snd.snd)
  simpa using! ((b p hp).prodMk ((t p).andThen ((a p hp).prodMk (b p hp)))).post c

end

lemma uniform {X : Type} [TopologicalSpace X] {A : Set X} (hc : IsCompact A)
    {P : ℕ → X → Prop} (h : ∀ x ∈ A, ∀ᶠ z in atTop ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ i in atTop, ∀ x ∈ A, ∀ᶠ y in 𝓝 x, P i y :=
  tube hc fun x hx => (h x hx).eventually_snd

abbrev System := VarSymSystem EParam SplitSp

def Y (c : Cap) (u : V 4 → SplitSp) := raw (decode u (gauge (makeVac c)))

structure Growth (k : ℕ∞ω) (c : Cap) (K : Set (V 4)) (D : V 3 → RawSp)
    (S : System) (u : V 4 → SplitSp) : Prop extends Ref k c K where
  plant : Plant k c K D
  system : IsReduction S
  smooth {p : V 4} : p ∈ K → ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k (Y c u) q
  sol {p : V 4} : p ∈ K → ∀ᶠ q in 𝓝 p, Solved 6 S (gauge (makeVac c)) u q 0
  data {x : V 3} : x ∈ base K → ∀ᶠ y in 𝓝 x, u (tx 0 y) = (D y).toSplit

lemma order_choice (lo : 6 ≤ k) (hi : k ≤ ∞) :
    ∃ n : ℕ, 6 ≤ n ∧ n ≤ k ∧ (k = n ∨ k = ∞) := by
  cases k with
  | top => exact ((by decide : ¬ (ω : ℕ∞ω) ≤ ∞) hi).elim
  | coe k =>
    cases k with
    | top => exact ⟨6, le_rfl, lo, .inr rfl⟩
    | coe n => exact ⟨n, by exact_mod_cast (show (6 : ℕ∞ω) ≤ n from lo), le_rfl, .inl rfl⟩

variable {D : V 3 → RawSp} {S : System} {u : V 4 → SplitSp}

/-- Perturb both data and residual to match D and zero, respectively,
through small margins. Use the indexed solution theorem with
regularity persistence and extract a successful index. -/
lemma grow [EvolutionAPI] [DivAPI] [BridgeAPI] [VarSymAPI]
    (r : Ref k c K) (hi : k ≤ ∞) (d : Plant k c K D) :
    ∃ S u, Growth k c K D S u := by
  obtain ⟨n, n₀, lo, alt⟩ := order_choice r.order hi
  obtain ⟨S, hS⟩ := EvolutionAPI.reduction
  have hc := r.room.compact
  have hb : IsCompact (base K) := compact_bottom hc
  have loss (m : ℕ) (h : m ≤ k) : ((m+11 : ℕ) : ℕ∞ω) ≤ k+11 := by
    push_cast
    exact add_le_add_left h 11
  obtain ⟨E, hE, Ebase⟩ := blend (k = ∞) hb r.room.foot d.1
    (fun x hx => still 11 lo ((r.ready x hx).1.mono fun _ a m h => a.of_le (loss m h)))
    (fun x hx => still 11 lo ((d.2 x hx).mono fun _ a m h => a.1.of_le (loss m h)))
  have zero : EqOn (fun _ => 0) (residual S (makeVac c)) K :=
    fun _ hp => ((r.here hp).zero hS (r.exact hp).2).symm
  obtain ⟨F, hF, Fcap⟩ := blend (k = ∞) hc r.room.thick zero
    (fun _ hp => still 11 lo ((r.regular hp).mono fun _ a m h => (a m h).cd_resid hS))
    (fun _ _ => StrongAt.fixed (Eventually.of_forall fun _ => contDiffAt_const))
  obtain ⟨u, a⟩ := solve_family n₀ ⟨id, tendsto_id⟩ hS hc
    (fun _ hp => (r.regular hp).self_of_nhds n lo) hE
    (fun _ hp => still 12 lo ((r.regular hp).mono fun _ b m h => (b m h).cd_gauge)) hF
  have cd p (hp : p ∈ K) : ∀ᶠ z in atTop ×ˢ 𝓝 p, ContDiffAt ℝ k (Y c (u z.1)) z.2 := by
    rcases alt with e | e
    · rw [e]; exact (a.strong p hp).reg
    · rw [e]; exact (a.strong p hp).smooth e
  obtain ⟨i, scale, e, f, s, b⟩ := ((uniform hc (P := fun i => ContDiffAt ℝ k (Y c (u i))) cd).and
    (Ebase.and (Fcap.and
      ((uniform hc (P := fun i q => Solved n S (gauge (makeVac c)) (u i) q (F i q)) a.solved).and
        (uniform hb (P := fun i x => u i (tx 0 x) = (E i x).toSplit) a.data))))).exists
  refine ⟨S, u i, r, d, hS, scale _, ?_, ?_⟩
  · intro p hp
    filter_upwards [s p hp, f p hp] with q g z
    have l : ((6+1 : ℕ) : ℕ∞ω) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.add_le_add_right n₀ 1
    exact ⟨g.cd.of_le l, g.gauge.of_le l, g.dom, g.eqn.trans z⟩
  · intro x hx
    filter_upwards [b x hx, e x hx] with y h m using h.trans (congrArg _ m)

/-! ## Uniqueness and restoration

Safety gives dependence for the original evolution. By uniqueness,
the new solution coincides at least for metric and scale, so again
we have safety and can restore all equations up to a margin.
Also get coincidence of germs around protected bottom points.
For vacuum recall that nonvanishing scale on a dense set corresponds
to nonvanishing tractor. -/

structure Compared (c : Cap) (S : System) (u : V 4 → SplitSp) (p : V 4) : Prop
    extends Evolve.Reg 6 (makeVac c) p where
  original : Exact (makeVac c) 0 p 0
  metric : (makeVac c p).metric = c.g p
  solved : Solved 6 S (gauge (makeVac c)) u p 0
  start : p 0 = 0 → u p = state (makeVac c) p

def Same (c c' : Cap) (p : V 4) : Prop :=
  c'.g p = c.g p ∧ c'.Ω p = c.Ω p

lemma unique [EvolutionAPI] [DivAPI] (hs : IsReduction S) (dep : Depends c.g K B)
    (h : ∀ p ∈ K, Compared c S u p) (hp : p ∈ K) :
    Same c (cap (Y c u)) p := by
  let X := makeVac c
  have e : state X p = u p := S.unique (p := param (gauge X)) dep
    (fun _ a => by rw [← (h _ a).metric]; exact (h _ a).frame.sliced)
    (fun _ a => (h _ a).cd_param.of_le (by decide))
    (fun _ a => (h _ a).cd_state.of_le (by decide))
    (fun _ a => (h _ a).solved.cd.of_le (by decide))
    (fun _ a => (h _ a).dom hs) (fun _ a => (h _ a).solved.dom)
    (fun z a => by
      have m : c.g z = (decode (state X) (gauge X) z).metric := by
        rw [reference]; exact (h _ a).metric.symm
      rw [m]
      exact hs.causal (param (gauge X) z) (state X z) ((h _ a).dom hs))
    (fun _ a => ((h _ a).zero hs (h _ a).original).trans (h _ a).solved.eqn.symm)
    (fun _ a => ((h _ a.1).start a.2).symm) p hp
  have m : decode u (gauge X) p = (X p).toSplit :=
    (congrArg (fun w => SplitSp.decode w (gauge X p)) e.symm).trans (congrFun reference p)
  constructor
  · rw [Y, raw_metric]
    exact (congrArg Split.metric m).trans (h _ hp).metric
  · exact (congrArg (fun a : Split => a.I.Ω) m).trans (Perturb.omega ..)

namespace Growth

variable (a : Growth k c K D S u) [EvolutionAPI]
include a

lemma red (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, Reduced (decode u (gauge (makeVac c)))
    (fun q => (gauge (makeVac c) q).v) q :=
  (a.sol hp).mono fun _ h => h.reduced le_rfl a.system rfl

lemma cut (hx : x ∈ base K) : cutSp (Y c u) 0 =ᶠ[𝓝 x] D := by
  filter_upwards [(Perturb.t0 x).eventually (a.red hx), (a.data hx).eventually_nhds]
    with y r e using Evolve.cut (r.input.differentiableAt (by decide)) e

variable [BridgeAPI] [DivAPI]

lemma same (hp : p ∈ K) : Same c (cap (Y c u)) p := by
  refine unique a.system (Depends.forward a.room.compact ?_) ?_ hp
  · intro q hq
    rcases (a.room.time hq).eq_or_lt with e | t
    · exact .inr e.symm
    · exact .inl (a.room.step hq t)
  · intro q hq
    obtain ⟨m, e⟩ := a.exact hq
    refine ⟨a.here hq, e, m.metric, (a.sol hq).self_of_nhds, fun z => ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y, tx 0 y = q := ⟨sp q, by rw [← z, tx_sp]⟩
    exact (a.data hq).self_of_nhds.trans (congrArg RawSp.toSplit (a.plant.1 hq))

variable [FinitePropagation]

lemma local_eq (hx : x ∈ base K) (vac : c.Vacuum 6 (tx 0 x)) (e : D =ᶠ[𝓝 x] seed c) :
    Agree c (cap (Y c u)) (tx 0 x) := by
  have start : ∀ᶠ y in 𝓝 x, u (tx 0 y) = state (makeVac c) (tx 0 y) := by
    filter_upwards [a.data hx, e] with y h e using h.trans (congrArg RawSp.toSplit e)
  have t : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by simpa using continuous_sp.tendsto (tx 0 x)
  have near : ∀ᶠ q in 𝓝 (tx 0 x), Compared c S u q := by
    filter_upwards [a.regular hx, vac.eventually (by decide), a.sol hx, t.eventually start]
      with q r v s z
    obtain ⟨m, e⟩ := makeVac_of_vacuum (v.of_le (by decide))
    exact ⟨r 6 a.order, e, m.metric, s, fun b => by rwa [← b, tx_sp] at z⟩
  obtain ⟨L, m, sub, d⟩ := Depends.germ vac.cd_g.continuousAt vac.sliced.self_of_nhds near
  exact eventually_and.mp (Eventually.mono m fun _ h => unique a.system d (fun _ b => sub b) h)

lemma restore (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, Exact (Y c u) 0 q 0 := by
  have s : Safe (cap (Y c u)).g K :=
    ⟨a.room.compact, a.room.time, fun h t v b n =>
      a.room.step h t v b (by rwa [← (a.same h).1])⟩
  refine Evolve.restore s (fun _ => a.red) ?_ p hp
  intro y hy
  filter_upwards [a.plant.2 y hy, (a.cut hy).eventuallyEq_nhds] with z d e
    using d.2.congr e.symm

lemma live (hp : p ∈ K) : (Y c u p).I ≠ 0 := by
  apply (dense_iff ((a.smooth hp).self_of_nhds.of_le (le_trans (by decide) a.order))
    (a.restore hp).self_of_nhds.det
    ((a.restore hp).mono fun _ e => by rw [e.eqn]; rfl)).mp
  suffices interior K ⊆ closure {q | (Y c u q).I.Ω ≠ 0} from
    closure_minimal this isClosed_closure
      (mem_closure_iff_frequently.mpr (a.room.thick.frequent hp))
  intro q hq
  have f := mem_closure_iff_frequently.mp (a.inside hq).dense.self_of_nhds
  exact mem_closure_iff_frequently.mpr
    ((f.and_eventually (mem_interior_iff_mem_nhds.mp hq)).mono fun _ h =>
      (a.same h.2).2.trans_ne h.1)

lemma clean (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, Perturb.Clean k (Y c u) q := by
  have c : ContinuousAt (fun q => (Y c u q).I) p :=
    (a.smooth hp).self_of_nhds.continuousAt.fst
  filter_upwards [a.smooth hp, a.red hp, c.eventually_ne (a.live hp), a.restore hp]
    with q d r l e using ⟨⟨le_trans (by decide) a.order, d, r.time, l⟩, e⟩

lemma harvest [InitialAPI] : Harvest k c (cap (Y c u)) K D where
  vacuum hp := (a.clean hp).eventually_nhds.mono fun _ => Perturb.vacuum
  jets hp := (a.room.thick.frequent hp).mono fun _ h =>
    eventually_and.mp (Eventually.mono (mem_interior_iff_mem_nhds.mp h) fun _ b => a.same b)
  bottom {x} hx := by
    filter_upwards [(a.cut hx).eventuallyEq_nhds, (Perturb.t0 x).eventually (a.clean hx)]
      with y e b
    exact ⟨congrArg (fun z : RawSp => z.I.Ω) e.eq_of_nhds, fun n =>
      (selector_cut b.diff b.exact b.time n).symm.trans (selector_congr e)⟩
  local_eq := a.local_eq

end Growth

public theorem makeRawAPI [BridgeAPI] [DivAPI] [EvolutionAPI] [InitialAPI]
    [FinitePropagation] [VarSymAPI] : RawAPI where
  extend {_} lo hi {_ _} h room :=
    let r := Ref.mk h lo room
    ⟨r.ready, fun _ d => by
      obtain ⟨S, u, a⟩ := grow r hi d
      exact ⟨_, a.harvest⟩⟩

end BufferGranting

/-!
# Outflow geometry

Both shapes support inward deformation. Moreover, when we update the
fields using the buffer lemma, we want to retain the same geometry
predicates, in particular the local iff's using the new defining
functions. This is also proved for the double-zero vertex.
-/

section Geometry

variable {g : V 4 → Mat 4 4} {K : Set (V 4)}
  {c c' : Cap} {p v : V 4} {k : ℕ∞ω}

/-! ## Uniform inward step

For `Safe` K and a timelike v, the past-step property ensures
`Opens` anywhere above the bottom. -/

lemma opens {n : ℕ} {p v : V n} {K : Set (V n)}
    (near : ∀ᶠ z in 𝓝 ((0 : ℝ), (p, v)), 0 < z.1 → z.2.1 ∈ K → z.2.1 - z.1 • z.2.2 ∈ K) :
    Opens K p v := by
  unfold Opens
  filter_upwards [near.eventually_nhds] with ⟨t, q, u⟩ h ht hq
  let e : V n ≃ₜ V n := (Homeomorph.smulOfNeZero t ht.ne').trans (.subLeft q)
  change e u ∈ interior K
  rw [mem_interior_iff_mem_nhds, ← e.map_nhds_eq]
  have tu : Tendsto (fun u => (t, (q, u))) (𝓝 u) (𝓝 (t, (q, u))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact (tu.eventually h).mono fun _ H => H ht hq

lemma long {X : Type} [TopologicalSpace X] {p : X} {P : ℝ × X → Prop}
    (hp : ∀ᶠ z in 𝓝 ((0 : ℝ), p), P z) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), p), ∀ t ∈ Icc 0 z.1, P (t, z.2) := by
  obtain ⟨I, i, S, s, m⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨_, _, t0, a, b⟩ := exists_Icc_mem_subset_of_mem_nhds i
  filter_upwards [prod_mem_nhds a s] with z h t ht
  exact m (a := (t, z.2)) ⟨b ⟨t0.1.trans ht.1, ht.2.trans h.1.2⟩, h.2⟩

def ray (qv : V 4 × V 4) (t : ℝ) := qv.1 - t • qv.2

lemma dray (qv : V 4 × V 4) (t : ℝ) : HasDerivAt (ray qv) (-qv.2) t := by
  simpa using! (hasDerivAt_const t qv.1).sub ((hasDerivAt_id' t).smul_const (qv.2))

lemma tends_ray : Tendsto (fun z => ray z.2 z.1) (𝓝 ((0 : ℝ), (p, v))) (𝓝 p) := by
  simpa using! (continuous_snd.fst.sub (continuous_fst.smul continuous_snd.snd)).tendsto
    ((0 : ℝ), (p, v))

theorem segment (safe : Safe g K) {t : ℝ} (ht : 0 ≤ t)
    (hp : p ∈ K) (vt : 0 < v 0)
    (good : ∀ s ∈ Icc 0 t, 0 < (p - s • v) 0 ∧ bil (g (p - s • v)) v v < 0) :
    p - t • v ∈ K := by
  have cl : IsClosed {s : ℝ | p - s • v ∈ K} :=
    safe.compact.isClosed.preimage (continuous_const.sub (continuous_id.smul continuous_const))
  refine (cl.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
    (by simpa) ?_ (right_mem_Icc.mpr ht)
  rintro s ⟨hs, hs'⟩
  obtain ⟨pos, neg⟩ := good s (Ico_subset_Icc_self hs')
  have sub : Tendsto (fun u : ℝ => u - s) (𝓝[>] s) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
        have i : Tendsto id (𝓝[>] s) (𝓝 s) := nhdsWithin_le_nhds
        simpa using! i.sub_const s,
      (eventually_mem_nhdsWithin).mono fun x h => sub_pos.mpr (show s < x from h)⟩
  filter_upwards [sub.eventually (safe.step hs pos v vt neg)] with u hu
  rwa [sub_smul, sub_sub_sub_cancel_right] at hu

theorem inward (safe : Safe g K) (pt : 0 < p 0)
    (cg : ContinuousAt g p) (vt : 0 < v 0) (neg : bil (g p) v v < 0) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), (p, v)), 0 < z.1 → z.2.1 ∈ K →
      z.2.1 - z.1 • z.2.2 ∈ interior K := by
  let l := 𝓝 ((0 : ℝ), (p, v))
  have w : Tendsto (fun z => z.2.2) l (𝓝 v) := continuous_snd.snd.continuousAt
  have go := tends_ray (p := p) (v := v)
  apply opens
  filter_upwards [long (((continuous_apply 0).continuousAt.tendsto.comp go).eventually
      (lt_mem_nhds pt)),
    long (((cg.tendsto.comp go).bil w w).eventually (gt_mem_nhds neg)),
    ((continuous_apply 0).continuousAt.tendsto.comp w).eventually (lt_mem_nhds vt)]
    using fun _ a b t pos q => segment safe pos.le q t fun s hs => ⟨a s hs, b s hs⟩

/-! ## Entering through a list of barriers

From nearby points satisfying the new inequalities, take a past
timelike step. For a fixed small step size we get into the interior
by `inward` and continuity, and we'll arrange strict barrier signs
along every positive step on the way. Thus no first entry through
the old boundary is possible. -/

variable {w : V 4 → V 4} {f : V 4 → ℝ} {Q : V 4 → Prop}

lemma enter (safe : Safe g K) (hp : p ∈ K) (pt : 0 < p 0)
    (cg : ContinuousAt g p) (cw : ContinuousAt w p)
    (pos : 0 < w p 0) (neg : bil (g p) (w p) (w p) < 0)
    (clear : ∀ᶠ z in 𝓝 ((0 : ℝ), (p, w p)), 0 < z.1 → Q z.2.1 → z.2.2 = w z.2.1 →
      ray z.2 z.1 ∈ K → ray z.2 z.1 ∈ interior K) :
    ∀ᶠ q in 𝓝 p, Q q → q ∈ K := by
  have b : Tendsto (fun t => (t, (p, w p))) (𝓝[>] (0 : ℝ)) (𝓝 (0, (p, w p))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  obtain ⟨t, ht, C, E⟩ := (eventually_mem_nhdsWithin.and
    ((b.eventually (long clear).eventually_nhds).and
      (b.eventually (inward safe pt cg pos neg)))).exists
  have gt : 0 < t := ht
  have e : K ∈ 𝓝 (ray (p, w p) t) := mem_interior_iff_mem_nhds.mp (E ht hp)
  have ct : ContinuousAt (fun q => ray (q, w q) t) p :=
    continuousAt_id.sub (cw.const_smul t)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds cw)).eventually C, ct e]
    with q c r hq
  suffices ray (q, w q) 0 ∈ K by simpa [ray] using this
  have cl : IsClosed {s | ray (q, w q) s ∈ K} :=
    safe.compact.isClosed.preimage (continuous_iff_continuousAt.mpr fun _ => (dray ..).continuousAt)
  refine (cl.inter isClosed_Icc).Icc_subset_of_forall_exists_lt r ?_
    (left_mem_Icc.mpr gt.le)
  rintro s ⟨hs, hs'⟩ y l
  have nh := mem_interior_iff_mem_nhds.mp (c s (Ioc_subset_Icc_self hs') hs'.1 hq rfl hs)
  exact (((dray ..).continuousAt.tendsto.eventually nh).filter_mono nhdsWithin_le_nhds
    |>.and (Ico_mem_nhdsLT l)).exists

lemma rises {u : ℝ → ℝ} {du : ℝ → ℝ} {t : ℝ} (t0 : 0 < t) (zero : 0 ≤ u 0)
    (d : ∀ s ∈ Icc 0 t, HasDerivAt u (du s) s)
    (pos : ∀ s ∈ Icc 0 t, 0 < s → 0 < du s) : 0 < u t := by
  obtain ⟨s, hs, slope⟩ := exists_hasDerivAt_eq_slope u du t0
    (fun s m => (d s m).continuousAt.continuousWithinAt)
    (fun s m => d s (Ioo_subset_Icc_self m))
  rw [sub_zero] at slope
  have h := (lt_div_iff₀ t0).mp ((pos s (Ioo_subset_Icc_self hs) hs.1).trans_eq slope)
  rw [zero_mul] at h
  exact zero.trans_lt (sub_pos.mp h)

lemma pushes {Q : V 4 × V 4 → Prop} (cf : ContDiffAt ℝ 1 f p)
    (slope : ∀ᶠ z in 𝓝 ((0 : ℝ), (p, v)), 0 < z.1 → Q z.2 →
      0 < fderiv ℝ f (ray z.2 z.1) (-z.2.2)) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), (p, v)), 0 < z.1 → 0 ≤ f z.2.1 → Q z.2 →
      0 < f (ray z.2 z.1) := by
  filter_upwards [long slope, long (tends_ray.eventually (cf.eventually (by decide)))]
    with z slopes reg pos base hq
  exact rises (du := fun s => fderiv ℝ f (ray z.2 s) (-z.2.2))
    (u := fun s => f (ray z.2 s)) pos (by simpa [ray])
    (fun s m => ((reg s m).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (dray ..))
    (fun s m t => slopes s m t hq)

lemma eval {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → V 4 →L[ℝ] E} {a : X → V 4} {F₀ a₀} {l : Filter X}
    (h : Tendsto F l (𝓝 F₀)) (g : Tendsto a l (𝓝 a₀)) :
    Tendsto (fun z => F z (a z)) l (𝓝 (F₀ a₀)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (h.prodMk_nhds g)

lemma simple_barrier (cf : ContDiffAt ℝ 1 f p)
    (here : 0 ≤ f p) (slope : f p = 0 → fderiv ℝ f p v < 0) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), (p, v)), 0 < z.1 → 0 ≤ f z.2.1 → 0 < f (ray z.2 z.1) := by
  rcases here.eq_or_lt with e | pos
  · have s : 0 < fderiv ℝ f p (-v) := by rw [map_neg]; exact neg_pos.mpr (slope e.symm)
    have t := eval ((cf.continuousAt_fderiv one_ne_zero).tendsto.comp (tends_ray (v := v)))
      continuous_snd.snd.neg.continuousAt
    exact (pushes (Q := fun _ => True) cf
      ((t.eventually (lt_mem_nhds s)).mono fun _ a _ _ => a)).mono fun _ h b c => h b c trivial
  · exact ((cf.continuousAt.tendsto.comp tends_ray).eventually (lt_mem_nhds pos)).mono
      fun _ a _ _ => a

lemma double_barrier (cf : ContDiffAt ℝ 2 f p)
    (acc : 0 < fderiv ℝ (grad f) p (-v) ⬝ᵥ (-v)) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), (p, v)), 0 < z.1 → 0 ≤ f z.2.1 →
      0 ≤ fderiv ℝ f z.2.1 (-z.2.2) → 0 < f (ray z.2 z.1) := by
  apply pushes (Q := fun z => 0 ≤ fderiv ℝ f z.1 (-z.2)) (cf.of_le (by decide))
  have dg := cf.grad (k := 1) le_rfl
  have wt : Tendsto (fun z => -z.2.2) (𝓝 ((0 : ℝ), (p, v))) _ :=
    continuous_snd.snd.neg.continuousAt
  have t := (eval ((dg.continuousAt_fderiv one_ne_zero).tendsto.comp tends_ray) wt).dotProduct wt
  filter_upwards [long (t.eventually (lt_mem_nhds acc)),
      long (tends_ray.eventually (dg.eventually (by decide)))]
    with z pos reg t0 hz
  rw [← grad_dot]
  refine rises (u := fun s => grad f (ray z.2 s) ⬝ᵥ (-z.2.2))
    (du := fun s => fderiv ℝ (grad f) (ray z.2 s) (-z.2.2) ⬝ᵥ (-z.2.2)) t0 ?_ ?_
    (fun s m _ => pos s m)
  · rw [grad_dot]
    simpa [ray] using hz
  · intro s m
    simpa only [dotProduct_zero, add_zero, zero_add] using!
      (((reg s m).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (dray ..)).dotProduct
        (hasDerivAt_const s (-z.2.2))

/-! ## Safety -/

lemma safe_past (hk : 2 ≤ k) (h : Fields (k+14) c K) (sh : PastShape c K v) :
    Safe c.g K where
  compact := sh.compact
  time hp := (sh.nonneg hp).1
  step hp pt :=
    let r := (h.near hk hp).self_of_nhds
    sh.step hp pt r.slice (r.cd_g.of_le (by decide)) r.cd_Ω

lemma Quadrant.here (sh : Quadrant c K f) (hp : p ∈ K) :
    0 ≤ p 0 ∧ 0 ≤ c.Ω p ∧ 0 ≤ f p :=
  (sh.shape hp).self_of_nhds.mp hp

lemma safe_future (hk : 2 ≤ k) (h : Fields (k+14) c K) (sh : Quadrant c K f) :
    Safe c.g K where
  compact := sh.compact
  time hp := (sh.here hp).1
  step {p} hp pt := by
    have r := (h.near hk hp).self_of_nhds
    apply pastStep_of_local
      ((pastStep_ge r.slice (r.cd_Ω.differentiableAt (by decide)) 0
          (sh.here hp).2.1 (sh.scri hp)).inter
        (pastStep_ge r.slice ((sh.regular hp).differentiableAt one_ne_zero) 0
          (sh.here hp).2.2 (sh.side hp)))
    filter_upwards [sh.shape hp, (continuous_apply 0).continuousAt.eventually (le_mem_nhds pt)]
      using fun _ a b d => a.mpr ⟨b, d⟩

/-! ## Transfer

The defining functions agree to available order along K. At corner-type
points above the base, use `enter`: the active barriers are all strict
along short past timelike segments. At the vertex the new scale also
immediately becomes positive along a past-directed slice-normal segment
from any point satisfying both inequalities: initial derivative nonnegative
and second derivative strictly positive. -/

lemma Trace.out (t : Trace c c' p) (o : Outflow c c.Ω p) : Outflow c' c'.Ω p := by
  unfold Outflow
  rw [t.normal, t.metric]
  exact o

section
variable (hk : 2 ≤ k) (h : Fields (k+14) c K) (t : Through k c c' K)
def BottomMatch (c c' : Cap) (K : Set (V 4)) : Prop :=
  ∀ p ∈ K, p 0 = 0 → c.Ω p = 0 → Agree c c' p

variable (bottom : BottomMatch c c' K)
include hk h t bottom

lemma corner (safe : Safe c.g K) (hp : p ∈ K) (cf : ContDiffAt ℝ 1 f p)
    (shape : ∀ᶠ q in 𝓝 p, q ∈ K ↔ 0 ≤ q 0 ∧ 0 ≤ c.Ω q ∧ 0 ≤ f q)
    (out : c.Ω p = 0 → Outflow c c.Ω p)
    (side : f p = 0 → Outflow c f p) :
    ∀ᶠ q in 𝓝 p, q ∈ K ↔ 0 ≤ q 0 ∧ 0 ≤ c'.Ω q ∧ 0 ≤ f q := by
  let Q (q : V 4) := 0 ≤ q 0 ∧ 0 ≤ c'.Ω q ∧ 0 ≤ f q
  suffices rev : ∀ᶠ q in 𝓝 p, Q q → q ∈ K by
    filter_upwards [shape, rev] with q m b
    exact ⟨fun a => by rw [(t.trace hk h a).scale]; exact m.mp a, b⟩
  rcases (safe.time hp).eq_or_lt with e | pt
  · rcases (shape.self_of_nhds.mp hp).2.1.eq_or_lt with z | z
    · filter_upwards [shape, (bottom p hp e.symm z.symm).2] with q m eq a
      exact m.mpr (by rw [← eq]; exact a)
    · filter_upwards [shape, (h.near hk hp).self_of_nhds.cd_Ω.continuousAt.eventually
        (le_mem_nhds z)] with q m b a
      exact m.mpr ⟨a.1, b, a.2.2⟩
  have r := (h.near hk hp).self_of_nhds
  have r' := (t.near hk hp).self_of_nhds
  have tr := t.trace hk h hp
  let w : V 4 → V 4 := fun _ => sliceNormal (c.g p)
  have time := r.slice.sliceNormal_time
  have cw : ContinuousAt w p := continuousAt_const
  apply enter safe hp pt r.cd_g.continuousAt cw time.2 time.1
  obtain ⟨_, o0, f0⟩ := shape.self_of_nhds.mp hp
  have slope : c'.Ω p = 0 → fderiv ℝ c'.Ω p (w p) < 0 := by
    rw [tr.scale, tr.do']
    exact fun e => (out e).neg r.slice time.2 time.1
  have oa := simple_barrier (r'.cd_Ω.of_le (by decide)) (by rwa [tr.scale]) slope
  have fa := simple_barrier cf f0 (fun e => (side e).neg r.slice time.2 time.1)
  filter_upwards [fa, oa, tends_ray.eventually shape.eventually_nhds,
    tends_ray.eventually (cf.eventually (by decide)),
    ((continuous_apply 0).continuousAt.tendsto.comp tends_ray).eventually (lt_mem_nhds pt)]
    with z F O m df tz pos a _ kz
  have oz := (O pos a.2.1).trans_eq (t.trace hk h kz).scale
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [m, (continuous_apply 0).continuousAt.eventually (le_mem_nhds tz),
    (h.near hk kz).self_of_nhds.cd_Ω.continuousAt.eventually (le_mem_nhds oz),
    df.continuousAt.eventually (le_mem_nhds (F pos a.2.2))]
    using fun _ m t b u => m.mpr ⟨t, b, u⟩

lemma future_shape (sh : Quadrant c K f) : Quadrant c' K f where
  compact := sh.compact
  regular := sh.regular
  shape hp := corner hk h t bottom (safe_future hk h sh) hp (sh.regular hp)
    (sh.shape hp) (sh.scri hp) (sh.side hp)
  scri hp :=
    let tr := t.trace hk h hp
    fun e => tr.out (sh.scri hp (tr.scale.symm.trans e))
  side hp e := by
    unfold Outflow Coord.gradUp
    rw [(t.trace hk h hp).metric]
    exact sh.side hp e

omit bottom in
lemma vertex (sh : PastShape c K v) :
    ∀ᶠ q in 𝓝 v, q ∈ K ↔ 0 ≤ c'.Ω q ∧ 0 ≤ Coord.gradUp c'.g c'.Ω q 0 := by
  let Q (q : V 4) := 0 ≤ c'.Ω q ∧ 0 ≤ Coord.gradUp c'.g c'.Ω q 0
  suffices rev : ∀ᶠ q in 𝓝 v, Q q → q ∈ K by
    filter_upwards [rev, sh.cone_iff] with q b m
    exact ⟨fun a => by rw [(t.trace hk h a).scale, (t.trace hk h a).normal]; exact m.mp a, b⟩
  let w := fun q => sliceNormal (c'.g q)
  have r := (h.near hk sh.vertex).self_of_nhds
  have r' := (t.near hk sh.vertex).self_of_nhds
  have cw : ContinuousAt w v := (r'.cd_g.sliceNormal r'.slice).continuousAt
  have time := r'.slice.sliceNormal_time
  have tr := t.trace hk h sh.vertex
  apply enter (safe_past hk h sh) sh.vertex sh.time_pos r.cd_g.continuousAt cw time.2
    (by rw [← tr.metric]; exact time.1)
  have acc : 0 < fderiv ℝ (grad c'.Ω) v (-w v) ⬝ᵥ (-w v) := by
    obtain ⟨b, b0, H⟩ := sh.hess
    rw [deriv_grad_crit r'.slice r'.cd_Ω (tr.do'.trans sh.crit) b
      (by rwa [tr.hess, tr.metric]), smul_dotProduct, smul_eq_mul, dotProduct_comm _ (-w v)]
    refine mul_pos_of_neg_of_neg b0 ?_
    rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    exact time.1
  filter_upwards [double_barrier r'.cd_Ω acc,
    ((continuous_apply 0).continuousAt.tendsto.comp tends_ray).eventually (lt_mem_nhds sh.time_pos),
    continuous_snd.fst.continuousAt.tendsto.eventually (t.near hk sh.vertex)]
    with z adv tz reg pos q eq kz
  have speed : 0 ≤ fderiv ℝ c'.Ω z.2.1 (-z.2.2) := by
    rw [map_neg, df reg.slice, eq]
    dsimp only [w]
    rw [reg.slice.bil_sliceNormal, neg_mul, neg_neg]
    exact mul_nonneg reg.slice.lapse_pos.le q.2
  have oz := (adv pos q.1 speed).trans_eq (t.trace hk h kz).scale
  have ne : ray z.2 z.1 ≠ v := fun e => oz.ne' (e.symm ▸ sh.Ω_zero)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [sh.local_iff kz ne, (continuous_apply 0).continuousAt.eventually (le_mem_nhds tz),
    (h.near hk kz).self_of_nhds.cd_Ω.continuousAt.eventually (le_mem_nhds oz)]
    using fun _ m t o => m.mpr ⟨t, o⟩

lemma past_shape (sh : PastShape c K v) : PastShape c' K v where
  compact := sh.compact
  local_iff hp n := by
    simpa using corner hk h t bottom (safe_past hk h sh) hp (f := fun _ => 1)
      contDiffAt_const (by simpa using sh.local_iff hp n)
      (sh.scri hp n) (fun z => (one_ne_zero z).elim)
  scri hp n :=
    let tr := t.trace hk h hp
    fun e => tr.out (sh.scri hp n (tr.scale.symm.trans e))
  vertex := sh.vertex
  time_pos := sh.time_pos
  Ω_zero := (t.trace hk h sh.vertex).scale.trans sh.Ω_zero
  crit := (t.trace hk h sh.vertex).do'.trans sh.crit
  hess := by
    rw [(t.trace hk h sh.vertex).hess, (t.trace hk h sh.vertex).metric]
    exact sh.hess
  cone_iff := vertex hk h t sh

end

/-! ## Bottom thickness

Here we only have to face the time inequality and at most one active
outflow condition. Its normal is in its kernel but transverse to the
base, so can step into K with zero as well as positive time increment. -/

def Foot (c : Cap) (K : Set (V 4)) (p : V 4) : Prop :=
  ∃ f : V 4 → ℝ, ContDiffAt ℝ 1 f p ∧
    (∀ᶠ q in 𝓝 p, q ∈ K ↔ 0 ≤ q 0 ∧ 0 ≤ f q) ∧ (f p = 0 → Outflow c f p)

lemma Foot.any_time (F : Foot c K p) (hp : p ∈ K) (s : Sliced (c.g p)) (a : ℝ) :
    ∃ v : V 4, v 0 = a ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), (p, v)), 0 < z.1 → z.2.1 ∈ K → z.2.2 0 ≤ 0 →
        z.2.1 - z.1 • z.2.2 ∈ K := by
  obtain ⟨f, cf, l, out⟩ := F
  obtain ⟨v, e, d⟩ : ∃ v : V 4, v 0 = a ∧ (f p = 0 → fderiv ℝ f p v < 0) := by
    by_cases z : f p = 0
    · let n := Coord.gradUp c.g f p
      let t := sliceNormal (c.g p)
      have h : 0 < n 0 := (out z).1
      have dz : fderiv ℝ f p n = 0 := (df s f n).trans (out z).2
      refine ⟨t + ((a - t 0) / n 0) • n, ?_, fun _ => ?_⟩
      · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h.ne', add_sub_cancel]
      · rw [map_add, map_smul, dz, smul_zero, add_zero]
        exact (out z).neg s s.sliceNormal_time.2 s.sliceNormal_time.1
    · exact ⟨fun _ => a, rfl, fun h => (z h).elim⟩
  refine ⟨v, e, ?_⟩
  filter_upwards [simple_barrier cf (l.self_of_nhds.mp hp).2 d,
    continuous_snd.fst.continuousAt.tendsto.eventually l, tends_ray.eventually l]
    with z step before after pos q nonpos
  exact after.mpr ⟨sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos pos.le nonpos).trans
    (before.mp q).1), (step pos (before.mp q).2).le⟩

lemma room (hk : 2 ≤ k) (h : Fields (k+14) c K) (s : Safe c.g K)
    (foot : ∀ p ∈ K, p 0 = 0 → Foot c K p) : Room c.g K where
  toSafe := s
  thick p hp := by
    have r := (h.near hk hp).self_of_nhds
    rcases (s.time hp).eq_or_lt with e | pos
    · obtain ⟨v, hv, d⟩ := (foot p hp e.symm).any_time hp r.slice (-1)
      refine ⟨v, opens ?_⟩
      filter_upwards [d,
        ((continuous_apply 0).comp continuous_snd.snd).continuousAt.tendsto.eventually
          (ge_mem_nhds (hv.trans_lt (neg_lt_zero.mpr one_pos)))]
        using fun _ d z a b => d a b z
    · exact ⟨_, inward s pos r.cd_g.continuousAt
        r.slice.sliceNormal_time.2 r.slice.sliceNormal_time.1⟩
  foot x hx := by
    obtain ⟨v, hv, d⟩ := (foot (tx 0 x) hx rfl).any_time hx
      (h.near hk hx).self_of_nhds.slice 0
    refine ⟨sp v, opens ?_⟩
    have e : tx 0 (sp v) = v := by rw [← hv, tx_sp]
    have t : Tendsto (fun z => (z.1, (tx 0 z.2.1, tx 0 z.2.2)))
        (𝓝 ((0 : ℝ), (x, sp v))) (𝓝 (0, (tx 0 x, v))) := by
      refine continuous_fst.continuousAt.tendsto.prodMk_nhds
        ((continuous_const.tx continuous_snd.fst).continuousAt.tendsto.prodMk_nhds ?_)
      conv_rhs => rw [← e]
      exact (continuous_const.tx continuous_snd.snd).continuousAt
    filter_upwards [t.eventually d] with z D pos q
    have g : tx 0 z.2.1 - z.1 • tx 0 z.2.2 ∈ K := D pos q le_rfl
    rw [← tx_smul, ← tx_sub, mul_zero, sub_zero] at g
    exact g

lemma past_room (hk : 2 ≤ k) (h : Fields (k+14) c K) (sh : PastShape c K v) :
    Room c.g K := room hk h (safe_past hk h sh) fun p hp e =>
  have n : p ≠ v := fun he => sh.time_pos.ne' (he ▸ e)
  ⟨c.Ω, (h.near hk hp).self_of_nhds.cd_Ω.of_le (by decide), sh.local_iff hp n, sh.scri hp n⟩

lemma future_room (hk : 2 ≤ k) (h : Fields (k+14) c K) (sh : Quadrant c K f)
    (no_triple : ∀ p ∈ K, p 0 = 0 → f p = 0 → c.Ω p ≠ 0) :
    Room c.g K := by
  apply room hk h (safe_future hk h sh)
  intro p hp e
  have o := (h.near hk hp).self_of_nhds.cd_Ω
  obtain ⟨_, a, b⟩ := sh.here hp
  rcases b.eq_or_lt with z | pos
  · refine ⟨f, sh.regular hp, ?_, sh.side hp⟩
    filter_upwards [sh.shape hp, o.continuousAt.eventually
      (le_mem_nhds (a.lt_of_ne' (no_triple p hp e z.symm)))] with q m b
    rw [m, and_iff_right b]
  · refine ⟨c.Ω, o.of_le (by decide), ?_, sh.scri hp⟩
    filter_upwards [sh.shape hp, (sh.regular hp).continuousAt.eventually (le_mem_nhds pos)]
      with q m b
    rw [m, and_iff_left b]

end Geometry

/-!
# Buffer lemma for both shapes

Insert the ADM lift for a bottom data margin on the inner part;
leave seeds unchanged through the outer part. Check compatibility
with the existing closed-base seeds by first working at base-interior
points, where we can apply the ADM lift characterization
(`eq_adm`, cf. `Quiet.Perturb.trace_adm`).
-/

variable {k : ℕ∞ω} {c : Cap} {K : Set (V 4)} {R : ℝ} {d : Data} {x : V 3}

def insert (c : Cap) (R : ℝ) (d : Data) (y : V 3) :=
  if rad y ≤ R then adm 0 d y else seed c y

structure Prepared (k : ℕ∞ω) (c : Cap) (K : Set (V 4)) (R : ℝ) (d : Data) : Prop
    extends Ref k c K, Input (k+14) c K R d

namespace Prepared

variable (h : Prepared k c K R d)
include h

variable [InitialAPI]

lemma adm_near (hx : x ∈ base K) (a : rad x ≤ R) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k+11) (adm 0 d) y ∧ Perturb.Mark (fun _ => 1) d (adm 0 d) y := by
  filter_upwards [(h.inner hx a).2.eventually_nhds] with y r
  obtain ⟨cd, v, _⟩ := r.self_of_nhds
  have l : k+11+2 ≤ k+14 := by rw [add_assoc]; exact add_le_add_right (by decide) _
  exact ⟨cd_adm (cd.of_le l) v.pos _,
    Perturb.mark_adm (cd.of_le (le_trans (by decide) (h.order.trans le_self_add)))
      (r.mono fun _ b => b.2.1)⟩

variable [BridgeAPI] [SecondAPI]

structure TraceAt (c : Cap) (d : Data) (x : V 3) : Prop where
  canonical : CanonicalSp (seed c x)
  normal : (seed c x).I.Ω = 1 ∧ (seed c x).I.n = 0
  selector : CEFE.selector (seed c) x = d x

lemma trace (hx : x ∈ base K) (a : rad x ≤ R) :
    ∀ᶠ y in 𝓝 x, y ∈ base K → TraceAt c d y := by
  obtain ⟨o, b⟩ := h.inner hx a
  filter_upwards [(Perturb.t0 x).eventually o.eventuallyEq_nhds, b] with y g m hy
  obtain ⟨made, e⟩ := h.exact hy
  have r := h.here hy
  have nz := (made.omega.trans g.eq_of_nhds).trans_ne one_ne_zero
  have live : (makeVac c (tx 0 y)).I ≠ 0 :=
    fun z => nz (congrArg Tcr.Ω z)
  have lift : Perturb.Lift 3 c (tx 0 y) :=
    ⟨⟨⟨le_rfl, r.cd.of_le (by decide), r.frame, live⟩, e⟩, made, (h.framed hy).self_of_nhds⟩
  have agree := Cap.physical_congr (h.metric hy) (Eventually.of_forall fun _ => Perturb.omega ..)
  exact ⟨lift.canonical, lift.normal g, (selector_cut r.diff e r.frame nz).trans
    ((Coord.sliceData_congr agree).trans (m.2.2 hy))⟩

lemma on_interior (hx : x ∈ base K) (a : rad x ≤ R) :
    ∀ᶠ y in 𝓝 x, y ∈ interior (base K) → seed c y = adm 0 d y := by
  filter_upwards [(h.trace hx a).eventually_nhds] with y m hy
  have hy' := mem_interior_iff_mem_nhds.mp hy
  have t := Eventually.mp hy' m
  obtain ⟨cd, s, _⟩ := h.ready y (interior_subset hy)
  have sol : SolSp (seed c) 0 y :=
    ⟨cd.self_of_nhds.of_le (le_trans (by decide) (h.order.trans le_self_add)),
      ⟨s, t.self_of_nhds.normal.1.trans_ne one_ne_zero⟩,
      Eventually.mono hy' fun _ a => ⟨_, (h.ready _ a).2.2⟩⟩
  exact (eq_adm sol (t.mono fun _ => TraceAt.canonical)
    (t.mono fun _ => TraceAt.normal)).trans (adm_congr (t.mono fun _ => TraceAt.selector) _)

lemma on_base (hx : x ∈ base K) (a : rad x ≤ R) : seed c x = adm 0 d x :=
  tendsto_nhds_unique_of_frequently_eq (h.ready x hx).1.self_of_nhds.continuousAt
    (h.adm_near hx a).self_of_nhds.1.continuousAt
    (((h.room.foot.frequent hx).and_eventually (h.on_interior hx a)).mono fun _ m => m.2 m.1)

lemma seam_eq (hx : x ∈ base K) (e : rad x = R) :
    seed c =ᶠ[𝓝 x] adm 0 d := by
  filter_upwards [h.on_interior hx e.le, (h.seam hx e).eventually_nhds]
    using fun _ a b => a (mem_interior_iff_mem_nhds.mpr b)

lemma inner_fields (hx : x ∈ base K) (a : rad x ≤ R) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k+11) (insert c R d) y ∧
      Perturb.Mark (fun _ => 1) d (insert c R d) y := by
  have agree : insert c R d =ᶠ[𝓝 x] adm 0 d := by
    rcases a.eq_or_lt with e | e
    · filter_upwards [h.seam_eq hx e] with y b
      unfold insert; split <;> [rfl; exact b]
    · exact (continuous_rad.continuousAt.eventually (ge_mem_nhds e)).mono fun _ b => ite_eq_left b
  filter_upwards [agree.eventuallyEq_nhds, h.adm_near hx a]
    using fun _ b c => ⟨c.1.congr_of_eventuallyEq b, c.2.congr b⟩

lemma outer_eq (hx : x ∈ base K) (a : R ≤ rad x) :
    insert c R d =ᶠ[𝓝 x] seed c := by
  rcases a.eq_or_lt with e | e
  · filter_upwards [h.seam_eq hx e.symm] with y b
    unfold insert; split <;> [exact b.symm; rfl]
  · exact (continuous_rad.continuousAt.eventually (lt_mem_nhds e)).mono fun _ t =>
      ite_eq_right (not_le.mpr t)

lemma plant : Plant k c K (insert c R d) := by
  constructor
  · intro y hy
    unfold insert
    split
    · exact (h.on_base hy ‹_›).symm
    · rfl
  · intro x hx
    rcases le_total (rad x) R with a | a
    · exact (h.inner_fields hx a).mono fun _ m => ⟨m.1, m.2.exact⟩
    · filter_upwards [(h.outer_eq hx a).eventuallyEq_nhds, (h.ready x hx).1,
        (Perturb.t0 x).eventually ((h.outer hx a).eventually (by decide)),
        (Perturb.t0 x).eventually (h.regular hx)] with y e cd v b
      have m := (makeVac_of_vacuum (v.of_le (by decide))).2.cut (b 6 h.order).diff
      exact ⟨cd.congr_of_eventuallyEq e, m.congr e.symm⟩

lemma upgraded {c'} (g : Harvest k c c' K (insert c R d)) : Upgraded k c c' K R d where
  toThrough := g.toThrough
  inner hx a := by
    filter_upwards [g.bottom hx, h.inner_fields hx a] with y m b
    have nz := b.2.scale.trans_ne one_ne_zero
    exact ⟨m.1.trans b.2.scale, (m.2 (m.1.trans_ne nz)).trans (b.2.read nz)⟩
  outer hx a := g.local_eq hx (h.outer hx a) (h.outer_eq hx a)

end Prepared

lemma buffer [RawAPI] [BridgeAPI] [InitialAPI] [SecondAPI]
    (lo : 6 ≤ k) (hi : k ≤ ∞) (i : Input (k+14) c K R d) (room : Room c.g K) :
    ∃ c', Upgraded k c c' K R d ∧ BottomMatch c c' K := by
  obtain ⟨_, extd⟩ := RawAPI.extend lo hi i.toFields room
  have h : Prepared k c K R d := { i with order := lo, room := room }
  obtain ⟨c', g⟩ := extd _ h.plant
  have u := h.upgraded g
  refine ⟨c', u, fun p hp e z => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, tx 0 y = p := ⟨sp p, by rw [← e, tx_sp]⟩
  exact u.outer hp (le_of_not_gt fun a => ((i.inner hp a.le).1.eq_of_nhds.trans_ne one_ne_zero) z)

public theorem makeAPI [RawAPI] [BridgeAPI] [InitialAPI] [SecondAPI] : API where
  past {k} lo hi {_ _ _ _ _} i sh := by
    have a : 2 ≤ k := le_trans (by decide) lo
    obtain ⟨_, u, b⟩ := buffer lo hi i (past_room a i.toFields sh)
    exact ⟨_, u, past_shape a i.toFields u.toThrough b sh⟩
  future {k} lo hi {_ _ _ _ _} i sh n := by
    have a : 2 ≤ k := le_trans (by decide) lo
    obtain ⟨_, u, b⟩ := buffer lo hi i (future_room a i.toFields sh n)
    exact ⟨_, u, future_shape a i.toFields u.toThrough b sh⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Assembly] attribute [instance] NullInfinity.Upgrade.makeAPI NullInfinity.Upgrade.makeRawAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Upgrade
