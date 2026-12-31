module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.EvolutionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymLocal

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Perturbative CEFE evolutions and quiet stability

We use the localized variable-symmetrizer theorem on the split
conformal equations in a threading gauge. We solve near an arbitrary
compactum through which a reference solution is given. The full
equations will follow through safe buffers from constraints there.
This leaves the choice of the new domain to geometry, without a
dependence of hyperbolic estimates on its shape.

Cf. Ak1 and Zc2–3. We also give an extension lemma used in Rg.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

section
namespace Evolve

open _root_.Set _root_.Filter CEFE PDE Buffer
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {K : Set (V 4)} {p : V 4} {x : V 3}

variable {flag : Prop} {k : ℕ} {S : VarSymSystem EParam SplitSp} {X : V 4 → Raw}

@[expose] public section
open scoped PolyFamily

/-! ## Restoration through a neighborhood -/

lemma bottom_near {x : V 4} {Q : V 3 → Prop}
    (h : x 0 = 0 → ∀ᶠ y in 𝓝 (sp x), Q y) :
    ∀ᶠ y in 𝓝 x, y 0 = 0 → Q (sp y) := by
  by_cases hx : x 0 = 0
  · exact (((continuous_id.sp).tendsto x).eventually (h hx)).mono fun _ a _ => a
  · exact ((continuous_apply 0).continuousAt.eventually_ne hx).mono fun _ a b => (a b).elim

def B : Set (V 4) := {p | p 0 = 0}

lemma safe_singleton (g : V 4 → Mat 4 4) (hp : p 0 = 0) : Safe g {p} where
  compact := isCompact_singleton
  time := by rintro _ rfl; exact hp.ge
  step := by rintro _ rfl ht; exact (ht.ne' hp).elim

lemma thicken {g : V 4 → Mat 4 4} (s : Safe g K)
    (hg : ∀ p ∈ K, ContDiffAt ℝ 1 g p ∧ Sliced (g p))
    {U : Set (V 4)} (hU : ∀ p ∈ K, U ∈ 𝓝 p) :
    ∃ L ⊆ U, (∀ p ∈ L, 0 ≤ p 0) ∧ Depends g L B ∧
      ∀ p ∈ K, ∀ᶠ q in 𝓝 p, 0 ≤ q 0 → q ∈ L := by
  obtain ⟨L, hc, sub, time, near, δ, hδ, step⟩ :=
    Quiet.guard s.compact hg (fun _ => s.step) (mem_nhdsSet_iff_forall.mpr hU)
  refine ⟨L, sub, time, Depends.forward hc fun p hp => ?_, near⟩
  rcases (time _ hp).eq_or_lt with h | h
  · exact Or.inr h.symm
  · exact Or.inl (step g p hp h (by rw [dist_self]; exact hδ.le))

structure Reduced (u : V 4 → Split) (v : V 4 → V 3) (p : V 4) : Prop where
  input : ContDiffAt ℝ 2 u p
  thread : Thread (u p).cof (v p)
  field : ContDiffAt ℝ 1 v p
  eqn : redAt u p (v p) 0 = 0

section
variable {u : V 4 → Split} {v : V 4 → V 3}

lemma raw_metric : (cap (raw u)).g = fun p => (u p).metric :=
  funext fun _ => congrArg (pull _) (Split.raw_cof ..)

lemma Reduced.time (h : Reduced u v p) : TimeFrame (raw u p).cof := by
  rw [raw, Split.raw_cof]; exact h.thread.toTimeFrame

variable [EvolutionAPI]

lemma Reduced.reg (h : Reduced u v p) :
    ContDiffAt ℝ 1 (cap (raw u)).g p ∧ Sliced ((cap (raw u)).g p) :=
  ⟨cd_rawmetric (EvolutionAPI.cd_raw (k := 1) h.input),
    h.time.sliced⟩

/-- Restore on a fixed dependence set. -/
lemma restore_lens [DivAPI]
    {L : Set (V 4)}
    (d : Depends (cap (raw u)).g L B)
    (red : ∀ p ∈ L, ∀ᶠ q in 𝓝 p, Reduced u v q)
    (bottom : ∀ x, tx 0 x ∈ L → ExactSp (cutSp (raw u) 0) 0 x 0)
    (p) (h : p ∈ L) : Exact (raw u) 0 p 0 := by
  rw [raw_metric] at d
  have r p hp := (red p hp).self_of_nhds
  refine (restore_vacuum (κ := 0) d (fun _ h => (r _ h).input)
    (fun _ h => (r _ h).field) (fun _ h => (r _ h).thread)
    (fun _ h => (red _ h).mono fun _ => Reduced.eqn) ?_ ?_ p h).elim fun e n =>
      ⟨(r p h).time.det, n, e⟩
  · rintro t x ⟨h, ht : t = 0⟩; subst t
    exact (bottom _ h).cons
  · rintro z ⟨h, ht : z 0 = 0⟩
    obtain ⟨x, rfl⟩ : ∃ x, tx 0 x = z := ⟨sp z, by rw [← ht, tx_sp]⟩
    exact (bottom _ h).normEq

variable [DivAPI] [FinitePropagation]

lemma restore (s : Safe (cap (raw u)).g K)
    (r : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Reduced u v q)
    (hb : ∀ x, tx 0 x ∈ K → ∀ᶠ y in 𝓝 x, ExactSp (cutSp (raw u) 0) 0 y 0) :
    ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Exact (raw u) 0 q 0 := by
  let U := {p | (∀ᶠ q in 𝓝 p, Reduced u v q) ∧
    (p 0 = 0 → ExactSp (cutSp (raw u) 0) 0 (sp p) 0)}
  have hU p (hp : p ∈ K) : U ∈ 𝓝 p := by
    apply Eventually.and (eventually_eventually_nhds.mpr (r p hp))
    exact bottom_near fun ht => hb (sp p) (by rwa [← ht, tx_sp])
  have hg p (hp : p ∈ K) := (r p hp).self_of_nhds.reg
  intro p hp
  obtain ⟨L, sub, d, m⟩ : ∃ L ⊆ U, Depends (cap (raw u)).g L B ∧ L ∈ 𝓝 p := by
    rcases (s.time hp).eq_or_lt with ht | ht
    · obtain ⟨L, m, sub, d⟩ := Depends.germ (hg p hp).1.continuousAt (hg p hp).2 (hU p hp)
      rw [← ht] at d
      exact ⟨_, sub, d, m⟩
    · obtain ⟨L, sub, _, d, j⟩ := thicken s hg hU
      refine ⟨_, sub, d, ?_⟩
      filter_upwards [j p hp, (continuous_apply 0).tendsto p (le_mem_nhds ht)]
        with q h h' using h h'
  filter_upwards [m] with q hq
  exact restore_lens d (fun _ h => (sub h).1)
    (fun _ h => by simpa only [sp_tx] using (sub h).2 rfl) q hq

end

/-! ## Convergence calculus -/

variable {ι : Type} {l : Filter ι}

lemma strong_parts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → V 4 → E} {f₀}
    (h : StrongAt flag (k+1) l f f₀ p) :
    StrongAt flag k l (fun i => parts (f i)) (parts f₀) p := by
  constructor
  · refine h.conv.mono fun _ c => TendsCAt.pi fun j => ?_
    exact (c.fderiv_right (m := k) (by simp)).clm_apply tendsCAt_fixed
  · exact fun s => (h.smooth s).mono fun _ d => cd_parts d

lemma strong_raw {u : ι → V 4 → Split} {u₀}
    (h : StrongAt flag (k+1) l u u₀ p) :
    StrongAt flag k l (fun i => raw (u i)) (raw u₀) p := by
  have d : ContDiff ℝ ∞
    (fun z : Split × Frm Split => z.1.raw (ofPartials z.2).da) := by poly_fam
  exact ((h.of_le (Nat.le_succ k)).prodMk (strong_parts h)).post d

def param (g : V 4 → Driver) := eparam g (fun _ => 0)

lemma strong_param {g : ι → V 4 → Driver} {g₀}
    (h : StrongAt flag (k+1) l g g₀ p) :
    StrongAt flag k l (fun i => param (g i)) (param g₀) p :=
  (h.of_le (Nat.le_succ k)).prodMk ((strong_parts h).prodMk
    (StrongAt.fixed (f₀ := fun _ => (0 : Current))
      (Eventually.of_forall fun _ => contDiffAt_const)))

/-! ## The reference solution -/

def state (X : V 4 → Raw) (p : V 4) := (X p).toSplit.spatial
def gauge (X : V 4 → Raw) (p : V 4) :=
  (X p).toSplit.driver (-sliceShift ((cap X).g p))

lemma reference :
    decode (state X) (gauge X) = fun p => (X p).toSplit :=
  funext fun _ => driver_decode ..

def residual (S : VarSymSystem EParam SplitSp) (X : V 4 → Raw) :=
  S.resid (param (gauge X)) (state X)

/-- Regularity of the reference evolution at a point.
Here k is the desired output regularity. -/
structure Reg (k : ℕ) (X : V 4 → Raw) (p : V 4) : Prop where
  cd : ContDiffAt ℝ (k+12 : ℕ) X p
  frame : TimeFrame (X p).cof

namespace Reg

variable (h : Reg k X p)
include h

lemma near : ∀ᶠ q in 𝓝 p, Reg k X q := by
  filter_upwards [h.cd.eventually ((show ∀ n : ℕ, (n : ℕ∞ω) ≠ ∞ from by simp) _),
    (cd_rawcof h.cd).continuousAt.eventually h.frame.eventually] with q d f using ⟨d, f⟩

lemma cd1 : ContDiffAt ℝ 1 X p :=
  h.cd.of_le (by exact_mod_cast (show 1 ≤ k+12 by omega))

lemma diff : DifferentiableAt ℝ X p := h.cd1.differentiableAt one_ne_zero

lemma cd_toSplit : ContDiffAt ℝ (k+12 : ℕ) (fun p => (X p).toSplit) p :=
  Raw.toSplitCL.contDiff.comp_contDiffAt p h.cd

lemma cd_state : ContDiffAt ℝ (k+12 : ℕ) (state X) p :=
  Split.spatialCL.contDiff.comp_contDiffAt p h.cd_toSplit

lemma thread : Thread (decode (state X) (gauge X) p).cof (gauge X p).v := by
  rw [reference]
  exact h.frame.thread

lemma dom (hs : IsReduction S) : (param (gauge X) p, state X p) ∈ S.dom :=
  (hs.dom _ _).mpr h.thread

variable [EvolutionAPI]

lemma cd_gauge : ContDiffAt ℝ (k+12 : ℕ) (gauge X) p :=
  (EvolutionAPI.cd_driver _).comp_contDiffAt p
    (h.cd_toSplit.prodMk ((cd_rawmetric h.cd).sliceShift h.frame.sliced).neg)

lemma zero [DivAPI] (hs : IsReduction S) (e : Exact X 0 p 0) :
    residual S X p = 0 := by
  have hz : (↑(k+12 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (show k+12 ≠ 0 by omega)
  rw [residual, param, hs.resid (h.cd_state.differentiableAt hz)
    (h.cd_gauge.differentiableAt hz) h.thread, reference]
  exact red_zero_toSplit h.cd1 e.eqn _

end Reg

/-! ## Solution operator -/

/-- Local output, before testing if the source is zero. -/
structure Solved (k : ℕ) (S : VarSymSystem EParam SplitSp) (g : V 4 → Driver)
    (u : V 4 → SplitSp) (p : V 4) (f : SplitSp) : Prop where
  cd : ContDiffAt ℝ (k+1 : ℕ) u p
  gauge : ContDiffAt ℝ (k+1 : ℕ) g p
  dom : (param g p, u p) ∈ S.dom
  eqn : S.resid (param g) u p = f

namespace Solved
variable [EvolutionAPI] {g : V 4 → Driver} {u : V 4 → SplitSp} {f : SplitSp}
  (h : Solved k S g u p f)
include h

lemma split : ContDiffAt ℝ (k+1 : ℕ) (decode u g) p :=
  (EvolutionAPI.cd_decode _).comp_contDiffAt p (h.cd.prodMk h.gauge)

lemma cd_raw : ContDiffAt ℝ k (raw (decode u g)) p :=
  EvolutionAPI.cd_raw (by simpa only [Nat.cast_add, Nat.cast_one] using h.split)

lemma reduced (hk : 6 ≤ k) (hs : IsReduction S) (hf : f = 0) :
    Reduced (decode u g) (fun p => (g p).v) p := by
  have a : (2 : ℕ∞ω) ≤ (k+1 : ℕ) := by exact_mod_cast (show 2 ≤ k+1 by omega)
  have b : (↑(k+1 : ℕ) : ℕ∞ω) ≠ 0 := ((by decide : (0 : ℕ∞ω) < 2).trans_le a).ne'
  have t : Thread (decode u g p).cof (g p).v := (hs.dom (param g p) (u p)).mp h.dom
  refine ⟨h.split.of_le a, t, h.gauge.fst.of_le (le_trans (by decide) a), ?_⟩
  have r := h.eqn.trans hf
  rw [param, hs.resid (h.cd.differentiableAt b) (h.gauge.differentiableAt b) t] at r
  exact r

end Solved

lemma cut {g : V 4 → Driver} {u : V 4 → SplitSp} {D : V 3 → RawSp}
    (d : DifferentiableAt ℝ (decode u g) (tx 0 x))
    (h : ∀ᶠ y in 𝓝 x, u (tx 0 y) = (D y).toSplit) :
    cutSp (raw (decode u g)) 0 x = D x := by
  rw [cutSp, raw_spatial d, ← rawSpAt_toSplit x D]
  exact rawSpAt_congr (h.mono fun _ e => (decode_spatial ..).trans e)

structure Family (flag : Prop) (k : ℕ) (l : Filter ι) (S : VarSymSystem EParam SplitSp)
    (K : Set (V 4)) (X : V 4 → Raw) (D : ι → V 3 → RawSp) (g : ι → V 4 → Driver)
    (f u : ι → V 4 → SplitSp) : Prop where
  state : ∀ p ∈ K, StrongAt flag (k+1) l u (state X) p
  strong : ∀ p ∈ K, StrongAt flag k l (fun i => raw (decode (u i) (g i))) X p
  solved : ∀ p ∈ K, ∀ᶠ z in l ×ˢ 𝓝 p, Solved k S (g z.1) (u z.1) z.2 (f z.1 z.2)
  data : ∀ x, tx 0 x ∈ K → ∀ᶠ z in l ×ˢ 𝓝 x, u z.1 (tx 0 z.2) = (D z.1 z.2).toSplit

variable {D : ι → V 3 → RawSp}

lemma solve_family [EvolutionAPI] [VarSymAPI] (hk : 6 ≤ k)
    (hl : ∃ r : ι → ℕ, Tendsto r l atTop)
    (hs : IsReduction S) (hc : IsCompact K)
    (reg : ∀ p ∈ K, Reg k X p)
    (d : ∀ x, tx 0 x ∈ K → StrongAt flag (k+11) l D (cutSp X 0) x)
    {g : ι → V 4 → Driver} (hg : ∀ p ∈ K, StrongAt flag (k+12) l g (gauge X) p)
    {f : ι → V 4 → SplitSp} (hf : ∀ p ∈ K, StrongAt flag (k+11) l f (residual S X) p) :
    ∃ u, Family flag k l S K X D g f u := by
  have input : S.LocalInputs flag (k+1) l K 0 (param (gauge X)) (state X)
      (fun i => param (g i)) (fun i x => (D i x).toSplit) f :=
    ⟨hc, fun _ hp => (reg _ hp).dom hs, fun _ hp => (reg _ hp).cd_state,
      fun _ hp => strong_param (hg _ hp),
      fun _ hx => (d _ hx).post RawSp.toSplitCL.contDiff, hf⟩
  obtain ⟨u, a⟩ := S.local_solve (by omega) hl input
  have cg p (hp : p ∈ K) := (hg p hp).of_le (show k+1 ≤ _ by omega)
  refine ⟨u, a.conv, ?_, ?_, a.data⟩
  · intro p hp
    refine (strong_raw (((a.conv p hp).prodMk (cg p hp)).post
      (EvolutionAPI.cd_decode ∞))).congr_limit ?_
    change raw (decode (state X) (gauge X)) =ᶠ[𝓝 p] X
    rw [reference]
    exact (reg p hp).near.mono fun _ r => raw_toSplit r.diff
  · intro p hp
    filter_upwards [(a.conv p hp).reg, (cg p hp).reg, a.solves p hp]
      with z cu cg h using ⟨cu, cg, h.1, h.2⟩

/-- The new evolutions: convergence on neighborhoods, data on neighborhoods;
full equations through any safe buffer on which the trace meets the constraints. -/
structure Solution (flag : Prop) (k : ℕ) (l : Filter ι) (K : Set (V 4)) (X : V 4 → Raw)
    (D : ι → V 3 → RawSp) (Y : ι → V 4 → Raw) : Prop where
  strong : ∀ p ∈ K, StrongAt flag k l Y X p
  data : ∀ x, tx 0 x ∈ K → ∀ᶠ z in l ×ˢ 𝓝 x, cutSp (Y z.1) 0 z.2 = D z.1 z.2
  exact :
    ∃ U ∈ 𝓝ˢ K, ∀ᶠ i in l, ∀ L ⊆ U, Safe (cap (Y i)).g L →
      (∀ x, tx 0 x ∈ L → ∀ᶠ y in 𝓝 x, ExactSp (cutSp (Y i) 0) 0 y 0) →
      ∀ p ∈ L, ∀ᶠ q in 𝓝 p, Exact (Y i) 0 q 0

lemma Family.solution [DivAPI] [EvolutionAPI] [FinitePropagation]
    {g : ι → V 4 → Driver} {u : ι → V 4 → SplitSp}
    (a : Family flag k l S K X D g (fun _ _ => 0) u)
    (hk : 6 ≤ k) (hs : IsReduction S) (hc : IsCompact K) :
    Solution flag k l K X D (fun i => raw (decode (u i) (g i))) := by
  let r i := Reduced (decode (u i) (g i)) (fun p => (g i p).v)
  have hr p (hp : p ∈ K) : ∀ᶠ z in l ×ˢ 𝓝 p, r z.1 z.2 :=
    (a.solved p hp).mono fun _ h => h.reduced hk hs rfl
  refine ⟨a.strong, ?_, ?_⟩
  · intro x hx
    have t : Tendsto (fun z => (z.1, tx 0 z.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (tx 0 x)) :=
      tendsto_fst.prodMk (((continuous_const.tx continuous_id).tendsto x).comp tendsto_snd)
    filter_upwards [t.eventually (hr _ hx), (a.data x hx).eventually_snd] with z h e
      using cut (h.input.differentiableAt (by decide)) e
  · obtain ⟨U, m, b⟩ := Buffer.select (P := fun i p => ∀ᶠ q in 𝓝 p, r i q) hc
       (fun p hp => (hr p hp).eventually_snd)
    exact ⟨U, m, b.mono fun _ h _ sub s => restore s (fun p hp => h p (sub hp))⟩

lemma strong_zero [DivAPI] [EvolutionAPI] (hs : IsReduction S)
    (reg : ∀ p ∈ K, Reg k X p) (vac : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Exact X 0 q 0) :
    ∀ p ∈ K, StrongAt flag (k+11) l (fun _ _ => 0) (residual S X) p := by
  intro p hp
  apply (StrongAt.fixed (Eventually.of_forall fun _ => contDiffAt_const)).congr_limit
  filter_upwards [(reg p hp).near, vac p hp] with q r e using (r.zero hs e).symm

/-- Perturb the slice fields through a neighborhood of a compact spacetime region.
The output `Solution` provides local convergence and full vacuum on safe buffers
assuming slice constraints there. No choice of a buffer is needed as input. -/
theorem solve [DivAPI] [EvolutionAPI] [FinitePropagation] [VarSymAPI]
    (hk : 6 ≤ k) (hl : ∃ r : ι → ℕ, Tendsto r l atTop) (hc : IsCompact K)
    (reg : ∀ p ∈ K, Reg k X p)
    (vac : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Exact X 0 q 0)
    (d : ∀ x, tx 0 x ∈ K → StrongAt flag (k+11) l D (cutSp X 0) x) :
    ∃ Y, Solution flag k l K X D Y := by
  obtain ⟨S, hs⟩ := EvolutionAPI.reduction
  obtain ⟨g, hg⟩ := exists_strong_smooth (flag := flag) hl hc
    (fun _ hp => (reg _ hp).cd_gauge)
  have hf := strong_zero hs reg vac (l := l) (flag := flag)
  obtain ⟨u, a⟩ := solve_family hk hl hs hc reg d hg hf
  exact ⟨_, a.solution hk hs hc⟩

/-! ## Extension through the slice

Suppose we have a regular reference evolution, exact to the positive
side. Perturb its reduced-equation forcing by advancing it slightly.
Then this forcing is zero through a neighborhood of time zero, so we
can continue backwards. With unchanged threading, uniqueness matches
the solutions forwards.
-/

lemma strong_still {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : A → E} {a : A}
    (h : ContDiffAt ℝ k u a) :
    StrongAt False k l (fun _ => u) u a :=
  ⟨(h.eventually (by simp)).mono (fun _ => ContDiffAt.tendsCAt), False.elim⟩

variable [EvolutionAPI]

lemma Reg.cd_param (h : Reg k X p) :
    ContDiffAt ℝ (k+11 : ℕ) (param (gauge X)) p :=
  (strong_param (strong_still (l := atTop (α := ℕ)) h.cd_gauge)).cd

lemma Reg.cd_resid (h : Reg k X p) (hs : IsReduction S) :
    ContDiffAt ℝ (k+11 : ℕ) (residual S X) p := by
  have w : ((k+11 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have m := S.open_dom.mem_nhds (h.dom hs)
  have pair := h.cd_param.prodMk (h.cd_state.of_le (by exact_mod_cast (k+11).le_succ))
  have a i := (((S.smooth_A i).contDiffAt m).of_le w).comp p pair
  have f := ((S.smooth_F.contDiffAt m).of_le w).comp p pair
  have d i : ContDiffAt ℝ (k+11 : ℕ) (pd i (state X)) p :=
    h.cd_state.pd i (by rw [← Nat.cast_add_one])
  exact ((d _).sub (ContDiffAt.sum (fun i _ => (a i).clm_apply (d _)))).sub f

end

variable [EvolutionAPI] [DivAPI]

structure Side (k : ℕ) (X : V 4 → Raw) (p : V 4) : Prop extends Reg k X p where
  vac : 0 ≤ p 0 → Exact X 0 p 0

lemma solve_side [VarSymAPI] (hk : 6 ≤ k)
    (hs : IsReduction S) (hc : IsCompact K)
    (ht : ∀ p ∈ K, 0 ≤ p 0)
    (h : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Side k X q) :
    ∃ u : V 4 → SplitSp,
      (∀ p ∈ K, ∀ᶠ q in 𝓝 p, Solved k S (gauge X) u q 0) ∧
      ∀ x, tx 0 x ∈ K → ∀ᶠ y in 𝓝 x, u (tx 0 y) = state X (tx 0 y) := by
  obtain ⟨e, _, pos, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let δ (i : ℕ) : V 4 := fun _ => e i
  let l : Filter ℕ := atTop
  let J i p := p + δ i
  have st (p) : StrongAt False (k+11) l J id p := by
    have td : Tendsto δ l (𝓝 0) := tendsto_pi_nhds.mpr fun _ => t
    refine ⟨Eventually.of_forall (fun q => ?_), False.elim⟩
    simpa only [add_zero] using!
      (tendsCAt_id (x := q) (n := (k+11 : ℕ))).add (tendsCAt_const td)
  have reg p (hp : p ∈ K) := (h p hp).self_of_nhds.toReg
  obtain ⟨u, a⟩ := solve_family hk ⟨id, tendsto_id⟩ hs hc reg
    (fun _ hx => strong_still (cd_cutSp
      ((reg _ hx).cd.of_le (by exact_mod_cast (k+11).le_succ))))
    (fun p hp => strong_still (reg p hp).cd_gauge)
    (fun p hp => (st p).andThen (strong_still ((reg p hp).cd_resid hs)))
  let P i q := 0 ≤ J i q 0 → Solved k S (gauge X) (u i) q 0
  have pp p (hp : p ∈ K) : ∀ᶠ z in l ×ˢ 𝓝 p, P z.1 z.2 := by
    filter_upwards [a.solved p hp, (st p).tends.tendsto.eventually (h p hp)]
      with z s b hz
    rw [← b.toReg.zero hs (b.vac hz)]
    exact s
  obtain ⟨U, m, j⟩ := Buffer.select (P := P) hc pp
  obtain ⟨V, n, d⟩ := Buffer.select_bottom (P := fun i x => u i (tx 0 x) = state X (tx 0 x))
    hc a.data
  obtain ⟨i, r, w⟩ := (j.and d).exists
  refine ⟨u i, fun p hp => ?_, fun x hx => ?_⟩
  · have ht' : 0 < p 0 + e i := add_pos_of_nonneg_of_pos (ht p hp) (pos i)
    filter_upwards [nhds_le_nhdsSet hp m, ((continuous_apply 0).add continuous_const).tendsto p
      (le_mem_nhds ht')] with q hq hq' using r q hq hq'
  · filter_upwards [(continuous_const.tx continuous_id).tendsto x
      (nhds_le_nhdsSet hx n)] with y hy using w y hy

variable {u : V 4 → SplitSp}

lemma match_state (hs : IsReduction S)
    (h : ∀ᶠ q in 𝓝 (tx 0 x), Side k X q)
    (s : ∀ᶠ q in 𝓝 (tx 0 x), Solved k S (gauge X) u q 0)
    (d : ∀ᶠ y in 𝓝 x, state X (tx 0 y) = u (tx 0 y)) :
    ∀ᶠ q in 𝓝 (tx 0 x), 0 ≤ q 0 → state X q = u q := by
  have i := h.self_of_nhds
  let U := {q | Side k X q ∧ Solved k S (gauge X) u q 0 ∧
    state X (tx 0 (sp q)) = u (tx 0 (sp q))}
  have t : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by
    simpa only [sp_tx] using continuous_sp.tendsto (tx 0 x)
  have m : U ∈ 𝓝 (tx 0 x) := h.and (s.and (t.eventually d))
  obtain ⟨L, sub, time, dep, j⟩ := thicken (U := U) (safe_singleton (p := tx 0 x) (cap X).g rfl)
    (by rintro _ rfl; exact ⟨cd_rawmetric i.cd1, i.frame.sliced⟩) (by rintro _ rfl; exact m)
  filter_upwards [j _ rfl] with q jq ht
  refine S.unique (p := param (gauge X)) dep
    (fun _ a => (sub a).1.frame.sliced)
    (fun _ a => (sub a).1.cd_param.of_le ?_)
    (fun _ a => (sub a).1.cd_state.of_le ?_)
    (fun _ a => (sub a).2.1.cd.of_le ?_)
    (fun _ a => (sub a).1.dom hs) (fun _ a => (sub a).2.1.dom) ?_ ?_ ?_ q (jq ht)
  · exact_mod_cast (show 1 ≤ k+11 by omega)
  · exact_mod_cast (show 1 ≤ k+12 by omega)
  · exact_mod_cast (show 1 ≤ k+1 by omega)
  · intro z a
    have e : (cap X).g z = (decode (state X) (gauge X) z).metric := by rw [reference]; rfl
    rw [e]
    intro w
    exact hs.causal (param (gauge X) z) (state X z) ((sub a).1.dom hs) w
  · intro z a
    obtain ⟨side, sol, _⟩ := sub a
    exact (side.zero hs (side.vac (time z a))).trans sol.eqn.symm
  · rintro z ⟨a, b : z 0 = 0⟩
    rw [← show tx 0 (sp z) = z by rw [← b, tx_sp]]
    exact (sub a).2.2

lemma match_raw (hs : IsReduction S)
    (h : ∀ᶠ q in 𝓝 (tx 0 x), Side k X q)
    (s : ∀ᶠ q in 𝓝 (tx 0 x), Solved k S (gauge X) u q 0)
    (d : ∀ᶠ y in 𝓝 x, state X (tx 0 y) = u (tx 0 y)) :
    ∀ᶠ q in 𝓝 (tx 0 x), 0 ≤ q 0 → X q = raw (decode u (gauge X)) q := by
  let Y := raw (decode u (gauge X))
  have pos : ∀ᶠ q in 𝓝 (tx 0 x), 0 < q 0 → X q = Y q := by
    filter_upwards [h, eventually_eventually_nhds.mpr (match_state hs h s d)]
      with q side agree ht
    have e : (fun q => (X q).toSplit) =ᶠ[𝓝 q] decode u (gauge X) := by
      rw [← reference]
      filter_upwards [agree, (continuous_apply 0).tendsto q (le_mem_nhds ht)] with z a b
      exact congrArg (fun w => SplitSp.decode w _) (a b)
    have de : parts (fun q => (X q).toSplit) q = parts (decode u (gauge X)) q :=
      funext fun _ => e.pd_eq
    refine (raw_toSplit side.diff).symm.trans ?_
    unfold Y raw splitD
    rw [de, ← e.eq_of_nhds]
  filter_upwards [h, s, eventually_eventually_nhds.mpr pos] with q side sol agree ht
  have t : Tendsto (fun z : ℝ => tx z (sp q)) (𝓝[>] (q 0)) (𝓝 q) := by
    have c : Continuous (fun z => tx z (sp q)) := continuous_id.tx continuous_const
    simpa only [tx_sp] using (c.tendsto (q 0)).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (side.cd.continuousAt.tendsto.comp t)
    (sol.cd_raw.continuousAt.tendsto.comp t) ?_
  filter_upwards [t.eventually agree, self_mem_nhdsWithin] with z a hz using a (ht.trans_lt hz)

structure Good (k : ℕ) (X : V 4 → Raw) (p : V 4) : Prop where
  cd : ContDiffAt ℝ k X p
  frame : TimeFrame (X p).cof
  exact : Exact X 0 p 0

omit [EvolutionAPI] [DivAPI] in
lemma Good.congr (h : Good k X p) {Y} (e : Y =ᶠ[𝓝 p] X) : Good k Y p :=
  ⟨h.cd.congr_of_eventuallyEq e, e.eq_of_nhds.symm ▸ h.frame, h.exact.congr e⟩

def glue (X Y : V 4 → Raw) (q : V 4) :=
  if 0 ≤ q 0 then X q else Y q

variable [FinitePropagation]

lemma slice (hk : 6 ≤ k) (hs : IsReduction S)
    (h : ∀ᶠ q in 𝓝 (tx 0 x), Side k X q)
    (s : ∀ᶠ q in 𝓝 (tx 0 x), Solved k S (gauge X) u q 0)
    (d : ∀ᶠ y in 𝓝 x, state X (tx 0 y) = u (tx 0 y)) :
    ∀ᶠ q in 𝓝 (tx 0 x), Good k (glue X (raw (decode u (gauge X)))) q := by
  let Y := raw (decode u (gauge X))
  have m := match_raw hs h s d
  have t := (show Continuous (tx 0) from continuous_const.tx continuous_id).tendsto x
  have e : cutSp X 0 =ᶠ[𝓝 x] cutSp Y 0 :=
    (t.eventually m).mono fun _ a => congrArg Raw.spatial (a le_rfl)
  have hb : ∀ᶠ y in 𝓝 x, ExactSp (cutSp Y 0) 0 y 0 := by
    filter_upwards [e.eventuallyEq_nhds, t.eventually h] with y e a
    exact ((a.vac le_rfl).cut a.diff).congr e
  have r := s.mono fun _ a => a.reduced hk hs rfl
  have v : ∀ᶠ q in 𝓝 (tx 0 x), Exact Y 0 q 0 := by
    apply restore (v := fun q => (gauge X q).v) (safe_singleton _ rfl) _ _ _ rfl
    · rintro _ rfl; exact r
    · rintro y (a : tx 0 y = tx 0 x)
      have : y = x := by simpa using congrArg sp a
      exact this.symm ▸ hb
  have eg : glue X Y =ᶠ[𝓝 (tx 0 x)] Y :=
    m.mono fun q a => by unfold glue; split; exact a ‹_›; rfl
  filter_upwards [s, r, v, eg.eventuallyEq_nhds] with q a b c e
  exact Good.congr ⟨a.cd_raw, b.time, c⟩ e

public theorem makeExtend [VarSymAPI] : Extend where
  negative {k} hk {K} hc ht X reg vac := by
    have h p (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, Side k X q := by
      have loss : ((k+12 : ℕ) : ℕ∞ω) ≤ (k : ℕ∞ω) + 20 := by
        exact_mod_cast (show k+12 ≤ k+20 by omega)
      have r : Reg k X p := ⟨(reg p hp).1.of_le loss, (reg p hp).2⟩
      filter_upwards [r.near, vac p hp] with q a b using ⟨a, b⟩
    obtain ⟨S, hs⟩ := EvolutionAPI.reduction
    obtain ⟨u, s, d⟩ := solve_side hk hs hc ht h
    let Y := raw (decode u (gauge X))
    refine ⟨glue X Y, fun _ a => ite_eq_left a, fun p hp => ?_⟩
    suffices hz : ∀ᶠ q in 𝓝 p, Good k (glue X Y) q from
      hz.mono fun _ a => ⟨a.cd, a.frame, a.exact⟩
    rcases (ht p hp).eq_or_lt with z | pos
    · obtain ⟨x, rfl⟩ : ∃ x, tx 0 x = p := ⟨sp p, by rw [z, tx_sp]⟩
      exact slice hk hs (h _ hp) (s _ hp) ((d _ hp).mono fun _ => Eq.symm)
    · have t : ∀ᶠ q in 𝓝 p, 0 ≤ q 0 := (continuous_apply 0).tendsto p (le_mem_nhds pos)
      have e : glue X Y =ᶠ[𝓝 p] X := t.mono fun _ a => ite_eq_left a
      filter_upwards [t, h p hp, e.eventuallyEq_nhds] with q t a e
      exact Good.congr ⟨a.cd.of_le (by simp), a.frame, a.vac t⟩ e

end Evolve
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Quiet.Evolve.makeExtend

/-! ## Quiet stability

For a leg in prepared gauge, make the canonical conformal fields
of the old cap. On the inner bottom their trace is the canonical
ADM lift of d; replace it with the canonical lift of the new data.
This is a smooth prescription through the whole *old* aperture
(even if the new one is smaller). Hence we can perturb the fields.
The full equations need not hold through that aperture: we will
restrict to outflow-type buffers seeing the constraints.
-/

section
namespace Perturb

open _root_.Set _root_.Filter Cartan CEFE PDE Buffer
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {flag : Prop} {k : ℕ}

variable {m R : ℝ} {d : Data} {c : Cap} {K : Set (V 4)}
  {p : V 4} {x : V 3} {X : V 4 → Raw} {j : ℕ∞ω}

@[expose] public section

lemma t0 (x : V 3) : Tendsto (tx 0) (𝓝 x) (𝓝 (tx 0 x)) :=
  (continuous_const.tx continuous_id).tendsto x

/-! ### Nonvanishing tractor and raw fields -/

structure Ready (j : ℕ∞ω) (X : V 4 → Raw) (p : V 4) : Prop where
  order : 3 ≤ j
  cd : ContDiffAt ℝ j X p
  time : TimeFrame (X p).cof
  live : (X p).I ≠ 0

structure Clean (j : ℕ∞ω) (X : V 4 → Raw) (p : V 4) : Prop extends Ready j X p where
  exact : Exact X 0 p 0

def witness (x : Raw) : FrameData := (x.I, x.A)

lemma cd_witness : ContDiff ℝ ∞ witness :=
  contDiff_fst.prodMk contDiff_snd.fst

namespace Clean
variable (h : Clean j X p)
include h

lemma cd1 : ContDiffAt ℝ 1 X p := h.cd.of_le (le_trans (by decide) h.order)
lemma diff : DifferentiableAt ℝ X p := h.cd1.differentiableAt one_ne_zero

lemma par_zero : (unsplitAt X p 0).E = 0 := by rw [h.exact.eqn]; rfl

lemma frame (m : Made X c p) : FrameAt c (witness ∘ X) p where
  cd := (cd_witness.of_le (by decide)).comp_contDiffAt p
    (h.cd.of_le (le_trans (by decide) h.order))
  metric := m.metric.symm
  sliced := m.metric ▸ h.time.sliced
  Ω := m.omega.symm
  norm := h.exact.normEq
  parallel := h.par_zero

end Clean

lemma vacuum [BridgeAPI] (h : ∀ᶠ q in 𝓝 p, Clean j X q) : (cap X).Vacuum j p := by
  have a := h.self_of_nhds
  refine vacuum_of_exact a.cd a.order (h.mono fun _ => Clean.exact) a.time ?_
  filter_upwards [h.eventually_nhds] with q b
  have g := b.self_of_nhds
  exact (dense_iff g.cd1 g.time.det (b.mono fun _ => Clean.par_zero)).mpr g.live

/-! ### Canonical lift -/

structure Lift (j : ℕ∞ω) (c : Cap) (p : V 4) : Prop extends Clean j (makeVac c) p where
  made : Made (makeVac c) c p
  framed : Cartan.Framed c.g (fun z => sliceCoframe (c.g z)) 1 p

lemma omega (c : Cap) (p : V 4) : (makeVac c p).I.Ω = c.Ω p := make_Ω ..

lemma make_agree [BridgeAPI] [WeylAPI] {c' : Cap} {j'}
    (a : c.Vacuum j p) (b : c'.Vacuum j' p)
    (e : ∀ᶠ q in 𝓝 p, c.g q = c'.g q ∧ c.Ω q = c'.Ω q) :
    makeVac c =ᶠ[𝓝 p] makeVac c' := by
  have g : c.g =ᶠ[𝓝 p] c'.g := e.mono fun _ => And.left
  have o : c.Ω =ᶠ[𝓝 p] c'.Ω := e.mono fun _ => And.right
  have de := WeylAPI.congr (a.of_le bot_le) (b.of_le bot_le) g o
  filter_upwards [g.eventuallyEq_nhds, o.eventuallyEq_nhds, de] with q g o d
  exact make_congr g o d (g.fun_comp sliceCoframe) rfl

lemma make_lift [BridgeAPI] (hj : 3 ≤ j)
    (v : ∀ᶠ q in 𝓝 p, c.Vacuum (j+2) q) : Lift j c p := by
  have a := v.self_of_nhds
  have ex q (b : c.Vacuum (j+2) q) := makeVac_of_vacuum
    (b.of_le (le_trans (by decide) (add_le_add_left hj 2)))
  have cd := cd_makeVac a.cd_g a.cd_Ω (a.cd_d.of_le le_self_add) a.sliced
  obtain ⟨made, e⟩ := ex p a
  refine ⟨⟨⟨hj, cd, makeVac_timeFrame a.sliced.self_of_nhds, ?_⟩, e⟩, made,
    Cartan.Framed.slice (a.cd_g.of_le ((le_trans (by decide) hj).trans le_self_add))
      a.sliced⟩
  apply (dense_iff (cd.of_le (le_trans (by decide) hj)) e.det
    (v.mono fun q b => by rw [(ex q b).2.eqn]; rfl)).mp
  simpa only [omega] using a.dense.self_of_nhds

section
variable [InitialAPI]

lemma Lift.lam (h : Lift j c p) (i : Fin 4) : ((makeVac c p).A i).lam = 0 :=
  make_lam h.framed _ _

lemma Lift.canonical (h : Lift j c p) : CanonicalSp (makeVac c p).spatial :=
  canonical_of_cof (h.frame h.made).sliced
    (make_cof (m := fun z => sliceCoframe (c.g z)) (x := p) h.framed.det _) fun _ => h.lam _

lemma Lift.normal (h : Lift j c p) (o : c.Ω =ᶠ[𝓝 p] fun _ => 1) :
    (makeVac c p).I.Ω = 1 ∧ (makeVac c p).I.n = 0 := by
  have g : (cap (makeVac c)).Ω =ᶠ[𝓝 p] fun _ => 1 :=
    o.mono fun q e => (omega ..).trans e
  have z : parts (cap (makeVac c)).Ω p = 0 :=
    funext fun _ => g.pd_eq.trans (pd_const _)
  refine ⟨g.eq_of_nhds, ?_⟩
  rw [← normal_from_scale (Y := 0) h.diff h.time.det
      (by rw [h.par_zero]; exact fun _ => rfl),
    z, show (fun i => ((makeVac c p).A i).lam) = 0 from funext h.lam,
    smul_zero, add_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]

variable [SecondAPI]

def trace0 (c : Cap) := cutSp (makeVac c) 0

lemma selector_lift (h : ∀ᶠ q in 𝓝 (tx 0 x), Lift j c q) (o : c.Ω (tx 0 x) ≠ 0) :
    selector (trace0 c) x = Coord.sliceData c.physical 0 x := by
  have a := h.self_of_nhds
  rw [trace0, selector_cut a.diff a.exact a.time ((omega ..).trans_ne o)]
  apply Coord.sliceData_congr
  filter_upwards [h] with q b
  exact congrArg₂ (fun r : ℝ => fun g : Mat 4 4 => r⁻¹ ^ 2 • g)
    b.made.omega b.made.metric

lemma trace_adm (h : ∀ᶠ q in 𝓝 (tx 0 x), Lift j c q)
    (o : c.Ω =ᶠ[𝓝 (tx 0 x)] fun _ => 1)
    (s : Coord.sliceData c.physical 0 =ᶠ[𝓝 x] d) :
    trace0 c x = adm 0 d x ∧ (d.h x).PosDef := by
  have c₀ : Clean j (makeVac c) (tx 0 x) := h.self_of_nhds.toClean
  have near := (t0 x).eventually h
  have hi : (trace0 c x).Inside :=
    ⟨c₀.time.spacelike, ((omega ..).trans o.eq_of_nhds).trans_ne one_ne_zero⟩
  have sol : SolSp (trace0 c) 0 x :=
    ⟨cd_cutSp (c₀.cd.of_le (le_trans (by decide) c₀.order)), hi,
      near.mono fun _ a => ⟨_, a.exact.cut a.diff⟩⟩
  have e : selector (trace0 c) =ᶠ[𝓝 x] d := by
    filter_upwards [(t0 x).eventually h.eventually_nhds,
      (t0 x).eventually o, s] with y hy oy sy
    exact (selector_lift hy (oy.trans_ne one_ne_zero)).trans sy
  refine ⟨(eq_adm sol (near.mono fun _ => Lift.canonical) ?_).trans (adm_congr e 0), ?_⟩
  · filter_upwards [near, (t0 x).eventually o.eventuallyEq_nhds] with y a b using a.normal b
  · unfold Data.h
    rw [← e.eq_of_nhds]
    exact (cd_selector (k := 1) sol.cd hi).valid.self_of_nhds.pos

end

/-! ### Convergence of input trace -/

variable {ι : Type} {l : Filter ι} {f : ι → Data}

lemma strong_parts3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → V 3 → E} {f₀}
    (h : StrongAt flag (k+1) l f f₀ x) :
    StrongAt flag k l (fun i => parts3 (f i)) (parts3 f₀) x := by
  constructor
  · refine h.conv.mono fun _ c => TendsCAt.pi fun j => ?_
    exact (c.fderiv_right (m := k) (by simp)).clm_apply tendsCAt_fixed
  · exact fun s => (h.smooth s).mono fun _ d =>
      contDiffAt_pi.mpr fun _ => d.pd _ le_rfl

lemma fixed_analytic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (d : ContDiffAt ℝ ω f x) : StrongAt flag k l (fun _ => f) f x :=
  StrongAt.fixed ((d.eventually (by decide)).mono fun _ h => h.of_le (by decide))

lemma strong_adm [InitialAPI] (h : StrongAt flag (k+2) l f d x) (pos : (d.h x).PosDef) :
    StrongAt flag k l (fun i => adm 0 (f i)) (adm 0 d) x := by
  have hs : StrongAt flag (k+2) l (fun i => (f i).h) d.h x := h.post contDiff_fst
  have ks : StrongAt flag (k+2) l (fun i => (f i).k) d.k x := h.post contDiff_snd
  have s : StrongAt flag (k+1) l (fun i => admA 0 (f i)) (admA 0 d) x :=
    ((hs.of_le (k+1).le_succ).prodMk ((ks.of_le (k+1).le_succ).prodMk
      (strong_parts3 hs))).andThen (fixed_analytic (cd_admASlot pos _ _ _))
  exact ((s.of_le k.le_succ).prodMk (strong_parts3 s)).post (cd_admFromA 0)

/-- k: desired final regularity. k+60 given, k+50 on prepared leg.
    Use k+1 raw solution, hence k+13 reference makeVac. -/
structure Input (flag : Prop) (k : ℕ) (l : Filter ι) (m R : ℝ) (d : Data) (c : Cap) (K : Set (V 4))
    (f : ι → Data) (b : ι → V 3 → Prop) : Prop where
  high : 20 ≤ k
  leg : Leg (k+50 : ℕ) m R d c K
  compact : IsCompact K
  normal : Normalized m R c K
  radius : ∀ x, tx 0 x ∈ K → rad x ≤ 10 * R
  strong_inner {x : V 3} : tx 0 x ∈ K → rad x ≤ R → StrongAt flag (k+60) l f d x
  shelf {x : V 3} : rad x = R → ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = d z.2
  constraints : ∀ᶠ i in l, ∀ x, rad x ≤ R → b i x → ∀ᶠ y in 𝓝 x, (f i).VacAt y

def data (c : Cap) (R : ℝ) (f : ι → Data) (i : ι) (y : V 3) :=
  if rad y ≤ R then adm 0 (f i) y else trace0 c y

variable {b : ι → V 3 → Prop}
namespace Input

variable (h : Input flag k l m R d c K f b)
include h

variable [BridgeAPI]

lemma lift (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, Lift (k+13 : ℕ) c q :=
  (h.leg.vacuum hp).eventually_nhds.mono fun _ v =>
    make_lift (by exact_mod_cast (show 3 ≤ k+13 by omega))
      (v.mono fun _ b => b.of_le (by exact_mod_cast (show k+13+2 ≤ k+50 by omega)))

lemma reg (hp : p ∈ K) : Evolve.Reg (k+1) (makeVac c) p :=
  ⟨(h.lift hp).self_of_nhds.cd, (h.lift hp).self_of_nhds.time⟩

lemma smooth_outer [EdgeAPI] [WeylAPI]
    (hx : tx 0 x ∈ K) (r : R ≤ rad x) :
    ∀ᶠ q in 𝓝 (tx 0 x), ContDiffAt ℝ ∞ (makeVac c) q := by
  have rr := h.radius x hx
  have v := EdgeAPI.vacuum_bottom h.leg.radius (h.leg.static r) rr
  have e := make_agree (h.leg.vacuum hx).self_of_nhds v.self_of_nhds (h.normal.1 r rr)
  filter_upwards [e.eventuallyEq_nhds, v] with q e v
  exact (cd_makeVac (k := ∞) v.cd_g v.cd_Ω v.cd_d v.sliced).congr_of_eventuallyEq e

lemma trace_smooth [EdgeAPI] [WeylAPI]
    (hx : tx 0 x ∈ K) (r : R ≤ rad x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (trace0 c) y :=
  ((t0 x).eventually (h.smooth_outer hx r)).mono fun _ => cd_cutSp

variable [InitialAPI] [SecondAPI]

lemma inner (hx : tx 0 x ∈ K) (r : rad x ≤ R) :
    trace0 c =ᶠ[𝓝 x] adm 0 d ∧ (d.h x).PosDef := by
  have b := h.leg.inner hx r
  have s : Coord.sliceData c.physical 0 =ᶠ[𝓝 x] d := b.mono fun _ => And.right
  have o : c.Ω =ᶠ[𝓝 (tx 0 x)] fun _ => 1 := h.normal.2 x hx r
  refine ⟨?_, (trace_adm (h.lift hx) o s).2⟩
  filter_upwards [(t0 x).eventually (h.lift hx).eventually_nhds,
    (t0 x).eventually o.eventuallyEq_nhds, s.eventuallyEq_nhds]
    with y a b e using (trace_adm a b e).1

lemma seam (hx : tx 0 x ∈ K) (r : rad x = R) :
    ∀ᶠ z in l ×ˢ 𝓝 x, trace0 c z.2 = adm 0 (f z.1) z.2 := by
  filter_upwards [tendsto_snd.eventually (h.inner hx r.le).1,
    (h.shelf r).eventually_snd] with z e b using e.trans (adm_congr b 0).symm

lemma in_data (hx : tx 0 x ∈ K) (r : rad x ≤ R) :
    ∀ᶠ z in l ×ˢ 𝓝 x, data c R f z.1 z.2 = adm 0 (f z.1) z.2 := by
  rcases r.eq_or_lt with e | t
  · filter_upwards [h.seam hx e] with z a; unfold data; split; rfl; exact a
  · filter_upwards [tendsto_snd.eventually (continuous_rad.tendsto x (ge_mem_nhds t))]
      with z a using ite_eq_left a

lemma out_data (hx : tx 0 x ∈ K) (r : R ≤ rad x) :
    ∀ᶠ z in l ×ˢ 𝓝 x, data c R f z.1 z.2 = trace0 c z.2 := by
  rcases r.eq_or_lt with e | t
  · filter_upwards [h.seam hx e.symm] with z a; unfold data; split; exact a.symm; rfl
  · filter_upwards [tendsto_snd.eventually (continuous_rad.tendsto x (lt_mem_nhds t))]
      with z a using ite_eq_right (not_le.mpr a)

lemma strong_data [EdgeAPI] [WeylAPI] (hx : tx 0 x ∈ K) :
    StrongAt flag (k+12) l (data c R f) (trace0 c) x := by
  rcases le_total (rad x) R with r | r
  · obtain ⟨e, pos⟩ := h.inner hx r
    exact (strong_adm ((h.strong_inner hx r).of_le (by omega)) pos).congr
      ((h.in_data hx r).mono fun _ => Eq.symm) e.symm
  · exact (StrongAt.fixed (h.trace_smooth hx r)).congr
      ((h.out_data hx r).mono fun _ => Eq.symm) .rfl

end Input

/-! ### Readback and aperture -/

structure Mark (o : V 3 → ℝ) (d : Data) (D : V 3 → RawSp) (y : V 3) : Prop where
  exact : ExactSp D 0 y 0
  scale : (D y).I.Ω = o y
  read : (D y).I.Ω ≠ 0 → selector D y = d y

lemma Mark.congr {o D D'} (h : Mark o d D x) (e : D' =ᶠ[𝓝 x] D) :
    Mark o d D' x where
  exact := h.exact.congr e.symm
  scale := by rw [e.eq_of_nhds]; exact h.scale
  read := by rw [e.eq_of_nhds, selector_congr e]; exact h.read

lemma Mark.cut [InitialAPI] {o} (h : Mark o d (cutSp X 0) x)
    (c : Clean j X (tx 0 x)) :
    (cap X).Ω (tx 0 x) = o x ∧
      ((cap X).Ω (tx 0 x) ≠ 0 → Coord.sliceData (cap X).physical 0 x = d x) :=
  ⟨h.scale, fun a => (selector_cut c.diff c.exact c.time a).symm.trans (h.read a)⟩

def StaticMark (m R : ℝ) :=
  Mark ((edge m R).Ω ∘ tx 0) (Coord.sliceData (edge m R).physical 0)

structure Both (m R : ℝ) (d : Data) (D : V 3 → RawSp) (x : V 3) : Prop where
  inner : rad x ≤ R → ∀ᶠ y in 𝓝 x, Mark (fun _ => 1) d D y
  outer : R ≤ rad x → ∀ᶠ y in 𝓝 x, StaticMark m R D y

lemma Both.exact {D} (h : Both m R d D x) : ∀ᶠ y in 𝓝 x, ExactSp D 0 y 0 := by
  rcases le_total (rad x) R with r | r
  · exact (h.inner r).mono fun _ => Mark.exact
  · exact (h.outer r).mono fun _ => Mark.exact

lemma mark_leg [BridgeAPI] [InitialAPI] (a : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Clean j X q)
    (hm : 0 ≤ m) (hr : 20000 * m < R)
    (b : ∀ x, tx 0 x ∈ K → Both m R d (cutSp X 0) x) :
    Leg j m R d (cap X) K where
  vacuum hp := (a _ hp).eventually_nhds.mono fun _ => vacuum
  mass := hm
  radius := hr
  inner {x} hx r := by
    filter_upwards [(t0 x).eventually (a _ hx), (b x hx).inner r] with y c m
    obtain ⟨e, t⟩ := m.cut c
    exact ⟨e, t (e.trans_ne one_ne_zero)⟩
  outer {x} hx r := by
    filter_upwards [(t0 x).eventually (a _ hx), (b x hx).outer r] with y c m
    exact Mark.cut m c

lemma mark_adm [InitialAPI] (cd : ContDiffAt ℝ 4 d x)
    (vac : ∀ᶠ y in 𝓝 x, d.VacAt y) :
    Mark (fun _ => 1) d (adm 0 d) x := by
  have hd : DataAt 4 d x := ⟨cd, vac.mono fun _ v => v.toValidAt⟩
  refine ⟨?_, rfl, fun _ => selector_adm (hd.of_le (by decide)) 0⟩
  have z : charge 0 d x = 0 := by
    rw [charge_zero_iff hd.valid.self_of_nhds, mul_zero, Data.vacAtΛ_zero]
    exact vac.self_of_nhds
  rw [← z]
  exact exact_adm hd 0

structure Run (flag : Prop) (k : ℕ) (l : Filter ι) (m R : ℝ) (d : Data) (c : Cap) (K : Set (V 4))
    (f : ι → Data) (b : ι → V 3 → Prop) (Y : ι → V 4 → Raw) : Prop
    extends Input flag k l m R d c K f b,
      Evolve.Solution flag (k+1) l K (makeVac c) (data c R f) Y

namespace Run

variable [BridgeAPI] {Y : ι → V 4 → Raw} (h : Run flag k l m R d c K f b Y)
include h

section
variable [InitialAPI] [SecondAPI]

lemma in_cut (hx : tx 0 x ∈ K) (r : rad x ≤ R) :
    ∀ᶠ z in l ×ˢ 𝓝 x, cutSp (Y z.1) 0 z.2 = adm 0 (f z.1) z.2 := by
  filter_upwards [h.data x hx, h.in_data hx r] with _ e a using e.trans a

lemma out_cut (hx : tx 0 x ∈ K) (r : R ≤ rad x) :
    ∀ᶠ z in l ×ˢ 𝓝 x, cutSp (Y z.1) 0 z.2 = trace0 c z.2 := by
  filter_upwards [h.data x hx, h.out_data hx r] with _ e a using e.trans a

lemma bottom (hx : tx 0 x ∈ K) :
    ∀ᶠ z in l ×ˢ 𝓝 x, (cap (Y z.1)).Ω (tx 0 z.2) = c.Ω (tx 0 z.2) := by
  change ∀ᶠ z in l ×ˢ 𝓝 x, (cutSp (Y z.1) 0 z.2).I.Ω = _
  rcases le_total (rad x) R with r | r
  · filter_upwards [h.in_cut hx r, tendsto_snd.eventually (h.leg.inner hx r)]
      with z e a; rw [e, a.1]; rfl
  · filter_upwards [h.out_cut hx r] with z e; rw [e]; exact omega ..

lemma in_mark (hx : tx 0 x ∈ K) :
    ∀ᶠ z in l ×ˢ 𝓝 x, rad z.2 ≤ R → b z.1 z.2 → ∀ᶠ y in 𝓝 z.2,
      Mark (fun _ => 1) (f z.1) (cutSp (Y z.1) 0) y := by
  rcases lt_or_ge R (rad x) with t | r
  · filter_upwards [tendsto_snd.eventually (continuous_rad.tendsto x (lt_mem_nhds t))]
      with _ a w using (not_le.mpr a w).elim
  · filter_upwards [(h.in_cut hx r).eventually_snd, (h.strong_inner hx r).reg.eventually_snd,
      tendsto_fst.eventually h.constraints] with z e d v rz bz
    filter_upwards [eventually_eventually_nhds.mpr e, d, (v _ rz bz).eventually_nhds]
      with y e cd vac
    exact (mark_adm (cd.of_le (by exact_mod_cast (show 4 ≤ k+60 by omega))) vac).congr e

lemma out_mark (hx : tx 0 x ∈ K) :
    ∀ᶠ z in l ×ˢ 𝓝 x, R ≤ rad z.2 → ∀ᶠ y in 𝓝 z.2, StaticMark m R (cutSp (Y z.1) 0) y := by
  rcases lt_or_ge (rad x) R with t | r
  · filter_upwards [tendsto_snd.eventually (continuous_rad.tendsto x (gt_mem_nhds t))]
      with _ a w using (not_le.mpr a w).elim
  · have old : ∀ᶠ y in 𝓝 x, StaticMark m R (trace0 c) y := by
      filter_upwards [(t0 x).eventually (h.lift hx).eventually_nhds, h.leg.outer hx r] with y lft w
      have a := lft.self_of_nhds
      refine ⟨a.exact.cut a.diff, (omega ..).trans w.1, fun n => ?_⟩
      have o : c.Ω (tx 0 y) ≠ 0 := (omega ..).symm.trans_ne n
      exact (selector_lift lft o).trans (w.2 o)
    filter_upwards [(h.out_cut hx r).eventually_snd,
      tendsto_snd.eventually old.eventually_nhds] with z e g _
    filter_upwards [eventually_eventually_nhds.mpr e, g] with _ a b using Mark.congr b a

lemma both (hx : tx 0 x ∈ K) :
    ∀ᶠ z in l ×ˢ 𝓝 x, (rad z.2 ≤ R → b z.1 z.2) →
      Both m R (f z.1) (cutSp (Y z.1) 0) z.2 := by
  filter_upwards [h.in_mark hx, h.out_mark hx] with _ a o s using ⟨fun r => a r (s r), o⟩

end

/-! ### Convergence and recovery on buffers -/

lemma ready (jr : j = k ∨ (flag ∧ j = ∞)) (hp : p ∈ K) :
    ∀ᶠ z in l ×ˢ 𝓝 p, Ready j (Y z.1) z.2 := by
  have a := h.strong p hp
  have old := (h.lift hp).self_of_nhds
  have co : ContinuousAt Raw.cof (makeVac c p) :=
    (cd_rawcof (contDiffAt_id (n := 1))).continuousAt
  have ci : ContinuousAt Raw.I (makeVac c p) := continuousAt_id.fst
  have reg : ∀ᶠ z in l ×ˢ 𝓝 p, ContDiffAt ℝ j (Y z.1) z.2 := by
    rcases jr with rfl | ⟨s, rfl⟩
    · exact a.reg.mono fun _ d => d.of_le (by exact_mod_cast k.le_succ)
    · exact a.smooth s
  filter_upwards [reg, a.tends.tendsto.eventually (co.eventually old.time.eventually),
    a.tends.tendsto.eventually (ci.eventually_ne old.live)] with z d t i
  refine ⟨?_, d, t, i⟩
  rcases jr with rfl | ⟨_, rfl⟩
  · exact_mod_cast (le_trans (by decide : 3 ≤ 20) h.high)
  · decide

variable [InitialAPI] [SecondAPI]

lemma approx : Approx (k+1) l c K (fun i => cap (Y i)) where
  order := le_add_self
  metric hp := by
    filter_upwards [(h.strong _ hp).conv, (h.lift hp).eventually_nhds] with q t a
    rw [Nat.cast_add, Nat.cast_one] at t
    exact (t.post (cd_rawmetric contDiffAt_id)).congr
      (Eventually.of_forall fun _ => rfl) (a.mono fun _ b => b.made.metric)
  scale hp := by
    filter_upwards [(h.strong _ hp).conv] with q t
    exact ((t.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega))).post
      (cd_rawIΩ contDiffAt_id)).congr (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => omega ..)
  sliced hp := (h.ready (.inl rfl) hp).mono fun _ a => a.time.sliced
  bottom {p} hp := by
    by_cases ht : p 0 = 0
    · have a : tx 0 (sp p) ∈ K := by rwa [← ht, tx_sp]
      have t : Tendsto (fun z => (z.1, sp z.2)) (l ×ˢ 𝓝 p) (l ×ˢ 𝓝 (sp p)) :=
        tendsto_fst.prodMk ((continuous_sp.tendsto p).comp tendsto_snd)
      filter_upwards [t.eventually (h.bottom a)] with z e t
      rw [← show tx 0 (sp z.2) = z.2 by rw [← t, tx_sp]]
      exact e
    · filter_upwards [tendsto_snd.eventually
        ((continuous_apply 0).continuousAt.eventually_ne ht)] with _ a b using (a b).elim

lemma recover (jr : j = k ∨ (flag ∧ j = ∞)) :
    Recover l R K (fun i => cap (Y i)) b (fun i L =>
      Leg j m R (f i) (cap (Y i)) L ∧
      ∀ p ∈ L, ∀ᶠ q in 𝓝 p, Clean j (Y i) q) := by
  obtain ⟨U, u, t⟩ := select (P := fun i p => ∀ᶠ q in 𝓝 p, Ready j (Y i) q)
    h.compact (fun _ hp => (h.ready jr hp).eventually_snd)
  obtain ⟨V, v, g⟩ := select_bottom (P := fun i x => (rad x ≤ R → b i x) →
    Both m R (f i) (cutSp (Y i) 0) x) h.compact (fun _ hx => h.both hx)
  obtain ⟨W, w, e⟩ := h.exact
  refine ⟨_, inter_mem (inter_mem u v) w, ?_⟩
  filter_upwards [t, g, e] with i r s ex L sub safe ap
  have m x (hx : tx 0 x ∈ L) := s x (sub hx).1.2 (ap x hx)
  have a : ∀ p ∈ L, ∀ᶠ q in 𝓝 p, Clean j (Y i) q := by
    intro p hp
    filter_upwards [r p (sub hp).1.1,
      ex L (fun _ hq => (sub hq).2) safe (fun x hx => (m x hx).exact) p hp]
      with q r e using ⟨r, e⟩
  exact ⟨mark_leg a h.leg.mass h.leg.radius m, a⟩

lemma restores (jr : j = k ∨ (flag ∧ j = ∞)) :
    Restores j l m R K (fun i => cap (Y i)) f b := by
  obtain ⟨U, u, t⟩ := h.recover jr
  exact ⟨U, u, t.mono fun _ e L s a p => (e L s a p).1⟩

lemma framed : Buffer.Framed l R c K (fun i => cap (Y i)) b := by
  refine ⟨witness ∘ makeVac c, fun i => witness ∘ Y i,
    fun _ hp => (h.lift hp).mono fun _ a => a.frame a.made,
    fun _ hp => (h.strong _ hp).conv.mono (fun _ c =>
      (c.of_le bot_le).post ((cd_witness.of_le bot_le).contDiffAt)), ?_⟩
  obtain ⟨U, u, t⟩ := h.recover (.inl rfl)
  exact ⟨U, u, t.mono fun _ e L s a g p hp =>
    ((e L s a g).2 p hp).mono fun _ c => c.frame ⟨rfl, rfl, rfl⟩⟩

end Run

end

/-! ### Assembly -/

variable {f : ℕ → Data} {b : ℕ → V 3 → Prop}

lemma orders :
    (2 : ℕ∞ω) ≤ (k+50 : ℕ) ∧ ((k+50 : ℕ) : ℕ∞ω) ≤ ∞ ∧
    (((k+50 : ℕ) : ℕ∞ω) + 10 ≤ (k+60 : ℕ)) := by
  refine ⟨?_, WithTop.coe_le_coe.mpr le_top, ?_⟩
  · exact_mod_cast (show 2 ≤ k+50 by omega)
  · exact_mod_cast (show k+50+10 ≤ k+60 by omega)

variable [BridgeAPI] [InitialAPI] [SecondAPI] [EdgeAPI] [WeylAPI]
  [DivAPI] [EvolutionAPI] [FinitePropagation] [VarSymAPI]

lemma solve {K'} (hk : 20 ≤ k)
    (q : Leg (k+50 : ℕ) m R d c K') (hc : IsCompact K') (n : Normalized m R c K')
    (rad' : ∀ x, tx 0 x ∈ K' → rad x ≤ 10 * R)
    (g : ∀ x, tx 0 x ∈ K' → tx 0 x ∈ K)
    (pt : Perturbs (k+60 : ℕ) R d K f b)
    (sm : flag → SmoothInputs R K f) :
    ∃ Y, Run flag k atTop m R d c K' f b Y := by
  have h : Input flag k atTop m R d c K' f b :=
    ⟨hk, q, hc, n, rad', fun hx r =>
      ⟨pt.converges (g _ hx) r, fun s => sm s _ (g _ hx) r⟩,
      pt.shelf, pt.constraints⟩
  obtain ⟨Y, s⟩ := Evolve.solve (by omega) ⟨id, tendsto_id⟩ hc
    (fun _ => h.reg)
    (fun _ hp => (h.lift hp).mono fun _ a => a.exact)
    (fun _ => h.strong_data)
  exact ⟨Y, h, s⟩

variable [CurvatureAPI] [Recolor]

lemma past (hk : 20 ≤ k) (jr : j = k ∨ (flag ∧ j = ∞)) {v}
    (p : Past (k+60 : ℕ) m R d c K v)
    (pt : Perturbs (k+60 : ℕ) R d K f (fun _ _ => True))
    (sm : flag → SmoothInputs R K f) :
    ∀ᶠ i in atTop, ∃ c' K' v', Past j m R (f i) c' K' v' := by
  obtain ⟨a, b', w⟩ := orders (k := k)
  obtain ⟨c', K', _, q, n⟩ := Past.prepare a b' (p.of_le w)
  have g x : tx 0 x ∈ K' → tx 0 x ∈ K := fun hx => p.bottom.mpr (q.bottom.mp hx)
  obtain ⟨Y, h⟩ := solve hk q.toLeg q.compact n (fun _ => q.bottom.mp) g pt sm
  exact (Buffer.past (q.of_le a) h.approx (h.restores jr) h.framed).mono
    fun _ r => ⟨_, r⟩

variable [Eikonal.API] [ConformalAPI]

lemma future (hk : 20 ≤ k) {α a h β}
    (p : Future (k+60 : ℕ) m R d α a c K h)
    (pt : Perturbs (k+60 : ℕ) R d K f (fun i x => 0 ≤ β i x))
    (band : BandPerturbation (k+60 : ℕ) R α a β) :
    ∀ᶠ i in atTop, ∃ c' K' h', Future k m R (f i) (β i) a c' K' h' := by
  obtain ⟨a', b', w⟩ := orders (k := k)
  obtain ⟨c', K', _, q, n⟩ := Future.prepare a' b' (p.of_le w)
  have g x : tx 0 x ∈ K' → tx 0 x ∈ K := fun hx => p.bottom.mpr (q.bottom.mp hx)
  obtain ⟨Y, h⟩ := solve (flag := False) hk q.toLeg q.compact n
    (fun _ hx => (q.bottom.mp hx).1) g pt False.elim
  have bd : BandPerturbation (k+1) R α a β :=
    ⟨fun i j => (band.converges i j).mono fun _ t =>
      t.of_le (by exact_mod_cast (show k+1 ≤ k+60 by omega)),
      band.below, band.above, band.outer⟩
  have hi : (2 : ℕ∞ω) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  exact (Buffer.future hi (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)) (q.of_le a') h.approx bd
    (h.restores (.inl rfl))).mono fun _ r => ⟨_, r⟩

public theorem makeStability : Stability where
  past hk := fun p pt => past (flag := False) hk (.inl rfl) p pt False.elim
  smooth_past p pt sm := past (k := 20) le_rfl (.inr ⟨trivial, rfl⟩) p pt (fun _ => sm)
  future hk := fun p pt bd => future hk p pt bd

end Perturb
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Quiet.Perturb.makeStability

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet
