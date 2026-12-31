module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIPattern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.SteadyAt

/-!
# Parameter-family kit

We will often operate on internal families of smooth fields, depending
on a parameter from a fixed compact space (continuously with respect to
all derivatives). Here we bundle judgements of parameter dependence and
jet bounds in these families, all at single points. We want things like:

* To prove an eventual assertion throughout a compact slab, it's enough
  to test through each point. Similarly for continuous dependence.
* Formulas can be evaluated piecewise to extract estimates and continuous
  dependence simultaneously; through seams it's enough to provide local
  formulas.
* Two fields close up to a controlled error remain close after differential
  substitutions.

The "through" tests are `Around p x`. Tactic syntax:

```
around [h] with i q y h
around [h₁, h₂] using [g] with i q y h₁ h₂ g
```

In an `Around p x` goal, this passes to a single index `i` and nearby
point `(q, y)` satisfying the conclusions of all hypotheses (also
`Around p x`); the optional `using` clause additionally specializes
`Ev` hypotheses at `i`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set Function Filter Topology
open scoped ContDiff FastInstances FastInstances.Normed

variable {P : Type} [TopologicalSpace P]

/-! ## Through each point -/

section
variable {X : Type} [TopologicalSpace X]

def Around (p : Hy P) (x : Hy X) (good : Hy (P → X → Prop)) : Prop :=
  Ev (∀ᶠ z in 𝓝 (p, x), good z.1 z.2)

variable {p : Hy P} {x : Hy X} {good safe : Hy (P → X → Prop)}

namespace Around

theorem center (h : Around p x good) : Ev (good p x) :=
  Ev.mono h fun g => g.self_of_nhds

theorem through (h : Around p x good) :
    Around p x (fun q y => ∀ᶠ z in 𝓝 (q, y), good z.1 z.2) :=
  Ev.mono h fun g => g.eventually_nhds

theorem of_forall (h : ∀ [UIdx] q y, good q y) : Around p x good :=
  Ev.of_forall (Eventually.of_forall fun _ => h _ _)

theorem mp (h : Around p x good) (h' : Around p x (fun q y => good q y → safe q y)) :
    Around p x safe := by
  filter_upwards [h, h'] with _ h h' using h.mp h'

theorem mp_ev {a : Hy Prop} (ha : Ev a) (h : Around p x (fun q y => a → safe q y)) :
    Around p x safe := by
  filter_upwards [ha, h] with _ ha h using h.mono (fun _ h' => h' ha)

end Around

open Lean.Parser.Tactic in
scoped syntax &"around" " [" term,* "]" (" using " "[" term,* "]")? " with"
  (ppSpace colGt rintroPat)+ : tactic

open Lean.Parser.Tactic in
macro_rules
| `(tactic| around [$hs,*] $[using [$gs,*]]? with $ps:rintroPat*) => do
  let mut proof ← `(Around.of_forall ?_)
  for h in hs.getElems do
    proof ← `(Around.mp $h $proof)
  for g in gs.toArray.flatMap (·.getElems) do
    proof ← `(Around.mp_ev $g $proof)
  `(tactic| (refine $proof; rintro $ps:rintroPat*))

theorem Around.mono (h : Around p x good) (f : ∀ [UIdx] q y, good q y → safe q y) :
    Around p x safe := by
  around [h] with i q y h
  exact f q y h

namespace Around

theorem and (h : Around p x good) (h' : Around p x safe) :
    Around p x (fun q y => good q y ∧ safe q y) := by
  around [h, h'] with i q y h h'
  exact ⟨h, h'⟩

theorem slice (h : Around p x good) : Ev (∀ᶠ y in 𝓝 x, good p y) := by
  filter_upwards [h] with i h
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

theorem hood (h : Around p x good) :
    Around p x (fun q y => ∀ᶠ z in 𝓝 y, good q z) := by
  around [h.through] with i q y h
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

variable {Y : Type} [TopologicalSpace Y] {f : Hy (P → X → Y)}
  {post : Hy (P → Y → Prop)}

theorem comp (h : Around p (f p x) post)
    (hc : Ev (ContinuousAt (uncurry f) (p, x))) :
    Around p x (fun q y => post q (f q y)) := by
  filter_upwards [h, hc] with i h c
  exact (continuousAt_fst.prodMk_nhds c).eventually h

theorem fst {good : Hy (P → Prop)} (h : Ev (∀ᶠ q in 𝓝 p, good q)) :
    Around p x (fun q _ => good q) := by
  filter_upwards [h] with i h
  exact continuousAt_fst.tendsto.eventually h

theorem snd {good : Hy (X → Prop)} (h : Ev (∀ᶠ y in 𝓝 x, good y)) :
    Around p x (fun _ y => good y) := by
  filter_upwards [h] with i h
  exact continuousAt_snd.tendsto.eventually h

theorem fixed {good : X → Prop} {a : X} (hx : Near (𝓝 a) x)
    (h : ∀ᶠ y in 𝓝 a, good y) : Around p x (fun _ y => good y) :=
  snd (hx.ev h.eventually_nhds)

variable {s : Hy (Set X)}

theorem localize (h : Ev (∀ᶠ y in 𝓝ˢ s, ∀ q, good q y)) (hx : Ev (x ∈ s)) :
    Around p x good := by
  refine (snd (good := fun y => ∀ q, good q y) ?_).mono fun q _ g => g q
  filter_upwards [h, hx] with i h hx using h.filter_mono (nhds_le_nhdsSet hx)

end Around

theorem collect [CompactSpace P] {s : Hy (Set X)}
    (h : ∀ p : Hy P, ∀ x : Hy X, Ev (x ∈ s) → Around p x good) :
    Ev (∀ᶠ y in 𝓝ˢ s, ∀ q, good q y) := by
  have hi : Ev (∀ p x, x ∈ s → ∀ᶠ z in 𝓝 (p, x), good z.1 z.2) :=
    ev_forall.mpr fun p => ev_forall.mpr fun x => ev_imp.mpr (h p x)
  refine hi.mono fun hi => through_family fun y hy q => ?_
  rw [← nhds_prod_eq]
  exact hi q y hy

end

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Local version of `Runs`, for internal families. -/
def RunsAround (f : Hy (P → E → F)) (p : Hy P) (x : Hy E) : Prop :=
  Around p x (fun q y => TendsCAt ∞ (𝓝 q) f (f q) y)

variable {p : Hy P} {x : Hy E} {f g : Hy (P → E → F)}

namespace RunsAround
open SmoothBranching.Extensions

theorem tends (h : RunsAround f p x) :
    Ev (TendsCAt ∞ (𝓝 p) f (f p) x) :=
  (Around.center h :)

theorem cont (h : RunsAround f p x) :
    Ev (ContinuousAt (uncurry f) (p, x)) := by
  filter_upwards [h.tends] with i h
  rw [ContinuousAt, nhds_prod_eq]
  exact h.tendsto

theorem cd (h : RunsAround f p x) :
    Around p x (fun q y => ContDiffAt ℝ ∞ (f q) y) := by
  around [h] with i q y h
  exact h.contDiffAt

theorem congr (h : RunsAround f p x) (he : Around p x (fun q y => f q y = g q y)) :
    RunsAround g p x := by
  around [h, he.through, he.hood] with i q y h he he'
  exact h.congr (by rwa [← nhds_prod_eq]) he'

protected theorem fderiv (h : RunsAround f p x) :
    RunsAround (fun q => fderiv ℝ (f q)) p x := by
  around [h] with i q y h
  exact h.fderiv_right (by simp)

theorem prodMk {u : Hy (P → E → G)} (h : RunsAround f p x) (h' : RunsAround u p x) :
    RunsAround (fun q y => (f q y, u q y)) p x := by
  around [h, h'] with i q y h h'
  exact h.prodMk h'

theorem comp {u : Hy (P → F → G)}
    (hu : RunsAround u p (f p x)) (h : RunsAround f p x) :
    RunsAround (fun q y => u q (f q y)) p x := by
  around [h, Around.comp hu h.cont] with i q y h hu
  exact h.andThen hu

theorem post {u : Hy (F → G)} (h : RunsAround f p x)
    (hu : Around p x (fun q y => ContDiffAt ℝ ∞ u (f q y))) :
    RunsAround (fun q y => u (f q y)) p x := by
  around [h, hu] with i q y h hu
  exact h.post hu

theorem fixed {u : Hy (E → F)} (h : Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y)) :
    RunsAround (fun _ => u) p x := by
  around [Around.snd h] with i q y h
  exact h.tendsCAt

theorem const {c : Hy (P → F)} (h : Ev (∀ᶠ q in 𝓝 p, ContinuousAt c q)) :
    RunsAround (fun q _ => c q) p x := by
  around [Around.fst h] with i q y h
  exact tendsCAt_const h.tendsto

theorem lands (h : RunsAround f p x) {a : Hy (F → Prop)}
    (ha : Ev (∀ᶠ z in 𝓝 (f p x), a z)) :
    Around p x (fun q y => a (f q y)) := by
  filter_upwards [h.cont, ha] with i h ha using h.tendsto.eventually ha

theorem halo (h : RunsAround f p x) {z : F} (hz : Near (𝓝 z) (f p x))
    {a : F → Prop} (ha : ∀ᶠ y in 𝓝 z, a y) :
    Around p x (fun q y => a (f q y)) :=
  h.lands (hz.ev ha.eventually_nhds)

theorem change {Q : Type} [TopologicalSpace Q] {c : Hy (Q → P)} {r : Hy Q}
    (h : RunsAround f (c r) x) (hc : Ev (∀ᶠ q in 𝓝 r, ContinuousAt c q)) :
    RunsAround (fun q => f (c q)) r x := by
  filter_upwards [h, hc] with i h hc
  have ht : ContinuousAt (fun z => (c z.1, z.2)) (r, x) :=
    (hc.self_of_nhds.comp_of_eq continuousAt_fst rfl).prodMk continuousAt_snd
  filter_upwards [ht.tendsto.eventually h, continuousAt_fst.tendsto.eventually hc] with z hz g
  exact hz.reindex g.tendsto

end RunsAround

/-! ## Chain rule with an initial plateau

If derivative bounds are `T^max(m-k, 0)`, `k ≥ 1`, stable composition
costs no loss (through all finite orders). For `k=0` we need a better
outer function. We scale the induction by an offset `a`: cost through
order `m` up to `T^max(m+a-k, 0)`.
-/

namespace Partition
open ContinuousLinearMap

variable {T : Hy ℝ} {k a d c n : ℕ} {b : Budget}
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {u : Hy (E → F)} {v : Hy (E → G)}

def At (n : ℕ) (b : Budget) (k : ℕ) (T : Hy ℝ) (a : ℕ) (u : Hy (E → F)) (x : Hy E) : Prop :=
  ∀ m ≤ n, JetAt b m (T^(m+a-k)) u x

theorem At.pred (h : At (n+1) b k T a u x) :
    At n b k T a u x :=
  fun m hm => h m (by omega)

theorem At.slope (h : At (n+1) b k T a u x) :
    At n b k T (a+1) (fderiv ℝ u) x := by
  intro m hm
  rw [show m+(a+1)=m+1+a by omega]
  exact JetAt.fderiv (h (m+1) (by omega))

variable (hT : 1 ≲[b] T)
include hT

theorem inc {m n : ℕ} (hm : m ≤ n) : T^m ≲[b] T^n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa [pow_add] using (Budget.Bound.refl (b := b) (T^m)).mul (hT.pow j)

theorem At.bilinear (hu : At n b k T a u x) (hv : At n b k T d v x)
    (L : F →L[ℝ] G →L[ℝ] H) (ha : a ≤ c) (hd : d ≤ c) (hs : a+d ≤ c+k) :
    At n b k T c (fun y => L (u y) (v y)) x := by
  induction n generalizing F G H a d c with
  | zero =>
    intro m hm
    obtain rfl := Nat.eq_zero_of_le_zero hm
    refine ((hu 0 le_rfl).bilinear L (hv 0 le_rfl) (.const _)).mono ?_
    simpa only [pow_add] using inc hT (show 0+a-k+(0+d-k) ≤ 0+c-k by omega)
  | succ m ih =>
    have hz := ih hu.pred hv.pred L ha hd hs
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact hz j (by omega)
    have hg := ih (c := c+1) hu.pred hv.slope ((compL ℝ E G H).comp L)
      (by omega) (by omega) (by omega)
    have hh := ih (c := c+1) hv.pred hu.slope ((compL ℝ E F H).comp L.flip)
      (by omega) (by omega) (by omega)
    rw [show m+1+c=m+(c+1) by omega]
    refine ((hg m le_rfl).add (hh m le_rfl)).of_hasFDerivAt
      ((hz m le_rfl).val.trans (inc hT (by omega))) ?_
    filter_upwards [(hu 1 (by omega)).cd,(hv 1 (by omega)).cd] with i hu hv
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hy hv
    exact (L.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).clm_apply
      (hv.differentiableAt (by simp)).hasFDerivAt

theorem At.chain {w : Hy (F → G)} (hu : At n b k T 0 u x)
    (hw : At n b k T a w (u x))
    (h0 : k = 0 → ∀ m ≤ n, JetAt b m (T^a) w (u x)) :
    At n b k T a (fun y => w (u y)) x := by
  induction n generalizing G a with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    have hu' := hu 0 le_rfl
    simp only [zero_add, Nat.zero_sub, pow_zero] at hu'
    exact hu'.comp_left (hw 0 le_rfl) (.const _)
  | succ n ih =>
    have hz := ih hu.pred hw.pred (fun hk _ _ => h0 hk _ (by omega))
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact hz j (by omega)
    let d := if k = 0 then a else a+1
    have g0 (hk : k = 0) (m : ℕ) (hm : m ≤ n) :
        JetAt b m (T^d) (fderiv ℝ w) (u x) := by
      rw [show d = a from ite_eq_left hk]
      exact JetAt.fderiv (h0 hk (m+1) (by omega))
    have gd : At n b k T d (fderiv ℝ w) (u x) := by
      by_cases hk : k = 0
      · intro m hm
        exact (g0 hk m hm).mono (inc hT (by omega))
      · rw [show d = a+1 from ite_eq_right hk]
        exact hw.slope
    have hb := At.bilinear (c := a+1) hT (ih hu.pred gd g0) hu.slope (compL ℝ E F G)
      (by unfold d; split <;> omega) (by omega) (by unfold d; split <;> omega)

    rw [show n+1+a=n+(a+1) by omega]
    refine (hb n le_rfl).of_hasFDerivAt ((hz n le_rfl).val.trans (inc hT (by omega))) ?_
    filter_upwards [(hu 1 (by omega)).cd,(hw 1 (by omega)).cd] with i hu hw
    filter_upwards [hu.eventually (by simp),
      hu.continuousAt.tendsto.eventually (hw.eventually (by simp))] with y hy hw
    exact (hw.differentiableAt (by simp)).hasFDerivAt.comp y
      (hy.differentiableAt (by simp)).hasFDerivAt

end Partition

namespace SteadyAt

variable {T : Hy ℝ} {k : ℕ} {u : Hy (E → F)} {w : Hy (F → G)}

theorem partition_iff :
    SteadyAt k T u x ↔ ∀ n, Partition.At n .base k T 0 u x := by
  constructor
  · intro h n m _
    exact (h (m+0-k)).of_le (.of_forall (by omega))
  · intro h m
    simpa using h _ (k+m) le_rfl

theorem compose (hw : SteadyAt k T w (u x)) (hu : SteadyAt k T u x)
    (hT : 1 ≲ T) (hk : 0 < k) :
    SteadyAt k T (fun y => w (u y)) x :=
  partition_iff.mpr fun n => Partition.At.chain (Budget.bound_base.mpr hT)
    (partition_iff.mp hu n) (partition_iff.mp hw n) (fun h => (hk.ne' h).elim)

theorem andThen_all (hu : SteadyAt k T u x)
    (hT : 1 ≲ T) (hw : AllJetAt .base 1 w (u x)) :
    SteadyAt k T (fun y => w (u y)) x := by
  have hb := Budget.bound_base.mpr hT
  refine partition_iff.mpr fun n => Partition.At.chain hb (partition_iff.mp hu n) ?_ ?_
  · intro m _
    exact (hw m).mono (by simpa using hb.pow (m+0-k))
  · intro _ m _
    simpa using hw m

end SteadyAt

theorem RunsAround.of_runs {s : Hy (Set E)}
    (h : Ev (Runs f s)) (hx : Ev (x ∈ s)) : RunsAround f p x :=
  Around.localize h hx

theorem ev_runs_iff [CompactSpace P] {s : Hy (Set E)} :
    Ev (Runs f s) ↔ ∀ (p : Hy P) (x : Hy E), Ev (x ∈ s) → RunsAround f p x :=
  ⟨fun h _ _ hx => .of_runs h hx, collect⟩

/-! ## Through-point estimates -/

/-- Smoothness and derivative bounds through the given point and parameter. -/
structure Hearth (k : ℕ) (T : Hy ℝ) (f : Hy (P → E → F)) (p : Hy P) (x : Hy E) : Prop where
  high : 1 ≲ T
  runs : RunsAround f p x
  steady : SteadyAt k T (f p) x

variable {k l : ℕ} {T σ : Hy ℝ}

namespace Hearth

variable (h : Hearth k T f p x)

theorem congr (h : Hearth k T f p x) (he : Around p x (fun q y => f q y = g q y)) :
    Hearth k T g p x :=
  ⟨h.high, h.runs.congr he, h.steady.congr (he.slice.mono fun hh => EventuallyEq.symm hh)⟩

include h

theorem of_le (hl : l ≤ k) : Hearth l T f p x :=
  ⟨h.high, h.runs, h.steady.of_le hl⟩

theorem jet : JetAt .base k 1 (f p) x := h.steady.low

theorem val : ‖f p x‖ ≲ 1 := h.steady.val

theorem exists_near [ProperSpace F] : ∃ a : F, Near (𝓝 a) (f p x) := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp h.val
  refine exists_near_of_norm_le (C := C) ?_
  filter_upwards [hC] with i hC using by simpa using hC

theorem cd : Around p x (fun q y => ContDiffAt ℝ ∞ (f q) y) := h.runs.cd

theorem halo {z : F} (hz : Near (𝓝 z) (f p x))
    {a : F → Prop} (ha : ∀ᶠ y in 𝓝 z, a y) :
    Around p x (fun q y => a (f q y)) := h.runs.halo hz ha

theorem prodMk {u : Hy (P → E → G)} (hu : Hearth k T u p x) :
    Hearth k T (fun q y => (f q y, u q y)) p x :=
  ⟨h.high, h.runs.prodMk hu.runs, h.steady.prodMk hu.steady⟩

omit h

theorem low (hT : 1 ≲ T) (hr : RunsAround f p x) (hj : AllJetAt .base 1 (f p) x) :
    Hearth k T f p x :=
  ⟨hT, hr, .of_all hj hT⟩

theorem fixed (hT : 1 ≲ T) {u : E → F} {a : E}
    (hx : Near (𝓝 a) x) (hu : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ u y) :
    Hearth k T (fun _ => u) p x :=
  low hT (.fixed (hx.ev hu.eventually_nhds))
    (fun _ => .of_near (hu.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)) hx)

theorem const (hT : 1 ≲ T) {c : Hy (P → F)}
    (hc : Ev (∀ᶠ q in 𝓝 p, ContinuousAt c q)) (hv : ‖c p‖ ≲ 1) :
    Hearth k T (fun q _ => c q) p x :=
  low hT (.const hc) (fun _ => .const (Budget.bound_base.mpr hv))

theorem constant (hT : 1 ≲ T) {c : Hy F} (hc : ‖c‖ ≲ 1) :
    Hearth k T (fun _ _ => c) p x :=
  const hT (.of_forall (Eventually.of_forall fun _ => continuousAt_const)) hc

theorem zero (hT : 1 ≲ T) :
    Hearth k T (fun _ _ => (0 : F)) p x := constant hT (.const _)

protected theorem id (hT : 1 ≲ T) (hx : ‖x‖ ≲ 1) :
    Hearth k T (fun _ y => y) p x :=
  low hT (.fixed (.of_forall (Eventually.of_forall fun _ => contDiffAt_id)))
    (fun _ => .id (Budget.bound_base.mpr hx))

protected theorem fderiv (h : Hearth (k+1) T f p x) :
    Hearth k T (fun q => fderiv ℝ (f q)) p x :=
  ⟨h.high, h.runs.fderiv, h.steady.fderiv⟩

theorem comp {u : Hy (P → F → G)}
    (hu : Hearth k T u p (f p x)) (h : Hearth k T f p x) (hk : 0 < k) :
    Hearth k T (fun q y => u q (f q y)) p x :=
  ⟨h.high, hu.runs.comp h.runs, hu.steady.compose h.steady h.high hk⟩

include h

/-- Smooth differential substitution (allowing nonopen smoothness domains). -/
theorem post_of_cd {z : F} {u : F → G} (hz : Near (𝓝 z) (f p x))
    (hu : ContDiffAt ℝ ∞ u z)
    (ha : Around p x (fun q y => ContDiffAt ℝ ∞ u (f q y))) :
    Hearth k T (fun q y => u (f q y)) p x :=
  ⟨h.high, h.runs.post ha, h.steady.andThen_all h.high fun _ =>
    .of_near (hu.of_le (WithTop.coe_le_coe.mpr le_top)) hz⟩

theorem post {z : F} {u : F → G} (hz : Near (𝓝 z) (f p x))
    (hu : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y) :
    Hearth k T (fun q y => u (f q y)) p x :=
  h.post_of_cd hz hu.self_of_nhds (h.halo hz hu)

theorem post_global [ProperSpace F] {u : F → G}
    (hu : ContDiff ℝ ∞ u) : Hearth k T (fun q y => u (f q y)) p x := by
  obtain ⟨z, hz⟩ := h.exists_near
  exact h.post hz (Eventually.of_forall fun _ => hu.contDiffAt)

theorem map (L : F →L[ℝ] G) : Hearth k T (fun q y => L (f q y)) p x :=
  ⟨h.high, h.runs.post (.of_forall fun _ _ => L.contDiff.contDiffAt),
    h.steady.map L⟩

theorem add (h' : Hearth k T g p x) : Hearth k T (fun q y => f q y + g q y) p x :=
  (h.prodMk h').map (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem sub (h' : Hearth k T g p x) : Hearth k T (fun q y => f q y - g q y) p x :=
  (h.prodMk h').map (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F)

omit h

theorem change {Q : Type} [TopologicalSpace Q] {c : Hy (Q → P)} {r : Hy Q}
    (h : Hearth k T f (c r) x) (hc : Ev (∀ᶠ q in 𝓝 r, ContinuousAt c q)) :
    Hearth k T (fun q => f (c q)) r x :=
  ⟨h.high, h.runs.change hc, h.steady⟩

end Hearth

/-! ## Paired estimates -/

structure Temper (k l : ℕ) (T σ : Hy ℝ) : Prop where
  high : 1 ≲ T
  tiny : σ ≺ 1
  le : l ≤ k

/-- Two fields belong to `Hearth` through order `k`; furthermore through order `l`
they are close at rate `σ`. -/
structure Paired (k l : ℕ) (T σ : Hy ℝ) (f g : Hy (P → E → F)) (p : Hy P) (x : Hy E)
    : Prop extends Temper k l T σ where
  left : Hearth k T f p x
  right : Hearth k T g p x
  diff : JetAt .base l σ (fun y => f p y - g p y) x

theorem Temper.of_le (h : Temper k l T σ) {k' l'} (hkl : l' ≤ k') : Temper k' l' T σ :=
  ⟨h.high, h.tiny, hkl⟩

namespace Paired

variable {f' g' : Hy (P → E → F)} (h : Paired k l T σ f g p x)

theorem refl (ht : Temper k l T σ) (hf : Hearth k T f p x) :
    Paired k l T σ f f p x :=
  ⟨ht, hf, hf, by simp only [sub_self]; exact .zero⟩

include h

theorem symm : Paired k l T σ g f p x :=
  ⟨h.toTemper, h.right, h.left, by simpa only [neg_sub] using h.diff.neg⟩

theorem trans (h' : Paired k l T σ g g' p x) : Paired k l T σ f g' p x :=
  ⟨h.toTemper, h.left, h'.right, by simpa only [sub_add_sub_cancel] using h.diff.add h'.diff⟩

theorem of_le {k' l'} (hk : k' ≤ k) (hl : l' ≤ l) (hkl : l' ≤ k') :
    Paired k' l' T σ f g p x :=
  ⟨h.toTemper.of_le hkl, h.left.of_le hk, h.right.of_le hk, h.diff.of_le (.of_forall hl)⟩

theorem rate {a : Hy ℝ} (ha : a ≺ 1) (hle : σ ≲ a) :
    Paired k l T a f g p x :=
  ⟨⟨h.high, ha, h.le⟩, h.left, h.right, h.diff.mono (Budget.bound_base.mpr hle)⟩

theorem pair : PairAt .base l σ (f p) (g p) x x :=
  .mk_same (h.left.of_le h.le).jet (h.right.of_le h.le).jet h.diff

theorem val : ‖f p x - g p x‖ ≲ σ := Budget.bound_base.mp h.diff.val

theorem near {z : F} (hz : Near (𝓝 z) (f p x)) : Near (𝓝 z) (g p x) :=
  hz.trans_dist (near_zero_iff.mpr (by simpa [dist_eq_norm] using h.val.trans_strict h.tiny))

theorem small : jnorm l (f p - g p) x ≺ 1 :=
  (Budget.bound_base.mp h.diff.bound).trans_strict h.tiny

theorem congr (hf : Around p x (fun q y => f q y = f' q y))
    (hg : Around p x (fun q y => g q y = g' q y)) :
    Paired k l T σ f' g' p x :=
  ⟨h.toTemper, h.left.congr hf, h.right.congr hg, h.diff.congr
    (((hf.and hg).mono fun _ _ h => congrArg₂ (· - ·) h.1.symm h.2.symm).slice)⟩

theorem congr_left (hf : Around p x (fun q y => f q y = f' q y)) :
    Paired k l T σ f' g p x :=
  h.congr hf (.of_forall fun _ _ => rfl)

theorem congr_right (hg : Around p x (fun q y => g q y = g' q y)) :
    Paired k l T σ f g' p x :=
  h.congr (.of_forall fun _ _ => rfl) hg

theorem prodMk {u v : Hy (P → E → G)} (hu : Paired k l T σ u v p x) :
    Paired k l T σ (fun q y => (f q y, u q y)) (fun q y => (g q y, v q y)) p x :=
  ⟨h.toTemper, h.left.prodMk hu.left, h.right.prodMk hu.right, h.diff.prodMk hu.diff⟩

theorem post_of_cd {z : F} {u : F → G} (hz : Near (𝓝 z) (g p x))
    (hu : ContDiffAt ℝ ∞ u z)
    (ha : Around p x (fun q y => ContDiffAt ℝ ∞ u (f q y)))
    (hb : Around p x (fun q y => ContDiffAt ℝ ∞ u (g q y))) :
    Paired k l T σ (fun q y => u (f q y)) (fun q y => u (g q y)) p x := by
  have hz' := h.symm.near hz
  exact ⟨h.toTemper, h.left.post_of_cd hz' hu ha, h.right.post_of_cd hz hu hb,
    ((PairAt.of_near (hu.of_le (WithTop.coe_le_coe.mpr le_top))
      hz' hz h.pair.val).comp h.pair).sub_jet⟩

theorem post {z : F} {u : F → G} (hz : Near (𝓝 z) (g p x))
    (hu : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y) :
    Paired k l T σ (fun q y => u (f q y)) (fun q y => u (g q y)) p x :=
  h.post_of_cd hz hu.self_of_nhds (h.left.halo (h.symm.near hz) hu) (h.right.halo hz hu)

theorem post_global [ProperSpace F] {u : F → G} (hu : ContDiff ℝ ∞ u) :
    Paired k l T σ (fun q y => u (f q y)) (fun q y => u (g q y)) p x := by
  obtain ⟨_, hz⟩ := h.right.exists_near
  exact h.post hz (Eventually.of_forall fun _ => hu.contDiffAt)

theorem map (L : F →L[ℝ] G) :
    Paired k l T σ (fun q y => L (f q y)) (fun q y => L (g q y)) p x :=
  ⟨h.toTemper, h.left.map L, h.right.map L, (h.pair.map L).sub_jet⟩

theorem add (h' : Paired k l T σ f' g' p x) :
    Paired k l T σ (fun q y => f q y + f' q y) (fun q y => g q y + g' q y) p x :=
  (h.prodMk h').map (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem sub (h' : Paired k l T σ f' g' p x) :
    Paired k l T σ (fun q y => f q y - f' q y) (fun q y => g q y - g' q y) p x :=
  (h.prodMk h').map (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F)

omit h

protected theorem fderiv (h : Paired (k+1) (l+1) T σ f g p x) :
    Paired k l T σ (fun q => fderiv ℝ (f q)) (fun q => fderiv ℝ (g q)) p x :=
  ⟨h.toTemper.of_le (Nat.le_of_succ_le_succ h.le), h.left.fderiv, h.right.fderiv,
    h.pair.fderiv.sub_jet⟩

theorem comp {u v : Hy (P → F → G)}
    (hu : Paired k l T σ u v p (f p x)) (hf : Hearth k T f p x) (hk : 0 < k) :
    Paired k l T σ (fun q y => u q (f q y)) (fun q y => v q (f q y)) p x :=
  ⟨hu.toTemper, hu.left.comp hf hk, hu.right.comp hf hk,
    (hu.pair.comp (.refl ((hf.of_le hu.le).jet))).sub_jet⟩

theorem change {Q : Type} [TopologicalSpace Q] {c : Hy (Q → P)} {r : Hy Q}
    (h : Paired k l T σ f g (c r) x) (hc : Ev (∀ᶠ q in 𝓝 r, ContinuousAt c q)) :
    Paired k l T σ (fun q => f (c q)) (fun q => g (c q)) r x :=
  ⟨h.toTemper, h.left.change hc, h.right.change hc, h.diff⟩

end Paired

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
