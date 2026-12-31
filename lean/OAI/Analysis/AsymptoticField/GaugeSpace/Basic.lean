module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.NormEstimates.Absorption

/-!
# Ultrametric gauges

A tiny wrapper for bookkeeping estimates. A gauge on a group consists
of "balls of log radius `r`" (`r : ℝ`) at zero, additive subgroups
increasing in `r`. We don't require these to define an honest norm;
in particular

* some nonzero elements may belong to every ball;
* many elements may belong to no ball;
* a minimal `r` needn't be attained.

This simplifies the use of regularity conditions in estimates on
functions. Think of a gauge on ALL functions, testing regularity, bounds,
linear constraints etc on some subset. `Separated` won't hold unless
behavior outside that subset is also pinned down, but one can still use
`Complete` for existence while checking the appropriate extensionality
manually for uniqueness.

## API

`g.B x r` means norm ≤ exp r. Dot lemmas on proofs of these estimates:

* `.mono h` increasing radius
* `.add`, `.neg`, `.sub` (same radius)
* `.symm`, `.trans` for differences.

Also `g.zero`, `g.refl`, `g.sum_bound`.

For existence, see `Complete.solve`.
For bootstrapping an estimate, `B.improve`. For gauges equivalent
to an ambient ultrametric norm, `NormLike`. For a bound from gauge
`g` to gauge `h` at given cost in log radius: `g.Cost h f p`.

See below for constructions; membership is transparent up to defeq.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public section

noncomputable section

namespace GaugeSpace

open Filter Topology

/-- Ultrametric ball gauge. `g.B x r` means that `x` is in the ball
of **log radius** `r`. -/
structure Gauge (X : Type*) [AddCommGroup X] where
  B : X → ℝ → Prop
  zero : ∀ {r}, B 0 r
  add : ∀ {x y r}, B x r → B y r → B (x + y) r
  neg : ∀ {x r}, B x r → B (-x) r
  mono : ∀ {x r s}, B x r → r ≤ s → B x s

namespace Gauge

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

section

variable (g : Gauge X) {x y z : X} {r s : ℝ}

def ball (r : ℝ) : AddSubgroup X where
  carrier := {x | g.B x r}
  zero_mem' := g.zero
  add_mem' := g.add
  neg_mem' := g.neg

theorem refl : g.B (x - x) r := by rw [sub_self]; exact g.zero

theorem sum_bound {ι : Type*} {f : ι → X} {t : Finset ι} (hf : ∀ i ∈ t, g.B (f i) r) :
    g.B (∑ i ∈ t, f i) r :=
  (g.ball r).sum_mem hf

variable {g}

theorem B.add : g.B x r → g.B y r → g.B (x + y) r := g.add

theorem B.mono : g.B x r → r ≤ s → g.B x s := g.mono

theorem B.neg : g.B x r → g.B (-x) r := g.neg

theorem B.sub (hx : g.B x r) (hy : g.B y r) : g.B (x - y) r :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem B.of_sub (h : g.B (x - y) r) (hy : g.B y r) : g.B x r :=
  sub_add_cancel x y ▸ h.add hy

theorem B.symm (h : g.B (x - y) r) : g.B (y - x) r :=
  neg_sub x y ▸ h.neg

theorem B.trans (h : g.B (x - y) r) (h' : g.B (y - z) r) : g.B (x - z) r :=
  sub_add_sub_cancel x y z ▸ h.add h'

end

/-- Bound with a fixed log-radius cost. -/
def Cost (g : Gauge X) (h : Gauge Y) (f : X → Y) (p : ℝ) : Prop :=
  ∀ ⦃x r⦄, g.B x r → h.B (f x) (r + p)

theorem Cost.mono {g : Gauge X} {h : Gauge Y} {p q f}
    (hf : g.Cost h f p) (hpq : p ≤ q) : g.Cost h f q :=
  fun _ _ hx => (hf hx).mono (by gcongr)

/-! ## Constructions -/

/-- Gauge obtained by multiplying the weights by exp(-s), i.e.
measuring the input at log radius `r + s`. -/
def shift (g : Gauge X) (s : ℝ) : Gauge X where
  B x r := g.B x (r + s)
  zero := g.zero
  add := g.add
  neg := g.neg
  mono hx h := hx.mono (by gcongr)

/-- Max-product. -/
def prod (g : Gauge X) (h : Gauge Y) : Gauge (X × Y) where
  B z r := g.B z.1 r ∧ h.B z.2 r
  zero := ⟨g.zero, h.zero⟩
  add hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  neg hx := ⟨hx.1.neg, hx.2.neg⟩
  mono hx h' := ⟨hx.1.mono h', hx.2.mono h'⟩

variable {ι : Type*} {Z : ι → Type*} [∀ i, AddCommGroup (Z i)]

/-- Sup-product. -/
def pi (g : ∀ i, Gauge (Z i)) : Gauge (∀ i, Z i) where
  B x r := ∀ i, (g i).B (x i) r
  zero i := (g i).zero
  add hx hy i := (hx i).add (hy i)
  neg hx i := (hx i).neg
  mono hx h i := (hx i).mono h

/-- Ignore budget: the constraint is membership in a subgroup. -/
def subgroup (S : AddSubgroup X) : Gauge X where
  B x _ := x ∈ S
  zero := S.zero_mem
  add := S.add_mem
  neg := S.neg_mem
  mono hx _ := hx

/-- Gauge pulled back by an additive map. -/
def pullback (g : Gauge Y) (f : X →+ Y) : Gauge X where
  B x r := g.B (f x) r
  zero := by rw [map_zero]; exact g.zero
  add hx hy := by rw [map_add]; exact hx.add hy
  neg hx := by rw [map_neg]; exact hx.neg
  mono := g.mono

/-- Require both gauges' estimates. -/
def inf (g h : Gauge X) : Gauge X where
  B x r := g.B x r ∧ h.B x r
  __ := (g.prod h).pullback <| (AddMonoidHom.id X).prod (AddMonoidHom.id X)

/-- Canonical gauge of an ultrametric seminormed group. -/
def norm (X : Type*) [SeminormedAddCommGroup X] [IsUltrametricDist X] : Gauge X where
  B x r := ‖x‖ ≤ Real.exp r
  zero := by rw [norm_zero]; exact (Real.exp_pos _).le
  add hx hy := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  neg hx := by rw [norm_neg]; exact hx
  mono hx h := hx.trans (Real.exp_le_exp.mpr h)

theorem norm_B {T : Type*} [SeminormedAddCommGroup T] [IsUltrametricDist T]
    {x : T} {r : ℝ} : (norm T).B x r ↔ ‖x‖ ≤ Real.exp r := Iff.rfl

/-! ## Separation and completeness -/

/-- Completeness for sequences whose steps lie in shrinking balls.
No compatibility with the topology (if any) is required. -/
def Complete (g : Gauge X) : Prop :=
  ∀ ⦃r : ℕ → ℝ⦄, Antitone r → Tendsto r atTop atBot →
  ∀ ⦃x : ℕ → X⦄, (∀ n, g.B (x (n + 1) - x n) (r n)) →
  ∃ y, ∀ n, g.B (y - x n) (r n)

/-- Only zero has arbitrarily small norm. -/
def Separated (g : Gauge X) : Prop :=
  ∀ ⦃x⦄, (∀ r, g.B x r) → x = 0

variable {g : Gauge X}

theorem chain {x : ℕ → X} {r : ℕ → ℝ} (hr : Antitone r)
    (hx : ∀ n, g.B (x (n + 1) - x n) (r n)) {m n : ℕ} (hmn : m ≤ n) :
    g.B (x n - x m) (r m) := by
  induction n, hmn using Nat.le_induction with
  | base => exact g.refl
  | succ n h ih => exact ((hx n).mono (hr h)).trans ih

section

variable {T : Type*} [SeminormedAddCommGroup T] [CompleteSpace T] {u : Gauge T}
    (hc : ∀ r, IsClosed {x | u.B x r})
    (hb : ∃ C : ℝ, ∀ ⦃r x⦄, u.B x r → ‖x‖ ≤ Real.exp (r + C))

include hc hb

theorem series_of_closed_bounded {r : ℕ → ℝ} (hr : Antitone r)
    (hr' : Tendsto r atTop atBot) {f : ℕ → T}
    (hf : ∀ n, u.B (f (n + 1) - f n) (r n)) :
    ∃ y, Tendsto f atTop (𝓝 y) ∧ ∀ n, u.B (y - f n) (r n) := by
  obtain ⟨C, hC⟩ := hb
  have shrink := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ C hr')
  have hy := (AsymptoticField.limit_of_le shrink (u := f) fun _ _ h => hC (chain hr hf h)).1
  exact ⟨_, hy, fun n => (hc _).mem_of_tendsto (hy.sub tendsto_const_nhds)
    ((eventually_ge_atTop n).mono fun _ hm => chain hr hf hm)⟩

theorem complete_of_closed_bounded : u.Complete := by
  intro _ hr hr' _ hf
  obtain ⟨y, -, hy⟩ := series_of_closed_bounded hc hb hr hr' hf
  exact ⟨y, hy⟩

end

theorem separated_norm (T : Type*) [NormedAddCommGroup T] [IsUltrametricDist T] :
    (norm T).Separated := by
  intro x hx
  exact norm_le_zero_iff.mp (ge_of_tendsto Real.tendsto_exp_atBot
    (.of_forall fun r => norm_B.mp (hx r)))

theorem Complete.shift (hg : g.Complete) (s : ℝ) : (g.shift s).Complete := by
  intro r hr hr' x hx
  have h : Antitone (fun n => r n + s) := fun _ _ h => by dsimp; gcongr; exact hr h
  exact hg h (tendsto_atBot_add_const_right _ _ hr') hx

theorem Separated.shift (hg : g.Separated) (s : ℝ) : (g.shift s).Separated := by
  intro x hx
  refine hg fun r => ?_
  simpa only [Gauge.shift, sub_add_cancel] using hx (r - s)

theorem Complete.prod {h : Gauge Y} (hg : g.Complete) (hh : h.Complete) :
    (g.prod h).Complete := by
  intro r hr hr' z hz
  obtain ⟨x, hx⟩ := hg hr hr' (x := fun n => (z n).1) (fun n => (hz n).1)
  obtain ⟨y, hy⟩ := hh hr hr' (x := fun n => (z n).2) (fun n => (hz n).2)
  exact ⟨(x, y), fun n => ⟨hx n, hy n⟩⟩

theorem Separated.prod {h : Gauge Y} (hg : g.Separated) (hh : h.Separated) :
    (g.prod h).Separated :=
  fun _ hz => Prod.ext (hg fun r => (hz r).1) (hh fun r => (hz r).2)

theorem complete_pi {g : ∀ i, Gauge (Z i)} (hg : ∀ i, (g i).Complete) :
    (pi g).Complete := by
  intro r hr hr' z hz
  choose x hx using fun i => hg i hr hr' (x := fun n => z n i) (fun n => hz n i)
  exact ⟨x, fun n i => hx i n⟩

theorem separated_pi {g : ∀ i, Gauge (Z i)} (hg : ∀ i, (g i).Separated) :
    (pi g).Separated :=
  fun _ hz => funext fun i => hg i fun r => hz r i

/-! ## Fixed point lemmas -/

/-- Correction iteration for a residual `f`. The residual map can
have a large Lipschitz constant (`exp C`). The gauge on residuals
needn't be complete or separated; use the conclusion with a separation
lemma to get an exact solution. -/
theorem Complete.solve (hg : g.Complete) {h : Gauge Y} {a : X} {R δ C : ℝ}
    (hδ : 0 < δ) {f : X → Y} (ha : h.B (f a) R)
    (lip : ∀ ⦃r x y⦄, r ≤ R → g.B (x - a) R → g.B (y - x) r →
      h.B (f y - f x) (r + C))
    (step : ∀ ⦃r x⦄, r ≤ R → g.B (x - a) R → h.B (f x) r →
      ∃ y, g.B (y - x) r ∧ h.B (f y) (r - δ)) :
    ∃ z, g.B (z - a) R ∧ ∀ s, h.B (f z) s := by
  -- Radii decreasing in steps of δ.
  let r (n : ℕ) := R - n * δ
  have r0 : r 0 = R := by simp [r]
  have hr : Antitone r := by intro m n h; dsimp [r]; gcongr
  have hr' : Tendsto r atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hδ))
  have hrR (n) : r n ≤ R := (hr (Nat.zero_le n)).trans_eq r0
  -- Iterate corrections; A n asserts we remain in the ball and reach precision r n.
  let A n := {x // g.B (x - a) R ∧ h.B (f x) (r n)}
  have next (n) (x : A n) : ∃ y : A (n + 1), g.B (y.val - x.val) (r n) := by
    obtain ⟨y, h, h'⟩ := step (hrR n) x.prop.1 x.prop.2
    refine ⟨⟨y, (h.mono (hrR n)).trans x.prop.1, ?_⟩, h⟩
    simpa only [r, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub] using h'
  choose move hm using next
  let x : ∀ n, A n := Nat.rec ⟨a, g.refl, r0.symm ▸ ha⟩ move
  -- Pass to a limit; control residual by lip, to any desired precision.
  obtain ⟨z, hz⟩ := hg hr hr' (x := fun n => (x n).val) (fun n => hm n (x n))
  refine ⟨z, r0 ▸ hz 0, fun s => ?_⟩
  obtain ⟨n, hn⟩ := (hr'.eventually (eventually_le_atBot (min s (s - C)))).exists
  obtain ⟨res, fee⟩ := le_min_iff.mp hn
  obtain ⟨hx, hfx⟩ := (x n).prop
  exact ((lip (hrR n) hx (hz n)).mono (le_sub_iff_add_le.mp fee)).of_sub (hfx.mono res)

/-- A priori estimate by absorption: descend the bound to a desired
radius when larger bounds improve by a fixed amount. -/
theorem B.improve {x : X} {R S δ : ℝ} (hx : g.B x R)
    (hδ : 0 < δ)
    (step : ∀ ⦃r⦄, S < r → r ≤ R → g.B x r → g.B x (max S (r - δ))) :
    g.B x S := by
  by_contra h
  have low {r} (hr : g.B x r) : S < r := lt_of_not_ge fun q => h (hr.mono q)
  obtain ⟨r, ⟨hr, hrR⟩, near⟩ := exists_near_min (P := fun r => g.B x r ∧ r ≤ R)
    hδ ⟨R, hx, le_rfl⟩ (fun _ hr => (low hr.1).le)
  have v := step (low hr) hrR hr
  rcases max_choice S (r - δ) with q | q <;> rw [q] at v
  · exact h v
  · exact (near _ ⟨v, (sub_le_self _ hδ.le).trans hrR⟩).ne' (sub_add_cancel _ _)

/-! ## Full gauges and comparison to the norm -/

/-- Every element fits inside some ball. -/
def Full (g : Gauge X) : Prop :=
  ∀ x, ∃ p, g.B x p

theorem Full.prod {g : Gauge X} {h : Gauge Y} (hg : g.Full) (hh : h.Full) :
    (g.prod h).Full := by
  intro z
  obtain ⟨p, hp⟩ := hg z.1
  obtain ⟨q, hq⟩ := hh z.2
  exact ⟨max p q, hp.mono (le_max_left ..), hq.mono (le_max_right ..)⟩

theorem full_pi [Finite ι]
    {g : ∀ i, Gauge (Z i)} (hg : ∀ i, (g i).Full) : (pi g).Full := by
  intro x
  choose p hp using fun i => hg i (x i)
  obtain ⟨q, hq⟩ := (Set.finite_range p).bddAbove
  exact ⟨q, fun i => (hp i).mono (hq ⟨i, rfl⟩)⟩

/-- Proof of vanishing by strict gain. -/
theorem Full.absorb (hf : g.Full)
    (hs : g.Separated) {x} {δ} (hd : 0 < δ)
    (h : ∀ ⦃r⦄, g.B x r → g.B x (r - δ)) : x = 0 := by
  obtain ⟨_, hx⟩ := hf x
  exact hs fun _ => hx.improve hd fun _ _ _ hy => (h hy).mono (le_max_right ..)

section

variable {A : Type*} [NormedAddCommGroup A] [IsUltrametricDist A]

/-- Equivalent to the default norm gauge up to constant costs. -/
def NormLike (g : Gauge A) : Prop :=
  ∃ C, (norm A).Cost g id C ∧ g.Cost (norm A) id C

theorem full_norm (A : Type*) [NormedAddCommGroup A] [IsUltrametricDist A] :
    (norm A).Full :=
  fun x => ⟨‖x‖, norm_B.mpr ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩

namespace NormLike

variable {g : Gauge A} (hg : g.NormLike)
include hg

theorem full : g.Full := by
  intro x
  obtain ⟨C, h, -⟩ := hg
  obtain ⟨p, hp⟩ := full_norm A x
  exact ⟨_, h hp⟩

theorem tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → A} {a : A} :
    Tendsto f l (𝓝 a) ↔ ∀ r, ∀ᶠ i in l, g.B (f i - a) r := by
  obtain ⟨C, h, h'⟩ := hg
  rw [Metric.tendsto_nhds]
  simp only [dist_eq_norm]
  constructor
  · intro hf r
    refine (hf _ (Real.exp_pos (r - C))).mono fun i hi => ?_
    exact (h (norm_B.mpr hi.le)).mono (sub_add_cancel _ _).le
  · intro hf ε hε
    obtain ⟨p, hp⟩ := (Real.tendsto_exp_atBot.eventually (gt_mem_nhds hε)).exists
    refine (hf (p - C)).mono fun i hi => lt_of_le_of_lt ?_ hp
    exact norm_B.mp ((h' hi).mono (sub_add_cancel _ _).le)

theorem separated : g.Separated := by
  obtain ⟨C, -, h⟩ := hg
  intro x hx
  exact separated_norm A fun r => (h (hx (r - C))).mono (sub_add_cancel _ _).le

theorem isClosed (r) : IsClosed {x | g.B x r} := by
  refine isClosed_iff_frequently.mpr fun x hx => ?_
  have ht : Tendsto id (𝓝 x) (𝓝 x) := tendsto_id
  obtain ⟨y, hy, hyx⟩ := (hx.and_eventually (hg.tendsto_iff.mp ht r)).exists
  exact hyx.symm.of_sub hy

theorem continuous {F : Type*} [FunLike F A A] [AddMonoidHomClass F A A]
    {f : F} {p} (hf : g.Cost g f p) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun a => hg.tendsto_iff.mpr fun r => ?_
  refine (hg.tendsto_iff.mp (tendsto_id (x := 𝓝 a)) (r - p)).mono fun x hx => ?_
  rw [← map_sub]
  exact (hf hx).mono (sub_add_cancel _ _).le

variable [CompleteSpace A]

theorem summable_decay {ι : Type*} {f : ι → A} {k : ι → ℕ} {s r : ℝ} (hs : s < 0)
    (hk : Tendsto k cofinite atTop) (hf : ∀ i, g.B (f i) (r + k i * s)) : Summable f := by
  have ht : Tendsto (fun n : ℕ => r + n * s) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hs)
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine hg.tendsto_iff.mpr fun t => ?_
  refine ((ht.comp hk).eventually (eventually_le_atBot t)).mono fun i hi => ?_
  rw [sub_zero]
  exact (hf i).mono hi

theorem summable_decay_nat {f : ℕ → A} {s r : ℝ} (hs : s < 0)
    (hf : ∀ n, g.B (f n) (r + n * s)) : Summable f :=
  hg.summable_decay (k := id) hs (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id) hf

theorem complete : g.Complete := by
  refine complete_of_closed_bounded hg.isClosed ?_
  obtain ⟨C, -, h⟩ := hg
  exact ⟨C, fun _ _ hx => norm_B.mp (h hx)⟩

end NormLike

end

end Gauge
end GaugeSpace

end

end

end OAI.Analysis.AsymptoticField
