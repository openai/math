module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.PinnedWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirror -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondRobustBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Localization -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.JetPds

-- internal

/-!
# Short reaches [V M2]

* `solve`: classical test waves, with `source` tracing activity
* `move`: interpreting as free propagation if the support trace stays off axis
* `Stem`, `sprout`: start such a wave from dual activity
* `extend`: from dual activity can thus reach further activity,
  even at precise short times
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Short

set_option autoImplicit false

@[expose] public section
noncomputable section

open StableAttractors.Extensions

open Focus Aug Set _root_.Filter Topology Cyl
open Metric Scale HScale

variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} {D : Shade j K p} [c.Ready]

open scoped Accelerate FastAdditive

variable (g : World v K p)

/-! ## Classical test waves -/

omit [c.Ready] in
/-- The decoded high state has many derivatives. -/
lemma data {y : ℋ (State c)} (hy : Test K (workHi c) y) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (∀ z, Wave.JetBound (c.r+1000) y.decode.pair z M) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := Torus.cBd_syn_of_bd 3 (c.r+1000) (s := (workHi c : ℝ)-1)
    (by unfold workHi; push_cast; linarith only)
  let n := c.r+1000
  refine ⟨(↑(3 : ℕ) : ℝ)^n * (C * y.norm (workHi c)),
    .mul (K.const_bd _).modt (.mul (K.const_bd _).modt hy.norm), ?_⟩
  evt [hy.has] with hy
  have hyw := hy.bd.snd
  have pos := mul_nonneg hC.le hyw.nonneg
  have h : CBd n y.decode.pair (C * y.norm (workHi c)) :=
    (CBd.prod (f := fun x => (y.decode.pair x).1) (g := fun x => (y.decode.pair x).2)
      (CBd.pi_iff.mpr ⟨pos, fun i => H ((hyw.y1 i).lower (by linarith only))⟩)
      (CBd.pi_iff.mpr ⟨pos, fun i => H (hyw.y2 i)⟩)).mono (max_le le_rfl le_rfl)
  exact fun z => .of_pds (by decide) (h.cAt z) (fun i hi => h.bound i hi z)

/-- Classical test wave on a slab. -/
structure TestWave (j : Job c) (p : ℋ (Play c)) (s t : ℋ ℝ) (u : ℋ Field) : Prop where
  reg : Ev (COn c.W u univ)
  eqn : Ev (EqOn (forward p.alignedEqn u) 0 (j.base.slab (Icc s t)))

def val (u : Field) (x : X 4) := (u x, pd 0 u x)

abbrev Matches (j : Job c) (u : ℋ Field) (s : ℋ ℝ) (y : ℋ (State c)) : Prop :=
  Ev (Snap.Agree (j.base.slice s) (.fromPair 0 u s) y.decode)

include g in
/-- Any high test data with zero slots launch such a wave. -/
lemma solve (s t : ℋ ℝ) {y : ℋ (State c)} (hy : Test K (workHi c) y)
    (hz : Ev (y.slots = 0)) :
    ∃ u, TestWave j p s t u ∧ Matches j u s y := /-impl-/ by
  obtain ⟨r, -, hp⟩ := data hy
  have hs := g.valid
  have h : Ev (∃ u : Field, COn c.W u univ ∧
      EqOn (forward p.alignedEqn u) 0 (j.base.slab (Icc s t)) ∧
      Snap.Agree (j.base.slice s) (.fromPair 0 u s) y.decode) := by
    evt [hp, g.reg_aligned, g.good_aligned, hz] with hp ca ga hz
    have := c.wave_sizes
    obtain ⟨u, hr, eqn, ini⟩ := cauchy (n := c.W + 3) (by omega) (hs.compact_slab
      (isCompact_Icc (a := s) (b := t)))
      (fun x hx => norm_slice (t := x 0) hs.small (by simpa using hx.1))
      (fun _ hx => (ca _ hx.1).lower (by norm_cast; omega))
      (fun _ hx => ga _ hx.1)
      (f := 0) (fun _ _ => contDiffAt_const)
      (fun z _ => (hp z).smooth.lower (by norm_cast; omega)) s
    refine ⟨u, by simpa using hr, fun x hx => ?_, hz.symm,
      fun _ hx => ini _ (norm_slice hs.small hx)⟩
    simp [forward, eqn x hx]
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp h
  exact ⟨u, ⟨hu.mono And.left, hu.mono fun h => h.2.1⟩, hu.mono fun h => h.2.2⟩

variable {s t : ℋ ℝ} {a b : ℝ} {u : ℋ Field} {y : ℋ (State c)}

omit [c.Ready] in
lemma Matches.slots (h : Matches j u s y) : Ev (y.slots = 0) := /-impl-/
  Ev.mono h fun h => h.1.symm

lemma TestWave.low (hu : TestWave j p s t u) :
    Ev (COn 2 u univ) := /-impl-/
  hu.reg.mono fun h => h.lower c.two_W

/-- Positive interval within a period in length, with specified limiting endpoints. -/
structure Lap (j : Job c) (s t : ℋ ℝ) (a b : ℝ) : Prop where
  cs : Cv s a
  ct : Cv t b
  lt : Ev (s < t)
  len : Ev (t ≤ s + j.root.L)

variable (lap : Lap j s t a b) (hu : TestWave j p s t u)

omit [c.Ready] in
include lap in
lemma Lap.window : Ev (s ≤ t ∧ t ≤ s + j.root.L) := /-impl-/
  (lap.lt.mono le_of_lt).and lap.len

omit [c.Ready] in
include lap in
lemma Lap.mono {s' t' : ℋ ℝ} {a' b'} (cs : Cv s' a') (ct : Cv t' b') (lt : a' < b')
    (l : Ev (s ≤ s')) (r : Ev (t' ≤ t)) : Lap j s' t' a' b' := /-impl-/ by
  refine ⟨cs, ct, cs.eventually_lt ct lt, ?_⟩
  evt [l, r, lap.len] with l r len
  exact r.trans (len.trans (by gcongr))

omit [c.Ready] in
lemma TestWave.mono {s' t' : ℋ ℝ} (hu : TestWave j p s t u) (l : Ev (s ≤ s')) (r : Ev (t' ≤ t)) :
    TestWave j p s' t' u := /-impl-/ by
  refine ⟨hu.reg, ?_⟩
  evt [l, r, hu.eqn] with l r e
  exact fun _ hx => e ⟨hx.1, Icc_subset_Icc l r hx.2⟩

include g lap hu in
/-- Tracing activity of a homogeneous solution to the initial slice. -/
lemma source {x : ℋ (X 4)} {x₀} (cv : Cv x x₀) (hx : Ev (x ∈ j.base.slab (Icc s t)))
    (hne : Ev (val u x ≠ 0)) :
    ∃ (z : ℋ (X 3)) (z₀ : X 3), Cv z z₀ ∧
      Ev (z ∈ j.base.slice s ∧ val u (X.cons s z) ≠ 0) ∧
      (spacetime j.G).Le (X.cons a z₀) x₀ := /-impl-/ by
  obtain ⟨y₀, y, le, cy, hy, hn|hn⟩ := g.origin lap.cs.dom lap.ct.dom lap.lt
    (hu.low.mono fun h _ _ => h _ (mem_univ _)) hu.eqn hx cv hne
  · have e : a = y₀ 0 := tendsto_nhds_unique lap.cs
      ((cy.post (continuous_apply _).continuousAt).congr_ev (hn.mono And.left))
    refine ⟨y.tail, y₀.tail, cy.xtail, ?_, by simpa only [e, X.cons_tail] using le⟩
    evt [hy, hn]
    rw [← hn.1, X.cons_tail]
    exact ⟨by simpa [Stage.slice] using hy.1, hn.2⟩
  · exact (Ev.not_iff.mp hn (Ev.all rfl)).elim

/-! ## Moving activity -/

/-- Short future misses axis. -/
def ClearTo (j : Job c) (x : X 4) (T : ℝ) : Prop :=
  ∀ w, (spacetime j.G).Le x w → w 0 ≤ T → w ∈ j.D.punct

include g lap hu in
/-- If initial support has short causal futures avoiding the axis,
our solution actually realizes free evolution on this lap.
Here the support condition tests standard limits (`safe`). -/
lemma move (hy : Test K (workHi c) y) (m : Matches j u s y)
    (safe : ∀ (z : ℋ (X 3)) z₀, Cv z z₀ →
      Ev (z ∈ j.base.slice s ∧ val u (X.cons s z) ≠ 0) → ClearTo j (X.cons a z₀) b) :
    Test K (workHi c) (p.freeProp s t y) ∧ Matches j u t (p.freeProp s t y) := /-impl-/ by
  -- No limiting activity on axis; thus not even internal closure of support meets axis.
  have clear : Ev (∀ τ ∈ Icc s t,
      j.D.axis τ ∉ closure (j.base.slab (Icc s t) ∩ Function.support u)) := by
    refine Ev.forall_iff.mpr fun τ => Ev.imp_iff.mpr fun hτ => ?_
    obtain ⟨q, -, cq⟩ := exists_cv_uIcc lap.cs lap.ct (hτ.mono fun h => Icc_subset_uIcc h)
    have qb := le_of_tendsto_of_tendsto cq lap.ct (hτ.mono And.right)
    have cv : Cv (j.D.axis τ) (j.D.axis q) := cq.xcons tendsto_const_nhds
    refine (Spillover.germ
      (p := fun x => x ∉ j.base.slab (Icc s t) ∩ Function.support u) ?_ cv).mono
      (fun h hc => mem_closure_iff_frequently.mp hc h)
    intro x cx
    refine Ev.not_iff.mpr fun hn => ?_
    obtain ⟨z, _, cz, hz, le⟩ := source g lap hu cx (hn.mono And.left)
      (hn.mono fun h e => h.2 (congrArg Prod.fst e))
    exact safe z _ cz hz _ le qb (X.tail_cons ..)
  refine ⟨g.free workHi_working hy lap.window, ?_⟩
  evt [g.holds workHi_working, lap.lt, lap.len, clear, hu.reg, hu.eqn, hy.has, m]
    with h hlt bound clear reg eqn has match₀
  exact (h _ _ hlt bound _ _ ⟨_, CBd.zero⟩ (fun _ _ => reg _ trivial)
    eqn clear _ has match₀).agree

include g in
/-- Points nearby have brief futures still in neighborhood `P`. -/
lemma briefly {x : X 4} {P : Set (X 4)} (hx : P ∈ 𝓝 x) :
    ∃ T > x 0, ∀ᶠ y in 𝓝 x, ∀ w, (spacetime j.G).Le y w → w 0 ≤ T → w ∈ P := /-impl-/ by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hx
  obtain ⟨C, hC, sp⟩ := g.speed
  obtain ⟨T, ht, td⟩ := exists_between (lt_add_of_pos_right (x 0) (div_pos hε hC))
  have d : dist x x + C * (T-x 0) < ε := by
    rw [dist_self, zero_add, mul_comm]
    exact (lt_div_iff₀ hC).mp ((sub_lt_iff_lt_add').mpr td)
  refine ⟨T, ht, ?_⟩
  have near : ∀ᶠ y in 𝓝 x, dist x y + C * (T-y 0) < ε :=
    (show Continuous (fun y => dist x y + C * (T-y 0)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds d)
  refine near.mono fun y hy w le hw => he ?_
  rw [Metric.mem_ball, dist_comm]
  refine (dist_triangle x y w).trans_lt (lt_of_le_of_lt (add_le_add le_rfl ?_) hy)
  exact (sp _ _ le).trans (by gcongr)

include g in
lemma brief {x : X 4} (hx : x ∈ j.D.punct) :
    ∃ T > x 0, ∀ᶠ y in 𝓝 x, ClearTo j y T := /-impl-/ by
  have op : IsOpen j.D.punct := isOpen_ne_fun X.continuous_tail continuous_const
  exact briefly g (op.mem_nhds hx)

/-! ## Short reach -/

/-- Low classical wave testing an active point through standard time b. -/
structure Stem (D : Shade j K p) (x : X 4) (b : ℝ) (s : ℋ ℝ)
    (y : ℋ (State c)) (u : ℋ Field) : Prop
    extends TestWave j p s b u, Lap j s b (x 0) b where
  start : Matches j u s y
  ok : Test K (workHi c) y
  heard : ¬ K.Negl (D.ℓ b (p.freeProp s b y))
  focus {z : ℋ (X 3)} : Ev (z ∈ j.base.slice s ∧ val u (X.cons s z) ≠ 0) → Cv z x.tail

variable {x : X 4} (h : D.Valid v)

omit [c.Ready] in
lemma work_le : work c ≤ workHi c := /-impl-/ Nat.add_le_add_left (by decide) _

include h in
/-- Generate a stem from activity. We can trace it even after its safe phase. -/
lemma sprout (hx : D.Active x) (lt : x 0 < b) (len : b < x 0+j.root.L) :
    ∃ s y u, Stem D x b s y u := /-impl-/ by
  obtain ⟨-, s, y, hs, hy, hz, hx, ne⟩ := hx
  obtain ⟨u, hu, m⟩ := solve h.toWorld s b hy hz
  have lap : Lap j s b (x 0) b :=
    ⟨hs, cv_const, hs.ev (gt_mem_nhds lt),
      (hs.add_const _).eventually (le_mem_nhds len)⟩
  refine ⟨s, y, u, hu, lap, m, hy, ?_, fun hz => hx _ ?_⟩
  · have hn := h.move hs.dom lap.window (hy.lower work_le)
    exact fun e => ne ((e.sub hn).congr (Ev.all (sub_sub_cancel _ _)))
  · evt [hz, m]
    exact ⟨hz.1, (m.2 hz.1).symm.trans_ne hz.2⟩

include g in
lemma Stem.origin (F : Stem D x b s y u) {w : ℋ (X 4)} {w₀} (cv : Cv w w₀)
    (hw : Ev (w ∈ j.base.slab (Icc s b))) (hne : Ev (val u w ≠ 0)) :
    (spacetime j.G).Le x w₀ := /-impl-/ by
  obtain ⟨z, z₀, cz, hz, le⟩ := source g F.toLap F.toTestWave cv hw hne
  rwa [tendsto_nhds_unique cz (F.focus hz), X.cons_tail] at le

include g in
lemma Stem.early (F : Stem D x b s y u) {d : ℝ} (ct : Cv t d) (lt : x 0 < d)
    (tb : Ev (t ≤ b)) (safe : ClearTo j x d) :
    Test K (workHi c) (p.freeProp s t y) ∧ Matches j u t (p.freeProp s t y) := /-impl-/ by
  have refl : Ev (s ≤ s) := Ev.all le_rfl
  refine move g (F.toLap.mono F.cs ct lt refl tb) (F.toTestWave.mono refl tb) F.ok F.start
    (fun _ _ cz hz => ?_)
  rwa [tendsto_nhds_unique cz (F.focus hz), X.cons_tail]

include h in
lemma reach (hx : D.Active x) (lt : x 0 < b) (len : b < x 0+j.root.L)
    (cl : ClearTo j x b) :
    ∃ z, (spacetime j.G).Le x z ∧ z 0 = b ∧ z ∈ j.arena ∧ D.Tapped z b := /-impl-/ by
  obtain ⟨s, y, u, F⟩ := sprout h hx lt len
  obtain ⟨test, m⟩ := F.early h.toWorld cv_const lt (Ev.all le_rfl) cl
  obtain ⟨z, w, zt, cw, hw, active⟩ := h.localize_time test m.slots F.heard cv_const
  have cv : Cv (X.cons b w) z := by
    nth_rw 1 [← X.cons_tail z, zt]
    exact tendsto_const_nhds.xcons cw
  have le : (spacetime j.G).Le x z := by
    refine F.origin h.toWorld cv ?_ ?_
    · exact (hw.and F.lt).mono fun h => ⟨h.1.1, h.2.le, le_rfl⟩
    evt [hw, m]
    exact (m.2 hw.1).trans_ne hw.2
  exact ⟨z, le, zt, active (cl _ le zt.le)⟩

include h in
/-- Off axis can reach further activity shortly later, uniformly locally. -/
lemma extend (hx : x ∈ j.D.punct) :
    ∀ᶠ r : X 4 × ℝ in 𝓝 (x, x 0), D.Active r.1 → r.1 0 < r.2 →
      ∃ y, (spacetime j.G).Le r.1 y ∧ y 0 = r.2 ∧ y ∈ j.arena ∧ D.Tapped y r.2 := /-impl-/ by
  obtain ⟨T, lt, clear⟩ := brief h.toWorld hx
  have len : ∀ᶠ r : X 4 × ℝ in 𝓝 (x, x 0), r.2 < r.1 0 + j.root.L :=
    (isOpen_lt continuous_snd (by fun_prop)).eventually_mem
      (lt_add_of_pos_right _ h.toWorld.positive)
  filter_upwards [len, continuous_fst.continuousAt.eventually clear,
    continuous_snd.continuousAt.eventually (gt_mem_nhds lt)] with r len cl l ax lt
  exact reach h ax lt len (fun w hw tw => cl w hw (tw.trans l.le))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Short
