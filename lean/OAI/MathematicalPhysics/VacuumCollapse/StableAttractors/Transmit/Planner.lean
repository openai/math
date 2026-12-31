module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Program
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Casting
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.PlayAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthStd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.PlayTaskAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planning ideal programs before polygon perturbation

We prove `planned`: on every active wire there is a preliminary program
of ideal cells, with the regular limit guarantees of `Program.Ideal`.

* Solution of the simple limiting task via the play theory.
  Linearize at the horizontal probe; persist exact test equations
  with rank. Then realize this solution on the ground, check the
  full rank triangularly, and obtain strict times.
* Planner at a single slot; the margin optimization that later
  lets us use fixed-size cells with good limits.
* Factoring the matrix goal into slot targets near identity
  (except for one scalar target).
* Verifying that the timetable works (enough periods in reserve,
  tasks precompact and simple at their limits) and assembling.

Almost all the file is private.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

noncomputable section

open scoped Entries Est

open Ep Filter Topology
open scoped Cache SpaceMemo

/-! ## Station climate -/

@[expose] public section

variable [Epoch]

structure Env [Cur] : Prop where
  regular : ∃ C, Ray.Regular stationI C
  periodic : Repeating stationI

theorem Env.flowing [Cur] (h : Env) : Flowing stationI :=
  h.regular.elim fun _ => Flowing.of_regular

def stationMet : 𝕊 Met := lay stationI flatI

theorem ambient [TxBase] : Ambient stationMet :=
  TxBase.climate.ambient

theorem env [TxBase] : Ev Env :=
  (TxBase.climate.regular.and TxBase.periodic).mono fun h => ⟨h.1, h.2⟩

end

/-!
## Linearization of the jet tests

At a horizontal response, exchanging derivatives shows that the
linearization is exactly the simpler linear test of the variation:
the vertical part only sees the variation of the vertical variable.
Here we need only smoothness of the limiting probe at zero.
-/

section

variable {J : ℕ}

/-- Horizontal tests of a candidate family. -/
def audition (p : Probe J) (a : Tests J) : Tests J :=
  test J (fun y => p (a, y))

@[expose] public def scrL : X 3 →L[ℝ] X 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := scr
      map_add' := by intros; funext i; fin_cases i <;> rfl
      map_smul' := by intros; funext i; fin_cases i <;> rfl }

namespace Linearize
open Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem line_deriv (v : Tests J) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v

/-- Exchange with a directional derivative in the parameter,
for a given component of a reading. -/
theorem select {f : Tests J → Tests J} (hf : DifferentiableAt ℝ f 0)
    (L : Tests J →L[ℝ] E) {g : Tests J × X 3 → E} (hg : CAt ⊤ g 0)
    (w : List (Fin 3))
    (eqn : ∀ a, L (f a) = pds w (fun y => g (a, y)) 0)
    (v : Tests J) {s : X 3 → E}
    (d : ∀ᶠ y in 𝓝 0, HasDerivAt (fun t : ℝ => g (t • v, y)) (s y) 0) :
    L (fderiv ℝ f 0 v) = pds w s 0 := by
  have q : HasDerivAt (fun t : ℝ => L (f (t • v))) (L (fderiv ℝ f 0 v)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt _
      (hf.hasFDerivAt.comp_hasDerivAt_of_eq _ (line_deriv v) (zero_smul _ _).symm)
  simp only [eqn] at q
  have r : CAt ⊤ (fun z : ℝ × X 3 => g (z.1 • v, z.2)) (0, 0) :=
    CAt.chain (x := ((0, 0) : ℝ × X 3)) (g := g) (k := ⊤) (f := fun z => (z.1 • v, z.2))
      (by simpa only [zero_smul] using! hg)
      ((contDiffAt_fst.smul contDiffAt_const).prodMk contDiffAt_snd)
  refine q.deriv.symm.trans ?_
  exact (pd_pds_family w () (g := fun t y => g (t • v, y)) (r.lower le_top)).trans
    (pds_congr w (d.mono fun y h => h.deriv))

theorem map_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {x : E} (h : HasDerivAt f x 0) :
    HasDerivAt (fun t => L (f t)) (L x) 0 :=
  L.hasFDerivAt.comp_hasDerivAt _ h

/-- Derivative of a pairing with one factor zero at center. -/
theorem pair {f g : ℝ → X 3} {x y : X 3} {i : Fin 3}
    (hf : HasDerivAt f x 0) (hg : HasDerivAt g y 0)
    (f0 : f 0 = 0) (g0 : g 0 = axis (X 3) i) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (x i) 0 := by
  have w : g 0 = Pi.single i 1 := g0
  simpa [w, f0] using hf.dotProd hg

theorem line_family {g : Tests J × X 3 → E} (h : CAt ⊤ g 0) (v : Tests J) :
    ∀ᶠ y in 𝓝 0,
      HasDerivAt (fun t : ℝ => g (t • v, y)) (fderiv ℝ (fun a => g (a, y)) 0 v) 0 := by
  have m : Tendsto (fun y : X 3 => ((0 : Tests J), y)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have r : CAt 1 g 0 := h.lower le_top
  filter_upwards [m.eventually (r.eventually (by simp))] with y hy
  have d : DifferentiableAt ℝ (fun a => g (a, y)) 0 :=
    (CAt.diff1 hy).comp 0 (differentiableAt_id.prodMk (differentiableAt_const _))
  exact d.hasFDerivAt.comp_hasDerivAt_of_eq _ (line_deriv v) (zero_smul _ _).symm

theorem rank_map {p : Probe J} (hp : CAt ⊤ p 0) (s : ∀ y, p (0, y) = horizontal y)
    (v : Tests J) :
    fderiv ℝ (audition p) 0 v = probeRankMap p v := by
  have j := Reg.fixed hp
  have hf : DifferentiableAt ℝ (audition p) 0 := (j.test J).cat.diff le_top
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · let L : Tests J →L[ℝ] X 2 :=
      (ContinuousLinearMap.proj w).comp (.fst ..)
    refine select hf L j.position.cat w.seq (fun _ => rfl) v ?_
    filter_upwards [line_family hp v] with y d
    exact map_deriv scrL ((map_deriv (.fst ..) d).sub_const y)
  · let L : Tests J →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj w).comp (.snd ..)
    let i := w.val.2
    refine select hf L (j.vertical i).cat w.val.1.seq (fun _ => rfl) v ?_
    filter_upwards [line_family hp v, line_family (j.fst.pd_slice i).cat v] with y d e
    refine pair (i := i) (map_deriv (.snd ..) d) e ?_ ?_
    · change (p ((0:ℝ) • v, y)).2 = _
      rw [zero_smul, s]; rfl
    · change pd i (fun x => (p ((0:ℝ) • v, x)).1) y = _
      simp only [zero_smul, s]
      exact pd_id i

theorem zero {p : Probe J} (s : ∀ y, p (0, y) = horizontal y) :
    audition p 0 = 0 := by
  have h (y) : p (0, y) = (y, 0) := s y
  have e : positionError (fun y => p (0, y)) = fun _ => 0 := by
    funext y; rw [positionError, h, sub_self]
    exact map_zero scrL
  have d (i) : verticalError (fun y => p (0, y)) i = fun _ => 0 := by
    funext y; rw [verticalError, h]; exact zero_dotProduct _
  simp only [audition, test, e, d, pds_zero]
  rfl

end Linearize

/-- Solve the test equations by persistence from the limit. -/
theorem solve_test {p : 𝕊 (Probe J)} (hp : Reg ⊤ p 0)
    (s : ∀ y, tip p (0, y) = horizontal y)
    (full : Function.Surjective (probeRankMap (tip p))) :
    ∃ a : ℋ (Tests J), Cv a 0 ∧
      Ev (audition (row p) a = 0 ∧
         Function.Surjective (fderiv ℝ (audition (row p)) a)) := by
  have r : Reg 1 (audition p) 0 := (hp.test J).lower le_top
  have w : Function.Surjective (fderiv ℝ (audition (tip p)) 0) := by
    rw [show ⇑(fderiv ℝ (audition (tip p)) 0) = _ from
      funext (Linearize.rank_map hp.cat s)]
    exact full
  obtain ⟨a, ha, e⟩ := r.solve w (y := 0) (by
    change Cv _ (audition (tip p) 0)
    rw [Linearize.zero s]; exact cv_const)
  exact ⟨a, ha, e.and ((r.der_close (x := lay a 0) ha).onto w)⟩

end

/-! ## Checking cell rank triangularly -/

section

variable {G : Met} {D : District} {span : ℝ} {J n : ℕ}

def sines (a : Angles n) := fun i => Real.sin (a i)

theorem sines_deriv :
    HasFDerivAt sines (ContinuousLinearMap.id ℝ (Angles n)) 0 := by
  let L (i : Fin n) : Angles n →L[ℝ] ℝ := .proj i
  have h (i : Fin n) :
      HasFDerivAt (fun x : Angles n => Real.sin (x i)) (L i) 0 := by
    simpa only [map_zero, Real.cos_zero, one_smul] using! ((L i).hasFDerivAt (x := 0)).sin
  exact hasFDerivAt_pi.mpr h

namespace Cell

variable {c : Cell J n}
    (h : HasFDerivAt (c.readings G) (c.slope G) c.ctrl)
include h

theorem slope_head (straight : c.block.angles = 0) (v : Controls J n) :
    (c.slope G v).1 =
      (fderiv ℝ (c.mold.gaps G) c.block.motions v.1.1, v.1.2) := by
  have m := (((hasFDerivAt_id (𝕜 := ℝ) c.block.motions).prodMk
    (hasFDerivAt_const c.block.angles _)).prodMk (hasFDerivAt_const c.kicks _))
  have g := h.fst.fst.comp c.block.motions
    (f := fun x => ((x, c.block.angles), c.kicks)) m
  have diff : DifferentiableAt ℝ (c.mold.gaps G) c.block.motions :=
    g.differentiableAt
  have s : HasFDerivAt sines _ c.block.angles := straight.symm ▸ sines_deriv
  have i := (hasFDerivAt_id (𝕜 := ℝ) c.ctrl).fst
  have e := h.fst.unique
    ((diff.hasFDerivAt.comp c.ctrl (f := fun x => x.1.1) i.fst).prodMk
      (s.comp c.ctrl (f := fun x => x.1.2) i.snd))
  exact congrArg (fun L => L v) e

theorem slope_tail (k : Kicks J n) :
    (c.slope G (0, k)).2 = c.kickSlope G k := by
  have d := h.snd.comp c.kicks (f := fun z => (c.block.setting, z))
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  exact congrArg (fun L => L k) d.fderiv.symm

theorem rank (straight : c.block.angles = 0)
    (gaps : Function.Surjective (fderiv ℝ (c.mold.gaps G) c.block.motions))
    (kick : Function.Surjective (c.kickSlope G)) :
    Function.Surjective (c.slope G) := by
  intro b
  obtain ⟨m, hm⟩ := gaps b.1.1
  let v : Controls J n := ((m, b.1.2), 0)
  obtain ⟨k, hk⟩ := kick (b.2 - (c.slope G v).2)
  refine ⟨v + (0, k), Prod.ext ?_ ?_⟩
  · rw [slope_head h straight, Prod.fst_add, add_zero]
    exact Prod.ext hm rfl
  · rw [map_add, Prod.snd_add, slope_tail h, hk, add_sub_cancel]

end Cell

/-- Putting it together: exact block with pose rank, differentiable kick family
realizing a probe, exact jet tests with rank, and clarity for these kicks. -/
theorem harvest {t : Task} {b : Block n} {k : Tests J → Kicks J n}
    {p : Probe J} {a : Tests J}
    (g : Ground G D span)
    (d : 0 < t.2.det)
    (hn : 0 < n)
    (hb : b.Exact D G span) (l : b.left = t.1.1) (r : b.right = t.1.2)
    (m : Function.Surjective (fderiv ℝ (b.mold.gaps G) b.motions))
    (hk : Differentiable ℝ k)
    (resp : ∀ x y, b.response G (k x) t.2 (horizontal y) = p (x, y))
    (test0 : audition p a = 0)
    (test_rank : Function.Surjective (fderiv ℝ (audition p) a))
    (clear : b.Clear G (k a)) :
    ∃ c : Cell J n, c.task = t ∧ c.Weak G D span := by
  let c : Cell J n := ((b.mold, t.2), b.setting, k a)
  have f : Tracks G c :=
    ⟨⟨g.ambient, hb.left, hb.right, hb.sound, d⟩, .fixed c⟩
  have test_eq : audition p = c.kickRead G ∘ k := by
    funext x
    exact congrArg (test J) (funext fun y => (resp x y).symm)
  have jet : (c.read G).2 = 0 := by rwa [test_eq] at test0
  have ks : Function.Surjective (c.kickSlope G) := by
    have w : DifferentiableAt ℝ (c.kickRead G) (k a) := f.kickRead.cat.diff1
    rw [test_eq, fderiv_comp a w (hk a)] at test_rank
    intro y
    obtain ⟨x, e⟩ := test_rank y
    exact ⟨fderiv ℝ k a x, e⟩
  have der : HasFDerivAt (c.readings G) (c.slope G) c.ctrl :=
    f.readings.cat.diff1.hasFDerivAt
  have e (i) : c.block.angles i = 0 := congrFun hb.straight i
  refine ⟨c, Prod.ext (Prod.ext l r) rfl, ?_, hb.ordered, ?_⟩
  · exact ⟨hn, hb.toGood, d, fun i => by simp [e], clear, Cell.rank der hb.straight m ks, ks⟩
  · refine Prod.ext (Prod.ext hb.join (funext fun i => ?_)) jet
    change Real.sin (c.block.angles i) = 0
    rw [e, Real.sin_zero]

end

/-! ## Solution on the ground -/

theorem stripe_det (x y : ℝ) : (stripe x y).det = x*y := by entries (defs := [stripe])

theorem stripe_anchor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Anchored (stripe x y) :=
  ⟨by rw [stripe_det]; exact mul_pos hx hy, by entries (defs := [stripe])⟩

theorem anchored_zoom {r : ℝ} (hr : 0 < r) : Anchored (zoom r) :=
  stripe_anchor hr hr

theorem solve {G : Met} {D : District} {span : ℝ} {t : Task} {J : ℕ}
    (hg : Ground G D span) (ht : SimpleTask G D t) (h : Soluble G D span t J) :
    ∃ n : ℕ, ∃ c : Cell J n, c.task = t ∧ c.Ideal G D span := by
  have d : 0 < t.2.det := by
    rw [ht.scalar]
    exact (anchored_zoom (Real.sqrt_pos.2 (div_pos ht.left.future ht.right.future))).pos
  obtain ⟨τ, f, safe, p, s⟩ := h
  -- Choose a play in which the tests can be solved, with rank, and
  -- the safety certificate works for the entire unit sphere.
  obtain ⟨a, ha, e⟩ := solve_test s.cv s.sheet s.full
  have cert : Ev (∀ y, ‖y‖ = 1 → safe a (t.1.1.changeIn G τ (horizontal y))) :=
    ev_ne fun _ _ => s.clear ha
  apply Ev.const_iff.mp
  evt [s.play, e, cert] with play test cert
  -- Realize it concretely, and harvest a weak solution.
  obtain ⟨n, b, k, hn, hb, l, r, m, hk, ok⟩ := play.task hg ht
  have cl : b.Clear G (k a) :=
    Block.clear_of_unit fun y hy => (ok a y).2 (cert y hy)
  obtain ⟨c, eqn, w⟩ := harvest (p := taskProbe G τ t f) hg d hn hb l r m hk
    (fun x y => (ok x y).1) test.1 test.2 cl
  -- Finally perturb for strict times.
  have time : c.task.1.1.time < c.task.1.2.time := eqn.symm ▸ ht.time
  obtain ⟨c', eqn', h'⟩ := w.solve hg time
  exact ⟨n, c', eqn'.trans eqn, h'⟩

section

variable [Epoch]

theorem txJ_pos : 0 < txJ := by
  rw [txJ_eq]
  exact Nat.mul_pos (by decide) (Epoch.num_pos _)

/-! ## Single-slot planner

Each slot task is a perturbation of a simple one; the cells are chosen
by optimizing regularity margin. Thus along any sequence of slots
we get a fixed-size regular limit.

To quantify margin, fix a compact exhaustion of the open set of
regular cells for the limiting metric (`temperate`), separately
in each dimension (i.e., for each possible number of bends).
Given the station task, minimize a single natural number (score)
that bounds both dimension and index in this exhaustion, subject
to ideality for the station metric. In particular

* the exhaustion doesn't depend on the varying station metric;
* feasibility with bounded score follows by solving first at
  a limiting task and then perturbing;
* optimal choices therefore have ideal limits: extract in a
  fixed compact set and use continuity (regularity is automatic
  in the set, so just pass the exact test equations to the limit).
-/

variable [TxBase]

def temperate (n : ℕ) : Set (Cell txJ n) :=
  {c | c.Good flatI district maxSpan ∧ c.mold.Strict}

theorem open_temperate (n) : IsOpen (temperate n) :=
  ambient.isOpen TxBase.ground.district

/-- Increasing compact exhaustion of the open set of regular cells. -/
def room (n : ℕ) : CompactExhaustion (temperate n) :=
  letI := (open_temperate n).locallyCompactSpace
  CompactExhaustion.choice _

section
variable [Cur]

structure Holds (t : Task) (w : Packet) (score : ℕ) : Prop where
  task : w.cell.task = t
  ideal : w.cell.Ideal stationI district maxSpan
  count : w.n ≤ score
  mem : w.cell ∈ Subtype.val '' room w.n score

/-- Choose with best score. -/
def deliver (t : Task) : Packet :=
  Classical.epsilon fun w => ∀ score w', Holds t w' score → Holds t w score

end

theorem Holds.mono [Cur] {t : Task} {w : Packet} {j k : ℕ}
    (h : Holds t w j) (le : j ≤ k) : Holds t w k :=
  ⟨h.task, h.ideal, h.count.trans le, Set.image_mono ((room _).subset le) h.mem⟩

theorem Holds.delivered [Cur] {t : Task} {w : Packet} {j : ℕ}
    (h : Holds t w j) : Holds t (deliver t) j := by
  classical
  have ex : ∃ s, ∃ w', Holds t w' s := ⟨_, _, h⟩
  obtain ⟨w', hw'⟩ := Nat.find_spec ex
  have opt : ∃ b : Packet, ∀ s w'', Holds t w'' s → Holds t b s :=
    ⟨w', fun _ _ hb => hw'.mono (Nat.find_min' ex ⟨_, hb⟩)⟩
  exact Classical.epsilon_spec opt j w h

theorem deliver_holds {t : ℋ Task} {t₀ : Task}
    (ht : SimpleTask flatI district t₀) (cv : Cv t t₀) :
    ∃ m : ℕ, Ev (Holds t (deliver t) m) := by
  have g := TxBase.ground
  obtain ⟨n, c₀, rfl, h₀⟩ := solve g ht (ht.soluble g txJ_pos)
  obtain ⟨c, hc, h⟩ := ambient.persist g.district h₀ cv
  obtain ⟨m, hm⟩ := (room n).exists_mem_nhds ⟨c₀, h₀.toGood, h₀.strict⟩
  refine ⟨max n m, ?_⟩
  evt [h, hc.ev ((open_temperate n).isOpenMap_subtype_val.image_mem_nhds hm)] with fit h
  exact Holds.delivered (w := ⟨n, c⟩) ⟨fit.1, fit.2, le_max_left ..,
    Set.image_mono ((room _).subset (le_max_right ..)) h⟩

omit [TxBase] in
theorem unpack {w : ℋ Packet} {m : ℕ} (bound : Ev (w.n ≤ m)) :
    ∃ n : ℕ, ∃ c : ℋ (Cell txJ n), Ev (w = ⟨n, c⟩) := by
  have ex : Ev (∃ j : Fin (m+1), w.n = j) := by
    evt [bound]
    exact ⟨⟨_, Nat.lt_succ_of_le bound⟩, rfl⟩
  obtain ⟨j, hj⟩ := Ev.exists_finite.mp ex
  have r : Ev (∃ c : Cell txJ j, w = ⟨j, c⟩) := by
    evt [hj]
    rw [← hj]
    exact ⟨w.cell, rfl⟩
  exact ⟨j, Ev.exists_iff.mp r⟩

theorem compact_cell {t : ℋ Task} {w : ℋ Packet} {m : ℕ}
    (h : Ev (Holds t w m)) :
    ∃ n : ℕ, ∃ c : ℋ (Cell txJ n), ∃ c₀ : Cell txJ n,
      Ev (w = ⟨n, c⟩) ∧ Cv c c₀ ∧ c₀.Ideal flatI district maxSpan := by
  obtain ⟨n, c, e⟩ := unpack (h.mono fun h => h.count)
  have hc : Ev (Holds t ⟨n, c⟩ m) := by evt [e, h]; rwa [← e]
  obtain ⟨_, ⟨⟨c₀, pair⟩, _, rfl⟩, cv⟩ := exists_cv_mem
    (((room n).isCompact m).image continuous_subtype_val) (hc.mono fun h => h.mem)
  refine ⟨n, c, c₀, e, cv, pair.1, pair.2, ?_⟩
  have j : Tracks stationMet (lay c c₀) := pair.1.tracks ambient cv
  exact tendsto_nhds_unique_of_eventuallyEq j.read_close.cv tendsto_const_nhds
    (hc.mono fun h => h.ideal.hit)

end

public section

namespace Anchored

variable {A B : Mat 3}

theorem row_mm (h : Anchored A) (B : Mat 3) : A.mm B 2 = B 2 := by
  conv => rhs; rw [← Mat.one_mm B]
  funext j
  change (∑ k, A 2 k * B k j) = _
  rw [h.row]
  rfl

theorem mm (ha : Anchored A) (hb : Anchored B) : Anchored (A.mm B) :=
  ⟨by rw [Mat.det_mm]; exact mul_pos ha.pos hb.pos, (ha.row_mm B).trans hb.row⟩

theorem inv (ha : Anchored A) : Anchored A.inv :=
  ⟨by rw [Mat.det_inv]; exact inv_pos.mpr ha.pos, by rw [← ha.row_mm A.inv, Mat.mm_inv ha.pos.ne']⟩

end Anchored
end

/-!
## Splitting an anchored target with subpower cost

For an anchored target A with subpower bounds both ways and a
step parameter h comparable to log K, `rise A h` walks from
identity to A in 3h+1 small steps (`Slow.walker`). Each
step multiplier tends to identity; this is convenient for
limiting slot problems. Every intermediate matrix is also
anchored with subpower bounds both ways.

Factor with QR as rotation times upper triangular; factor the
latter as diagonal times one *tiny* unitriangular factor times
diagonal. Walk along one-parameter subgroups for the rotation
and diagonals; the remaining factor takes just one step.
-/

open Mat

theorem stripe_one : stripe 1 1 = one 3 := by entries (defs := [stripe])

namespace Hoist

def R (t : ℝ) := onScreen (rot t)

theorem R_zero : R 0 = one 3 := by
  rw [R, rot_zero]; entries (defs := [onScreen])

theorem R_anchor (t : ℝ) : Anchored (R t) := by
  have e : (R t).det = 1 := by entries (defs := [R, onScreen]) [(rot_ok t).2]
  exact ⟨e.symm ▸ one_pos, by entries (defs := [R, onScreen])⟩

theorem R_inv (t : ℝ) : (R t).inv = (R t).tp :=
  inv_eq_right_inv (by entries (defs := [R, onScreen]) [(rot_ok t).1])

end Hoist

/-! ### Matrix bounds and convergence -/

theorem R_cont : Continuous Hoist.R := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Reg ⊤ Hoist.R x := by unfold Hoist.R onScreen; est
  exact h.cat.continuousAt

theorem stripe_cont : Continuous (fun x : ℝ × ℝ => stripe x.1 x.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Reg ⊤ (fun y => stripe y.1 y.2) x := by unfold stripe; est
  exact h.cat.continuousAt

section

structure Slow (A : ℋ (Mat 3)) : Prop where
  anchor : Ev (Anchored A)
  bd : K.Bd 0 A
  ibd : K.Bd 0 A.inv

structure Mild (x : ℋ ℝ) : Prop where
  pos : Ev (0 < x)
  mag : K.Mag 0 x

namespace Slow

variable {A B : ℋ (Mat 3)}

theorem congr (h : Slow A) (e : Ev (A = B)) : Slow B :=
  ⟨by evt [h.anchor, e]; exact e ▸ ‹Anchored _›,
    h.bd.congr e, h.ibd.congr (e.mono fun x => congrArg Mat.inv x)⟩

theorem of_cv {a : Mat 3} (h : Cv A a) (d : a.det ≠ 0) (g : Ev (Anchored A)) : Slow A :=
  ⟨g, .of_tendsto h, .of_tendsto (h.post (smoothAt_inv d).continuousAt)⟩

theorem mm (h : Slow A) (k : Slow B) : Slow (A.mm B) :=
  ⟨(h.anchor.and k.anchor).mono fun x => x.1.mm x.2, h.bd.mm₀ k.bd,
    (k.ibd.mm₀ h.ibd).congr (Ev.all (inv_mm A B).symm)⟩

theorem inv (h : Slow A) : Slow A.inv :=
  ⟨h.anchor.mono fun x => x.inv, h.ibd,
    h.bd.congr (h.anchor.mono fun x => (Mat.inv_inv x.pos.ne').symm)⟩

theorem det (h : Slow A) : Mild A.det :=
  ⟨h.anchor.mono fun x => x.pos,
    h.bd.det₀, h.ibd.det_lo (h.anchor.mono fun x => x.pos.ne')⟩

theorem rot {x : ℋ ℝ} {a : ℝ} (h : Cv x a) : Slow (Hoist.R x) :=
  .of_cv (R_cont.continuousAt.tendsto.comp h) (Hoist.R_anchor _).pos.ne'
    (Ev.all (Hoist.R_anchor _))

theorem one : Slow (Mat.one 3) := Hoist.R_zero ▸ rot (a := 0) cv_const

end Slow

/-- Comparable to log K. -/
def Pace (h : ℋ ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ Cv ((h:ℝ) / Real.log K.val) a

namespace Pace

variable {h : ℋ ℕ} (p : Pace h)
include p

theorem large : Follows (fun [_] => (h:ℝ)) atTop := by
  obtain ⟨a, ha, u⟩ := p
  have t := u.pos_mul_atTop ha K.log_tendsto
  refine t.congr' ?_
  filter_upwards [K.log_tendsto.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ hi.ne'

theorem pos : Ev (0 < h) := by
  simpa using p.large.ev (eventually_gt_atTop 0)

theorem bd : K.Bd 0 (fun [_] => (h:ℝ)) := by
  obtain ⟨a, _, u⟩ := p
  have t := (Scale.Bd.of_tendsto u).mul K.log_mag.bd
  rw [zero_add] at t
  refine t.congr ?_
  evt [K.log_tendsto.eventually (eventually_gt_atTop 0)] with hi
  exact div_mul_cancel₀ _ hi.ne'

end Pace

namespace Mild
variable {x y : ℋ ℝ}

theorem band (a : Mild x) (b : Mild y) : Slow (stripe x y) := by
  have d : K.Bd 0 (stripe x y) := by
    have hx := a.mag.bd
    have hy := b.mag.bd
    unfold Transmit.stripe
    open scoped EstAuto in est
  have l : K.Lo 0 (Transmit.stripe x y).det := by
    simp only [stripe_det]
    simpa only [zero_add] using (a.mag.mul b.mag).lo
  exact ⟨(a.pos.and b.pos).mono fun p => stripe_anchor p.1 p.2, d, d.mat_inv₀ l⟩

theorem mul (a : Mild x) (b : Mild y) : Mild (x*y) :=
  ⟨(a.pos.and b.pos).mono fun h => mul_pos h.1 h.2,
    by simpa using a.mag.mul b.mag⟩

theorem inv (a : Mild x) : Mild (x⁻¹) :=
  ⟨a.pos.mono fun h => inv_pos.mpr h, by simpa using a.mag.inv⟩

end Mild

/-! ### Walks -/

structure Walk (m : ℋ ℕ) (f : ℋ (ℕ → Mat 3)) (A : ℋ (Mat 3)) : Prop where
  start : Ev (f 0 = one 3)
  finish : Ev (f m = A)
  slow {i : ℋ ℕ} : Ev (i ≤ m) → Slow (f i)
  step {i : ℋ ℕ} : Ev (i < m) → Cv ((f (i+1)).mm (f i).inv) (one 3)

namespace Walk

def splice (m : ℕ) (f g : ℕ → Mat 3) (i : ℕ) :=
  if i ≤ m then f i else (g (i-m)).mm (f m)

theorem splice_right {m i : ℕ} {f g : ℕ → Mat 3}
    (h : g 0 = one 3) (hi : m ≤ i) :
    splice m f g i = (g (i-m)).mm (f m) := by
  rcases hi.eq_or_lt with rfl | h'
  · simp [splice, h]
  · exact ite_eq_right h'.not_ge

theorem append {m n : ℋ ℕ} {A B : ℋ (Mat 3)} {f g : ℋ (ℕ → Mat 3)}
    (h : Walk m f A) (k : Walk n g B) :
    Walk (m+n) (splice m f g) (B.mm A) where
  start := by
    evt [h.start]
    rw [splice, ite_eq_left (Nat.zero_le _)]
    assumption
  finish := by
    evt [k.start, h.finish, k.finish] with a b c
    rw [splice_right a (by omega), Nat.add_sub_cancel_left, b, c]
  slow {i} hi := by
    by_cases a : Ev (i ≤ m)
    · exact (h.slow a).congr (a.mono fun ha => (ite_eq_left ha).symm)
    · have b : Ev (i-m ≤ n) := hi.mono fun h => by omega
      exact ((k.slow b).mm (h.slow (Ev.all le_rfl))).congr
        ((Ev.not_iff.mpr a).mono fun ha => (ite_eq_right ha).symm)
  step {i} hi := by
    by_cases a : Ev (i < m)
    · refine (h.step a).congr_ev ?_
      evt [a]
      rw [splice, ite_eq_left (show i+1 ≤ m from a), splice, ite_eq_left a.le]
    · have am : Ev (m ≤ i) := (Ev.not_iff.mpr a).mono fun h => by omega
      have b : Ev (i-m < n) := by evt [hi, am]; omega
      refine (k.step b).congr_ev ?_
      evt [am, k.start, (h.slow (Ev.all le_rfl)).anchor] with am e d
      rw [splice_right e (by omega), splice_right e am, Nat.succ_sub am, inv_mm,
        mm_assoc, cancel_inv d.pos.ne']

def jump (A : Mat 3) (i : ℕ) := if i = 0 then one 3 else A

theorem single {A : ℋ (Mat 3)} (g : Ev (Anchored A)) (h : Cv A (one 3)) :
    Walk 1 (jump A) A where
  start := Ev.all rfl
  finish := Ev.all rfl
  slow {i} _ := by
    by_cases e : Ev (i = 0)
    · exact Slow.one.congr (e.mono fun h => (ite_eq_left h).symm)
    · exact (Slow.of_cv h (by simp) g).congr
        ((Ev.not_iff.mpr e).mono fun h => (ite_eq_right h).symm)
  step {i} hi := by
    refine h.congr_ev ?_
    evt [hi]
    simp [jump, show i = 0 by omega]

def arc (h : ℕ) (F : ℝ → Mat 3) (i : ℕ) := F (i / (h:ℝ))

/-- Walk along a one-parameter subgroup with infinitesimal first step. -/
theorem along {h : ℋ ℕ} (p : Pace h) {A : ℋ (Mat 3)} (F : ℋ (ℝ → Mat 3))
    (start : Ev (F 0 = one 3))
    (finish : Ev (F 1 = A))
    (add : Ev (∀ s t, F (s+t) = (F t).mm (F s)))
    (slow : ∀ t : ℋ ℝ, ∀ a, Cv t a → Slow (F t))
    (step : Cv (F (1/(h:ℝ))) (one 3)) : Walk h (arc h F) A := by
  have s {i : ℋ ℕ} (hi : Ev (i ≤ h)) : Slow (arc h F i) := by
    have e : Ev ((i:ℝ)/h ∈ Set.Icc (0:ℝ) 1) := by
      evt [p.pos, hi] with g hi
      exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩
    obtain ⟨_, _, cv⟩ := exists_cv_mem isCompact_Icc e
    exact slow _ _ cv
  refine ⟨by simpa [arc] using start, ?_, s, ?_⟩
  · evt [p.pos, finish] with g e
    rw [arc, div_self (by positivity), e]
  · intro i hi
    refine step.congr_ev ?_
    evt [add, (s (hi.mono Nat.le_of_lt)).anchor] with add a
    unfold arc at a ⊢
    rw [Nat.cast_add, Nat.cast_one, add_div, add, mm_assoc, mm_inv a.pos.ne', mm_one]

end Walk

open Hoist Walk

def turnArc (h : ℕ) (x : ℝ) := arc h (fun t => R (t*x))

theorem turn_walk {h : ℋ ℕ} (p : Pace h) {x : ℋ ℝ} {a} (c : Cv x a) :
    Walk h (turnArc h x) (R x) := by
  refine along p _ (Ev.all (by simp [R_zero])) (Ev.all (by simp))
    ?_ (fun _ _ r => Slow.rot (r.mul c)) ?_
  · exact Ev.all fun s t => by
      unfold R
      rw [add_comm, add_mul, rot_add]
      entries (defs := [onScreen])
  · have t : Cv (1/(h:ℝ)) 0 := cv_const.div_atTop p.large
    simpa only [zero_mul, R_zero] using Cv.post (t.mul c) R_cont.continuousAt

def swell (x t : ℝ) := Real.exp (t * Real.log x)

namespace Mild

variable {x : ℋ ℝ}

theorem log (a : Mild x) : Cv (Real.log x / Real.log K.val) 0 :=
  K.mag_exp_cv_iff.mp (a.mag.congr (a.pos.mono fun hx => (Real.exp_log hx).symm))

theorem grow (a : Mild x) {t : ℋ ℝ} {u} (c : Cv t u) : Mild (swell x t) := by
  refine ⟨Ev.all (Real.exp_pos _), K.mag_exp_cv_iff.mpr ?_⟩
  simp only [mul_div_assoc]
  simpa only [mul_zero] using c.mul a.log

theorem step (a : Mild x) {h : ℋ ℕ} (p : Pace h) :
    Cv (swell x (1/(h:ℝ))) 1 := by
  obtain ⟨_, b, r⟩ := p
  have t := (a.log.div r b.ne').rexp
  rw [zero_div, Real.exp_zero] at t
  refine Cv.congr_ev t ?_
  evt [K.log_tendsto.eventually (eventually_gt_atTop 0)] with g
  simp only [Pi.div_apply, swell, div_div_div_cancel_right₀ g.ne']
  rw [one_div, inv_mul_eq_div]

end Mild

def stretchArc (h : ℕ) (x y : ℝ) :=
  arc h fun t => stripe (swell x t) (swell y t)

theorem cv_stripe {x y : ℋ ℝ} {a b} (u : Cv x a) (v : Cv y b) :
    Cv (stripe x y) (stripe a b) :=
  Cv.post (f := fun z => stripe z.1 z.2) (u.prodMk_nhds v) stripe_cont.continuousAt

theorem stretch_walk {h : ℋ ℕ} (p : Pace h) {x y : ℋ ℝ}
    (a : Mild x) (b : Mild y) : Walk h (stretchArc h x y) (stripe x y) := by
  refine along p _ (Ev.all (by simp [swell, stripe_one]))
    ?_ ?_ (fun _ _ c => (a.grow c).band (b.grow c)) ?_
  · evt [a.pos, b.pos] with u v
    simp [swell, Real.exp_log u, Real.exp_log v]
  · exact Ev.all fun s t => by
      simp only [swell, add_mul, Real.exp_add]
      entries (defs := [stripe])
  · exact stripe_one ▸ cv_stripe (a.step p) (b.step p)

/-! ### Straighten, suppress, assemble -/

namespace Hoist

def Straight (A : Mat 3) (t : ℝ) : Prop :=
  |t| ≤ 4 ∧ (R t).tp.mm A 1 0 = 0 ∧ 0 < (R t).tp.mm A 0 0

variable (A : Mat 3)

def angle := Classical.epsilon (Straight A)

def Z := (R (angle A)).tp.mm A

variable {A}

theorem straight (h : Anchored A) : Straight A (angle A) := by
  have pos : 0 < A 0 0 ^ 2 + A 1 0 ^ 2 := by
    by_contra! hn
    have x : A 0 0 = 0 := by nlinarith only [hn]
    have y : A 1 0 = 0 := by nlinarith only [hn]
    apply h.pos.ne'
    entries (rw := [x, y, h.row])
  let d := Real.sqrt (A 0 0 ^ 2 + A 1 0 ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr pos
  have dsq : d^2 = _ := Real.sq_sqrt pos.le
  obtain ⟨t, b, x, y⟩ := angle_of_unit (x := A 0 0 / d) (y := A 1 0 / d)
    (by entries (gb := 3) [dsq.symm, hd.ne'])
  have c : (R t).tp.mm A 0 0 = d := by
    entries (defs := [R, onScreen, rot]) (gb := 3) (rw := [x, y]) [dsq.symm, hd.ne']
  exact Classical.epsilon_spec (p := Straight A) ⟨t, b.trans Real.pi_le_four,
    by entries (defs := [R, onScreen, rot]) (rw := [x, y]), c.symm ▸ hd⟩

theorem z_anchor (h : Anchored A) : Anchored (Z A) := by
  rw [Z, ← R_inv]
  exact (R_anchor _).inv.mm h

theorem z_zero (h : Anchored A) : Z A 1 0 = 0 := (straight h).2.1

theorem z_det (h : Anchored A) : (Z A).det = Z A 0 0 * Z A 1 1 := by
  entries (rw := [(z_anchor h).row, z_zero h])

theorem z_left (h : Anchored A) : 0 < Z A 0 0 := (straight h).2.2

theorem z_right (h : Anchored A) : 0 < Z A 1 1 :=
  pos_of_mul_pos_right ((z_det h) ▸ (z_anchor h).pos) (z_left h).le

/-!
The triangular Z resulting from QR gets diagonal factors on both
sides of a unitriangular matrix:
```
  Z = L · cross(d • Z) · D
```
Here d > 0 suppresses the size of Z; when dZ is infinitesimal,
`cross` is a single infinitesimal step. To see the formula,
choose L, D recursively from last diagonal entry (one), so
`L[i] D[i] = Z[i,i]` and `L[i] D[i+1] = d⁻¹`. This makes
each immediate superdiagonal entry of `cross` equal to the
corresponding entry of dZ. The remaining entry has an extra
small factor. All factors and inverses are subpower as we take
d of magnitude zero.
-/

def cross (M : Mat 3) : Mat 3 :=
  ![![1, M 0 1, M 1 1 * M 0 2], ![0, 1, M 1 2], ![0, 0, 1]]

theorem factor (g : Anchored A) {d : ℝ} (hd : d ≠ 0) :
    let t := Z A 1 1 * d
    (stripe (d*t)⁻¹ d⁻¹).mm ((cross (d • Z A)).mm (stripe (Z A 0 0 * (d*t)) t)) =
      Z A := by
  dsimp only
  entries (defs := [stripe, cross]) (rw := [(z_anchor g).row, z_zero g])
    [hd, (z_right g).ne']

theorem cross_anchor (M : Mat 3) : Anchored (cross M) := by
  have e : (cross M).det = 1 := by entries (defs := [cross])
  exact ⟨e.symm ▸ one_pos, by entries (defs := [cross])⟩

def damp [Cur] (M : Mat 3) :=
  (Real.log K.val * (‖M‖+1))⁻¹

theorem crossing (M : ℋ (Mat 3)) :
    Cv (cross (damp M • M)) (one 3) := by
  have h : Cv (damp M • M) 0 := by
    refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp K.log_tendsto)
    evt [K.log_tendsto.eventually (eventually_gt_atTop 0)] with g
    rw [norm_smul, damp, Real.norm_of_nonneg (by positivity)]
    change _ ≤ (Real.log K.val)⁻¹
    field_simp
    exact le_add_of_nonneg_right zero_le_one
  have r : Reg 1 cross 0 := by unfold cross; est
  have c : ContinuousAt cross 0 := r.cat.continuousAt
  rw [← show cross 0 = one 3 by entries (defs := [cross])]
  exact h.post c

def rise [Cur] (A : Mat 3) (h : ℕ) : ℕ → Mat 3 :=
  let d := damp (Z A)
  let t := Z A 1 1 * d
  let first := stretchArc h (Z A 0 0 * (d*t)) t
  let second := Walk.jump (cross (d • Z A))
  let third := stretchArc h (d*t)⁻¹ d⁻¹
  let fourth := turnArc h (angle A)
  splice (h+1+h) (splice (h+1) (splice h first second) third) fourth

end Hoist

namespace Slow
open scoped Dominance

variable {A : ℋ (Mat 3)} (s : Slow A)
include s

theorem angle_cv : ∃ t, Cv (angle A) t :=
  let ⟨_, _, r⟩ := exists_cv_mem (isCompact_Icc (a := (-4:ℝ)) (b := 4))
    (s.anchor.mono fun g => abs_le.mp (straight g).1)
  ⟨_, r⟩

theorem z : Slow (Z A) :=
  let ⟨_, r⟩ := s.angle_cv
  ((rot r).inv.mm s).congr (by evt []; rw [Z, R_inv])

theorem diagonals : Mild (Z A 0 0) ∧ Mild (Z A 1 1) := by
  have a := (s.z.bd.coord 0).coord 0
  have b := (s.z.bd.coord 1).coord 1
  have d := s.z.det.mag.congr (s.anchor.mono fun g => z_det g)
  exact ⟨⟨s.anchor.mono fun g => z_left g, by dominance only [a, b, d]⟩,
    ⟨s.anchor.mono fun g => z_right g, by dominance only [a, b, d]⟩⟩

theorem damping : Mild (damp A) := by
  have n : Mild (‖A‖+1) := by
    refine ⟨Ev.all (by intro; positivity), s.bd.norm.add (K.const_bd _), ?_⟩
    apply (K.const_mag (one_ne_zero (α := ℝ))).lo.mono_left
    evt []
    rw [norm_one, Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have l : Mild (Real.log K.val) :=
    ⟨K.log_tendsto.eventually (eventually_gt_atTop 0), K.log_mag⟩
  exact (l.mul n).inv

theorem walker {h : ℋ ℕ} (p : Pace h) :
    Walk (h+1+h+h) (rise A h) A := by
  obtain ⟨x, y⟩ := s.diagonals
  obtain ⟨_, a⟩ := s.angle_cv
  have d := s.z.damping
  have t := y.mul d
  have w₁ := stretch_walk p (x.mul (d.mul t)) t
  have w₂ := single (Ev.all (cross_anchor _)) (crossing (Z A))
  have w₃ := stretch_walk p (d.mul t).inv d.inv
  have w := ((w₁.append w₂).append w₃).append (turn_walk p a)
  refine ⟨w.start, ?_, w.slow, w.step⟩
  evt [w.finish, s.anchor, d.pos] with e g pos
  unfold rise
  refine e.trans ?_
  rw [factor g pos.ne', Z, ← R_inv, cancel_inv (R_anchor _).pos.ne']

end Slow
end

variable [Epoch]

/-! ## Geometry of the slot sequence -/

theorem Endpt.Ripe.shift [TxBase] {e : Endpt} (h : e.Ripe flatI district) (k : ℤ) :
    (e.shift (mark k)).Ripe flatI district := by
  have p := TxBase.periodic_district k
  refine ⟨h.toRaw.shift (TxBase.repeating k), ?_, ?_⟩
  · rw [shift_event, h.line, shift_time, District.event, District.event, p.line _]
    entries
  · unfold Admitted
    change (e.shift _).event ∈ district.region ∧ _ ∈ district.corridor (e.shift _).event
    rw [shift_event, p.corridor _]
    exact ⟨(p.region _).mpr h.admitted.1, h.admitted.2⟩

namespace Active

variable {p : ℋ Port} (h : Active p)
include h

theorem angle :
    ∃ x : ℋ ℝ, ∃ a, Cv x a ∧ Ev ((optic.tx p).R = rot x) := by
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp (h.ok.mono fun g => rot_classify g.2.2)
  obtain ⟨a, _, cv⟩ := exists_cv_mem isCompact_Icc
    (hx.mono fun g => abs_le.mp g.1)
  exact ⟨x, a, cv, hx.mono fun g => g.2.symm⟩

public theorem rotation :
    ∃ R : Mat 2, Cv (optic.tx p).R R ∧ R.IsRot := by
  obtain ⟨_, a, ca, e⟩ := h.angle
  have d : Reg 1 rot a := Reg.id.rot
  exact ⟨rot a, Cv.congr_ev (d.cat.continuousAt.tendsto.comp ca) (e.mono Eq.symm), rot_ok a⟩

theorem target_slow : Slow (matrixGoal p) := by
  have s : Slow (optic.tx p).A :=
    ⟨h.ok.mono (fun g => ⟨g.2.1, g.1⟩), h.linear, h.inverse⟩
  obtain ⟨_, _, ca, e⟩ := h.angle
  have b : Slow (shade p) :=
    (Slow.rot ca.neg).congr (by evt [e]; rw [shade, e, rot_tp]; rfl)
  exact b.mm s

theorem door_cv : ∃ f, Cv (door p) f ∧ f.Ripe flatI district := by
  obtain ⟨f, cf, g⟩ := h.right.ripe
  obtain ⟨R, c, b⟩ := h.rotation
  refine ⟨f.spun R, ?_, g.toRaw.spun b, g.line, g.admitted⟩
  have i : Reg 1 (fun y => y) (f, R) := .id
  have r : Reg 1 (fun y => y.1.spun y.2) (f, R) :=
    (i.fst.time.pair ((i.fst.sketch.mm i.snd.spin).pair i.fst.seed)).pair i.fst.endZ
  exact Cv.post (cf.prodMk_nhds c) r.cat.continuousAt

end Active

section
variable [Cur]

/-! ### The preliminary program

Ordinary slots go from sender gate to the same in the next epoch;
final slot goes to the receiver gate (with screen rotation included).
Leave enough epochs to this final cell to satisfy the waiting
condition of the simple limiting task. The linear-label task of
this cell is a zoom, dictated by gate data. Thus prescribe the
other slots' matrices to multiply to `residual`, the matrix goal
corrected for this zoom; these slot targets are identity in the
limit by `Slow.walker`.
-/

namespace Preliminary
variable (p : Port)

/-- Scale in target for the final slot. -/
def scale : ℝ := ratio (gate p) (door p)

/-- Arrange number of ordinary slots, leaving sufficient
periods for the final slot. -/
def reserve : ℤ := ⌈scale p / Δ⌉

/-- Number of steps along each of three arcs for the matrix factorization. -/
def beats : ℕ := (board.shift p - reserve p - 1).toNat / 3

def ordinarySlots : ℕ := beats p + 1 + beats p + beats p

def residual := (zoom (scale p)).inv.mm (matrixGoal p)

def seam (i : ℕ) : Endpt :=
  if i ≤ ordinarySlots p then (gate p).shift (mark i)
  else dest p

def prod (i : ℕ) : Mat 3 :=
  if i ≤ ordinarySlots p then Hoist.rise (residual p) (beats p) i
  else matrixGoal p

def task (i : ℕ) : Task :=
  (((seam p i).shift (-mark i), (seam p (i+1)).shift (-mark i)),
    (prod p (i+1)).mm (prod p i).inv)

end Preliminary

open Preliminary in
/-- The preliminary program (slot choices for this schedule of tasks). -/
def itinerary [TxBase] (p : Port) : Program where
  count := ordinarySlots p + 1
  seam := seam p
  prod := prod p
  slot i := deliver (task p i)

end

namespace Preliminary

variable {p : ℋ Port} {e f : Endpt} {k : ℤ}

/-- Limits of the gate data and period count in reserve
for the final cell. `beats` is comparable to log K. -/
structure Timetable (p : ℋ Port) (e f : Endpt) (k : ℤ) : Prop where
  active : Active p
  l : Cv (gate p) e
  r : Cv (door p) f
  left : e.Ripe flatI district
  right : f.Ripe flatI district
  scale_cv : Cv (scale p) (ratio e f)
  tail : Ev (board.shift p - ordinarySlots p = k)
  wait : ratio e f ≤ mark k
  pace : Pace (beats p)

theorem shift_cv (h : Active p) :
    ∃ x : ℝ, 0 < x ∧ Cv (board.shift p / Real.log K.val) x := by
  obtain ⟨a, ha, c⟩ := exists_cv_mem isCompact_Icc h.delay
  refine ⟨a / Δ, div_pos (zero_lt_one.trans_le ha.1) Δ_pos,
    Cv.congr_ev (c.div_const Δ) ?_⟩
  evt []
  rw [Ep.delay, mark, div_right_comm, mul_div_cancel_right₀ _ Δ_pos.ne']

theorem timing (h : Active p) {r : ℝ} (hr : 0 < r) (c : Cv (scale p) r) :
    ∃ k : ℤ, Ev (board.shift p - ordinarySlots p = k) ∧
      r ≤ mark k ∧ Pace (beats p) := by
  obtain ⟨x, hx, a⟩ := shift_cv h
  have l : Follows (fun [_] => (board.shift p : ℝ)) atTop := by
    refine (a.pos_mul_atTop hx K.log_tendsto).congr' ?_
    evt [K.log_tendsto.eventually (eventually_gt_atTop 0)] with y
    exact div_mul_cancel₀ _ y.ne'

  -- Rounding leaves a bounded number of periods.
  let q : ℤ := ⌈(r+1)/Δ⌉
  have b : Ev (board.shift p - ordinarySlots p ∈ Set.Icc (0:ℤ) (q+2) ∧
      scale p ≤ mark (board.shift p - ordinarySlots p)) := by
    evt [l.ev (eventually_gt_atTop (q:ℝ)),
      c.ev (Ioo_mem_nhds hr (lt_add_one r))] with g w
    have g : q < board.shift p := by exact_mod_cast g
    have d : scale p / Δ ≤ reserve p := Int.le_ceil _
    have pos : 0 < reserve p := Int.ceil_pos.mpr (div_pos w.1 Δ_pos)
    have bd : reserve p ≤ q := Int.ceil_mono (div_le_div_of_nonneg_right w.2.le Δ_pos.le)
    have a : reserve p ≤ board.shift p - ordinarySlots p := by
      unfold ordinarySlots beats; omega
    exact ⟨⟨by omega, by unfold ordinarySlots beats; omega⟩,
      (div_le_iff₀ Δ_pos).mp (d.trans (Int.cast_le.mpr a))⟩
  obtain ⟨k, _, e⟩ := exists_cv_mem isCompact_Icc (b.mono fun h => h.1)
  have tail : Ev (board.shift p - ordinarySlots p = k) :=
    e.ev (show ∀ᶠ i in 𝓝 k, i = k from by simp)
  refine ⟨k, tail, le_of_tendsto c ?_, ?_⟩
  · evt [tail, b]; rw [← tail]; exact b.2
  · refine ⟨x/3, by positivity, ?_⟩
    have u : Cv ((k+1:ℝ) / Real.log K.val) 0 := cv_const.div_atTop K.log_tendsto
    have z := (a.sub u).div_const 3
    rw [sub_zero] at z
    refine Cv.congr_ev z ?_
    evt [tail]
    rw [← tail]
    simp only [ordinarySlots]
    push_cast
    ring

theorem timetable (h : Active p) : ∃ e f k, Timetable p e f k := by
  obtain ⟨e, l, a⟩ := h.left.ripe
  obtain ⟨f, r, b⟩ := h.door_cv
  have m := div_pos a.future b.future
  have cv {x : ℋ Endpt} {y} (h : Cv x y) :
      Cv (x.sketch 0 0) (y.sketch 0 0) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.fst_nhds.snd_nhds.fst_nhds 0) 0
  have c : Cv (scale p) (ratio e f) :=
    ((cv l).div (cv r) b.future.ne').sqrt
  obtain ⟨k, t, w, v⟩ := timing h (Real.sqrt_pos.mpr m) c
  exact ⟨e, f, k, h, l, r, a, b, c, t, w, v⟩

omit [Epoch] in
theorem cv_shift {x : ℋ Endpt} (h : Cv x e) (d : ℝ) :
    Cv (x.shift d) (e.shift d) :=
  let r := Reg.id (k := 1) (x := e)
  let f := ((r.time.add (.fix d)).pair r.fst.snd).pair r.snd
  f.cat.continuousAt.tendsto.comp h

namespace Timetable

variable (s : Timetable p e f k) {i : ℋ ℕ}
include s

theorem pos : 0 < ratio e f := Real.sqrt_pos.mpr (div_pos s.left.future s.right.future)

theorem time : f.time = e.time :=
  tendsto_nhds_unique s.r.fst_nhds.fst_nhds s.l.fst_nhds.fst_nhds

theorem zoom_cv : Cv (zoom (scale p)) (zoom (ratio e f)) :=
  cv_stripe s.scale_cv s.scale_cv

theorem zoom_slow : Slow (zoom (scale p)) :=
  Slow.of_cv s.zoom_cv (anchored_zoom s.pos).pos.ne'
    ((s.scale_cv.ev (lt_mem_nhds s.pos)).mono fun h => anchored_zoom h)

theorem slow : Slow (residual p) :=
  s.zoom_slow.inv.mm s.active.target_slow

theorem walk : Walk (ordinarySlots p) (Hoist.rise (residual p) (beats p)) (residual p) :=
  s.slow.walker s.pace

theorem products : Slow (prod p i) := by
  by_cases hi : Ev (i ≤ ordinarySlots p)
  · exact (s.walk.slow hi).congr (hi.mono fun h => (ite_eq_left h).symm)
  · exact s.active.target_slow.congr ((Ev.not_iff.mpr hi).mono fun h => (ite_eq_right h).symm)

theorem final_matrix :
    Ev ((prod p (ordinarySlots p+1)).mm (prod p (ordinarySlots p)).inv = zoom (scale p)) := by
  evt [s.walk.finish, s.slow.anchor, s.zoom_slow.anchor] with endpt a z
  have q : (zoom (scale p)).mm (residual p) = matrixGoal p :=
    cancel_inv z.pos.ne' _
  rw [prod, ite_eq_right (by omega), prod, ite_eq_left le_rfl, endpt,
    ← q, mm_assoc, mm_inv a.pos.ne', mm_one]

variable [TxBase]

theorem ordinary_goal :
    SimpleTask flatI district ((e, e.shift Δ), Mat.one 3) := by
  have right := s.left.shift 1
  rw [show mark 1 = Δ by simp [mark]] at right
  have one : ratio e (e.shift Δ) = 1 := by
    rw [Endpt.ratio_shift_right, ratio, div_self s.left.future.ne', Real.sqrt_one]
  refine ⟨s.left, right, ?_, ?_, ?_⟩
  · exact lt_add_of_pos_right _ Δ_pos
  · simpa only [one, Endpt.shift_time, add_sub_cancel_left] using Real.one_lt_exp_iff.mpr Δ_pos
  · change Mat.one 3 = zoom (ratio e (e.shift Δ))
    rw [one]
    exact stripe_one.symm

theorem final_goal :
    SimpleTask flatI district ((e, f.shift (mark k)), zoom (ratio e f)) := by
  have t : (f.shift (mark k)).time - e.time = mark k := by rw [Endpt.shift_time, s.time]; ring
  have l := sub_pos.mp (t.symm ▸ (s.pos.trans_le s.wait))
  refine ⟨s.left, s.right.shift k, l, ?_, ?_⟩
  · change ratio e (f.shift _) < _
    rw [Endpt.ratio_shift_right, t]
    exact s.wait.trans_lt (Real.add_one_le_exp _ |>.trans_lt' (lt_add_one _))
  · exact congrArg zoom (e.ratio_shift_right _ f).symm

theorem goal (hi : Ev (i < (itinerary p).count)) :
    ∃ t₀, SimpleTask flatI district t₀ ∧ Cv (task p i) t₀ := by
  have h' : Ev (i ≤ ordinarySlots p) := hi.mono (fun g => Nat.le_of_lt_succ g)
  have l : Cv (task p i).1.1 e := by
    refine s.l.congr_ev ?_
    evt [h']
    change _ = (seam p i).shift _
    rw [seam, ite_eq_left h', Endpt.shift_shift, add_neg_cancel, Endpt.shift_zero]
  by_cases h : Ev (i = ordinarySlots p)
  · refine ⟨_, s.final_goal, (l.prodMk_nhds ?_).prodMk_nhds ?_⟩
    · refine (cv_shift s.r (mark k)).congr_ev ?_
      evt [h, s.tail] with hi hk
      rw [hi, seam, ite_eq_right (by omega), dest, Endpt.shift_shift, ← hk, mark_sub]
      rfl
    · refine s.zoom_cv.congr_ev ?_
      evt [h, s.final_matrix] with hi eq
      rw [hi]
      exact eq.symm
  · have g : Ev (i+1 ≤ ordinarySlots p) := by evt [h', Ev.not_iff.mpr h]; omega
    refine ⟨_, s.ordinary_goal, (l.prodMk_nhds ?_).prodMk_nhds ?_⟩
    · refine (cv_shift s.l Δ).congr_ev ?_
      evt [g]
      rw [seam, ite_eq_left g, Endpt.shift_shift]
      congr 1
      simp [mark]; ring
    · refine (s.walk.step g).congr_ev ?_
      evt [h', g]
      rw [prod, ite_eq_left g, prod, ite_eq_left h']

/-! ## Assembling slots -/

omit s in
theorem fitsCell [Cur] (p : Port) (g : ∀ i ≤ (itinerary p).count, Anchored (prod p i))
    {i n : ℕ} (hi : i < (itinerary p).count) {c : Cell txJ n}
    (h : c.task = task p i) : (itinerary p).FitsCell i c := by
  obtain ⟨e, m⟩ := Prod.mk.inj h
  obtain ⟨l, r⟩ := Prod.mk.inj e
  have a := g _ hi.le
  constructor
  · simp [l, itinerary]
  · simp [r, itinerary]
  · rw [m]
    exact (g _ hi).mm a.inv
  · change c.A.mm (prod p i) = prod p (i+1)
    rw [m, Mat.mm_assoc, Mat.inv_mm_self a.pos.ne', Mat.mm_one]

theorem supplied {i : ℋ ℕ} (hi : Ev (i < (itinerary p).count)) :
    ∃ m : ℕ, Ev (Holds (task p i) ((itinerary p).slot i) m) := by
  obtain ⟨_, ht, cv⟩ := s.goal hi
  exact deliver_holds ht cv

theorem exact : Ev (∀ i n (c : Cell txJ n), (itinerary p).At i c →
    c.task = task p i ∧ c.Ideal stationI district maxSpan) := by
  have g : Ev (∀ i < (itinerary p).count, ∃ m,
      Holds (task p i) ((itinerary p).slot i) m) := by
    refine Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => ?_
    obtain ⟨_, hm⟩ := s.supplied hi
    exact hm.mono fun z => ⟨_, z⟩
  evt [g]
  intro i n c hc
  obtain ⟨m, r⟩ := g i hc.lt
  rw [hc.slot] at r
  exact ⟨r.task, r.ideal⟩

theorem ideal : Program.Ideal (itinerary p) p where
  fits := by
    have z : Ev (∀ i ≤ (itinerary p).count, Anchored (prod p i)) :=
      Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun _ => s.products.anchor
    evt [s.exact, s.walk.start, z] with tasks start g
    exact
      { count_pos := Nat.succ_pos _
        start := by simp [itinerary, seam]
        stop := by simp [itinerary, seam]
        prod_start := by simpa [itinerary, prod] using start
        prod_stop := by simp [itinerary, prod]
        anchored := g
        fits := fun hc => fitsCell p g hc.lt (tasks _ _ _ hc).1 }
  many m := by
    evt [s.pace.large.ev (eventually_ge_atTop (m:ℝ))] with a
    have z : m ≤ beats p := by exact_mod_cast a
    change m ≤ ordinarySlots p + 1
    unfold ordinarySlots
    omega
  count := by
    change K.Bd 0 (fun [_] => ((ordinarySlots p + 1 : ℕ) : ℝ))
    unfold ordinarySlots
    push_cast
    have b := s.pace.bd
    have a := K.const_bd (1:ℝ)
    exact (((b.add a).add b).add b).add a
  products _ := ⟨s.products.bd, s.products.ibd⟩
  localize hi := by
    obtain ⟨_, r⟩ := s.supplied hi
    obtain ⟨n, c, c₀, e, cv, h₀⟩ := compact_cell r
    exact ⟨n, c, c₀, (hi.and e).mono (fun x => ⟨x.1, x.2⟩), cv, h₀⟩
  hits := s.exact.mono fun e _ _ _ hc => (e _ _ _ hc).2

end Timetable
end Preliminary

public theorem planned [TxBase] : Plans template := by
  refine Classical.epsilon_spec (p := Plans) ⟨itinerary, fun _ hp => ?_⟩
  obtain ⟨_, _, _, s⟩ := Preliminary.timetable hp
  exact s.ideal

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
