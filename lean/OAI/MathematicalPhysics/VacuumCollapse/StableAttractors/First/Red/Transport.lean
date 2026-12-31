module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route.Glow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Travel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameFreeze -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Lifts.SolveCapture -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveThaw -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port

/-!
# Gas transport solver

[V] C1.4–5. Brightness solves a transport equation with launch data,
in the regime of gentle ray flow (`Room`). Outgoing decay gives exact
uniqueness. In the packed Sobolev spaces there is no derivative loss
(including on launch data); velocity averaging yields an extra
`0.01` derivative on the stress moment. Also linearized solutions and
conservation. Estimates uniform in the length of the period.

For secant estimates also see `Fill`; D regime: `BankAPI`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

namespace Room

variable {n k : ℕ} {g : Met} {K : ℝ}

theorem solve_unique (hn : 20 ≤ n) (hg : Room n k g K)
    {b : Br} (hb : Gas 4 b) :
    trSolve g (initial b) (tr g b) = b := /-impl-/
  Route.solve_unique hn hg hb

/-- Launch nonnegativity propagates globally. -/
theorem gas_nonneg (hn : 20 ≤ n) (hg : Room n k g K)
    {b : Br} (hb : Gas 4 b) (ht : tr g b = 0)
    (hl : ∀ x p, 0 ≤ initial b x p) (x p) : 0 ≤ b x p := /-impl-/ by
  by_cases h : b x p = 0
  · exact h.ge
  obtain ⟨_, _, _, a, e⟩ :=
    Route.returning (z := (x, p)) hn hg hb (fun _ _ => congrFun ht _) h
  exact (mul_nonneg a (hl _ _)).trans e.ge

/-- Nonzero values trace back to launch. -/
theorem reaches (hn : 20 ≤ n) (hg : Room n k g K)
    {b : Br} (hb : Gas 4 b) (ht : tr g b = 0) (x p) (h : b x p ≠ 0) :
    ∃ t, (rayFlow g t (x, p)).1 0 = 0 := /-impl-/ by
  obtain ⟨t, q, _⟩ := Route.returning (z := (x, p)) hn hg hb (fun _ _ => congrFun ht _) h
  exact ⟨t, q⟩

/-- Uniqueness before a barrier. -/
theorem early_eq {b c : Br} (hn : 20 ≤ n) (hg : Room n k g K)
    (barrier : ∀ x : X 4, x ≠ 0 → x 0 = lip * len x →
      ∀ p : X 3, p ≠ 0 → lip * (x ⬝ᵥ (wind g x p).1) ≤ len x)
    (hb : Gas 4 b) (hc : Gas 4 c)
    (ht : ∀ x, x 0 < lip * len x → tr g b x = tr g c x) (hi : initial b = initial c) :
    ∀ x, x 0 < lip * len x → b x = c x := /-impl-/ by
  intro x hx; ext p
  refine Route.matchBack (z := (x, p)) hn hg hb hc hi (fun t r => ht _ ?_)
  rcases le_or_gt t 0 with h | h
  · exact (hg.toBase.wild (sixth hn)).barrier barrier r.here hx h
  · exact (nonpos_of_mul_nonneg_right r.outgoing (neg_neg_of_pos h)).trans_lt
      (mul_pos (by unfold lip; positivity) (len_pos.mpr r.there.1))

/-- Solve gas with high data, without any extra spare derivative. -/
theorem solve_spec (hn : 20 ≤ n) (hg : Room n k g K)
    {l : GasDir} {src : Br} {m : ℕ} (hm : 10 ≤ m) (hm' : m ≤ n)
    (hl : RepGas 4 l) (hl' : Gear.Has k m (pack l))
    (hs : Gear.Has k m src) :
    Gear.Has k m (trSolve g l src) ∧ initial (trSolve g l src) = l ∧
    tr g (trSolve g l src) = src := /-impl-/
  Route.Slot.solve ⟨hn, K, hg⟩ hm hm' hl hl' hs

variable {c h : Cell}

theorem bright_spec (hn : 20 ≤ n) (hg : Room n k c.g K)
    (hb : Gear.Has k n c.β) :
    Gear.Has k n (bright c) ∧
    initial (bright c) = c.β * c.β ∧ tr c.g (bright c) = 0 ∧
    Gear.Has k (n + 0.01) (G c) ∧ D c.g (G c) = 0 := /-impl-/
  have p : Route.Label n k c := ⟨⟨hn, K, hg⟩, hb⟩
  ⟨p.has, p.start, p.tr_eq, p.seen, p.D_eq⟩

/-- Linearized gas solution. The extra regularity on brightness follows,
for instance, if also the hypotheses on the metric and launch command
in `bright_spec` hold one order up (including Room). -/
theorem dbright_spec (hn : 20 ≤ n) (hg : Room n k c.g K)
    (hb : Gear.Has k n c.β) (hb' : Gear.Has k (n+1) (bright c))
    (hhg : Gear.Has k (n+1) h.g) (hhb : Gear.Has k n h.β) :
    Gear.Has k n (dbright c h) ∧
    initial (dbright c h) = 2 * c.β * h.β ∧
    tr c.g (dbright c h) = -dtr c.g h.g (bright c) ∧
    Gear.Has k (n + 0.01) (dG c h) ∧
    (h.g.Symm → D c.g (dG c h) = -dD c.g h.g (G c)) := /-impl-/
  have p : Route.Loaded n k c := ⟨⟨⟨hn, K, hg⟩, hb⟩, hb'⟩
  have q : Route.Path n k h := ⟨hhg, hhb⟩
  have v := p.ray_sol q
  ⟨v.1, v.2.1, v.2.2, p.ray_seen q, p.ray_D q⟩

theorem dbright_lin (hn : 20 ≤ n) (hg : Room n k c.g K)
    (hb : Gear.Has k n c.β) (hb' : Gear.Has k (n+1) (bright c))
    (hhg : Gear.Has k (n+1) h.g) (hhb : Gear.Has k n h.β)
    {h' : Cell} (hhg' : Gear.Has k (n+1) h'.g) (hhb' : Gear.Has k n h'.β)
    (s t : ℝ) :
    dbright c (s • h + t • h') = s • dbright c h + t • dbright c h' ∧
    dG c (s • h + t • h') = s • dG c h + t • dG c h' := /-impl-/
  have p : Route.Loaded n k c := ⟨⟨⟨hn, K, hg⟩, hb⟩, hb'⟩
  have q : Route.Path n k h := ⟨hhg, hhb⟩
  have q' : Route.Path n k h' := ⟨hhg', hhb'⟩
  Prod.ext_iff.mp (p.ray_lin q q' s t)

theorem bright_scale (hn : 20 ≤ n) (hg : Room n k c.g K)
    (hb : Gear.Has k n c.β) {s : ℝ} (hs : 0 < s) :
    bright (Gear.scale s c) = Gear.scale s (bright c) := /-impl-/
  Route.Label.scale_bright ⟨⟨hn, K, hg⟩, hb⟩ hs

end Room

theorem bright_vac {c : Cell} (h : c.β = 0) : bright c = 0 ∧ G c = 0 := /-impl-/
  Route.bright_nil h

theorem dbright_vac {c : Cell} (h : c.β = 0) (u : Cell) :
    dbright c u = 0 ∧ dG c u = 0 := /-impl-/
  Route.ray_nil h u

theorem dbright_zero (c : Cell) : dbright c 0 = 0 := /-impl-/
  (Route.ray_zero c).1

theorem dG_zero (c : Cell) : dG c 0 = 0 := /-impl-/
  (Route.ray_zero c).2

theorem dG_congr {c c' h h' : Cell}
    (h₁ : c.g = c'.g) (h₂ : c.β = c'.β)
    (h₃ : h.g = h'.g) (h₄ : h.β = h'.β) :
    dG c h = dG c' h' := /-impl-/
  Route.dG_eq h₁ h₂ h₃ h₄

namespace Roomy

variable {n : ℕ} {k : ℋ ℕ} {g : ℋ Met}

/-- Integer energy and averaging estimate, uniform in the length of the period. -/
theorem transport (hn : 20 ≤ n) (hg : Roomy n k g)
    {b : ℋ Br} (hb : Ev (Gas 4 b))
    (hb₁ : Ev (Gear.Has k 10 (tr g b))) (hb₂ : Ev (Gear.Has k 10 (pack (initial b))))
    {j : ℕ} (hj : j ≤ n)
    {d : ℋ ℝ} (ht : Gear.O k j (tr g b) d) (hl : Gear.O k j (pack (initial b)) d) :
    Gear.O k j b d ∧ Gear.O k (j + 0.01) (mom g b) d := /-impl-/
  Route.Sail.ride ⟨hn, hg⟩ hj hb
    ((hb₂.and hb₁).mono fun z => z.1.prod (Route.Stow.pack_has z.2))
    (hl.prod (Route.Stow.pack_pace ht))

variable {c h : ℋ Cell} {d : ℋ ℝ}

theorem bright_O (hn : 20 ≤ n) (hg : Roomy n k c.g)
    (hb : Gear.O k n c.β 1) :
    Gear.O k n (bright c) 1 ∧ Gear.O k (n + 0.01) (G c) 1 := /-impl-/
  have s : Route.Sail n k c.g := ⟨hn, hg⟩
  have p : Route.Lineup n k c := ⟨s, hb.uloc s.pos⟩
  ⟨(p.reach hb).beam, (p.reach hb).seen⟩

/-- Averaging gain for gas response. Real interpolation levels for pure
metric variations, integer levels for general variations. -/
theorem dG_gain (hn : 20 ≤ n) (hg : Roomy n k c.g)
    (hb : Gear.Bounded k n c.β) (hb' : Gear.Bounded k (n+1) (bright c))
    (hhg : Ev (Gear.Has k (n+1) h.g)) (hhb : Ev (Gear.Has k n h.β))
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ n)
    (hs'' : Ev (h.β = 0) ∨ ∃ j : ℕ, s = j)
    (hdg : Gear.O k (s+1) h.g d) (hdb : Gear.O k s h.β d) :
    Gear.O k (s + 0.01) (dG c h) d := /-impl-/
  have p : Route.Plump n k c := ⟨⟨⟨hn, hg⟩, hb⟩, hb'⟩
  p.gain ((hhg.and hhb).mono fun a => ⟨a.1, a.2⟩) hs hs' hs'' ⟨hdg, hdb⟩

end Roomy

/-! ## Fixed period: continuity

Useful for families on compact parameter sets. We assume pointwise convergence
and high total bounds. After the estimates above one can simply use Rellich:
extract a limit of the solution, pass to the limit in the equations, identify it by uniqueness.
-/

-- begin internal

namespace Route

open Filter Gear
open scoped Accelerate FastGear

variable {n k : ℕ} {g : ℋ Met} {g₀ : Met}

-- Local convergence for passing to the limit in the equations

private theorem chill {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F] [Thin F]
    {s : ℝ} {u : ℋ F} {z : F} (hk : 0 < k) (hs : 10 ≤ s)
    (h : O k s u 1) (r : Has k s z) (c : o k (s-1) (u-z) 1) : Freeze 1 u z :=
  (c.uloc (Ev.all hk)).stripLim.freeze (m := 1)
    (h.lower (sub_one_lt _).le).has (r.lower (sub_one_lt _).le) (by push_cast; linarith only [hs])

/-- Given total control on brightness, pass to the limit with launch and
source converging even just pointwise. Returns both local and total convergence. -/
private theorem Slot.freeze {b : ℋ Br} {l : GasDir} {s : Br}
    (p : Slot n k g₀) (hg : Ev (Temp g)) (cg : Freeze 1 g g₀)
    {j : ℝ} (hj : 10 ≤ j) (h : O k j b 1) (hi : Cv (initial b) l) (ht : Cv (tr g b) s) :
    Freeze 1 b (trSolve g₀ l s) ∧ o k (j-1) (b - trSolve g₀ l s) 1 := by
  obtain ⟨x, r, c, w⟩ := thaw_cv p.pos (by push_cast; linarith only [hj])
    (sub_one_lt _) (Stow.pack_pace h)
  obtain ⟨z, m, e⟩ := Lifts.Closed.unpack (h.has.mono fun y => y.rep)
    (fun _ => x) (fun _ => tendsto_pi_nhds.mp w)
  have eq : pack z = x := e ()
  subst x
  have hz := Stow.has m.1 r
  have t : o k (j-1) (b-z) 1 := by
    apply Stow.pace (h.has.mono fun y => (y.sub hz).1)
    exact c.congr (Ev.all (map_sub loadPack ..).symm)
  have f := chill p.pos hj h hz t
  rw [tendsto_nhds_unique hi (show Cv (initial b) (initial z) from
      tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp f.cv_br _),
    tendsto_nhds_unique ht (cg.tr (n := 0) hg p.temp f).cv_br,
    p.unique (p.beam hz (by linarith only [hj]))]
  exact ⟨f, t⟩

variable {Y : Type} [TopologicalSpace Y] {z : ℋ Y} {y : Y} {K : ℝ}
  {c : Y → Cell}

private theorem priced {E : Type} [Gear E] {f : ℋ E} {s : ℝ}
    (p : Ev (Bd k s f K)) : O k s f 1 :=
  ⟨max 1 K, by positivity, p.mono fun x => x.mono (by rw [mul_one]; exact le_max_right ..)⟩

private theorem familySeed (u : ∀ x p, Continuous (fun y => (c y).β x p)) (v : Cv z y) :
    Cv (c z).β (c y).β :=
  v.post (continuous_pi (fun x => continuous_pi (u x))).continuousAt

private theorem familyMet {s : ℝ} (u : ∀ x, Continuous (fun y => (c y).g x))
    (v : Cv z y) (hk : 0 < k) (hs : 10 ≤ s) (p : O k s (c z).g 1) :
    Freeze 1 (c z).g (c y).g := by
  obtain ⟨x, r, t, w⟩ := thaw_cv hk (by push_cast; linarith only [hs]) (sub_one_lt _) p
  obtain rfl := tendsto_nhds_unique w (v.post (continuous_pi u).continuousAt)
  exact chill hk hs p r t

/-- Compactness argument on the nonlinear solve. Keep bounds on the way
in, to use for the linear solve. -/
private theorem climate (hn : 20 ≤ n)
    (hg : ∀ y, Room n k (c y).g K) (hb : ∀ y, Bd k n (c y).β K)
    (hm : ∀ x, Continuous (fun y => (c y).g x))
    (hs : ∀ x p, Continuous (fun y => (c y).β x p)) (v : Cv z y) :
    (Lineup n k (c z) ∧ O k n (bright (c z)) 1) ∧ Freeze 1 (c z).g (c y).g ∧
    Freeze 1 (bright (c z)) (bright (c y)) ∧
    o k (n-1) (bright (c z) - bright (c y)) 1 := by
  have j : Sail n k (c z).g := ⟨hn, K, Ev.all (hg z)⟩
  have s : Slot n k (c y).g := ⟨hn, K, hg y⟩
  have r := priced (Ev.all (hb z))
  have l : Lineup n k (c z) := ⟨j, r.uloc j.pos⟩
  have g := familyMet hm v s.pos (by linarith only [s.twenty]) (Tide.total j.cap.metric.bd)
  have b := (l.reach r).beam
  refine ⟨⟨l, b⟩, g, s.freeze (j.slot.mono fun a => a.temp) g
    (by linarith only [s.twenty]) b ?_ ?_⟩
  · simp only [pow_two]
    have w := familySeed hs v
    exact (w.mul w).congr' (l.label.mono fun a => a.start.symm)
  · exact tendsto_const_nhds.congr' (l.label.mono fun a => a.tr_eq.symm)

end Route

open Filter Route

-- end internal

section Continuity

variable {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    {n k : ℕ} {K : ℝ} {c : Y → Cell}

/-- Continuity with a little spare regularity. -/
theorem continuous_bright (hn : 20 ≤ n)
    (hg : ∀ y, Room n k (c y).g K)
    (hb : ∀ y, Gear.Bd k n (c y).β K)
    (hg' : ∀ x, Continuous (fun y => (c y).g x))
    (hb' : ∀ x p, Continuous (fun y => (c y).β x p)) :
    Gear.ContinuousOn k (n-1) (fun y => bright (c y)) Set.univ := /-impl-/
  Gear.continuousOn_of_tiny fun _ _ _ v _ => (climate hn hg hb hg' hb' v).2.2.2

theorem continuous_dG
    (hg : ∀ y, Room 30 k (c y).g K)
    (hb : ∀ y, Gear.Bd k 30 (c y).β K)
    (hg' : ∀ x, Continuous (fun y => (c y).g x))
    (hb' : ∀ x p, Continuous (fun y => (c y).β x p))
    {h : Y → Cell}
    (hhg : ∀ y, Gear.Bd k 30 (h y).g K)
    (hhb : ∀ y, Gear.Bd k 30 (h y).β K)
    (hhg' : ∀ x, Continuous (fun y => (h y).g x))
    (hhb' : ∀ x p, Continuous (fun y => (h y).β x p)) (x) :
    Continuous (fun y => dG (c y) (h y) x) := /-impl-/ by
  refine continuous_iff_continuousAt.mpr fun y => tendsto_of_follows fun z v => ?_
  obtain ⟨⟨l, a⟩, g, b, -⟩ := climate (by decide) hg hb hg' hb' v
  have s : Slot 30 k (c y).g := ⟨by decide, K, hg y⟩
  have r : Cost true k (29 : ℕ) (h z) 1 :=
    ⟨(priced (Ev.all (hhg z))).lower (by norm_num), (priced (Ev.all (hhb z))).lower (by norm_num)⟩
  have m := familyMet hhg' v s.pos (by norm_num) r.met
  have t := l.sail.slot.mono fun a => a.temp
  -- The extra derivative: for linear response at order 29 we can use
  -- brightness control at order 30.
  have p : Plump 29 k (c z) :=
    ⟨⟨l.sail.lower (by decide) (by decide), l.seed.lower (by norm_num)⟩,
      (a.uloc l.sail.pos).lower (by norm_num)⟩
  have ready : Ready 29 k (h z) := (r.met.has.and r.seed.has).mono fun a => ⟨a.1, a.2⟩
  have sol := (p.loaded.and ready).mono fun ⟨a, q⟩ => (a.ray_sol q).2
  have d : Gear.Freeze 1 (dbright (c z) (h z)) (dbright (c y) (h y)) := by
    refine (s.freeze t g (by norm_num) (p.ray_reach ready le_rfl r).beam ?_ ?_).1
    · exact (((familySeed hb' v).const_mul 2).mul (familySeed hhb' v)).congr'
        (sol.mono fun a => a.1.symm)
    · exact (g.dtr (n := 0) t s.temp m b).neg.cv_br.congr'
        (sol.mono fun a => a.2.symm)
  exact tendsto_pi_nhds.mp ((g.dmom t s.temp m b).add (g.mom t s.temp d)).cv_field x

end Continuity

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
