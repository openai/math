module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route.Glow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Tide -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Lifts.SolveFrameLine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveAllowed -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Cap -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Closing the reduction

[V] C1. Last step after `Transport` (gas solver) and `Cap`. We run the
cap projection and the brightness/metric gas equations (unless in
vacuum). Compare to frame equations: the latter don't call either of
these nonlocal solvers. The comparison works also at the linearized
level; even with residuals.

* `Entry`, `Fleet` (`Port` file): hypotheses; `Fleet` for sequences.
* `Stamp`: postconditions on the replacements given by `fill`, `dfill`.
* For instance `Entry.T_zero`: vanishing residual iff vanishing frame
  error after fill.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

open scoped Accelerate FastGear
set_option autoImplicit false
set_option synthInstance.maxSize 512
attribute [local instance 2100] Module.Finite.self Module.Finite.pi -- faster synthesis

open Gear hiding norm C
open Filter Topology MeasureTheory -- internal

open Tide Route -- internal

/-! ## Ordinary and uniform entry criteria -/

section

variable {n k : ℕ} {v : Bool} {a : Anchor} {c : Cell}

namespace Entry

public theorem pos (h : Entry n k v a c) : 0 < k := /-impl-/ h.toSite.haven.pos

-- begin internal

variable (p : Entry n k v a c)
include p

theorem part : Input n k v a.e c :=
  ⟨p.has, p.base.choose_spec.has, p.allowed⟩

theorem label (hv : v = false) : Label n k c :=
  ⟨⟨p.order, Room.exists p.pos p.part.higher p.base.choose_spec.temp (p.gentle hv)⟩, p.has.snd.fst⟩
omit p

-- end internal

public theorem fleet (h : Entry n k v a c) : Fleet n k v a c := /-impl-/ by
  refine ⟨h.toSite.basin, Ev.all h.has, Ev.all h.allowed, fun hv => (h.label hv).slot.sail.room, ?_⟩
  exact ⟨_, Ev.all (h.has.snd.fst.bd.ub h.pos)⟩

end Entry
end

public section

section Estimates

variable {n : ℕ} {k : ℋ ℕ} {vac : Bool} {a : ℋ Anchor} {c : ℋ Cell}

namespace Fleet

theorem entry (hc : Fleet n k vac a c) : Ev (Entry n k vac a c) := /-impl-/ by
  have h : Ev (vac = false → Gentle c.g (rate n)) :=
    Ev.imp_iff.mpr fun hv =>
      (hc.room (Ev.const_iff.mp hv)).elim fun _ b => b.mono fun t => ⟨_, t.gentle⟩
  evt [hc.toPort.lock, hc.has, hc.allowed, h] with s f a h
  exact ⟨s, f, a, h⟩

theorem lower (hc : Fleet n k vac a c) {j : ℕ} (hj : 20 ≤ j) (hj' : j ≤ n) :
    Fleet j k vac a c := /-impl-/ by
  have d : (j:ℝ) ≤ n := by exact_mod_cast hj'
  refine ⟨⟨hj, hc.base.lower (by gcongr), hc.dock.lower hj', hc.safe⟩, low hc.has d,
    hc.allowed, fun hv => (hc.room hv).lower hj', ?_⟩
  obtain ⟨K, b⟩ := hc.launch
  exact ⟨K, b.mono fun t => t.lower d⟩

end Fleet
end Estimates

section Ordinary

variable {n k : ℕ} {vac : Bool} {a : Anchor} {c : Cell}

namespace Entry

theorem lower (hc : Entry n k vac a c) {j : ℕ} (hj : 20 ≤ j) (hj' : j ≤ n) :
    Entry j k vac a c := /-impl-/
  Ev.const_iff.mp (hc.fleet.lower hj hj').entry

end Entry
end Ordinary

end

-- begin internal

section

variable {n j : ℕ} {v : Bool}

/-! ## Stamps -/

section
variable {k : ℕ} {a : Anchor} {c h : Cell}

/-- Frame assembled from a cell, cap and gas. -/
def set (c : Cell) (S : Met) (b : Br) : Frame := ((c.g, c.β, c.a, S), b)

/-- Postconditions for both the nonlinear and linear auxiliary replacements.
`d` and `s` are sources in divergence and transport; `l` is launch. -/
structure Stamp (n k : ℕ) (v : Bool) (a : Anchor) (g : Met) (c : Cell)
    (d : Vec) (s : Br) (l : GasDir) (S : Met) (b : Br) : Prop where
  lock : Site n k a g
  part : Input n k v a.e c
  cap : Ticket k a g c.S d S
  level : Has k n S
  support : Inside a.e S
  gas : Has k n b
  init : initial b = l
  solves : tr g b = -s
  empty : v = true → b = 0

namespace Stamp

variable {g : Met} {d : Vec} {s : Br} {l : GasDir} {S : Met} {b : Br}
  (p : Stamp n k v a g c d s l S b)
include p

theorem has : Has k n (set c S b) :=
  (p.part.has.fst.prod (p.part.has.snd.fst.prod (p.part.has.snd.snd.fst.prod p.level))).prod p.gas

theorem sym : S.Symm :=
  p.cap.sym p.lock p.part.allowed.2.sym

theorem allowed : (set c S b).Allowed v a.e :=
  ⟨⟨p.part.allowed.1, p.sym, p.support, p.part.allowed.2.noGas⟩, p.empty⟩

theorem D_eq : D g S = -d := p.cap.dive p.lock

end Stamp

theorem pack_eq {u w : GasDir} (e : u = w) : pack (u-w) = 0 :=
  show loadPack (u-w) = 0 by rw [e, sub_self, map_zero]

namespace Entry

variable (p : Entry n k v a c)
include p

theorem stress : Has k 10 c.S := p.has.snd.snd.snd.lower p.toSite.ten

theorem empty (hv : v = true) : c.β = 0 := p.allowed.2.noGas hv

theorem stamp : Stamp n k v a c.g c 0 0 (c.β*c.β) (cap a.ref c) (bright c) := by
  have l := p.toSite
  have e : Has k n (bright c) ∧ initial (bright c) = c.β*c.β ∧ tr c.g (bright c) = 0 := by
    cases v
    · exact (p.label rfl).bright_sol
    · rw [(bright_nil (p.empty rfl)).1, p.empty rfl, zero_mul]
      exact ⟨has_zero, rfl, Beam.tr_zero _⟩
  exact ⟨l, p.part, l.cap_ticket p.stress, l.cap_has l.ten (lt_add_one _).le p.has.snd.snd.snd,
    l.sta.berth_full.capped p.allowed.2.supp, e.1, e.2.1, by rw [e.2.2, neg_zero],
    fun h => (bright_nil (p.empty h)).1⟩

theorem glow_nil (hv : v = true) : glow c = 0 :=
  Prod.ext (bright_nil (p.empty hv)).1 (bright_nil (p.empty hv)).2

end Entry

theorem Input.path {e : ℝ} (q : Input n k v e h) : Route.Path n k h :=
  ⟨q.higher, q.has.snd.fst⟩

/-- Meeting room: at a Spare entry we have enough to linearize (brightness
loses an order). In particular, use an entry one level up. -/
def Spare (n k : ℕ) (v : Bool) (a : Anchor) (c : Cell) :=
  Entry n k v a c ∧ Has k (n+1) (bright c)

theorem Entry.spare (p : Entry (n+1) k v a c) (w : 20 ≤ n) : Spare n k v a c :=
  ⟨p.lower w (by omega), by simpa using p.stamp.gas⟩

theorem Entry.ray_vac (p : Entry n k v a c) (hv : v = true) (h : Cell) : ray c h = 0 :=
  Prod.ext (ray_nil (p.empty hv) h).1 (ray_nil (p.empty hv) h).2

namespace Spare
variable (p : Spare n k v a c)
include p

theorem loaded (hv : v = false) : Loaded n k c := ⟨p.1.label hv, p.2⟩

variable (q : Input n k v a.e h)
include q

theorem stamp : Stamp n k v a c.g h (dD c.g h.g (cap a.ref c)) (dtr c.g h.g (bright c))
    (2*c.β*h.β) (dcap a.ref c h) (dbright c h) := by
  have l := p.1.toSite
  have e : Has k n (dbright c h) ∧ initial (dbright c h) = 2*c.β*h.β ∧
      tr c.g (dbright c h) = -dtr c.g h.g (bright c) := by
    cases v
    · exact (p.loaded rfl).ray_sol q.path
    · rw [(ray_nil (p.1.empty rfl) h).1, p.1.stamp.empty rfl,
        dtr_nil, neg_zero, p.1.empty rfl]
      rw [mul_zero, zero_mul]
      exact ⟨has_zero, rfl, Beam.tr_zero _⟩
  exact ⟨l, q, l.d_ticket p.1.stress (q.has.snd.snd.snd.lower l.ten) (q.has.fst.lower l.ten),
    (l.dcap_spec p.1.has.snd.snd.snd q.has.snd.snd.snd q.higher).1,
    l.sta.berth_full.dcapped p.1.allowed.2.supp q.allowed.2.supp, e.1, e.2.1, e.2.2,
    fun v => (ray_nil (p.1.empty v) h).1⟩

theorem aux : ((fill a.ref c).derr (dfill a.ref c h)).2.2 = 0 :=
  let w := p.stamp q
  Prod.ext (neg_eq_iff_add_eq_zero.mp w.D_eq.symm)
    (Prod.ext (neg_eq_iff_add_eq_zero.mp w.solves.symm) (pack_eq w.init))

end Spare

theorem vac_scale {t : ℝ} (e : c.β = 0) : (scale t c).β = 0 := by
  change scale _ c.β = _
  rw [e]
  rfl

/-! ## Elimination of gauge error

Conservation (Bianchi and its linearization) plus invertibility of
`D (Z ·)` in `Safe`. -/

def err (h : Cell) : Vec := C h.g - h.a

theorem Z_null (g : Met) : Z g 0 = 0 := by
  funext x
  simpa using (Z_lin (g := g) (x := x) (u := 0) (v := 0) 0 0
    (fun _ => CAt.const _) (fun _ => CAt.const _))

theorem D_null (g : Met) : D g 0 = 0 := by
  rw [← ld_eq (k := 1) has_zero, map_zero]

theorem Input.err_bound {e : ℝ} (q : Input n k v e h) (pos : 0 < k) (w : (10:ℝ) ≤ n) :
    Has k n (err h) := by
  have p := lot <| C_bound (Ev.all pos)
    (Ev.all (q.has.fst.lower (by linarith only [w]))) (const_O q.higher)
  rw [add_sub_cancel_right] at p
  exact p.sub q.has.snd.snd.fst

private theorem D_subtract {g f f' : Met}
    (p : COn 1 f {0}ᶜ) (q : COn 1 f' {0}ᶜ) :
    D g (f-f') = D g f - D g f' := by
  funext x
  simpa [sub_eq_add_neg] using D_lin (g := g) 1 (-1) (p x) (q x)

/-- Combine conservation of Einstein minus gas minus cap with a conserved
right hand side, leaving only divergence of the gauge term. -/
private theorem eliminate {g X Y S : Met} {h : Cell} (p : Site n k a g)
    (q : Input n k v a.e h)
    (hx : COn 1 X {0}ᶜ) (hy : Has k n Y) (hs : Has k n S)
    (e : D g X - D g Y - D g S = 0)
    (r : D g (X-Y-S + Z a.g (err h)) = 0) : err h = 0 := by
  have u := q.err_bound p.haven.pos p.ten
  have z := p.anchor.gauge (u.lower p.ten)
  have y₁ := reg hy (by linarith only [p.ten])
  have s₁ := reg hs (by linarith only [p.ten])
  have z₁ := reg z (by norm_num)
  have m : COn 1 (X-Y) {0}ᶜ := fun x h => (hx x h).sub (y₁ x h)
  have l : COn 1 (X-Y-S) {0}ᶜ := fun x h => (m x h).sub (s₁ x h)
  have sum : D g (X-Y-S + Z a.g (err h)) =
      D g (X-Y-S) + D g (Z a.g (err h)) := by
    funext x
    simpa using D_lin (g := g) 1 1 (l x) (z₁ x)
  rw [sum, D_subtract m s₁, D_subtract hx y₁, e, zero_add] at r
  obtain ⟨_, b⟩ := p.safe
  refine Bd.eq_zero (s := 1.505) ?_ p.haven.pos
  refine (u.lower (show (1.505:ℝ) ≤ n by linarith only [p.ten])).bd.mono ?_
  calc
    _ ≤ _ := b.gauge _ (u.lower p.ten)
    _ = 0 := by rw [show a.ref.g = a.g from rfl, r, Gear.norm_zero, mul_zero]

theorem five {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F] [Thin F]
    {f : F} (w : (10:ℝ) ≤ n) (h : Has k n f) : Gear.C 5 f :=
  h.c (n := 5) (by push_cast; linarith only [w])

theorem Input.regular {e} (q : Input n k v e h) (w : (10:ℝ) ≤ n)
    {r} (d : r ≤ 5) : Gear.C r h.g :=
  (five w q.has.fst).lower d

namespace Entry
variable (p : Entry n k v a c)
include p

theorem temp : Temp c.g := p.base.choose_spec.temp

theorem reg' {r} (d : r ≤ 5) : Gear.C r c.g := p.part.regular p.toSite.ten d

theorem metric {r} (d : r ≤ 5) {x : X 4} : x ≠ 0 → MetricAt r c.g x :=
  p.temp.gearMetric (p.reg' d)

-- The operator preserves convergence with loss of two orders.
-- In particular take constant sequences.

theorem dE_reg (q : Input n k v a.e h) : Gear.C 1 (dE c.g h.g) :=
  ((p.reg' (by decide)).freeze.dE (Ev.all p.temp) p.temp
    (q.regular p.toSite.ten (by decide)).freeze (Ev.all q.allowed.1) q.allowed.1).reg₀

theorem release (e : T a.ref c = 0) : E c.g - G c - cap a.ref c = 0 ∧ err c = 0 := by
  obtain ⟨y, d⟩ : Has k n (G c) ∧ D c.g (G c) = 0 := by
    cases v
    · exact ⟨(p.label rfl).seen.lower (by linarith only), (p.label rfl).D_eq⟩
    · rw [(bright_nil (p.empty rfl)).2]
      exact ⟨has_zero, D_null _⟩
  have x : D c.g (E c.g) = 0 := funext fun _ => Bianchi (p.metric (by decide))
  change _ + Z a.g (err c) = 0 at e
  have m : Gear.C 1 (E c.g) :=
    ((p.reg' (by decide)).freeze.E (Ev.all p.temp) p.temp).reg₀
  have z := eliminate p.toSite p.part m.2 y p.stamp.level
    (by rw [x, d, p.stamp.D_eq, neg_zero, sub_zero, sub_zero]) (by rw [e, D_null])
  rw [z, Z_null, add_zero] at e
  exact ⟨e, z⟩

end Entry

namespace Spare

variable (p : Spare n k v a c) (q : Input n k v a.e h)
include p q

theorem gas : Has k n (dG c h) ∧ D c.g (dG c h) = -dD c.g h.g (G c) := by
  cases v
  · exact ⟨((p.loaded rfl).ray_seen q.path).lower (by linarith only),
      (p.loaded rfl).ray_D q.path q.allowed.1⟩
  · rw [(ray_nil (p.1.empty rfl) h).2, (bright_nil (p.1.empty rfl)).2, D_null, kickd, map_zero]
    exact ⟨has_zero, neg_zero.symm⟩

end Spare

end

/-! ## Stability under small auxiliary residuals -/

section

variable {k : ℋ ℕ} {r : ℋ ℝ} {a : ℋ Anchor} {c : ℋ Cell}

theorem set_O {s : ℝ} {S : ℋ Met} {b : ℋ Br} (h : O k s c r)
    (t : O k s S r) (p : O k s b r) : O k s (set c S b) r :=
  (h.fst.prod (h.snd.fst.prod (h.snd.snd.fst.prod t))).prod p

variable {S : ℋ Met} {b : ℋ Br} {d : ℋ Vec} {s : ℋ Br} {l : ℋ GasDir} {u : ℋ Frame}

namespace Fleet

theorem lineup (p : Fleet n k v a c) (hv : v = false) : Lineup n k c := by
  refine ⟨⟨p.order, p.room hv⟩, ?_⟩
  obtain ⟨K, b⟩ := p.launch
  refine ⟨|K|+1, by positivity, ?_⟩
  evt [p.has, b] with h b
  exact ⟨h.snd.fst, b.mono (by rw [mul_one]; linarith only [le_abs_self K])⟩

-- Stability of the gas solver, seeing cargo as solving a transport
-- equation with prescribed launch and stress (both components).

private theorem gas_gap (p : Fleet n k v a c) (w : Ev (Stamp n k v a c.g u.cell d s l S b))
    (hu : HasE k n u) (av : Ev (u.Allowed v a.e)) (hj : j ≤ n)
    (hs : O k j (s + tr c.g u.b) r) (hl : O k j (pack (initial u.b - l)) r) :
    O k j (cargo c.g u.b - cargo c.g b) r := by
  by_cases hv : v = true
  · refine (pace_zero hs.nn).congr ((w.and av).mono ?_)
    rintro _ ⟨f, m⟩
    rw [m.2 hv, f.empty hv, sub_self]
  have sail := (p.lineup (Bool.eq_false_iff.mpr hv)).sail
  have t : (11:ℝ) ≤ n := by linarith only [sail.twenty]
  have lb : Laden k b := w.mono fun f => f.gas.lower t
  have lu : Laden k u.b := hu.mono fun m => m.snd.lower t
  suffices h : Reached true k j (cargo c.g u.b - cargo c.g b) r from
    h.beam.prod (h.seen.lower (by linarith only))
  refine sail.arrive hj (laden_sub lu lb) ?_ ?_
  · refine hl.congr (w.mono ?_)
    intro _ f
    rw [← f.init]; rfl
  · have m : Paid true k j (pack (s + tr c.g u.b), 0) r :=
      ⟨Stow.pack_pace hs, pace_zero hs.nn⟩
    refine m.congr ?_
    evt [w, sail.slot, sail.beam lu, sail.beam lb] with f g x y
    have e (z : Br) (hz : Beam z) : ticket c.g (cargo c.g z) = (loadPack (tr c.g z), 0) := by
      rw [g.turn.ticket_eq (z := cargo c.g z) hz]
      simp [cargo]
      rfl
    rw [map_sub, e _ x, e _ y, f.solves]
    exact Prod.ext (show loadPack _ = _ - _ by rw [← map_sub, sub_neg_eq_add, add_comm s])
      (sub_self _).symm

def aux (g : Met) (d : Vec) (s : Br) (l : GasDir) (u : Frame) : Frame.AuxError :=
  (d + D g u.S, s + tr g u.b, pack (initial u.b - l))

private theorem patched (p : Fleet n k v a c)
    (w : Ev (Stamp n k v a c.g u.cell d s l S b))
    (hu : HasE k n u) (av : Ev (u.Allowed v a.e)) (hj : j ≤ n)
    (e : O k j (aux c.g d s l u) r) :
    O k j (set u.cell S b - u) r ∧
    O k j (mom c.g u.b - mom c.g b - (S-u.S)) r := by
  have gas := p.gas_gap w hu av hj e.snd.fst e.snd.snd
  have z : RunTicket k a c.g u.S d S := w.mono fun f => f.cap
  have l' : (j:ℝ) ≤ n := by exact_mod_cast hj
  have t : O k j (S-u.S) r := z.gap p.toPort (by positivity) (by linarith only [l'])
    ((e.fst.lower (by linarith only)).congr (Ev.all (add_comm ..)))
  have m : O k j (u.cell-u.cell) r := (pace_zero e.nn).congr (Ev.all (sub_self _).symm)
  exact ⟨set_O m t (Tide.flip gas.fst), gas.snd.sub t⟩

private theorem algebra (E M N S S' Z : Met) :
    M - N - (S'-S) = (E-N-S'+Z) - (E-M-S+Z) := by abel

private theorem more (E D M N S S' Z : Met) :
    M - N - (S'-S) = (E-(D+N)-S'+Z) - (E-(D+M)-S+Z) := by abel

end Fleet
end

section

variable {k : ℕ} {u : Frame}

private theorem exact_of_gap (hk : 0 < k) {w : Frame} {s : ℝ} (h : O k s (w-u) 0) : w = u := by
  obtain ⟨M, _, b⟩ := h
  have y : Bd k s (w-u) (M*0) := Ev.const_iff.mp b
  rw [mul_zero] at y
  exact sub_eq_zero.mp (Bd.eq_zero y hk)

end

/-! ## Estimates on replacement -/

namespace Fleet

variable {k : ℋ ℕ} {a : ℋ Anchor} {c : ℋ Cell}

theorem stress (p : Fleet n k v a c) : HasE k 10 c.S := p.entry.mono fun l => l.stress

theorem plump (p : Fleet n k v a c) (hv : v = false) (b : Bounded k (n+1) (bright c)) :
    Plump n k c := ⟨p.lineup hv, b⟩

end Fleet

end

-- end internal

public section

/-! ## Public API -/

section Estimates

variable {n : ℕ} {k : ℋ ℕ} {vac : Bool} {a : ℋ Anchor} {c h : ℋ Cell}
  {u : ℋ Frame} {d : ℋ ℝ}

namespace Fleet

/-- With auxiliary residuals small, the replacement only makes a small change.
The reduced residual changes little from the one with the given fields. -/
theorem gap (hc : Fleet n k vac a u.cell) (hu : Ev (Gear.Has k n u))
    (hav : Ev (u.Allowed vac a.e))
    (he : Gear.O k n u.err.2.2 d) :
    Gear.O k n (fill a.ref u.cell - u) d ∧
    Gear.O k n (T a.ref u.cell - (u.err.1 + Z a.g u.err.2.1)) d := /-impl-/ by
  obtain ⟨h, t⟩ := hc.patched (hc.entry.mono fun x => x.stamp) hu hav le_rfl
    (he.congr (Ev.all <| by intro; unfold aux; rw [zero_add, zero_add]; rfl))
  exact ⟨h, t.congr (Ev.all (algebra ..))⟩

/-- Linear auxiliary residuals only need to be small at level 0
for realizing a target to small level-0 error. -/
theorem gap_lin (hn : 20 ≤ n) (hc : Fleet (n+1) k vac a c)
    (hh : Ev (Input n k vac a.e u.cell))
    (hu : Ev (Gear.Has k n u))
    (hav : Ev (u.Allowed vac a.e))
    (he : Gear.O k 0 ((fill a.ref c).derr u).2.2 d) :
    Gear.O k 0 (dfill a.ref c u.cell - u) d ∧
    Gear.O k 0 (dT a.ref c u.cell - ((fill a.ref c).response a.g u).1) d := /-impl-/ by
  obtain ⟨h, t⟩ := (hc.lower hn (by omega)).patched
    ((hc.entry.and hh).mono fun x => (x.1.spare hn).stamp x.2) hu hav (Nat.zero_le _)
    (by rw [Nat.cast_zero]; exact he)
  rw [Nat.cast_zero] at h t
  exact ⟨h, t.congr (Ev.all (more ..))⟩

/-- Lipschitz estimate around any base with enough regularity. -/
theorem increment {c' : ℋ Cell} (hc : Fleet n k vac a c) (hc' : Fleet n k vac a c')
    (hS : Gear.Bounded k n (cap a.ref c))
    (hb : Gear.Bounded k (n+1) (bright c))
    (hh : Gear.O k n (c'-c) d)
    (hg : Gear.O k (n+1) (c'.g-c.g) d) :
    Gear.O k n (fill a.ref c' - fill a.ref c) d ∧
    Gear.O k n (G c' - G c) d := /-impl-/ by
  have g : O k n (glow c' - glow c) d := by
    cases vac
    · have t := (hc.plump rfl hb).increment (hc'.lineup rfl) ⟨hg, hh.snd.fst⟩
      exact t.beam.prod (t.seen.lower (by linarith only))
    · refine (pace_zero hh.nn).congr ?_
      evt [hc.entry, hc'.entry] with x y
      rw [x.glow_nil rfl, y.glow_nil rfl, sub_self]
  have t := hc.toPort.increment hc'.toPort hc.stress hc'.stress hS hh.snd.snd.snd hg
  exact ⟨set_O hh t g.fst, g.snd⟩

/-- First-order expansion, and secant version in a lower norm. -/
theorem secant {c₀ c' : ℋ Cell}
    (hc₀ : Fleet n k vac a c₀) (hc : Fleet n k vac a c) (hc' : Fleet n k vac a c')
    (hS₀ : Gear.Bounded k n (cap a.ref c₀))
    (hb₀ : Gear.Bounded k (n+1) (bright c₀))
    (hS : Gear.Uo k n (cap a.ref c - cap a.ref c₀) 1)
    (hb : Gear.Uo k (n+1) (bright c - bright c₀) 1)
    (h₁ : Gear.Uo k n (c-c₀) 1)
    (h₂ : Gear.Uo k (n+1) (c.g-c₀.g) 1)
    (h₁' : Gear.Uo k n (c'-c₀) 1)
    (h₂' : Gear.Uo k (n+1) (c'.g-c₀.g) 1)
    (hh : Gear.O k n (c'-c) d)
    (hg : Gear.O k (n+1) (c'.g-c.g) d) :
    Gear.o k n (G c' - G c - dG c₀ (c'-c)) d ∧
    Gear.o k n (cap a.ref c' - cap a.ref c - dcap a.ref c₀ (c'-c)) d ∧
    Gear.o k (n-1 : ℝ) (bright c' - bright c - dbright c₀ (c'-c)) d := /-impl-/ by
  have t := hc₀.toPort.secant hc.toPort hc'.toPort hc₀.stress hc.stress hc'.stress
    hS₀ hS h₂ h₂' hh.snd.snd.snd hg
  cases vac
  · obtain ⟨b, g⟩ := (hc₀.plump rfl hb₀).secant (hc'.lineup rfl) (hc.lineup rfl)
      ⟨h₂', h₁'.snd.fst⟩ ⟨h₂, h₁.snd.fst⟩ hb ⟨hg, hh.snd.fst⟩
    exact ⟨g, t, b⟩
  · have m : o k n (residue c' c c₀) d := by
      refine (pace_zero hh.nn).congr ?_
      evt [hc₀.entry, hc.entry, hc'.entry] with z x y
      rw [residue, x.glow_nil rfl, y.glow_nil rfl, z.ray_vac rfl, sub_zero, sub_zero]
    exact ⟨m.snd, t, m.fst.lower (by linarith only)⟩

/-- Estimate on the linearized replacement at all integer levels.
For cap and gas gains see the separate statements. -/
theorem dfilled_O (hc : Fleet n k vac a c)
    (hS : Gear.Bounded k n (cap a.ref c))
    (hb : Gear.Bounded k (n+1) (bright c))
    (hh : Ev (Input n k vac a.e h))
    {j : ℕ} (hj : j ≤ n) (hd : Gear.O k j h d) (hg : Gear.O k (j+1) h.g d) :
    Gear.O k j (dfill a.ref c h) d := /-impl-/ by
  have l : (j:ℝ) ≤ n := by exact_mod_cast hj
  have z := hc.toPort.dcap_bound hc.stress hS
    (hh.mono fun t => t.has.snd.snd.snd.lower hc.toPort.ten)
    (hh.mono fun t => t.has.fst.lower hc.toPort.ten)
    (by positivity) (by linarith only [l]) hd.snd.snd.snd hd.fst
  have y : O k j (dbright c h) d := by
    cases vac
    · exact ((hc.plump rfl hb).ray_reach (hh.mono fun t => t.path) hj ⟨hg, hd.snd.fst⟩).beam
    · exact (pace_zero hd.nn).congr
        (hc.entry.mono fun t => (ray_nil (t.empty rfl) h).1.symm)
  exact set_O hd z y

end Fleet
end Estimates

section Ordinary

variable {n k : ℕ} {vac : Bool} {a : Anchor} {c h : Cell} {u : Frame}

namespace Entry

theorem filled_has (hc : Entry n k vac a c) : Gear.Has k n (fill a.ref c) := /-impl-/
  hc.stamp.has

theorem filled_allowed (hc : Entry n k vac a c) :
    (fill a.ref c).Allowed vac a.e := /-impl-/
  hc.stamp.allowed

theorem filled_aux (hc : Entry n k vac a c) :
    (fill a.ref c).err.2.2 = 0 := /-impl-/
  Prod.ext (hc.stamp.D_eq.trans neg_zero) (Prod.ext
    (hc.stamp.solves.trans neg_zero) (pack_eq hc.stamp.init))

/-- Exact recovery of a choice of auxiliary fields. -/
theorem filled_eq (hc : Entry n k vac a u.cell) (hu : Gear.Has k n u)
    (hav : u.Allowed vac a.e) (he : u.err.2.2 = 0) :
    fill a.ref u.cell = u := /-impl-/
  exact_of_gap hc.pos (hc.fleet.gap (Ev.all hu) (Ev.all hav)
    ((pace_zero (Ev.all le_rfl)).congr (Ev.all he.symm))).1

theorem T_symm (hc : Entry n k vac a c) : (T a.ref c).Symm := /-impl-/ by
  have e := E_symm (hc.reg' (by decide)) hc.temp
  exact ((e.sub mom_symm).sub hc.stamp.sym).add (Z_symm _)

/-- Elimination of the gauge variable using Bianchi. -/
theorem T_zero (hc : Entry n k vac a c) :
    T a.ref c = 0 ↔ (fill a.ref c).err = 0 := /-impl-/ by
  constructor
  · intro h
    obtain ⟨y, z⟩ := hc.release h
    exact Prod.ext y (Prod.ext z hc.filled_aux)
  · intro h
    change (fill a.ref c).err.1 + Z a.g (fill a.ref c).err.2.1 = 0
    rw [h]
    exact (zero_add _).trans (Z_null _)

theorem filled_idem (hc : Entry n k vac a c) :
    fill a.ref (fill a.ref c).cell = fill a.ref c := /-impl-/
  Entry.filled_eq ⟨hc.toSite, hc.stamp.has.fst, hc.stamp.allowed.1, hc.gentle⟩
    hc.stamp.has hc.stamp.allowed hc.filled_aux

section Linear

-- One level spare at the base; enough for the brightness loss.

theorem dfilled_has (hn : 20 ≤ n) (hc : Entry (n+1) k vac a c)
    (hh : Input n k vac a.e h) :
    Gear.Has k n (dfill a.ref c h) := /-impl-/
  ((hc.spare hn).stamp hh).has

theorem dfilled_allowed (hn : 20 ≤ n) (hc : Entry (n+1) k vac a c)
    (hh : Input n k vac a.e h) :
    (dfill a.ref c h).Allowed vac a.e := /-impl-/
  ((hc.spare hn).stamp hh).allowed

theorem response (hn : 20 ≤ n) (hc : Entry (n+1) k vac a c)
    (hh : Input n k vac a.e h) :
    (fill a.ref c).response a.g (dfill a.ref c h) = (dT a.ref c h, 0) := /-impl-/
  Prod.ext rfl ((hc.spare hn).aux hh)

theorem dfilled_eq (hn : 20 ≤ n) (hc : Entry (n+1) k vac a c)
    (hh : Input n k vac a.e u.cell) (hu : Gear.Has k n u)
    (hav : u.Allowed vac a.e)
    (he : ((fill a.ref c).derr u).2.2 = 0) :
    dfill a.ref c u.cell = u := /-impl-/
  exact_of_gap hc.pos (hc.fleet.gap_lin hn (Ev.all hh) (Ev.all hu) (Ev.all hav)
    ((pace_zero (Ev.all le_rfl)).congr (Ev.all he.symm))).1

theorem dT_symm (hn : 20 ≤ n) (hc : Entry (n+1) k vac a c)
    (hh : Input n k vac a.e h) :
    (dT a.ref c h).Symm := /-impl-/
  let p := hc.spare hn
  let e := dE_symm (p.1.reg' (by decide)) p.1.temp (hh.regular p.1.toSite.ten (by decide))
    hh.allowed.1
  ((e.sub (dmom_symm.add mom_symm)).sub (p.stamp hh).sym).add (Z_symm _)

/-- Linear gauge elimination for conserved forcing. -/
theorem conserved (hn : 20 ≤ n) (hc : Entry (n+1) k vac a c)
    (hc0 : T a.ref c = 0) (hh : Input n k vac a.e h)
    (he : D c.g (dT a.ref c h) = 0) :
    (fill a.ref c).derr (dfill a.ref c h) = (dT a.ref c h, 0) := /-impl-/ by
  have p := hc.spare hn
  have b : D c.g (dE c.g h.g) = -dD c.g h.g (E c.g) :=
    eq_neg_of_add_eq_zero_left <| funext fun _ =>
      dBianchi (p.1.metric (by decide)) ((hh.regular p.1.toSite.ten (by decide)).2 _)
        (fun _ => Eventually.of_forall hh.allowed.1)
  have e := (p.1.release hc0).1
  have w := p.stamp hh
  have l : err h = 0 := by
    refine eliminate p.1.toSite hh (p.1.dE_reg hh).2 (p.gas hh).1 w.level ?_ he
    rw [b, (p.gas hh).2, w.D_eq, kickd, kickd, kickd,
      sub_eq_iff_eq_add.mp (sub_eq_zero.mp e), map_add]
    abel
  refine Prod.ext ?_ (Prod.ext l (p.aux hh))
  change _ = _ + Z a.g (err h)
  rw [l, Z_null, add_zero]
  rfl

/-- Linearity on admissible inputs. -/
theorem lin (hn : 20 ≤ n) (hc : Entry (n+1) k vac a c)
    {h₁ h₂ : Cell} (hh₁ : Input n k vac a.e h₁) (hh₂ : Input n k vac a.e h₂)
    (s t : ℝ) :
    let h := s • h₁ + t • h₂
    dT a.ref c h = s • dT a.ref c h₁ + t • dT a.ref c h₂ ∧
    dfill a.ref c h = s • dfill a.ref c h₁ + t • dfill a.ref c h₂ ∧
    dG c h = s • dG c h₁ + t • dG c h₂ := /-impl-/ by
  have p := hc.spare hn
  have r : ray c (s•h₁+t•h₂) = s • ray c h₁ + t • ray c h₂ := by
    cases vac
    · exact (p.loaded rfl).ray_lin hh₁.path hh₂.path s t
    · simp [p.1.ray_vac rfl]
  have d : dG c (s•h₁+t•h₂) = s • dG c h₁ + t • dG c h₂ := congrArg Prod.snd r
  have w := p.1.toSite.ten
  have b := p.1.toSite.d_lin p.1.stress
    (u := h₁) (w := h₂)
    (hh₁.has.snd.snd.snd.lower w) (hh₁.has.fst.lower w)
    (hh₂.has.snd.snd.snd.lower w) (hh₂.has.fst.lower w) s t
  have l : dfill a.ref c (s•h₁+t•h₂) = s • dfill a.ref c h₁ + t • dfill a.ref c h₂ :=
    Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl b))) (congrArg Prod.fst r)
  refine ⟨?_, l, d⟩
  -- `dT` is the main component of frame response; use response linearity.
  obtain ⟨_, m⟩ := p.1.dock
  have live : Lifts.Live (fill a.ref c, a.g) :=
    ⟨⟨five w p.1.filled_has, five w (m.has.lower ((lt_add_one _).le.trans fuel_ok))⟩,
      p.1.temp, m.temp⟩
  have test {u} (q : Input n k vac a.e u) : Lifts.Test (dfill a.ref c u) :=
    ⟨five w (hc.dfilled_has hn q), q.allowed.1⟩
  have e := live.lin (test hh₁) (test hh₂) s t
  rw [← l] at e
  exact congrArg Prod.fst e

end Linear

section CSS

theorem scale_fill (hc : Entry n k vac a c) (ha : Gear.CSS a.g)
    (s : ℝ) (hs : 0 < s) :
    fill a.ref (Gear.scale s c) = Gear.scale s (fill a.ref c) := /-impl-/ by
  have e : bright (scale s c) = scale s (bright c) := by
    cases vac
    · exact (hc.label rfl).scale_bright hs
    · rw [(bright_nil (vac_scale (hc.empty rfl))).1, hc.stamp.empty rfl]; rfl
  unfold fill
  rw [cap_scale ha hs, e]
  rfl

theorem scale_dfill (hn : 20 ≤ n) (hc : Entry (n+1) k vac a c)
    (hh : Input n k vac a.e h) (ha : Gear.CSS a.g)
    (s : ℝ) (hs : 0 < s) :
    dfill a.ref (Gear.scale s c) (Gear.scale s h) = Gear.scale s (dfill a.ref c h) := /-impl-/ by
  have p := hc.spare hn
  have e : dbright (scale s c) (scale s h) = scale s (dbright c h) := by
    cases vac
    · exact (p.loaded rfl).scale_ray hh.path hs
    · rw [(ray_nil (vac_scale (p.1.empty rfl)) _).1, (p.stamp hh).empty rfl]; rfl
  unfold dfill
  rw [dcap_scale ha hs, e]
  rfl

end CSS
end Entry

end Ordinary

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
