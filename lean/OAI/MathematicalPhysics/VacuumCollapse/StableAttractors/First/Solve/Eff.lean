module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.EffDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Troupe -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveFreeze -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveLift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Solver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

-- internal

/-!
# Stationary effective solutions; closing cycles

`corrector`, `retract`, `cycle`: applications of the solver to [V]
C7–8. Here
"stationary" means continuously self-similar.

`Rest`: near a stationary seed, linear solver with estimates on
all periods, also for stationary corrections. `ReturnRig`: along a path
of seeds, choose a nonlinear solver to retract to usable stationary
solutions. Use the same high and low frequency arguments in both
(`Pier.peak`, `Pier.cert`). For cycles the preparations are in
`Troupe`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

-- Price notation: ¤ and ¤[hs] for price only (optional ¤{ids} to unfold).

open scoped Budget -- internal

noncomputable section

open scoped Dominance

open Red

-- begin internal

open scoped FastGear

section
open scoped Price

/-! ## Near a stationary seed -/

def arm : ℝ := (lip + 1) / 2

lemma arm_gap : lip < arm := by unfold arm; price only [lip_range.2]
lemma arm_lt : arm < 1 := by unfold arm; price only [lip_range.2]

def mast (g : Met) : Anchor := ⟨lip, arm, g⟩

variable {n N : ℕ} {U : Frame} {s : ℝ}

lemma Seed.regular (h : Seed N U) {k : ℕ} (l : s ≤ N) : Gear.Has k s U :=
  (h.reg.has h.css.periodic).lower l

section

variable {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Gear.Lawful F]

/-- Stationary input close to a stationary limit with regularity s. -/
structure At (s : ℝ) (f : ℋ F) (g : F) : Prop where
  reg : Gear.Has 1 s g
  fix : Gear.CSS g
  css : Ev (Gear.CSS f)
  close : Gear.o 1 s (f - g) 1

namespace At

variable {f : ℋ F} {g : F}

lemma lower (h : At s f g) {t : ℝ} (l : t ≤ s) : At t f g :=
  ⟨h.reg.lower l, h.fix, h.css, h.close.lower l⟩

lemma tiny (h : At s f g) (k : ℋ ℕ) : Gear.Uo k s (f - g) 1 :=
  (h.close.uloc (Ev.all Nat.one_pos)).changePeriod
    (h.css.mono fun c => (c.sub h.fix).periodic)

lemma bounded (h : At s f g) (k : ℋ ℕ) : Gear.Bounded k s f :=
  ((h.close.big.lhs h.reg.bounded).uloc (Ev.all Nat.one_pos)).changePeriod
    (h.css.mono fun c => c.periodic)

lemma freeze [Gear.Thin F] (h : At s f g) (l : 4 + (n : ℝ) < s) :
    Gear.Freeze n f g :=
  (h.tiny 1).stripLim.freeze (h.bounded 1).has h.reg l

lemma strip (h : At s f g) (i : ℋ ℤ) :
    Gear.StripLim s (Gear.scale (2 ^ i) f) g := by
  apply Gear.Pace.stripLim (k := 1)
  refine (h.tiny 1).congr ?_
  evt [h.css] with c
  rw [c _ (by positivity)]

end At
end

variable {u : ℋ Frame} {k : ℋ ℕ} {g : ℋ Met}

lemma At.met (h : At s u U) : At s u.g U.g :=
  ⟨h.reg.fst.fst, h.fix.fst.fst, h.css.mono (fun b => b.fst.fst), h.close.fst.fst⟩

/-- Stationary solution near a stationary seed. We want a solver
at height `n`, so ask for closeness through `fuel n`. -/
structure Rest (N n : ℕ) (U : Frame) (u : ℋ Frame) : Prop where
  lo : 200 ≤ n
  hi : fuel n ≤ N
  seed : Seed N U
  near : At (fuel n) u U
  allowed : Ev (u.Allowed false lip)
  solved : Ev (u.err = 0)

/-- Specify also the background metric for the anchor. We need not
anchor at the seed itself, or even at the solution itself. -/
structure Pier (N n : ℕ) (U : Frame) (u : ℋ Frame) (g : ℋ Met) : Prop
    extends Rest N n U u where
  sym : Ev g.Symm
  bg : At (fuel n) g U.g

lemma Seed.rest (h : Seed N U) (lo : 200 ≤ n) (hi : fuel n ≤ N) :
    Rest N n U U :=
  ⟨lo, hi, h, ⟨h.regular ¤[hi], h.css, Ev.all h.css, Gear.pace_refl (Ev.all zero_le_one)⟩,
    Ev.all h.allowed, Ev.all h.solved⟩

lemma Rest.fits (h : Rest N n U u) : n ≤ N :=
  le_trans (b := fuel n) ¤{fuel} h.hi

lemma Rest.self (h : Rest N n U u) : Pier N n U u u.g :=
  ⟨h, h.allowed.mono (fun b => b.1.1), h.near.met⟩

lemma Rest.room (h : Rest N n U u) (hk : Ev (0 < k)) : Roomy n k u.g := by
  have a := h.near.met.lower (t := n + 1) ¤{fuel}
  exact Roomy.of_strip ¤[h.lo] hk (a.bounded k).has h.self.sym
    (fun i => ⟨U.g, a.reg, h.seed.temporal, gentle_lower h.seed.gentle h.fits, a.strip i⟩)

namespace Pier

lemma moored (h : Pier N n U u g) (hk : Ev (0 < k)) :
    Moored n k (mast g) :=
  Moored.of_strip lip_range.1 arm_gap arm_lt hk (h.bg.bounded k).has h.sym
    (fun i => ⟨U.g, h.bg.reg, h.seed.temporal, h.seed.pole, h.bg.strip i⟩)

lemma camp (h : Pier N n U u g) (hk : Ev (0 < k)) :
    Camp n false k (mast g) u.cell ∧
    Ev (fill (mast g).ref u.cell = u ∧ T (mast g).ref u.cell = 0) := by
  have a := (h.moored hk).c_port ¤[h.lo]
  have b : Gear.Uo k (fuel n) (u.g - g) 1 :=
    (h.near.met.tiny k).trans' (h.bg.tiny k)
  exact Camp.exact (a.c_move h.self.sym (b.lower ¤{fuel}))
    (fun _ => h.room hk) ((h.near.bounded k).lower ¤{fuel})
    h.allowed h.solved

lemma eqn (h : Pier N n U u g) :
    Ev (fill (mast g).ref u.cell = u ∧ T (mast g).ref u.cell = 0) :=
  (h.camp (k := 1) (Ev.all Nat.one_pos)).2

/-- High-frequency prescription at any (varying) period, given
stationary symbols over a seed family. -/
lemma peak {V : ℝ → Frame} {p : ℝ → Coat} {y : ℋ ℝ} {t : ℝ}
    (h : Pier N n (V t) u g)
    (p₀ : Garb true 1 (ladder n) (fun y => (V y).g) (fun y => (V y).g) p)
    (l : Cv y t) (hk : Ev (0 < k)) :
    Peak n false (ladder n) k (mast g) u.cell (p y) :=
  ⟨(h.camp hk).1, p₀.crest l
    (h.bg.css.mono fun c => c.periodic)
    (h.near.met.css.mono fun c => c.periodic)
    (h.bg.freeze (n := 10) ¤{fuel}).frost
    (h.near.met.freeze (n := 10) ¤{fuel}).frost
    (Ev.all (.inr rfl)), h.lo⟩

/-- Low-frequency challenge solved since still near the seed. -/
lemma cert {A : Atom.Choir} {D ε C : ℝ} {H : ℕ → Lift.Op}
    (h : Pier N n U u g) (hk : Ev (0 < k))
    (l : Lift.Stationary A D ε N U H C) :
    Ev (Lift.Cert A D ε k (fill (mast g).ref u.cell) g (H k)) := by
  have b := l.cert k u g hk (h.camp hk).1.temporal
    (by evt [h.near.css, h.bg.css] with a b; exact a.prod b)
    ((h.near.freeze (n := 5) ¤{fuel}).prod (h.bg.freeze ¤{fuel}))
  evt [b, h.eqn] with b e
  rwa [e.1]

end Pier

lemma seed_garb {V : ℝ → Frame} (lo : 200 ≤ n) (hi : n ≤ N) (h : ∀ t, Seed N (V t))
    (c : Gear.ContinuousOn 1 20 V Set.univ) :
    ∃ p, Garb true 1 (ladder n) (fun y => (V y).g) (fun y => (V y).g) p :=
  css_garb (ladder_keys n) n (ladder_max n)
    (fun y => ⟨((h y).regular ¤[lo, hi]).fst.fst,
      (h y).temporal, (h y).css.fst.fst, gentle_lower (h y).gentle hi⟩) c.fst.fst

/-! ## Solvability -/

/-- Stage and equivariance at any varying period. -/
lemma Rest.stage (h : Rest N n U u) (hk : Ev (0 < k)) :
    ∃ (p : ℋ Coat) (L : ℋ LiftOp),
      Stage n false (ladder n) k (mast u.g) u.cell p L ∧ Still (ladder n) k (mast u.g) p L := by
  obtain ⟨p, b⟩ := seed_garb (V := fun _ => U) h.lo h.fits (fun _ => h.seed)
    (Gear.continuousOn_of_tiny fun _ _ _ _ _ => Gear.pace_refl (Ev.all zero_le_one))
  have pk := h.self.peak (V := fun _ => U) b (cv_const (a := (0 : ℝ))) hk
  obtain ⟨A, D, ε, e, c, hc, w⟩ := challenge (J := Unit)
    (fun _ => k) (fun _ => mast u.g) (fun _ => u.cell) (fun _ => p 0)
    (Sat.const True) (fun _ _ => pk)
  obtain ⟨L, C, pos, l⟩ := Lift.stationary A D e ¤[h.lo, h.fits] h.seed
  have d : Load N false k lip (L k) := load_cost pos (hk.mono (l.cost _))
  have load := d.lower h.fits (Ev.all (le_refl lip))
  exact ⟨_, _, ⟨pk, load, c, hc, w () trivial _ load (h.self.cert hk l)⟩,
    h.near.met.css, Ev.all ((b.good _).toStyle.period id (.inr rfl)), hk.mono (l.equi _)⟩

/-- Recover fuel via the linear solver. For each sequence of periods
the cost is uniformly bounded; thus any huge cost works. -/
lemma Rest.power (h : Rest N n U u) {m : ℕ} (lo : 100 ≤ m) (hi : m + 50 ≤ n) :
    Ev (Fuel m u) := by
  unfold Fuel
  refine Ev.exists_iff.mpr ⟨(fun [Cur] => (Cur.n : ℝ)), Ev.forall_imp.mpr fun k hk => ?_⟩
  obtain ⟨_, _, s, _⟩ := h.stage hk
  obtain ⟨C, _, R, a, _⟩ := s.pass (active_ladder lo hi)
  evt [a, h.self.eqn, huge_index C] with a e g
  refine ⟨R, fun f fs fr => ?_⟩
  have w := a f ⟨fs, fr⟩
  rw [← e.1]
  exact ⟨w.allowed, w.response, (w.bound _ le_rfl (ladder_mem ¤[hi])).1.mono
    (mul_le_mul_of_nonneg_right g (Gear.norm_nonneg ..))⟩

lemma Rest.usable (h : Rest N n U u) {m : ℕ} (l : m + 4200 ≤ n)
    (r : Ev (Gear.C (fee m) u)) : Ev (Usable m u) := by
  obtain ⟨_, d⟩ := h.self.moored (k := 1) (Ev.all Nat.one_pos)
  obtain ⟨_, b⟩ := h.room (k := 1) (Ev.all Nat.one_pos)
  have f : Ev (∀ j ∈ Set.Icc 10000 m, Fuel (j + 4000) u) :=
    (Ev.forall_mem_finite (Set.finite_Icc ..)).mpr fun j jl => h.power ¤ ¤[jl.2, l]
  evt [d, b, f, r, h.near.css, h.allowed, h.solved] with d b f r c a e
  exact ⟨r, c, a, e, b.temp, d.pole, gentle_lower ⟨_, b.gentle⟩ ¤[l],
    fun j lo hi => f j ⟨lo, hi⟩⟩

end

section

/-! ## Retraction -/

variable {p : ℕ} {U : Frame} {t : ℝ} {r : ℋ ℝ} {z : ℋ Frame}

/-- Input near a label and stationary seed. -/
structure Near (p : ℕ) (t : ℝ) (U : Frame) (r : ℋ ℝ) (z : ℋ Frame) : Prop where
  adm : Ev (Admissible p z)
  label : Cv r t
  close : Gear.o 1 p (z - U) 1

lemma Near.css (h : Near p t U r z) : Ev (Gear.CSS z) :=
  h.adm.mono fun a => a.2.1

lemma Near.add (h : Near p t U r z) {v : Frame} (hv : Admissible p v)
    {a : ℋ ℝ} (ha : Cv a 0) : Near p t U r (z + a • v) := by
  refine ⟨h.adm.mono (fun w => ⟨w.1.add (hv.1.smul _), w.2.1.add (hv.2.1.smul _),
    w.2.2.add (hv.2.2.smul _)⟩), h.label, ?_⟩
  exact (h.close.add (hv.1.bounded.cv_smul ha)).congr (Ev.all (sub_add_eq_add_sub ..))

lemma cv_small {x y : ℋ ℝ} (c : Cv y 0) (l : Ev (|x| < y)) : Cv x 0 :=
  Soft.cv (by dominance only [c.soft, l])

lemma near_ball {d : ℋ ℝ} (hd : Cv d 0)
    (a : Admissible p U) (b : Ev (Admissible p z))
    (l : Ev (|r - t| < d)) (g : Ev (Gear.norm 1 p (z - U) < d)) :
    Near p t U r z :=
  ⟨b, by simpa only [sub_add_cancel, zero_add] using (cv_small hd l).add_const t,
    Gear.tiny_of_norm (b.mono fun w => w.1.sub a.1)
      (hd.soft.smaller (g.mono le_of_lt) (Ev.all (Gear.norm_nonneg ..))).cv⟩

lemma tangent_kernel {k : ℕ} {b : Bool} {a : Anchor} {x : Cell} {v : Frame}
    (e : Entry (20 + 1) k b a x)
    (hr : Gear.Has k 21 v) (ha : v.Allowed b a.e)
    (hv : (fill a.ref x).derr v = 0) :
    linFill k b a x v.cell = v ∧ linT k b a x v.cell = 0 := by
  have r : Gear.Has k ((20 : ℕ) : ℝ) v := hr.lower ¤
  have i : Input 20 k b a.e v.cell :=
    ⟨r.fst, hr.fst.fst.lower ¤, ha.1⟩
  have f := e.dfilled_eq le_rfl i r ha (by rw [hv]; rfl)
  have l := e.response le_rfl i
  rw [f, Frame.response, hv] at l
  have z : 0 + Z a.g 0 = dT a.ref x v.cell := congrArg Prod.fst l
  rw [Z_nil, zero_add] at z
  rw [linFill_eq e i, linT_eq e i]
  exact ⟨f, z.symm⟩

end

section

/-! ### Choosing stages

`m`: target parameter (of `Usable`). Output regularity `q₀`,
input regularity `p₀`, stage height `n₀`. -/

-- Thus ReturnRig etc have first parameter m.

variable (m : ℕ)
local notation "q₀" => fee m
local notation "p₀" => (8 * q₀ : ℕ)
local notation "n₀" => (q₀ + 100 : ℕ)

/-- High and low prescriptions over a seed path so that for each limit
label `t`, if `(r,z)` is near `(t,V t)`, the prescription at label `r`
works for solving at the base `V t`, even using the metric of `z` itself
as background (important for defining a single return map). -/
structure ReturnRig (V : ℝ → Frame) (P : ℝ → Coat) (L : ℝ → LiftOp) : Prop where
  seed : ∀ t, Seed (fee q₀) (V t)
  garb : Garb true 1 (ladder n₀) (fun y => (V y).g) (fun y => (V y).g) P
  band : Band true (fee q₀) false 1 lip L
  base {t : ℝ} {r : ℋ ℝ} {z : ℋ Frame} : Near p₀ t (V t) r z →
    Stage n₀ false (ladder n₀) 1 (mast z.g) (V t).cell (P r) (L r) ∧
      Ev (fill (mast z.g).ref (V t).cell = V t ∧ T (mast z.g).ref (V t).cell = 0)

variable {V : ℝ → Frame}

structure Query where
  r : ℝ
  s : ℝ
  z : Frame

theorem rig_exists (h : ∀ t, Seed (fee q₀) (V t))
    (c : Gear.ContinuousOn 1 p₀ V Set.univ) :
    ∃ P L, ReturnRig m V P L := by
  have reg : ∀ x ∈ Set.univ, Gear.Has 1 p₀ (V x) := fun x _ => (h x).regular ¤{fee}
  have hn : n₀ ≤ fee q₀ := ¤{fee}
  obtain ⟨P, b⟩ := seed_garb ¤{fee} hn h (c.lower reg ¤{fee})

  -- Index the low-lift problem by (r, s, z). Allow solving at the
  -- base V(s), with s close to r and z close to V(s). This gives a
  -- Sat-family capturing all uses near all limit labels t.
  let test (j : ℋ Query) :=
    Ev (Admissible p₀ j.z) ∧ Cv (j.s - j.r) 0 ∧ Cv (Gear.norm 1 p₀ (j.z - V j.s)) 0
  have sat : Sat test :=
    (Sat.ev (fun j : Query => Admissible p₀ j.z)).and
      ((sat_cv (fun j : Query => j.s - j.r) 0).and
        (sat_cv (fun j : Query => Gear.norm 1 p₀ (j.z - V j.s)) 0))
  have pi (t : ℝ) (j : ℋ Query) (hz : test j) (l : Cv j.r t) :
      Pier (fee q₀) n₀ (V t) (V j.s) j.z.g := by
    have v : Cv j.s t := by simpa only [sub_add_cancel, zero_add] using hz.2.1.add l
    have u := c.toTiny reg trivial v (Ev.all trivial)
    have y := (Gear.tiny_of_norm (hz.1.mono fun w => w.1.sub (reg _ trivial)) hz.2.2).trans u
    have e : (fuel n₀ : ℝ) ≤ p₀ := ¤{fuel fee}
    have vu : At p₀ (V j.s) (V t) :=
      ⟨reg t trivial, (h t).css, Ev.all (h _).css, u⟩
    have vz : At p₀ j.z (V t) :=
      ⟨reg t trivial, (h t).css, hz.1.mono (fun w => w.2.1), y⟩
    exact ⟨⟨¤{fee}, ¤{fuel fee}, h t, vu.lower e, Ev.all (h _).allowed, Ev.all (h _).solved⟩,
      hz.1.mono (fun w => w.2.2.1.1), (vz.lower e).met⟩

  have hk : Ev (0 < (1 : ℕ)) := Ev.all Nat.one_pos
  obtain ⟨L, d, a⟩ := choose_band (e := lip) (css := true) sat (fun j => j.r)
    (fun j => mast j.z.g) (fun j => (V j.s).cell) (fun j => P j.r) hn
    (fun t j hz l => ⟨(pi t j hz l).peak b l hk, Ev.all le_rfl⟩)
    (fun t A D _ e => by
      obtain ⟨H, C, pos, w⟩ := Lift.stationary A D e ¤{fee} (h t)
      exact ⟨H 1, load_cost pos (Ev.all (w.cost 1 Nat.one_pos)),
        fun _ => w.equi 1 Nat.one_pos,
        fun j hz l => (pi t j hz l).cert hk w⟩)
  refine ⟨P, L, h, b, d, ?_⟩
  intro t r z near
  have w : test ⟨r, t, z⟩ := ⟨near.adm,
    by simpa only [sub_self] using near.label.const_sub t, near.close.norm_cv⟩
  exact ⟨a t _ w near.label, (pi t _ w near.label).eqn⟩

/-! ### The return map -/

def tuck (P : ℝ → Coat) (L : ℝ → LiftOp) (r : ℝ) (z : Frame) :=
  kick 1 (q₀ + 50) (q₀ + 50) (mast z.g) z.cell (P r) (L r)

def returnMap (P : ℝ → Coat) (L : ℝ → LiftOp) (r : ℝ) (z : Frame) :=
  fill (mast z.g).ref (tuck m P L r z)

namespace ReturnRig

lemma key : Active n₀ (ladder n₀) (q₀ + 10) :=
  active_ladder ¤{fee} ¤

variable {m} {P : ℝ → Coat} {L : ℝ → LiftOp} (h : ReturnRig m V P L)
variable {t : ℝ} {r : ℋ ℝ} {z : ℋ Frame}
include h

lemma adm (t : ℝ) : Admissible p₀ (V t) :=
  ⟨(h.seed t).regular ¤{fee}, (h.seed t).css, (h.seed t).allowed⟩

lemma fire (hz : Near p₀ t (V t) r z) :
    Shot n₀ false (ladder n₀) 1 (q₀ + 50) (mast z.g) (V t).cell z.cell
      (P r) (L r) (tuck m P L r z) :=
  (h.base hz).1.shoot (active_ladder ¤{fee} ¤)
    (Gear.pace_vanish ((h.base hz).2.mono And.right) (Ev.all zero_le_one))
    (hz.close.fst.lower ¤{fee})
    (hz.adm.mono fun a => a.2.2.1)

lemma fix (t : ℝ) : returnMap m P L t (V t) = V t := by
  have hz : Near p₀ t (V t) t (V t) :=
    ⟨Ev.all (h.adm t), cv_const, Gear.pace_refl (Ev.all zero_le_one)⟩
  obtain ⟨e, u⟩ := Ev.const_iff.mp (h.base hz).2
  unfold returnMap tuck
  rwa [kick_fixed u]

lemma close (hz : Near p₀ t (V t) r z) :
    Gear.o 1 q₀ (returnMap m P L r z - V t) 1 :=
  ((h.fire hz).close_fill.lower ¤).congr ((h.base hz).2.mono fun g => congrArg (_ - ·) g.1)

lemma returns (hz : Near p₀ t (V t) r z) :
    Ev (Usable m (returnMap m P L r z)) := by
  have f := h.fire hz
  have c := f.css (key m) ¤
    (h.band.still h.garb (hz.css.mono fun b => b.fst.fst))
    (Ev.all (h.seed t).css.fst) (hz.css.mono fun b => b.fst)
  -- Thus another Rest setup (at lower height), giving Usable.
  have b : Rest (fee q₀) (m + 4200) (V t) (returnMap m P L r z) :=
    ⟨¤, ¤{fuel fee}, h.seed t, ⟨(h.seed t).regular ¤{fuel fee}, (h.seed t).css,
      c, (h.close hz).lower ¤{fuel fee}⟩, f.valid, f.solved⟩
  exact b.usable le_rfl (f.camp.filled.has.mono fun w => w.c ¤)

/-! ### Stability -/

variable {d r' : ℋ ℝ} {z' : ℋ Frame}

lemma drift (hz : Near p₀ t (V t) r z) (a : Gear.O 1 p₀ (z' - z) d) :
    Drift 1 (q₀ + 10) (mast z.g) (mast z'.g) (V t).cell d := by
  refine ⟨Ev.all ⟨rfl, rfl⟩, .inl ⟨(a.fst.fst.uloc (Ev.all Nat.one_pos)).lower
    ¤{fuel fee}, Gear.pace_nil ?_ (Ev.all zero_le_one)⟩⟩
  exact (h.base hz).2.mono fun g => congrArg Frame.S g.1.symm

lemma lip_bound (hz : Near p₀ t (V t) r z) (hz' : Near p₀ t (V t) r' z') :
    Ev (Gear.norm 1 q₀ (returnMap m P L r z - returnMap m P L r' z') ≤
      Cur.n * (|r - r'| + Gear.norm 1 p₀ (z - z'))) := by
  have c := (h.close hz).trans' (h.close hz')
  refine lip_of_small (i := r) (j := r') huge_index (hz.close.trans' hz'.close).has c.big
    (fun _ => ⟨c, fun _ hd l a => ?_⟩)
  exact ((h.fire hz').change (h.fire hz) (key m) ¤ hd
    (h.band.shift h.garb hz'.label hz.label a.nn l ¤{fee})
    (h.drift hz' a.big) (a.fst.lower ¤{fee})).lower ¤

/-- Tangential derivative is identity. The tangent gives a silent
displacement of the cell, which in turn recovers that tangent exactly
upon linearized filling. Thus can apply `Shot.secant`. -/
lemma tangent (hz : Near p₀ t (V t) r z)
    {v : Frame} (hv : Admissible p₀ v) (he : (V t).derr v = 0)
    {a : ℋ ℝ} (ha : Cv a 0) :
    Gear.o 1 q₀ (returnMap m P L r (z + a • v) - returnMap m P L r z - a • v) |a| := by
  have k : Ev (linFill 1 false (mast z.g) (V t).cell v.cell = v ∧
      linT 1 false (mast z.g) (V t).cell v.cell = 0) := by
    evt [(h.base hz).1.entry, (h.base hz).2] with e f
    exact tangent_kernel (e.lower (by decide) ¤{fee})
      (hv.1.lower ¤{fee}) hv.2.2 (by rwa [f.1])
  have b := hv.1.bounded.smul_one a
  have l := (h.fire hz).secant (h.fire (hz.add hv ha)) (key m) ¤
    (d := |a|) (by simpa only [abs_zero] using ha.abs)
    (h.band.shift h.garb hz.label hz.label b.nn
      (by simp only [dist_self]; dominance only) ¤{fee})
    (h.drift hz (b.congr (Ev.all (add_sub_cancel_left ..).symm)))
    (w := a • v.cell)
    ⟨Ev.all (hv.2.2.1.smul _), k.mono fun c => by rw [map_smul, c.2, smul_zero],
      b.fst.lower ¤{fee}⟩
    (Gear.pace_nil (Ev.all (add_sub_cancel_left ..)) b.nn)
  exact (l.lower ¤).congr (k.mono fun c => by rw [map_smul, c.1]; rfl)

/-- Convert to ordinary neighborhoods, using a positive infinitesimal. -/
lemma retracts (t : ℝ) : Retracts m p₀ q₀ (returnMap m P L) t (V t) := by
  obtain ⟨d, c, e⟩ := exists_pos_cv_zero
  refine ⟨h.fix t, ?_, ?_⟩
  · apply Ev.const_iff.mp
    refine Ev.exists_iff.mpr ⟨d, Ev.exists_iff.mpr ⟨(fun [Cur] => (Cur.n : ℝ)), Ev.and e ?_⟩⟩
    simp only [Ev.forall_iff, Ev.imp_iff, Ev.and_iff]
    intro r z a b l
    have hz := near_ball c (h.adm t) a b l
    exact ⟨h.returns hz, fun _ _ u v w => h.lip_bound hz (near_ball c (h.adm t) u v w)⟩
  · intro v hv he ε hp
    apply Ev.const_iff.mp
    refine Ev.exists_iff.mpr ⟨d, Ev.and e ?_⟩
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro r z a b l l' w
    have g := h.tangent (near_ball c (h.adm t) b l l') hv he (cv_small c w) ε hp
    evt [g]
    rw [mul_comm]
    exact g.2

end ReturnRig
end

-- end internal

/-! ## Results -/

/-- At a seed, solve the linearized equation with conserved metric target,
in the stationary class. Estimates at all lower integer levels too. -/
public theorem corrector (n : ℕ) (hn : 10000 ≤ n) (u : Frame)
    (hu : Seed (fee n) u) :
    ∃ R : Met →ₗ[ℝ] Frame, ∃ C : ℝ,
      ∀ f : Met, f.Symm → D u.g f = 0 →
        Gear.Has 1 n f → Gear.CSS f →
        Admissible n (R f) ∧
        u.derr (R f) = (f, 0) ∧
        ∀ j : ℕ, j ≤ n →
          Gear.Bd 1 j (R f) (C * Gear.norm 1 j f) ∧
          Gear.Bd 1 (j + 1) (R f).g (C * Gear.norm 1 j f) := /-impl-/ by
  have h := hu.rest (n := n + 100) ¤[hn] ¤{fuel fee}
  obtain ⟨_, _, s, l⟩ := h.stage (k := 1) (Ev.all Nat.one_pos)
  obtain ⟨C, _, R, a, c⟩ := s.pass (active_ladder (m := n) ¤[hn] ¤)
  apply Ev.const_iff.mp
  evt [a, c l (Ev.all hu.css.fst), h.self.eqn] with a c e
  refine ⟨R, C, ?_⟩
  intro f fs fd fr fc
  have w := a f ⟨fs, fr⟩
  have b (j : ℕ) (hj : j ≤ n) := w.bound j hj (ladder_mem ¤[hj])
  refine ⟨⟨(b _ le_rfl).1.has, c f ⟨fs, fr⟩ fc, w.allowed⟩, ?_, b⟩
  have v := w.conserved e.2 fd
  rwa [e.1] at v

-- Lower cutoff not needed here; kept for a uniform API.

set_option linter.unusedVariables false in
/-- Along a path of seeds: nonlinear, stationary solver returning usable
solutions. Local Lipschitz and strict tangential derivative, per
`Retracts`. -/
public theorem retract (n : ℕ) (hn : 10000 ≤ n) (u : ℝ → Frame)
    (hu : ∀ t, Seed (fee (fee n)) (u t))
    (hc : Gear.ContinuousOn 1 (10 * fee n) u Set.univ) :
    ∃ R : ℝ → Frame → Frame, ∀ t,
      Retracts n (8 * fee n) (fee n) R t (u t) := /-impl-/ by
  obtain ⟨_, _, h⟩ := rig_exists n hu (hc.lower (fun t _ => (hu t).regular ¤{fee}) ¤)
  exact ⟨_, h.retracts⟩

/-- Close long approximate cycles (with frozen profiles through
usable solutions). Maintain parameter continuity. -/
public theorem cycle (n : ℕ) (hn : 10000 ≤ n) (k : ℋ ℕ)
    (hk : ∀ i : ℕ, Ev (i < k))
    (D : Set (X 4)) (x : ℋ (X 4 → Frame)) (hx : Cyclic n k D x) :
    ∃ y : ℋ (X 4 → Frame), Ev (Closed n k D y) ∧
      ∀ t : ℋ (X 4), Ev (t ∈ D) →
        Gear.o k (n + 100) (y t - x t) 1 := /-impl-/ by
  obtain ⟨p, L, h⟩ := Circuit.troupe
    ⟨hx, hn, hk 0, lip_range.1, le_rfl, arm_gap, arm_lt⟩
    (ladder_keys (ridge n)) (ladder_max _)
  let m := n + 300
  let a : ℋ (X 4 → Anchor) := fun t => moor lip arm (x t)
  let w : ℋ (X 4 → Cell) := fun t => kick k m m (a t) (x t).cell (p t) (L t)
  let z : ℋ (X 4 → Frame) := fun t => fill (a t).ref (w t)
  have shot {t : ℋ (X 4)} (ht : Ev (t ∈ D)) :
      Shot (ridge n) false (ladder (ridge n)) k m (a t) (x t).cell (x t).cell
        (p t) (L t) (w t) :=
    (h.stage ht).shoot (active_ladder ¤{m} ¤{m})
      ((h.miss ht).2.snd.lower ¤{m})
      (Gear.pace_refl (Ev.all zero_le_one)) (h.stage ht).allowed
  have l : (n : ℝ) + 100 ≤ m := ¤{m}

  refine ⟨z, Ev.and ?_ ?_, fun t ht => ((shot ht).close_fill.lower l).trans
    ((h.miss ht).2.fst.lower ¤)⟩
  · refine Ev.forall_imp.mpr fun t ht => ?_
    exact Ev.and ((shot ht).camp.filled.lower l).has (Ev.and (shot ht).valid (shot ht).solved)
  -- Continuity by solver stability.
  refine h.continue (j := n + 200 + 2) ¤ 1 ?_
  intro t t' r ht ht' cr e shift
  have v := (shot ht).change (shot ht')
    (active_ladder (m := n + 200) ¤ ¤) ¤{m} cr shift (h.drift ht ¤ e.big) (e.fst.lower ¤)
  exact (v.lower ¤).big.rcongr (Ev.all (mul_one _).symm)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
