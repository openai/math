module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route.Rudder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route.Dynamics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Velocity.Velocity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorUpper
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveThaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# The transport solution and mixed-norm bounds

Key steps:

* A priori estimate for smooth fields: energy from `Engine`, gain for
  stress through moment smoothing from `Velocity`: see `Sail.estimate`.
* Existence with rough coefficients: approximate data and metric,
  solve approximately by `Dynamics`, take a limit. Semicontinuity
  gives velocity averaging without an extra derivative: see `voyage`.
* Recovery of brightness and uniqueness from `Projector` yield the
  solution and estimate on gas fields: see `Slot.solve`, `Sail.ride`.
* Include stress correction term in bookkeeping: see `Sail.arrive`.
  This last form is key for linearized and secant estimates in `Glow`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Filter
open Gear hiding norm C
open Sheath hiding strip mom
open Tide hiding Band
open scoped FastGear

/-! ## Uniform coefficients -/

variable {n : ℕ}

/-- `Room` hypotheses at high order, uniformly (so the estimates will be uniform). -/
structure Sail (n : ℕ) (k : ℋ ℕ) (g : ℋ Met) : Prop where
  high : 20 ≤ n
  room : Roomy n k g

/-- Single-metric version (`Room` constant unspecified). -/
structure Slot (n k : ℕ) (g : Met) : Prop where
  high : 20 ≤ n
  room : ∃ K, Room n k g K

namespace Slot

variable {k : ℕ} {g : Met} {b : Br}

theorem twenty (p : Slot n k g) : (20 : ℝ) ≤ n := by exact_mod_cast p.high
theorem pos (p : Slot n k g) : 0 < k := p.room.choose_spec.pos
theorem wild (p : Slot n k g) : Wild g := p.room.choose_spec.toBase.wild (sixth p.high)
theorem turn (p : Slot n k g) : Turn g := wild_turn p.wild
theorem temp (p : Slot n k g) : Temp g := p.turn.temp
theorem has (p : Slot n k g) : Has k (n+1) g := p.room.choose_spec.has
theorem sail (p : Slot n k g) : Sail n k g := ⟨p.high, _, Ev.const_iff.mpr p.room.choose_spec⟩
theorem beam (p : Slot n k g) {s} (w : Has k s b) (l : 6 ≤ s) : Beam b :=
  br_gas p.pos (w.lower l)

theorem unique (p : Slot n k g) (hb : Beam b) : trSolve g (initial b) (tr g b) = b :=
  solve_unique p.high p.room.choose_spec hb

end Slot

namespace Sail
variable {k : ℋ ℕ} {g : ℋ Met}

theorem slot (p : Sail n k g) : Ev (Slot n k g) := by
  obtain ⟨K, h⟩ := p.room
  exact h.mono fun w => ⟨p.high, K, w⟩

theorem lower {j : ℕ} (p : Sail n k g) (hj : 20 ≤ j) (l : j ≤ n) : Sail j k g :=
  ⟨hj, p.room.lower l⟩

theorem twenty (p : Sail n k g) : (20 : ℝ) ≤ n := by exact_mod_cast p.high

theorem cap (p : Sail n k g) : Captain k n g :=
  ⟨by linarith only [p.twenty], p.room.based⟩

theorem pos (p : Sail n k g) : Ev (0 < k) := p.cap.pos

theorem perturb (p : Sail n k g) {h : ℋ Met} (q : Ev (Met.Symm h)) (d : o k (n+1) (h-g) 1) :
    Sail n k h :=
  ⟨p.high, p.room.stable p.high q (d.uloc p.pos)⟩

theorem reach (p : Sail n k g) {j : ℕ} (hj : j ≤ n) : Span n j :=
  p.cap.reach (by positivity) (by exact_mod_cast hj)

theorem speed (p : Sail n k g) : Bounded k n (ship g).v :=
  p.cap.fee.1.clm (.fst ..)

theorem force (p : Sail n k g) : Bounded k n (fun y => (steer g y).2) :=
  p.cap.fee.1.clm (.snd ..)

theorem engine (p : Sail n k g) (f : Ev (Fine k g)) : Engine k n (ship g) := by
  obtain ⟨K, h⟩ := p.room
  have law := (p.slot.and f).mono fun q => ship_law q.1.wild q.2
  obtain ⟨D, d, dec⟩ := pilot_decay p.high K
  refine ⟨law, ⟨D, d.le, h.mono (fun q => dec q)⟩,
    p.speed.lower (max_le (by linarith only [p.twenty]) le_rfl), ?_⟩
  exact (p.force.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ))).lower
    (max_le (by linarith only [p.twenty]) le_rfl)

end Sail

/-! ## A priori estimates for smooth fields -/

abbrev Launch := Z₀ → ℝ
abbrev Mail := Launch × Pack

/-- Read launch data and interior source of the projected transport equation. -/
def send (g : Met) (u : Pack) : Mail := (launch u, (ship g).P u)

/-- Stress observable. -/
def watch (g : Met) (u : Pack) : Met := view (scopeFn g) u

section
variable {d k : ℕ}

theorem Fine.mul {u v : X d → ℝ} (p : Fine k u) (q : Fine k v) : Fine k (fun y => u y * v y) :=
  p.bilin q (.mul ℝ ℝ)

theorem Fine.see {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Y → E}
    (p : Fine k u) : See u := fun _ h => (p.reg _ h).continuousAt

def shift (g : Met) (c : Pack) (y : Y) :=
  grad c y ((ship g).v y) + c y * (steer g y).2

theorem velocity_mul {u c : Pack} (p : Fine k u) (q : Fine k c) (g : Met) :
    Velocity.transport (ship g).v (fun y => u y * c y) = fun y =>
      (ship g).P u y * c y + u y * shift g c y := by
  funext y
  rw [ship_op]
  change grad (fun y => u y * c y) y _ = _
  unfold adv shift
  by_cases hy : y = 0
  · simp [hy, p.zero]
  simp only [grad, fderiv_fun_mul (p.diff hy) (q.diff hy), smul_apply, add_apply,
    smul_eq_mul]
  change _ = (_ * fderiv ℝ u y ((ship g).v y) - _) * _ + _
  ring

end

namespace Sail
variable {j : ℕ} {k : ℋ ℕ} {g : ℋ Met} {u c : ℋ Pack} {r : ℋ ℝ}

/-- Apply velocity averaging to the product with a moment weight `c`, itself supported
on `Velocity.shell`. The extra derivative on `c` pays for `shift`. -/
theorem gain_scalar (p : Sail n k g) (hj : j ≤ n) (f : Ev (Fine k u)) (q : Ev (Fine k c))
    (off : Ev (∀ y, y ∉ Velocity.shell → c y = 0)) (hc : Bounded k (n+1) c)
    (hu : O k j u r) (hp : O k j ((ship g).P u) r) :
    O k (j+0.03) (pool (fun y => u y * c y)) r := by
  let M := ContinuousLinearMap.mul ℝ ℝ
  have d := grad_bound hc (regE q)
  rw [add_sub_cancel_right] at d
  have h := hc.lower (show (n : ℝ) ≤ n+1 by linarith only)
  have hs : Bounded k n (shift g c) :=
    (times (ContinuousLinearMap.apply (E := Y) ℝ ℝ).flip p.cap.span d p.speed).add
      (times M p.cap.span h p.force)
  have hf := (f.and q).mono fun h => h.1.mul h.2
  have hz : Ev (∀ y, y ∉ Velocity.shell → u y * c y = 0) :=
    off.mono fun h y hy => by rw [h _ hy, mul_zero]
  refine (Velocity.estimate p.high p.cap.based p.speed (p.cap.temp.mono fun t => helm_velocity t)
    hj ?_ ?_ (times M (p.reach hj) hu h) ?_).congr
      ((hf.and hz).mono fun w => (pool_velocity w.1.see w.1.zero w.2).symm)
  · exact hf.mono fun h => ⟨h.zero, fun _ hx => (h.reg _ hx).lower le_top⟩
  · exact hz.mono fun h y hy => by_contra fun z => hy (h y z)
  · have cost := (times M (p.reach hj) hp h).add (times M (p.reach hj) hu hs)
    exact cost.congr ((f.and q).mono fun w => (velocity_mul w.1 w.2 g).symm)

theorem gain_dual (p : Sail n k g) (hj : j ≤ n) (q : Ev (Fine k g)) (f : Ev (Fine k u))
    (hu : O k j u r) (hp : O k j ((ship g).P u) r) (A : Mat 4 →L[ℝ] ℝ) :
    O k (j+0.03) (fun x => A (view (scopeFn g) u x)) r := by
  have wf : Ev (Fine k (scopeFn g)) := (q.and p.cap.temp).mono fun h => lens_ok.fine h.2 h.1
  refine (p.gain_scalar hj f (wf.mono fun w => w.clm A)
    (Ev.all (by intro _ y hy; rw [scope_off _ hy, map_zero])) (p.cap.fee.2.clm A) hu hp).congr ?_
  refine (f.and wf).mono fun z => ?_
  have c : See (fun y => u y • scopeFn g y) := fun _ hy => (z.1.see _ hy).smul (z.2.see _ hy)
  funext x
  change _ = A (pool _ x)
  rw [← pool_clm A c]
  simp

/-- Cost of the field and of its stress observable, using energy and scalar averaging
componentwise. We keep only .01 of the .03 gain. -/
theorem estimate (p : Sail n k g) (hj : j ≤ n) (q : Ev (Fine k g)) (f : Ev (Band k u))
    (hp : O k j (send g u) r) :
    O k j u r ∧ O k (j+0.01) (watch g u) r := by
  have hu := ((p.engine q).lower hj).static f hp.snd hp.fst
  refine ⟨hu, ?_⟩
  refine pace_pi hu.nn fun i => pace_pi hu.nn fun l => ?_
  have v := p.gain_dual hj q (f.mono fun h => h.toFine) hu hp.snd
    ((ContinuousLinearMap.proj l : X 4 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Mat 4 →L[ℝ] X 4))
  exact v.lower (by linarith only)

end Sail

/-- Cash with a uniform constant. We want to apply this to metrics smoothing a given `g`,
with cost controlled by that metric's Room constant, so use stability here as well. -/
theorem smooth_fare (hn : 20 ≤ n) {j : ℕ} (hj : j ≤ n) (K : ℝ) :
    ∃ C > 0, ∀ k g h u r, Room n k g K → Met.Symm h → Level true k (n+1) (h-g) C⁻¹ →
      Fine k h → Band k u → Level true k j (send h u) r →
      Level true k j u (C*r) ∧ Level true k (j+0.01) (watch h u) (C*r) := by
  obtain ⟨C, high⟩ : ∃ C : ℋ ℝ, Huge C := ⟨_, huge_index⟩
  refine Ev.const_iff.mp (Ev.exists_iff.mpr ⟨C, high.pos.and ?_⟩)
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro k g h u r room symm close f b z
  have p : Sail n k g := ⟨hn, K, room⟩
  have p' := p.perturb symm ((pace_big close).tiny high.inv_cv)
  obtain ⟨a, q⟩ := p'.estimate hj f b (pace_big z)
  exact (a.huge high).and (q.huge high)

/-! ## Approximation and closedness -/

section compact

variable {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]
  {k d : ℕ} {s t : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma plus_slack {x : ℋ F} {a : F} {q} (h : o k s (x-a) 1) (w : Level true k s a q) :
    ∃ b : ℋ ℝ, Cv b q ∧ Ev (Level true k s x b) := by
  refine ⟨Gear.norm k s (x-a)+q, ?_, h.has.mono fun z => ?_⟩
  · simpa using h.norm_cv.add (cv_const (a := q))
  · simpa using! z.bd.add w

lemma lower_closed {x : ℋ F} {a : F} {b : ℋ ℝ} {q} (h : o k s (x-a) 1) (w : Ev (Level true k s x b))
    (c : Cv b q) : Level true k s a q := by
  have e : Ev (Level true k s a (b+Gear.norm k s (x-a))) :=
    (h.has.and w).mono fun z => by simpa using z.2.sub z.1.bd
  refine ⟨Ev.const_iff.mp (e.mono fun z => z.has), ?_⟩
  have l := ge_of_tendsto (c.add h.norm_cv) (e.mono fun z => z.2)
  simpa using l

variable {f : ℋ (X d → E)} {a : X d → E}

lemma melt (hk : 0 < k) (hs : (d : ℝ)/2 < s) (h : o k s (f-a) 1) (y) : Cv (f y) (a y) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  obtain ⟨C, c, p⟩ := DSS.ub_eval d E s hs
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h.has.mono fun z => ?_)
    (by simpa using h.norm_cv.const_mul C :
      Cv (C * Gear.norm k s (f-a)) 0)
  change ‖(f-a) y‖ ≤ _
  by_cases hy : y = 0
  · rw [hy, z.1, _root_.norm_zero]
    exact mul_nonneg c.le (Gear.norm_nonneg ..)
  · exact p ((show Level true k s (f-a) _ from z.bd).uloc hk).uniform hy

lemma melted_unique (hk : 0 < k) (hs : (d : ℝ)/2 < s) {a'}
    (h : o k s (f-a) 1) (h' : o k s (f-a') 1) : a = a' :=
  funext fun y => tendsto_nhds_unique (melt hk hs h y) (melt hk hs h' y)

/-- Strong convergence at order `s` gives lower semicontinuity at arbitrary `t`:
for `t > s`, use that high balls are closed for pointwise convergence. -/
lemma closed_cost (hk : 0 < k) (hs : (d : ℝ)/2 < s) (h : o k s (f-a) 1) {b : ℋ ℝ} {q}
    (c : Cv b q) (w : Ev (Level true k t f b)) : Level true k t a q := by
  rcases le_total t s with l | l
  · exact lower_closed (h.lower l) w c
  refine Level.of_dyadic ?_ (DSS.bd_of_pointwise hk (hs.trans_le l)
    (w.mono fun z => z.dyadic) c (fun y _ => melt hk hs h y))
  exact (lower_closed h (w.mono fun z => z.lower l) c).atZero

lemma shine (p : Has k s a) : ∃ f : ℋ (X d → E), Ev (Fine k f) ∧ o k s (f-a) 1 := by
  obtain ⟨r, c, h⟩ := exists_pos_cv_zero
  have q : Ev (∃ f, Fine k f ∧ Level true k s (f-a) r) := by
    refine h.mono fun e => ?_
    obtain ⟨f, z, t, m, b⟩ := p.2.approx e
    exact ⟨f, ⟨z, m, t⟩, Level.of_dyadic (by simp [z, p.1]) b⟩
  obtain ⟨f, hf, b⟩ := Ev.exists_and.mp q
  exact ⟨f, hf, (pace_big b).tiny c⟩

end compact

variable {k : ℕ} {g : Met}

open Mat (mirror mirror_eq mirror_symm) in
theorem Slot.shine (p : Slot n k g) :
    ∃ h : ℋ Met, Ev (Met.Symm h) ∧ Ev (Fine k h) ∧ o k (n+1) (h-g) 1 := by
  obtain ⟨h, w, r⟩ := Route.shine p.has
  have e (x) : mirror (g x) = g x := by
    by_cases hx : x = 0
    · rw [hx, p.has.1, map_zero]
    exact mirror_eq (p.temp x hx).lorentz.symm
  have q : o k (n+1) ((fun x => mirror (h x)) - g) 1 :=
    (r.clm mirror).congr (Ev.all (by intro; ext; simp [e]))
  exact ⟨_, Ev.all (fun _ => mirror_symm _), w.mono (fun z => z.clm mirror), q⟩

def pouch := inset (1/2) 1 2 3 (by norm_num) (by norm_num) (by norm_num)
def Wrapped {d : ℕ} (f : X (d+3) → ℝ) := ∀ y, pouch.m y * f y = f y

theorem wrap_pack {d : ℕ} (b : X d → X 3 → ℝ) : Wrapped (pack b) := by
  intro y
  rw [pack_eq, Inset.m, rad]
  by_cases z : window (len (Sheath.mom y)) = 0
  · simp [z]
  rw [pouch.one (Set.Ioo_subset_Icc_self (window_spec.2.1 _ z)), one_mul]

theorem shine_wrapped {d : ℕ} {f : X (d+3) → ℝ} {s : ℝ} (h : Has k s f) (w : Wrapped f) :
    ∃ u : ℋ (X (d+3) → ℝ), Ev (Fine k u ∧ ∀ y, y ∉ neck (1/2) 3 → u y = 0) ∧ o k s (u-f) 1 := by
  obtain ⟨v, q, r⟩ := shine h
  refine ⟨fun y => pouch.m y * v y, q.mono fun p => ⟨(pouch.fine k).mul p, fun y hy => ?_⟩, ?_⟩
  · simp only [pouch.off hy, zero_mul]
  · refine (pouch.pace_smul r).congr (Ev.all ?_)
    intro; ext y
    change pouch.m y * (v y-f y) = pouch.m y * v y - f y
    rw [mul_sub, w y]

variable {m : ℕ} {l : Mail}

structure Registered (k m : ℕ) (l : Mail) : Prop where
  has : Has k m l
  launch : Wrapped l.1
  src : Wrapped l.2

theorem Slot.approach (s : Slot n k g) (hm : m ≤ n) (q : Fine k g)
    (a : Spot k l.1) (b : Band k l.2) {δ : ℝ} (d : 0 < δ) :
    ∃ u, Band k u ∧ Level true k m (send g u - l) δ := by
  have r := (s.sail.engine (Ev.const_iff.mpr q)).lower hm
  obtain ⟨u, f, e, w⟩ := approximation (Ev.const_iff.mp r.law) r b a d
  refine ⟨u, f, ?_⟩
  have z : Level true k m (launch u - l.1) δ := by
    rw [e, sub_self]; exact level_zero.mono d.le
  exact z.prod (by simpa using! w.neg)

/-- For smooth metric, any registered mail `l` can be approximated by
`send h u` on smooth `u`. Smooth the mail and apply approximate solvability. -/
theorem memory (hm : m ≤ n) (reg : Registered k m l) {h : ℋ Met}
    (s : Ev (Slot n k h)) (q : Ev (Fine k h)) :
    ∃ u : ℋ Pack, Ev (Band k u) ∧ o k m (send h u-l) 1 := by
  obtain ⟨f, p, d⟩ := shine_wrapped reg.has.fst reg.launch
  obtain ⟨v, r, e⟩ := shine_wrapped reg.has.snd reg.src
  obtain ⟨δ, c, t⟩ := exists_pos_cv_zero
  have z : Ev (∃ u, Band k u ∧ Level true k m (send h u - (f, v)) δ) := by
    evt [s, q, t, p, r]
    exact s.approach (l := (f, v)) hm q
      ⟨p.1, fun y hy => p.2 y (mt (cons_neck y).mpr hy)⟩ ⟨r.1, r.2⟩ t
  obtain ⟨u, b, w⟩ := Ev.exists_and.mp z
  refine ⟨u, b, (((pace_big w).tiny c).add (d.prod e)).congr (Ev.all ?_)⟩
  intro; apply Prod.ext <;> simp

/-! ## Closing the estimate -/

lemma fair_high {s} {u : Pack} (hs : 6 ≤ s) (h : Has k s u) : Fair u :=
  has_COn (n := 1) h (by push_cast; linarith)

lemma port_read {u} (hu : Fair u) (g : Met) :
    pair (rail g) u = ((send g u).2, watch g u) := by
  refine Prod.ext ((pair_fst hu _).trans ?_) rfl
  change _ = (ship g).P u
  rw [ship_op]; rfl

/-- Strong convergence passes the equation (order 7) and stress observable (order 8).
For the interior source and stress, use the coupled difference estimates from `Rudder`:
split `pair h u - pair g v` schematically into `pair h (u-v)` and
`(pair h - pair g) v`. -/
lemma closing {h : ℋ Met} (p : Sail n k h) (p' : Sail n k g) {u : ℋ Pack} {v : Pack}
    (w : Has k (7+1) v) (d : o k (n+1) (h-g) 1) (a : o k (7+1) (u-v) 1) :
    o k 7 (send h u-send g v) 1 ∧ o k (7+1) (watch h u-watch g v) 1 := by
  have w1 := fair_high (by norm_num) w
  have w2 := a.has.mono fun z => fair_high (by norm_num) z
  have wu := w2.mono fun z => show Fair u from by
    rw [← sub_add_cancel u v]
    exact fun _ hx => (z _ hx).add (w1 _ hx)
  have t := p.cap.reach (s := 7) (by norm_num) (by linarith only [p.twenty])
  have q := p.cap.diff p'.cap t (d.lower (by linarith only [p.twenty]))
  have c := (p.cap.fee.right t w2 a).add
    (q.left (Tide.band (by norm_num)) (Ev.all w1) ((const_O w).uloc p.pos))
  have b : o k 7 (launch u-launch v) 1 :=
    (launch_pace a (by norm_num)).lower (by norm_num)
  simp only [map_sub, LinearMap.sub_apply, sub_add_sub_cancel] at c
  refine ⟨b.prod (c.1.congr (wu.mono fun z => ?_)),
    c.2.congr (wu.mono fun z => ?_)⟩ <;>
    simp [port_read z, port_read w1]

structure Answer (k m : ℕ) (g : Met) (l : Mail) (v : Pack) : Prop where
  has : Has k m v
  off : ∀ y, y ∉ strip → v y = 0
  eq : send g v = l

/-- Solve with data `l` of regularity `m`, with estimates at a
specified order `j ≤ m` (integer). All on ordinary punctured spaces,
without requiring `l` to come from gas. -/
theorem voyage (hn : 20 ≤ n) (K : ℝ) {j : ℕ} (hj : j ≤ n) :
    ∃ F > 0, ∀ k g m l r, Room n k g K → 10 ≤ m → m ≤ n → j ≤ m →
      Registered k m l → Level true k j l r →
        ∃ v, Answer k m g l v ∧ Level true k j v (F*r) ∧
          Level true k (j+0.01) (watch g v) (F*r) := by
  obtain ⟨F, d, w⟩ := smooth_fare hn hj K
  refine ⟨F, d, ?_⟩
  intro k g m l r p high hm jm q b
  -- Smooth approximations
  have base : Slot n k g := ⟨hn, K, p⟩
  obtain ⟨h, symm, fine, e⟩ := base.shine
  have a := base.sail.perturb symm e
  obtain ⟨u, hu, err⟩ := memory hm q a.slot fine
  -- Estimate at m for compactness, producing an answer v
  have t : O k m (send h u) 1 := by simpa using err.big.add (const_O q.has)
  have bd := (a.estimate hm fine hu t).1
  have hs : 7+1 < (m : ℝ) := by exact_mod_cast (show 7+1 < m by omega)
  obtain ⟨v, hv, nv, -⟩ := thaw_cv p.pos (by push_cast; linarith only [hs]) hs bd
  obtain ⟨one, two⟩ := closing a base.sail (hv.lower hs.le) e nv
  have av : Answer k m g l v := by
    refine ⟨hv, fun y hy => ?_, ?_⟩
    · exact tendsto_nhds_unique (melt p.pos (by norm_num) nv y)
        (cv_const.congr_ev (hu.mono fun z => (z.off _ hy).symm))
    · have low := err.lower (show (7 : ℝ) ≤ m by linarith only [hs])
      exact Prod.ext (melted_unique p.pos (by norm_num) one.fst low.fst)
        (melted_unique p.pos (by norm_num) one.snd low.snd)
  -- Estimate at j (with uniform constant F); pass by semicontinuity
  obtain ⟨r', cv, bd'⟩ := plus_slack (err.lower (by exact_mod_cast jm)) b
  have small := e F⁻¹ (by positivity)
  simp only [mul_one] at small
  have ew : Ev (Level true k j u (F*r') ∧ Level true k (j+0.01) (watch h u) (F*r')) := by
    evt [symm, small, fine, hu, bd']
    exact w _ _ _ _ _ p symm small fine hu bd'
  exact ⟨v, av, closed_cost p.pos (by norm_num) nv (cv.const_mul F) (ew.mono And.left),
    closed_cost p.pos (by norm_num) two (cv.const_mul F) (ew.mono And.right)⟩

/-! ## Passage back to brightness -/

section
variable {l₀ : GasDir} {src : Br}

theorem Answer.recover (p : Slot n k g) (hm : 10 ≤ m) (hl : RepGas 4 l₀)
    (hs : RepGas 4 src) {v : Pack} (a : Answer k m g (pack l₀, pack src) v) :
    Beam (trSolve g l₀ src) ∧ initial (trSolve g l₀ src) = l₀ ∧ tr g (trSolve g l₀ src) = src ∧
      pack (trSolve g l₀ src) = v := by
  have w : (10 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨C, c, e⟩ := DSS.ub_eval 7 ℝ m (by push_cast; linarith only [w])
  have b := (show Level true k m v _ from a.has.bd).uloc p.pos
  refine recover_beam p.high p.room.choose_spec p.turn.drives hl hs
    ⟨a.has.1, fair_high (by linarith only [w]) a.has⟩
    (mul_nonneg c.le b.nonneg) (fun _ hy => e b.uniform hy) a.off (congrArg Prod.fst a.eq) ?_
  rw [← ship_op]
  exact congrArg Prod.snd a.eq

end

def loadPack {d : ℕ} : (X d → X 3 → ℝ) →ₗ[ℝ] (X (d+3) → ℝ) where
  toFun := pack
  map_add' _ _ := pack_add
  map_smul' s _ := pack_smul s

/-! Translate between gear norms of a gas field itself and norms of its packing. -/

namespace Stow
variable {s : ℝ} {T b : Bool} {d w : ℕ} {x : X d → X 3 → ℝ}

theorem pack_has (p : @Has _ (gasGear w) k s x) : Has k s (pack x) := ⟨pack_origin x, p.2⟩
theorem has (m : RepGas w x) (p : Has k s (pack x)) : @Has _ (gasGear w) k s x := ⟨m, p.2⟩

theorem pack_level {r} (p : @Level _ (gasGear w) T k s x r) : Level T k s (pack x) r := by
  cases T
  · exact ⟨pack_has p.1, pack_origin x, p.2.2⟩
  · exact ⟨pack_has p.1, p.2⟩

theorem level {r} (m : RepGas w x) (p : Level T k s (pack x) r) :
    @Level _ (gasGear w) T k s x r := by
  cases T
  · exact ⟨has m p.1, m, p.2.2⟩
  · exact ⟨has m p.1, p.2⟩

variable {k : ℋ ℕ} {x : ℋ (X d → X 3 → ℝ)} {r : ℋ ℝ}

theorem pack_pace (p : @Pace _ (gasGear w) T b k s x r) : Pace T b k s (pack x) r :=
  letI : Gear (X d → X 3 → ℝ) := gasGear w
  p.map fun _ _ z => z.mono fun t => pack_level t

theorem pace (m : Ev (RepGas w x)) (p : Pace T b k s (pack x) r) :
    @Pace _ (gasGear w) T b k s x r :=
  letI : Gear (X d → X 3 → ℝ) := gasGear w
  p.map fun _ _ z => (m.and z).mono fun t => level t.1 t.2

end Stow

/-- Transport solution for gas data on a single background, with Sobolev regularity. -/
theorem Slot.solve (p : Slot n k g) (hm : 10 ≤ m) (hm' : m ≤ n) {l : GasDir} {s : Br}
    (hl : RepGas 4 l) (a : Has k m (pack l)) (hs : Has k m s) :
    Has k m (trSolve g l s) ∧ initial (trSolve g l s) = l ∧ tr g (trSolve g l s) = s := by
  obtain ⟨K, r⟩ := p.room
  have b := Stow.pack_has hs
  obtain ⟨F, _, f⟩ := voyage p.high K hm'
  obtain ⟨v, z, _⟩ := f k g m (pack l, pack s) _ r hm hm' le_rfl
    ⟨a.prod b, wrap_pack _, wrap_pack _⟩ (a.prod b).bd
  obtain ⟨w, i, t, e⟩ := z.recover p hm hl hs.1
  exact ⟨Stow.has w.rep (e ▸ z.has), i, t⟩

def fare (g : Met) (b : Br) : Mail := (pack (initial b), pack (tr g b))

/-- Cost of an arbitrary admissible brightness and its stress.
To run `voyage` and invoke uniqueness we ask for order 10 membership of the
data, but charge only their order `j` cost. -/
theorem tariff (hn : 20 ≤ n) (K : ℝ) {j : ℕ} (hj : j ≤ n) :
    ∃ F > 0, ∀ k g b r, Room n k g K → Beam b →
      Has k 10 (fare g b) → Level true k j (fare g b) r →
        Level true k j b (F*r) ∧ Level true k (j+0.01) (mom g b) (F*r) := by
  obtain ⟨F, d, f⟩ := voyage hn K hj
  refine ⟨F, d, ?_⟩
  intro k g b r w t h z
  have p : Slot n k g := ⟨hn, K, w⟩
  have a : Has k (max 10 j : ℕ) (fare g b) := by
    rcases le_total 10 j with q | q
    · rw [max_eq_right q]; exact z.has
    · simpa only [max_eq_left q, Nat.cast_ofNat]
  obtain ⟨v, x, e, c⟩ := f k g _ _ _ w (le_max_left ..) (max_le (by omega) hj)
    (le_max_right ..) ⟨a, wrap_pack _, wrap_pack _⟩ z
  obtain ⟨_, _, _, u⟩ := x.recover p (le_max_left ..) t.rep.initial t.rep.tr
  rw [p.unique t] at u
  subst v
  rw [mom_eq_view p.temp t]
  exact ⟨Stow.level t.rep e, c⟩

namespace Sail

variable {j : ℕ} {k : ℋ ℕ} {g : ℋ Met}

theorem ride (p : Sail n k g) (hj : j ≤ n) {b : ℋ Br} (hb : Ev (Beam b))
    (hh : HasE k 10 (fare g b)) {r : ℋ ℝ} {B} (h : Pace true B k j (fare g b) r) :
    Pace true B k j b r ∧ Pace true B k (j+0.01) (mom g b) r := by
  obtain ⟨K, w⟩ := p.room
  obtain ⟨F, c, f⟩ := tariff p.high K hj
  have both (a : ℝ) (z : Ev (Level true k j (fare g b) (a*r))) :
      Ev (Level true k j b (F*a*r) ∧ Level true k (j+0.01) (mom g b) (F*a*r)) := by
    evt [w, hb, hh, z]
    rw [mul_assoc]
    exact f _ _ _ _ w hb hh z
  exact ⟨h.transfer c fun a _ z => (both a z).mono And.left,
    h.transfer c fun a _ z => (both a z).mono And.right⟩

end Sail

/-! ## Incidence algebra

We keep both the brightness and its observed stress on the output side,
and price the transport launch, interior source and stress *correction*.

For Trip `z = (b, s)`, together `checkIn` and `ticket g` measure
`(initial b; tr g b, mom g b - s)`, with the gas fields packed. These are
total linear extensions (using the machinery of `pair`); see `Turn.ticket_eq`.
Changing background is just adding a correction (`ticket_shift`).
-/

abbrev Trip := Br × Met

def ticket (g : Met) : Trip →ₗ[ℝ] EchoPair :=
  ((pair (rail g)).comp (loadPack.comp (LinearMap.fst ..))) -
    ((LinearMap.inr ..).comp (LinearMap.snd ..))

def checkIn : Trip →ₗ[ℝ] Launch where
  toFun z := loadPack (initial z.1)
  map_add' _ _ := by rw [← map_add]; rfl
  map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul]; rfl

theorem ticket_eq (g : Met) (z : Trip) : ticket g z =
    pair (rail g) (loadPack z.1) - (0, z.2) := rfl

theorem ticket_shift (g h : Met) (z : Trip) :
    ticket g z = ticket h z + pair (rail g-rail h) (loadPack z.1) := by
  rw [ticket_eq, ticket_eq, map_sub, LinearMap.sub_apply]
  exact ((add_comm ..).trans (sub_add_sub_cancel ..)).symm

theorem Turn.ticket_eq (t : Turn g) {z : Trip} (hb : Beam z.1) :
    ticket g z = (pack (tr g z.1), mom g z.1-z.2) := by
  change pair (rail g) (pack z.1) - _ = _
  rw [t.pair_rail hb]
  exact Prod.ext (sub_zero _) rfl

theorem Slot.dark (p : Slot n k g) {z : Trip} (hb : Beam z.1)
    (l : checkIn z = 0) (i : ticket g z = 0) : z = 0 := by
  have j := i
  rw [p.turn.ticket_eq hb] at i
  have e : initial z.1 = 0 := hb.rep.initial.ext .zero (l.trans pack_zero.symm)
  have d : tr g z.1 = 0 := hb.rep.tr.ext .zero ((congrArg Prod.fst i).trans pack_zero.symm)
  have b := p.unique hb
  rw [e, d, solve_zero] at b
  rw [ticket_eq, ← b, map_zero, map_zero, sub_eq_zero] at j
  have e₂ := congrArg Prod.snd j.symm
  exact Prod.ext b.symm e₂

theorem trace_pack (b : Br) : pack (initial b) = launch (pack b) := by
  funext x
  rw [launch, pack_eq, pack_eq]
  simp only [Sheath.mom, cons_spac, cons_last, cons_len]
  rfl

theorem Slot.fare (p : Slot n k g) {b : Br} (hb : Has k 11 b) : Has k 10 (fare g b) := by
  have w := p.beam hb (by norm_num)
  have x := const_O (Stow.pack_has hb)
  have l := launch_pace x (by norm_num)
  rw [← trace_pack] at l
  have t := p.sail.cap.reach (s := 10) (by norm_num) (by linarith only [p.twenty])
  have y := p.sail.cap.fee.right t (Ev.const_iff.mpr w.fair) (x.lower (by norm_num))
  rw [p.turn.pair_rail w] at y
  exact (lot (l.lower (by norm_num))).prod (lot y.1)

/-- Destination estimate: brightness order `s`, stress order `s+.01`. `B` chooses big/little O. -/
structure Reached (B : Bool) (k : ℋ ℕ) (s : ℝ) (z : ℋ Trip) (r : ℋ ℝ) : Prop where
  beam : Pace true B k s z.1 r
  seen : Pace true B k (s+0.01) z.2 r

/-- Enough regularity to use `ride` (via `Slot.fare`). -/
abbrev Laden (k : ℋ ℕ) (b : ℋ Br) := HasE k 11 b
/-- Ticket cost: interior source order `s`, stress correction order `s+1`. -/
abbrev Paid (B : Bool) := Fee true B

namespace Sail
variable {j : ℕ} {k : ℋ ℕ} {g : ℋ Met} {z : ℋ Trip} {B : Bool} {r : ℋ ℝ}

theorem beam (p : Sail n k g) {b : ℋ Br} (h : Laden k b) : Ev (Beam b) :=
  (p.slot.and h).mono fun w => w.1.beam w.2 (by norm_num)

theorem fair (p : Sail n k g) {b : ℋ Br} (h : Laden k b) : Ev (Fair (pack b)) :=
  (p.beam h).mono fun w => w.fair

/-- Central incidence estimate at all integer orders in range, provided the
brightness is known a priori to have order 11 regularity. -/
theorem arrive (p : Sail n k g) (hj : j ≤ n) (b : Laden k z.1)
    (l : Pace true B k j (checkIn z) r) (i : Paid B k j (ticket g z) r) : Reached B k j z r := by
  have t := p.beam b
  have e := (p.slot.and t).mono fun q => q.1.turn.ticket_eq (z := z) q.2
  have u := i.1.congr (e.mono fun h => congrArg Prod.fst h)
  have v := i.2.congr (e.mono fun h => congrArg Prod.snd h)
  obtain ⟨a, c⟩ := p.ride hj t ((p.slot.and b).mono fun q => q.1.fare q.2) (l.prod u)
  refine ⟨a, (c.sub (v.lower (by linarith only))).congr (Ev.all ?_)⟩
  intro; simp

end Sail

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Route
