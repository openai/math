module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Route
import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Paving.Nominal
import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.Placement
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Expand
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-!
# Access to the nominal terminal arms (§CK)

`Access` (see `Route`). In the prediction calculus with
setting free and valid, we can predict tags and reduced readouts at
**any** queried prefix, as well as the result (relative end-to-end map),
on the working windows; see `Show.Accessible` for precise conditions.
This proof concerns nominal maps in both legs; production of the
prediction for physical maps uses these oracles in a perturbative iteration.
Here “exact” for a numerical value means `RunsR`, access to arbitrary
polynomial bit precision (versus more limited power accuracy).

* Work with paths (indexed families of trails) and laws (likewise arrows).
  Make domains explicit so we can compose: `Play`, `Read`. Concatenate
  (`append`) by computing the length of the first piece and branching.
  Compose through a frame change (`right`) by the readout chain rule;
  our predictions always maintain regularity at each query.
* For the primitives based on through paths (also drifts, shear and
  inverse shear), we have small-rate algorithms with exact inputs, thanks
  to indexing in strict-path coordinates, accumulated through bias being
  known from counts, and NC access to lab scales, spin derivatives, etc.
  See CE.Bridge. The step to approximate inputs uses analytic
  bounds on a neighborhood of the query with power-controlled margin
  (`Pocket`). So in particular it's fine to feed the result of predicting
  a calibrated core—with limited power precision—to through operations.
* Reset prediction itself is by spec. As for the other primitives, the
  rate tends to zero and available power precision tends to infinity
  in the outer parameter choices, as needed to give cheap outputs.
* The final queries fit these domains by the window checks (`pockets`).
  Prefix-capable access for the whole path now follows compositionally.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CK

namespace Query
open Two Final CE Filter NC
open scoped FastBox FastNormed

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}
variable {κ α : Type} {S : Late κ α} {X : Show E S}

/-! ## A compositional prediction calculus for nominal trails -/

/-- One sample of the late family: stage and row. -/
structure Sample (E : CB.Engine A) where
  w : Stage E
  i : Row D

namespace Sample
variable (d : Sample E)
abbrev t := d.w.t
abbrev n := d.i.1
abbrev r := d.w.r
abbrev rom := d.w.rom
abbrev g := d.w.gauge d.i
abbrev read := readout d.g
abbrev Reg (a : Arr D.d) := a.Reg d.g d.g
end Sample

def sample (X : Show E S) (a : α) : Sample E := ⟨X.stage a, X.row a⟩

abbrev Path (E : CB.Engine A) := Sample E → Trail D.d (Lab.Tag E)
abbrev Law (E : CB.Engine A) := Sample E → Arr D.d
abbrev Dom (E : CB.Engine A) := Sample E → Loc D.d → Prop

structure Test (P : Dom E) (X : Show E S) (x : α → Loc D.d) : Prop where
  good : X.Good
  cheap : Cheap S x
  ok : ∀ᶠ a in S.l, P (sample X a) (x a)

variable {P Q : Dom E} {x : α → Loc D.d}

lemma Test.mono (h : Test P X x) (e : ∀ d z, P d z → Q d z) : Test Q X x :=
  ⟨h.good, h.cheap, h.ok.mono fun _ => e _ _⟩

structure CheapHere (X : Show E S) (x : α → Loc D.d) (a : α → Arr D.d) : Prop where
  cheap : Cheap S (fun j => (sample X j).read (a j) (x j))
  reg : ∀ᶠ j in S.l, (sample X j).Reg (a j) (x j)

lemma CheapHere.mul {a b : α → Arr D.d} (ha : CheapHere X x a)
    (hb : CheapHere X (fun i => (a i).eval (x i)) b) :
    CheapHere X x (fun i => b i * a i) where
  cheap := ((Cheap.zero.pair ha.cheap.snd).add hb.cheap).congr
    ((hb.reg.and ha.reg).mono fun _ h => (readout_mul h.1 h.2).symm)
  reg := (hb.reg.and ha.reg).mono fun _ h => h.1.mul h.2

def Read (a : Law E) (P : Dom E) : Prop :=
  ∀ ⦃κ α : Type⦄ ⦃S : Late κ α⦄ ⦃X : Show E S⦄ ⦃x⦄, Test P X x →
    CheapHere X x (fun i => a (sample X i))

/-- Domain enabling a query at `x` then one at `a.eval x`. -/
def seq (a : Law E) (P Q : Dom E) : Dom E :=
  fun d x => P d x ∧ Q d ((a d).eval x)

lemma Read.next {a} (h : Read a P) (t : Test (seq a P Q) X x) :
    CheapHere X x (fun i => a (sample X i)) ∧
      Test Q X (fun i => (a (sample X i)).eval (x i)) :=
  let v := h (t.mono fun _ _ => And.left)
  ⟨v, t.good, t.cheap.fst.pair v.cheap.fst, t.ok.mono fun _ => And.right⟩

lemma Read.mul {a b} (hb : Read b Q) (ha : Read a P) :
    Read (fun d => b d * a d) (seq a P Q) := by
  intro _ _ _ _ _ t
  obtain ⟨v, u⟩ := ha.next t
  exact v.mul (hb u)

/-- We can play this nominal path on the specified domain (on any show at
cheap inputs). -/
structure Play (r : Path E) (P : Dom E) : Prop where
  len {κ α : Type} {S : Late κ α} {X : Show E S} :
    X.Good → Free S (fun i => (r (sample X i)).len)
  tag {κ α : Type} {S : Late κ α} {X : Show E S} {j} :
    X.Good → Free S j → (∀ᶠ i in S.l, j i < (r (sample X i)).len) →
      Free S (fun i => (r (sample X i)).tag (j i))
  step {κ α : Type} {S : Late κ α} {X : Show E S} {j x} :
    Test P X x → Free S j → (∀ᶠ i in S.l, j i ≤ (r (sample X i)).len) →
      CheapHere X x (fun i => (r (sample X i)).loc (j i))

variable {r s : Path E}

lemma Play.right {a} (hr : Play r Q) (ha : Read a P) :
    Play (fun d => (r d).right (a d)) (seq a P Q) where
  len := hr.len
  tag := hr.tag
  step t j bound :=
    let v := ha.next t
    v.1.mul (hr.step v.2 j bound)

lemma CheapHere.choose {u : α → Prop} [DecidablePred u] {a b c : α → Arr D.d}
    (ha : CheapHere X x a) (hb : CheapHere X x b) (hu : Free S u)
    (e : ∀ i, c i = if u i then a i else b i) :
    CheapHere X x c where
  cheap := (Cheap.ite hu ha.cheap hb.cheap).congr (Eventually.of_forall fun i => by
    dsimp only; rw [e]; split <;> rfl)
  reg := (ha.reg.and hb.reg).mono fun i h => by rw [e]; split; exact h.1; exact h.2

lemma difference {j r s : ℕ} (h : j < r + s) (v : ¬ j < r) : j - r < s := by omega

lemma Play.append (hr : Play r P) (hs : Play s Q) :
    Play (fun d => (r d).append (s d)) (fun d x => P d x ∧ Q d x) where
  len g := (hr.len g).add (hs.len g)
  tag := by
    intro _ α S X j g free good
    let len i := (r (sample X i)).len
    let u i := j i < len i
    refine Free.split (P := u) (free.lt (hr.len g)) ?_ ?_
    · exact (hr.tag (g.pull (.on S {i | u i})) (free.on _) Late.mem_on).congr
        (Late.mem_on.mono fun _ h => (Trail.append_tag_left _ _ h).symm)
    · let v := {i | ¬ u i}
      have h : ∀ᶠ i in (S.on v).l, j i - len i < (s (sample X i)).len := by
        rw [S.l_on, eventually_inf_principal]
        exact good.mono fun _ x y => difference x y
      exact (hs.tag (g.pull (.on S v)) ((free.sub (hr.len g)).on _) h).congr
        (Late.mem_on.mono fun _ h => (Trail.append_tag_right _ _ (not_lt.mp h)).symm)
  step := by
    intro _ _ S X j x t free good
    have len := hr.len t.good
    have l := hr.step (t.mono fun _ _ => And.left) (free.minNat len)
      (Eventually.of_forall fun _ => min_le_right ..)
    have r := hs.step (t.mono fun _ _ => And.right) (free.sub len)
      (good.mono fun _ h => Nat.sub_le_iff_le_add'.mpr h)
    refine l.choose r (free.lt len) fun i => ?_
    split
    · rename_i h; rw [min_eq_left h.le, Trail.append_loc_left _ _ h]
    · exact Trail.append_loc_right _ _ (not_lt.mp ‹_›)

/-! ## Transport through fixed-stage predictors -/

abbrev fee (w : Stage E) := w.k.lo 28500
abbrev reserve (w : Stage E) := w.k.hi 28500

lemma low (g : X.Good) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in S.outer, fee (X.outer k) ≤ ε * S.rate k := by
  intro ε h
  rw [g.rate]
  exact (g.low.eventually (ge_mem_nhds h)).mono fun _ hk =>
    hk.trans (mul_one _).ge

variable {W B : Type} [Encode W] [Encode B] {u : α → W}

lemma discrete (g : X.Good) (R : Stage E → ℕ → W → B → Prop) {v : α → B}
    (hp : ∀ w : Stage E, w.Ready → PredictD (fee w) (R w))
    (hu : Free S u) (ok : ∀ᶠ i in S.l, R (X.stage i) (S.n i) (u i) (v i)) :
    Free S v :=
  free_of_predictD (R := R ∘ X.outer) (g.ready.mono fun _ h => hp _ h) (low g) hu ok

abbrev Reading (d : ℕ) := PC d × ℝ × ℝ

lemma numeric (g : X.Good) (R : Stage E → ℕ → W → Loc D.d → Reading D.d → Prop) {d : ℝ}
    {v : α → Reading D.d}
    (hp : ∀ w : Stage E, w.Ready → Predict (fee w) (reserve w) d (R w))
    (hu : Free S u) (hx : Cheap S x)
    (ok : ∀ᶠ i in S.l, R (X.stage i) (S.n i) (u i) (x i) (v i)) :
    Cheap S v :=
  cheap_of_predict (R := R ∘ X.outer) (g.ready.mono fun _ h => hp _ h)
    (low g) g.high hu hx ok

/-! ## Primitive exact methods -/

/-- Exact request: at a fixed stage, any row and index with the discrete
data in NC. -/
structure Ask (w : Stage E) (α : Type) where
  C : Ctx α
  s : α → Setting D
  j : α → ℕ
  big : Tendsto C.n C.l atTop
  input : Runs .nc C s
  valid : ∀ᶠ i in C.l, w.valid (C.n i, s i)
  code : Runs .nc C j

namespace Ask
variable {w : Stage E} (q : Ask w α)
abbrev row (i) := (q.C.n i, q.s i)
abbrev d (i : α) : Sample E := ⟨w, q.row i⟩
lemma ext : Ext w.t.ctx q.C q.row :=
  Setting.ext_ctx q.big q.input q.valid
end Ask

abbrev run (w : Stage E) := NC.Mode.rate (fee w)

variable {ok : Sample E → ℕ → Prop}

lemma exact_free (g : X.Good) (f : Sample E → ℕ → B)
    (call : ∀ (w : Stage E), w.Ready → ∀ {α : Type} (q : Ask w α),
      (∀ᶠ i in q.C.l, ok (q.d i) (q.j i)) → Runs (run w) q.C (fun i => f (q.d i) (q.j i)))
    {j} (hj : Free S j) (e : ∀ᶠ i in S.l, ok (sample X i) (j i)) :
    Free S (fun i => f (sample X i) (j i)) := by
  let R (w : Stage E) n (u : Setting D × ℕ) y :=
    w.valid (n, u.1) ∧ ok ⟨w, n, u.1⟩ u.2 ∧ f ⟨w, n, u.1⟩ u.2 = y
  refine discrete g R ?_ (g.free.pair hj)
    ((g.valid.and e).mono fun _ h => ⟨h.1, h.2, rfl⟩)
  intro w hw β C u y big code good
  let q : Ask w β := ⟨C, _, _, big, code.fst, good.mono fun _ h => h.1, code.snd⟩
  exact (call w hw q (good.mono fun _ h => h.2.1)).congr (good.mono fun _ h => h.2.2)

abbrev Sample.pocket (d : Sample E) := Paving.Pocket d.t d.n

/-- Exact-on-supplied-inputs rate method for a family of arrows;
only needs to work for indices qualified by `ok`, parameters in
the inner half ball. -/
def Calls (ok : Sample E → ℕ → Prop) (a : Sample E → ℕ → Arr D.d) : Prop :=
  ∀ (w : Stage E), w.Ready → ∀ {α : Type} (q : Ask w α),
    (∀ᶠ i in q.C.l, ok (q.d i) (q.j i)) →
    ∀ {x : α → Loc D.d}, RunsR .nc q.C x →
    (∀ᶠ i in q.C.l, dist (x i).1 w.t.l.ref ≤ w.t.l.rad / 2) →
    RunsR (run w) q.C (fun i => (q.d i).read (a (q.d i) (q.j i)) (x i))

namespace Calls

variable {a : Sample E → ℕ → Arr D.d}

def rel (ok : Sample E → ℕ → Prop) (a : Sample E → ℕ → Arr D.d)
    (p : Sample E → Loc D.d → Arr D.d → Prop)
    (w : Stage E) (n) (u : Setting D × ℕ) (x y) :=
  let d : Sample E := ⟨w, n, u.1⟩
  w.valid (n, u.1) ∧ ok d u.2 ∧ p d x (a d u.2) ∧ d.read (a d u.2) x = y

lemma margin : ∀ᶠ n in atTop, let L := scaleL n
    L ^ (1 : ℝ) ≤ L ^ (5 : ℝ) ∧
    L ^ (-5 : ℝ) < L ^ (-1 : ℝ) ∧
    L ^ (1 : ℝ) / (L ^ (-1 : ℝ) - L ^ (-5 : ℝ)) ≤ L ^ (5 - 1 : ℝ) := by
  have low : ∀ᶠ n in atTop, (1 / 2 : ℝ) * scaleL n ^ (-1 : ℝ) ≥ scaleL n ^ (-5 : ℝ) := by
    rates scaleL.tendsto
  have high : ∀ᶠ n in atTop, scaleL n ^ (1 : ℝ) ≤
      scaleL n ^ (5 - 1 : ℝ) * ((1 / 2 : ℝ) * scaleL n ^ (-1 : ℝ)) := by rates scaleL.tendsto
  filter_upwards [low, high, scaleL.tendsto.eventually (eventually_gt_atTop 1)] with n lo hi one
  have pos := zero_lt_one.trans one
  have small := Real.rpow_lt_rpow_of_exponent_lt one (show (-5 : ℝ) < -1 by norm_num)
  exact ⟨Real.rpow_le_rpow_of_exponent_le one.le (by norm_num), small,
    (div_le_iff₀ (sub_pos.mpr small)).mpr (hi.trans
      (mul_le_mul_of_nonneg_left (by est [lo]) (Real.rpow_pos_of_pos pos _).le))⟩

/-- Convert to a power predictor (still at fixed stage), restricting
to queries with margins. -/
lemma predictor (h : Calls ok a) (w : Stage E) (hw : w.Ready) :
    Predict (fee w) (reserve w) 5 (rel ok a Sample.pocket w) := by
  apply predict_of_lipschitz (R' := rel ok a (fun _ x _ => dist x.1 w.t.l.ref ≤ w.t.l.rad / 2) w)
  · intro β C u x y big code run good
    let q : Ask w β := ⟨C, _, _, big, code.fst, good.mono fun _ h => h.1, code.snd⟩
    exact ((h w hw q (good.mono fun _ h => h.2.1) run
      (good.mono fun _ h => h.2.2.1)).congr (good.mono fun _ h => h.2.2.2)).approx _
  · refine margin.mono ?_
    rintro n hn u x y ⟨_, _, p, rfl⟩
    exact (p.bound.norm_le (Real.rpow_pos_of_pos (by unfold scaleL; positivity) _)).trans hn.1
  · refine margin.mono ?_
    rintro n ⟨_, lo, hi⟩ u x y z ⟨v, e, p, rfl⟩ hz
    rw [dist_comm] at hz
    refine ⟨_, ⟨v, e, ?_, rfl⟩, ?_⟩
    · dsimp only; rw [dist_eq_norm]
      exact p.margin.bound z (hz.trans_lt lo)
    · exact (p.bound.lip lo (Metric.mem_closedBall_self (dist_nonneg.trans hz)) hz).trans
        (mul_le_mul_of_nonneg_right hi dist_nonneg)

lemma play (h : Calls ok a) (g : X.Good) {j}
    (free : Free S j) (cheap : Cheap S x)
    (e : ∀ᶠ i in S.l, ok (sample X i) (j i) ∧ (sample X i).pocket (x i) (a (sample X i) (j i))) :
    CheapHere X x (fun i => a (sample X i) (j i)) where
  cheap := numeric g (rel ok a Sample.pocket) h.predictor (g.free.pair free) cheap
    ((g.valid.and e).mono fun _ h => ⟨h.1, h.2.1, h.2.2, rfl⟩)
  reg := e.mono fun _ h => h.2.regular

lemma read {a : Law E} (h : Calls (fun _ _ => True) (fun d _ => a d)) :
    Read a (fun d x => d.pocket x (a d)) := by
  intro _ _ _ _ _ t
  exact h.play t.good (Free.const 0) t.cheap (t.ok.mono fun _ h => ⟨trivial, h⟩)

end Calls

/-! ## Through primitives -/

inductive Lane | Enter | Exit | Send

variable (out : Side)

open Lane Macro

namespace Lane

def path (a : Lane) (d : Sample E) : StrictPath E :=
  match a with
  | Enter => d.r.enter out d.i
  | Exit => d.r.exit out d.i
  | Send => d.r.send out d.i

def reel (a : Lane) : Path E :=
  fun d => Bridge.convert d.t.l out d.n (a.path out d)

section
variable (a : Lane) {w : Stage E} (hw : w.Ready) (q : Ask w α)
include hw

lemma runs :
    RunsPath (Paving.rate w.k) q.C (fun i => a.path out (q.d i)) := by
  have e := hw.paving.easy out
  cases a
  · exact e.enter.lift q.ext
  · exact e.exit.lift q.ext
  · exact e.send.lift q.ext

lemma window :
    ∀ᶠ i in q.C.l, ∃ u v, Bridge.Window w.k (q.C.n i) (a.path out (q.d i)) u v := by
  filter_upwards [q.ext.tendsto.eventually (hw.paving.tiled out)] with i h
  cases a
  · exact ⟨_, _, h.enter⟩
  · exact ⟨_, _, h.exit⟩
  · exact ⟨_, _, h.send⟩

lemma speed : w.k.lo 31000 ≤ fee w := by let := hw.strong; cost

end

variable (a : Lane)

lemma call :
    Calls (fun d j => j ≤ (a.path out d).len)
      (fun d j => (a.reel (E := E) out d).loc j) := by
  intro w hw _ q bound x hx half
  exact (Bridge.access hw.engine hw.kit.lab out q.big (a.runs out hw q) q.code hx.up
    (bound.and (half.and (a.window out hw q)))).rate_mono (speed hw)

lemma play : Play (a.reel (E := E) out)
    (fun d x => ∀ j ≤ (a.path out d).len, d.pocket x ((a.reel out d).loc j)) where
  len g := exact_free (ok := fun _ _ => True) g (fun d _ => (a.path out d).len)
    (fun _ hw _ q _ => (a.runs out hw q).len.up) (Free.const 0)
    (Eventually.of_forall fun _ => trivial)
  tag g free bound := exact_free (ok := fun d j => j < (a.path out d).len)
    g (fun d j => (a.reel out d).tag j)
    (fun w hw _ q h =>
      (Bridge.access_tag w.t.l out (a.runs out hw q) q.code h).rate_mono (speed hw))
    free bound
  step t free bound := (a.call out).play t.good free t.cheap
    ((bound.and t.ok).mono fun _ h => ⟨h.1, h.2 _ h.1⟩)

end Lane

def spot (a : Law E) : Dom E := fun d x => d.pocket x (a d)

lemma spin (side : Side) (count : Sample E → ℕ)
    (cheap : ∀ (w : Stage E), w.Ready → ∀ {α} (q : Ask w α),
      Runs .nc q.C (fun i => count (q.d i))) :
    let a d := drift (Sample.t d).l side d.n (count d)
    Read a (spot a) := by
  apply Calls.read
  intro w hw _ q _ x hx half
  exact (runs_drift hw.kit.lab q.big side (cheap w hw q) hx half).up

def kick (flip : Bool) (d : Sample E) : Lift D.d ℂ :=
  shear (d.i.2.head.axis out) (bif flip then -(d.r.coeff out d.i : ℝ) else d.r.coeff out d.i)

def kickLaw (flip : Bool) : Law E :=
  fun d => bif flip then (d.r.P d.t out d.i)⁻¹ else d.r.P d.t out d.i

lemma kick_eq (flip : Bool) (d : Sample E) :
    (kick out flip d).arr (d.t.l.s d.n) = kickLaw out flip d := by
  cases flip
  · rfl
  · rw [kick, Bool.cond_true, shear_neg, Lift.arr_inv _ (shear_good ..).real]
    rfl

lemma kick_runs (flip : Bool) {w : Stage E} (hw : w.Ready) (q : Ask w α) :
    RunsLift .nc q.C (fun i => kick out flip (q.d i)) := by
  have shape := (Header.runs_axis (Setting.runs_head q.input) (Runs.const out)).finite shearShape
  have m := RunsR.real_intCast ((hw.paving.easy out).coeff.lift q.ext)
  cases flip
  · exact RunsLift.shape shape m.ofReal.neg
  · exact RunsLift.shape shape m.neg.ofReal.neg

lemma kick_read (flip : Bool) : Read (kickLaw (E := E) out flip) (spot (kickLaw out flip)) := by
  apply Calls.read
  intro w hw _ q _ x hx half
  have h := runs_arr hw.kit.lab q.big (kick_runs out flip hw q)
    (Eventually.of_forall fun _ => shear_good ..) hx half
  exact h.up.congr (Eventually.of_forall fun i =>
    congrArg (fun a => (q.d i).read a (x i)) (kick_eq out flip (q.d i)))

/-! ## Reset -/

def fit : Dom E := fun d => d.r.Fits d.t d.rom out d.i

def runAt (d : Sample E) := d.r.run d.rom out d.i

abbrev ticket (d : Sample E) := Kit.priv d.rom d.i

lemma free_ticket (g : X.Good) : Free S (fun i => ticket (sample X i)) :=
  exact_free (ok := fun _ _ => True) g (fun d _ => ticket d)
    (fun w _ _ q _ => (Priv.runs_mk Runs.n (Runs.const w.rom) q.input).up)
    (Free.const 0) (Eventually.of_forall fun _ => trivial)

abbrev valid (w : Stage E) := (w.r.reset out).Valid w.t.S w.k (Paving.use out)

lemma usable (g : X.Good) :
    ∀ᶠ i in S.l, valid out (X.stage i) (S.n i) (ticket (sample X i)) :=
  g.eventually (fun w i => valid out w i.1 (Kit.priv w.rom i)) fun w hw =>
    let pv := Priv.fromSetting w.t.S w.k w.rom
    ((pv.tendsto.eventually (Priv.good _ _)).and (hw.paving.tiled out)).mono
      fun _ h => ⟨rfl, h.1, h.2.loaded⟩

lemma core : Read (fun d : Sample E => (runAt out d).core) (fit out) := by
  intro _ _ _ X x t
  refine ⟨numeric t.good _ (fun _ hw => (hw.paving.reset out).predict.core)
    (free_ticket t.good) t.cheap ?_, t.ok.mono fun _ h => h.core⟩
  exact ((usable out t.good).and t.ok).mono fun _ h => ⟨h.1, h.2.mem, rfl⟩

lemma reset : Play (fun d : Sample E => (runAt out d).trail) (fit out) where
  len g := discrete g _ (fun _ hw => (hw.paving.reset out).predict.trail.len)
    (free_ticket g) ((usable out g).mono fun _ h => ⟨h, rfl⟩)
  tag g free bound := discrete g _ (fun _ hw => (hw.paving.reset out).predict.trail.tag)
    ((free_ticket g).pair free)
    (((usable out g).and bound).mono fun _ h => ⟨h.1, h.2, rfl⟩)
  step t free bound := ⟨numeric t.good _
      (fun _ hw => (hw.paving.reset out).predict.trail.loc)
      ((free_ticket t.good).pair free) t.cheap
      (((usable out t.good).and (bound.and t.ok)).mono fun _ h =>
        ⟨h.1, h.2.1, h.2.2.mem, rfl⟩),
    (bound.and t.ok).mono fun _ h => h.2.step _ h.1⟩

/-! ## Composition -/

lemma Read.on {a : Law E} (ha : Read a Q) (e : ∀ d x, P d x → Q d x) : Read a P := by
  intro _ _ _ _ _ t
  exact ha (t.mono e)

lemma Play.on (hr : Play r Q) (e : ∀ d x, P d x → Q d x) : Play r P where
  len := hr.len
  tag := hr.tag
  step t := hr.step (t.mono e)

abbrev steer : Dom E := fun d => d.r.Steer d.t d.rom out d.i
abbrev deliver : Dom E := fun d => d.r.Deliver d.t out d.i

lemma pre : Read (fun d : Sample E => d.r.pre d.t out d.i) (steer out) := by
  have drift := spin out (fun d : Sample E => (Enter.path out d).len)
    (fun _ hw _ q => (Enter.runs out hw q).len)
  refine ((kick_read out false).mul drift).on ?_
  intro d x h
  exact ⟨h.drift₁, by rw [drift_eval]; exact h.turn⟩

lemma post : Read (fun d : Sample E => d.r.post d.t d.rom out d.i) (steer out) := by
  have drift := spin (!out) (fun d : Sample E =>
    (Enter.path out d).len + (Exit.path out d).len + (Send.path out d).len)
    (fun _ hw _ q => ((Enter.runs out hw q).len.add (Exit.runs out hw q).len).add
      (Send.runs out hw q).len)
  simp only [Paving.post, drift_inv]
  refine ((drift.mul (core out)).mul (pre out)).on ?_
  intro d x h
  refine ⟨h, ?_⟩
  rw [Paving.pre_eval]
  exact ⟨h.fits, h.drift₂⟩

abbrev route (c : Arm) : Path E := fun d => d.w.trail c out d.i

lemma steering : Play (route (E := E) out .steer) (steer out) := by
  refine (((Enter.play out).append ((reset out).right (pre out))).append
    ((Exit.play out).right (post out))).on ?_
  intro d x h
  refine ⟨⟨h.enter, h, ?_⟩, h, ?_⟩
  · rw [Paving.pre_eval]
    exact h.fits
  · dsimp only
    rw [Paving.post, drift_inv, Arr.eval_mul, Paving.pre_eval, Arr.eval_mul, drift_eval]
    exact h.exit

lemma result : Read (fun d : Sample E => d.r.H d.t d.rom out d.i) (steer out) :=
  (((kick_read out true).mul (core out)).mul (kick_read out false)).on fun _ _ h =>
    ⟨h.turn, h.fits, h.undo⟩

lemma delivery : Play (route (E := E) out .deliver) (deliver out) := by
  have drift := spin (!out) (fun d : Sample E => (Send.path out d).len)
    (fun _ hw _ q => (Send.runs out hw q).len)
  unfold route
  simp only [Stage.trail, Paving.trail, Paving.paid, drift_inv]
  refine ((Send.play out).right drift).on ?_
  intro d x h
  exact ⟨h.fee, by rw [drift_eval]; exact h.send⟩

def screen (c : Arm) : Dom E :=
  match c with
  | .steer => steer out
  | .deliver => deliver out

lemma play (c) : Play (route (E := E) out c) (screen out c) := by
  cases c
  · exact steering out
  · exact delivery out

/-! ## Specialize to the route windows -/

lemma test (g : X.Good) {c} (cheap : Cheap S x) (inside : X.Inside c x) :
    Test (screen out c) X x := by
  let claim (w : Stage E) (i : Row D) :=
    ∀ y, w.On c i y → screen out c ⟨w, i⟩ y
  have : ∀ᶠ i in S.l, claim (X.stage i) (X.row i) := by
    refine g.eventually claim fun w hw => ?_
    let := hw.strong
    filter_upwards [hw.paving.pockets hw.kit hw.engine out] with i h
    rintro y ⟨p, z, hp, hz, rfl⟩
    cases c
    · obtain rfl : p = 0 := hp; exact h.1 _ hz
    · exact h.2 _ hp _ hz
  exact ⟨g, cheap, (this.and inside).mono fun _ h => h.1 _ h.2⟩

lemma acc (g : X.Good) (c) : X.Accessible c out where
  len := (play out c).len g
  tag := (play out c).tag g
  loc free bound _ cheap inside :=
    ((play out c).step (test out g cheap inside) free bound).cheap
  result cheap inside := by
    cases c
    · exact (result out (test out g cheap inside)).cheap
    · have e := ((play out .deliver).step (test out g cheap inside)
        ((play out .deliver).len g) (Eventually.of_forall fun _ => le_rfl)).cheap
      have endpt (w : Stage E) (hw : w.Ready) :
          ∀ᶠ i in w.t.ctx.l, (w.trail .deliver out i).stop = w.result .deliver out i := by
        filter_upwards [hw.nominal out] with i h
        exact (h.1 .deliver).stop.trans (one_mul _)
      exact e.congr ((g.eventually _ endpt).mono fun i h =>
        congrArg (fun a => readout (X.gauge i) a _) h)

end Query

public theorem access : Access :=
  fun _ g c out => Query.acc out g c

end OAI.MathematicalPhysics.NewtonianGravity.Three.CK
