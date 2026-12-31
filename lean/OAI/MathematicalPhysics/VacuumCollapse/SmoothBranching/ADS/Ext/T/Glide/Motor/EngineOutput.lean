module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor.EngineLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff.Intake
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Raw tests for orbit and tuning data

Continuation of `Ledger`. Sections:

* Raw tests for orbit and tuning data.
* Low orders through iteration, requiring some further raw tests.
* Output: velocity and frequency estimates; running the construction
  (Wing, Anchor, etc.); conclusion of `Motor.Theory`.

We want to recognize, by assertions about raw data, the good behavior
of an engine. Some such assertions are already built into the hypotheses,
like links to raw data at **any** relevant zoom; bounds through order ten;
and exact equations. But the construction also uses specific
inequalities that hold at the block zoom; these, too, we will want
at other zooms. We see here that it's sufficient to include certain tests
on the raw data.

We treat the initial and post-tuning tests, then low-order derivative tests, by sandwiching each
test between strict and weak versions in the zoom. For instance,
`Lit` implies the raw test (eventually); that in turn implies `Spark`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix KArith

open Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Swift

sb_fix_matrix

open Quay Ultra ZoomCalc
open ZoomCalc.Cart (size)

open Stage Engine

section

/-! ## Rules for such tests -/

structure Sandwich (strict weak : Prop) (test : Hy Prop) : Prop where
  passes : strict → Ev test
  solves : Ev test → weak

namespace Sandwich
variable {P Q P' Q' : Prop} {p p' : Hy Prop}

lemma next (h : Sandwich P Q p) (h' : Q → Sandwich P' Q' p') :
    Sandwich (P ∧ P') (Q ∧ Q') (p ∧ p') where
  passes hp :=
    let e := h.passes hp.1
    e.and ((h' (h.solves e)).passes hp.2)
  solves e :=
    let q := h.solves e.left
    ⟨q, (h' q).solves e.right⟩

lemma and (h : Sandwich P Q p) (h' : Sandwich P' Q' p') :
    Sandwich (P ∧ P') (Q ∧ Q') (p ∧ p') :=
  h.next (fun _ => h')

lemma gate {R : Prop} (h : R → Sandwich P Q p) :
    Sandwich (R → P) (R → Q) (R → p) where
  passes hp := ev_imp.mpr fun e =>
    let l := ev_const.mp e
    (h l).passes (hp l)
  solves e r := (h r).solves ((ev_const.mpr r).mp e)

lemma finite {ι : Type} {P Q : ι → Prop} {p : Hy (ι → Prop)}
    {D : ι → Prop} (hd : Set.Finite {i | D i})
    (h : ∀ i, D i → Sandwich (P i) (Q i) (p i)) :
    Sandwich (∀ i, D i → P i) (∀ i, D i → Q i) (∀ i, D i → p i) where
  passes hp := (eventually_all_finite hd).mpr fun i hi => (h i hi).passes (hp i hi)
  solves e i hi := (h i hi).solves (e.mono fun hp => hp i hi)

lemma lt [Zoom] {a b : K} {x y : Hy ℝ} (hx : Reads a x) (hy : Reads b y) :
    Sandwich (a < b) (a ≤ b) (x < y) :=
  ⟨hx.ev_lt hy, fun e => hx.le hy (e.mono fun h => h.le)⟩

end Sandwich

/-- Domains of quantification, e.g. a closed interval. -/
structure Matches {A R : Type} [Reps A R] (D : A → Prop) (d : Hy (R → Prop)) : Prop where
  down (x : Hy R) : Ev (d x) → ∃ a, D a ∧ Reads a x
  up {a} : D a → ∃ x : Hy R, Ev (d x) ∧ Reads a x

namespace Matches

section
variable {A R : Type} [Reps A R] {D D' : A → Prop} {d d' : Hy (R → Prop)}

lemma all {P Q : A → Prop} {p : Hy (R → Prop)} (h : Matches D d)
    (f : ∀ a, D a → ∀ x : Hy R, Reads a x → Sandwich (P a) (Q a) (p x)) :
    Sandwich (∀ a, D a → P a) (∀ a, D a → Q a) (∀ x, d x → p x) where
  passes hp := ev_forall.mpr fun x => ev_imp.mpr fun e => by
    obtain ⟨a, ha, hx⟩ := h.down x e
    exact (f a ha x hx).passes (hp a ha)
  solves e a ha := by
    obtain ⟨x, hx, r⟩ := h.up ha
    exact (f a ha x r).solves (hx.mp (e.all x))

lemma congr (h : Matches D d) (f : ∀ a, D' a ↔ D a) (g : ∀ [UIdx] x, d' x ↔ d x) :
    Matches D' d' := by
  have : D' = D := funext fun _ => propext (f _)
  have : @d' = @d := funext fun i => funext fun _ => propext (@g i _)
  subst D'; subst d'
  exact h

lemma or (h : Matches D d) (h' : Matches D' d') :
    Matches (fun a => D a ∨ D' a) (fun x => d x ∨ d' x) where
  down x e := by
    rcases ev_or.mp e with e | e
    · obtain ⟨a, ha, r⟩ := h.down x e
      exact ⟨a, .inl ha, r⟩
    · obtain ⟨a, ha, r⟩ := h'.down x e
      exact ⟨a, .inr ha, r⟩
  up ha := by
    rcases ha with ha | ha
    · obtain ⟨x, e, r⟩ := h.up ha
      exact ⟨x, e.mono (fun h => .inl h), r⟩
    · obtain ⟨x, e, r⟩ := h'.up ha
      exact ⟨x, e.mono (fun h => .inr h), r⟩

end

variable [Zoom] {l u : K} {L U : Hy ℝ}

lemma interval (hl : Reads l L) (hu : Reads u U) (h : l < u) :
    Matches (fun a => l ≤ a ∧ a ≤ u) (fun x => L ≤ x ∧ x ≤ U) where
  down x e := by
    have b : Moderate (x - L) :=
      (hu.sub hl).moderate.of_bound (.of_le
        (e.left.mono fun hx => sub_nonneg.mpr hx)
        (e.right.mono fun hx => sub_le_sub hx le_rfl))
    have c : Moderate x := (b.add hl.moderate).congr (.of_forall (sub_add_cancel ..))
    exact ⟨_, ⟨hl.le c.reads e.left, c.reads.le hu e.right⟩, c.reads⟩
  up {a} ha := by
    have r := hl.max ((Reads.rep a).min hu)
    rw [min_eq_left ha.2, max_eq_right ha.1] at r
    exact ⟨_, (hl.ev_lt hu h).mono
      (fun e => ⟨le_max_left .., max_le e.le (min_le_right ..)⟩), r⟩

lemma abs (hu : Reads u U) (h : 0 < u) :
    Matches (fun a => |a| ≤ u) (fun x => |x| ≤ U) :=
  (interval hu.neg hu (by karith [h])).congr (fun _ => abs_le) (fun _ => abs_le)

lemma ball (hl : Reads l L) (hu : Reads u U) (h : 0 < u) :
    Matches (fun a => |a - l| ≤ u) (fun x => |x - L| ≤ U) :=
  (interval (hl.sub hu) (hu.add hl) (by karith [h])).congr
    (fun _ => by rw [abs_le, sub_le_iff_le_add, neg_le_sub_iff_le_add,
      sub_le_iff_le_add]) (fun _ => by rw [abs_le, sub_le_iff_le_add, neg_le_sub_iff_le_add,
      sub_le_iff_le_add])

lemma eight : Matches (fun a : K => |a| ≤ 8) (fun x => |x| ≤ 8) :=
  abs (.ofNat _) (by karith)

end Matches

lemma order_left {A B : Type} {D : A → Prop} {E : B → Prop} {F : A → B → Prop} :
    (∀ a b, D a → E b → F a b) ↔ (∀ a, D a → ∀ b, E b → F a b) :=
  ⟨fun f a h b => f a b h, fun f a b h => f a h b⟩

/-! ## The tests -/

namespace Trial

def circleR (s : ℝ) : V 2 := vec2 (Real.cos s) (Real.sin s)
def tangentR (s : ℝ) : V 2 := vec2 (-Real.sin s) (Real.cos s)

def zs (r : Roll ℝ) (p s : ℝ) : V 2 := fderiv ℝ (r.z p 0) s 1

def bend (r : Roll ℝ) (p s : ℝ) : ℝ :=
  let v := fderiv ℝ (zs r p) s 1
  let w := zs r p s
  v 0 * w 1 - v 1 * w 0

def mat (phi tau omega : ℝ → ℝ) (p : ℝ) : Mat 3 3 :=
  Matrix.of fun i =>
    ![iteratedFDeriv ℝ (i.val + 1) phi p (fun _ => 1),
      iteratedFDeriv ℝ (i.val + 1) tau p (fun _ => 1),
      iteratedFDeriv ℝ (i.val + 1) omega p (fun _ => 1)]

def rank (e : Stock) (p : ℝ) : ℝ :=
  (mat e.roll.Φ (fun x => e.boost.ut * e.roll.mean x 0) e.roll.Ω p).det *
    fderiv ℝ e.roll.Φ p 1

def interior (H x : ℝ) : Prop := 1 < H * x ∧ x < H

variable [Request] [Design] [Block] [Ridge] [Loop] [Board.Theory]
variable [Wing.Theory] [Belt.Geometry]
variable (P : Pattern) (H : ℝ) (e : Stock) (m : Mark ℝ)
local notation "pow" => e.belt.pow
local notation "h₀" => pow hVal
local notation "unit" => pow (0.95 * hVal)
local notation "length" => e.belt.len

def tiny : Prop := pow 1 < (bill P H)⁻¹

def box (p n : ℝ) := |p - P.u.P| ≤ 100 * P.u.W ∧ |n| ≤ 100 * P.u.W

def spark : Prop :=
  |m.p₀ - P.u.P| < P.u.W / 200 ∧
  interior H (e.boost.ut * h₀ / length) ∧
  interior H (e.boost.uz * h₀ / length) ∧
  interior H (e.boost.vz / h₀ / length) ∧
  |3 * (√3) * e.boost.uz - e.boost.ut| < 0.001 * e.boost.ut ∧
  (∀ p, box P p 0 → |e.roll.ℓ p - 1| < 0.01) ∧
  (∀ p, box P p 0 → |e.roll.mean p 0 - 1| < 0.01) ∧
  (∀ p, box P p 0 → ∀ s, |s| ≤ 8 → |e.roll.vel p s 0 - 1| < 0.01) ∧
  (∀ p, box P p 0 → ∀ s, |s| ≤ 8 →
    1 < P.M * e.roll.A p s ∧ 1 < P.M * e.roll.ρ p s ∧ 1 < P.M * e.roll.ξ p s) ∧
  (∀ p, box P p 0 → ∀ s ∈ P.net.points,
    |e.roll.A p s - P.q.A s| < P.net.δ ∧
    |e.roll.B p s - P.q.B s| < P.net.δ ∧
    |e.roll.ρ p s - P.q.ρ s| < P.net.δ ∧
    |e.roll.ξ p s - P.q.ξ s| < P.net.δ) ∧
  (∀ p n, box P p n → ∀ s, |s| ≤ 8 →
    ‖e.roll.z p n s - circleR s‖ < 1 / 10^7 ∧
    ‖fderiv ℝ (e.roll.z · n s) p 1 + P.orient • circleR s‖ < 1 / 10^7 ∧
    ‖fderiv ℝ (e.roll.z p · s) n 1 - P.orient • circleR s‖ < 1 / 10^7 ∧
    ‖fderiv ℝ (e.roll.z p n) s 1 - tangentR s‖ < 1 / 10^7) ∧
  (¬ P.Main → ∀ p, box P p 0 → ∀ s, |s| ≤ 8 →
    ‖fderiv ℝ (zs e.roll p) s 1 + circleR s‖ < 1 / 10^7)

def thrust : Prop :=
  (P.Main → interior H (m.Rmark / unit)) ∧
  (P.Main → interior H (m.Lmark / unit)) ∧
  (P.Main → ∀ p s, |p-m.p₀| ≤ h₀^4 →
    (|s| ≤ 2 * m.Rmark ∨ |s - Real.pi| ≤ 2 * m.Lmark) →
    |bend e.roll p s - pow P.depth| < pow P.depth / 10^7) ∧
  (P.Main → ∀ p, |p-m.p₀| ≤ h₀^4 →
    ∀ s, 0 ≤ s → s ≤ 0.2 → zs e.roll p s 0 < h₀) ∧
  (∀ p, |p-m.p₀| ≤ pow (s 460) → pow (s 450) < |rank e p|)

end Trial

/-! ## Reading differentiated orbit data -/

section
variable [Zoom]

lemma strip_near {u : Pin} {x : KV 3} (hx : x ∈ u.strip) : NearZ x u.strip :=
  mem_nhdsZ.mp ((abs_near ((LimZ.id.apply 0).sub (.const _)) hx.1).and
    (abs_near (LimZ.id.apply 1) hx.2))

lemma read_circle {s : K} {t : Hy ℝ} (h : Reads s t) : Reads (circle s) (Trial.circleR t) := by
  intro i; fin_cases i
  · exact h.cos
  · exact h.sin

lemma read_tangent {s : K} {t : Hy ℝ} (h : Reads s t) :
    Reads (tangent s) (Trial.tangentR t) := by
  intro i; fin_cases i
  · exact h.sin.neg
  · exact h.cos

lemma read_column [TransferTheory] {p : K} {x : Hy ℝ} {f : K → K} {g : Hy (ℝ → ℝ)}
    (h : DrawsAt f g p) (hx : Reads p x) (n) :
    Reads (iterZ n f p (fun _ => 1)) (iteratedFDeriv ℝ n g x (fun _ => 1)) :=
  let ⟨_, hp, m, t⟩ := h
  m.reads_iterZ t hp hx (fun _ => Reads.one)

lemma Sandwich.interior {H : ℝ} {x : K} {r : Hy ℝ} (hx : Reads x r) :
    Sandwich (Interior (K.real H) x) (Window (K.real H) x) (Trial.interior H r) :=
  .and (.lt .one ((Reads.real H).mul hx)) (.lt hx (.real H))

end

variable [Request] [Design] [Block] [Ridge] [Loop] [Board.Theory]
variable [Wing.Theory] [Belt.Geometry]
variable [Zoom] {P : Pattern} {H t : ℝ} {k : Mode} {e : Engine} {m : Mark K}
local notation "H₀" => K.real H
local notation "Ω" => K.real (bill P H)

namespace Check

variable (h : Check P H t e k)
include h

section

variable {u : K} {p n s : K → K} {x y z : Hy (ℝ → ℝ)}

lemma draw_flag (hp : DrawsAt p x u) (hn : DrawsAt n y u) (hs : DrawsAt s z u)
    (hD : P.more.Room (p u) (n u)) (f) :
    DrawsAt (fun v => e.roll.val f (vec3 (p v) (n v) (s v)))
      (fun v => e.raw.roll.val f (vec3 (x v) (y v) (z v))) u := by
  have q : DrawsAt (fun v => vec3 (p v) (n v) (s v)) (fun v => vec3 (x v) (y v) (z v)) u := by
    apply DrawsAt.pi
    intro i; fin_cases i
    · exact hp
    · exact hn
    · exact hs
  have flag {v : KV 3} (hv : v ∈ P.more.strip) :
      DrawsAt (e.roll.val f) (e.raw.roll.val f) v :=
    ⟨_, strip_near hv, h.fuel.link.val f, h.fuel.link.tame f⟩
  exact DrawsAt.comp (h := q) (flag hD)

lemma draw_z (hp : DrawsAt p x u) (hn : DrawsAt n y u) (hs : DrawsAt s z u)
    (hD : P.more.Room (p u) (n u)) :
    DrawsAt (fun v => e.roll.z (p v) (n v) (s v)) (fun v => e.raw.roll.z (x v) (y v) (z v)) u := by
  apply DrawsAt.pi
  intro i
  fin_cases i <;> exact h.draw_flag hp hn hs hD _

end

variable [TransferTheory] {p s : K} {x y : Hy ℝ}

lemma draw_zs (hp : P.more.Room p 0) (hx : Reads p x) (s : K) :
    DrawsAt (e.roll.zs p) (Trial.zs e.raw.roll x) s :=
  (h.draw_z (.const hx) .zero (DrawsAt.id (a := s)) hp).difZ .one

lemma read_bend (hp : P.more.Room p 0) (hx : Reads p x) (hy : Reads s y) :
    Reads (e.roll.bend p s) (Trial.bend e.raw.roll x y) :=
  let q := h.draw_zs hp hx s
  let v := q.reads_difZ hy .one
  let w := q.reads hy
  ((v.apply 0).mul (w.apply 1)).sub ((v.apply 1).mul (w.apply 0))

lemma read_rank (hp : P.more.Room p 0) (hx : Reads p x) :
    Reads (e.wr p) (Trial.rank e.raw x) := by
  have flag := h.draw_flag (DrawsAt.id (a := p)) .zero .zero hp
  have tau := (DrawsAt.const h.fuel.boost.ut).mul (flag (.mean 0))
  refine Reads.mul (.det ?_) ((flag .Φ).reads_difZ hx .one)
  intro i j
  fin_cases j
  · exact read_column (flag .Φ) hx _
  · exact read_column tau hx _
  · exact read_column (flag .Ω) hx _

end Check

/-! ## Trial transfers -/

attribute [mk_iff lit_iff] Engine.Lit
attribute [mk_iff spark_iff] Spark
attribute [mk_iff thrust_iff] Engine.Thrust
attribute [mk_iff push_iff] Push

lemma trial_tiny (h : e.Fueled P t k) :
    Sandwich (e.mag.pow 1 < Ω⁻¹) (e.mag.pow 1 ≤ Ω⁻¹) (Trial.tiny P H e.raw) :=
  .lt (h.belt.pow _) ((Reads.real _).inv (by karith [big P H]))

variable [TransferTheory] {r : Hy (Mark ℝ)}

lemma trial_spark (h : Check P H t e k) (w : m.Link r) :
    Sandwich (e.Lit P H₀ m.p₀) (Spark P e H₀ m.p₀) (Trial.spark P H e.raw r) := by
  rw [lit_iff, spark_iff]
  unfold Trial.spark
  have radius : Reads (100*P.u.wide) (100*P.u.W) := (.mul (.ofNat _) (.real _))
  have pos : 0 < 100*P.u.wide := by karith [h.w_pos]
  have ref : Reads P.u.ref P.u.P := .real _
  have horiz := Matches.ball ref radius pos
  have vert := Matches.abs radius pos
  have box : Matches (Box P · 0) (Trial.box P · 0) := by
    have u : 0 ≤ 100*P.u.W := by karith [h.pat.tiny.1]
    simp only [Box, Trial.box, abs_zero, pos.le, u, and_true]
    exact horiz
  have eps : Reads (1/10^7 : K) (1/10^7) :=
    .div .one (.pow (.ofNat _) _) (by karith)
  have boost := h.fuel.boost
  have read_h := h.fuel.belt.pow hVal
  have divide {x} {y : Hy ℝ} (hx : Reads x y) :
      Reads (x / (e.belt P).len) (y / e.raw.belt.len) :=
    hx.div h.len_read h.len.pos.ne'
  refine .and (.lt ((w.p₀.sub ref).abs) (.div (.real _) (.ofNat _) (by karith))) ?_
  refine .and (.interior (divide (boost.ut.mul read_h))) ?_
  refine .and (.interior (divide (boost.uz.mul read_h))) ?_
  refine .and (.interior (divide (boost.vz.div read_h (h.mag.pos _).ne'))) ?_
  -- slope
  apply Sandwich.and
  · exact .lt (.abs (.sub (.mul (.mul (.ofNat _) (.real _)) boost.uz) boost.ut))
      (.mul sci boost.ut)
  -- single orbit readings
  refine .and (box.all ?_) ?_
  · intro p hp x hx
    exact .lt (.abs (.sub (h.read_flag (h.box_more hp) hx .zero .zero _) .one)) sci
  refine .and (box.all ?_) ?_
  · intro p hp x hx
    exact .lt (.abs (.sub (h.read_flag (h.box_more hp) hx .zero .zero _) .one)) sci
  refine .and (box.all ?_) ?_
  · intro p hp x hx
    apply Matches.eight.all
    intro s _ y hy
    exact .lt (.abs (.sub (h.read_flag (h.box_more hp) hx .zero hy _) .one)) sci
  -- positive
  refine .and (box.all ?_) ?_
  · intro p hp x hx
    apply Matches.eight.all
    intro s _ y hy
    have f := h.read_flag (h.box_more hp) hx .zero hy
    refine .and ?_ (.and ?_ ?_) <;> exact .lt .one (.mul (.real _) (f _))
  -- finite sample
  refine .and (box.all ?_) ?_
  · intro p hp x hx
    apply Sandwich.finite P.net.points.finite_toSet
    intro s _
    have f := h.read_flag (h.box_more hp) hx .zero (.real s)
    refine .and ?_ (.and ?_ (.and ?_ ?_)) <;> exact .lt (.abs (.sub (f _) (.real _))) (.real _)
  apply Sandwich.and
  -- pose
  · simp only [Box, Trial.box, and_imp, order_left]
    apply horiz.all
    intro p hp x hx
    apply vert.all
    intro n hn y hy
    apply Matches.eight.all
    intro s _ z hz
    have ok := h.box_more ⟨hp, hn⟩
    have dp := h.draw_z (DrawsAt.id (a := p)) (.const hy) (.const hz) ok
    have dn := h.draw_z (.const hx) (DrawsAt.id (a := n)) (.const hz) ok
    have ds := h.draw_z (.const hx) (.const hy) (DrawsAt.id (a := s)) ok
    have normal := (Reads.real P.orient).smul (read_circle hz)
    refine .and (.lt ((dp.reads hx).sub (read_circle hz)).size eps) ?_
    refine .and (.lt ((dp.reads_difZ hx .one).add normal).size eps) ?_
    refine .and (.lt ((dn.reads_difZ hy .one).sub normal).size eps) ?_
    exact .lt ((ds.reads_difZ hz .one).sub (read_tangent hz)).size eps
  -- acceleration
  · refine .gate fun _ => box.all ?_
    intro p hp x hx
    apply Matches.eight.all
    intro s _ y hy
    have d := h.draw_zs (h.box_more hp) hx s
    exact .lt ((d.reads_difZ hy .one).add (read_circle hy)).size eps

lemma trial_thrust (h : Started P H t e k m) (w : m.Link r) :
    Sandwich (e.Thrust P H₀ m) (Push P e H₀ m) (Trial.thrust P H e.raw r) := by
  rw [thrust_iff, push_iff]
  unfold Trial.thrust
  have u : 0 < unitOff e.mag := h.mag.pos _
  have off := h.fuel.belt.pow (0.95 * hVal)
  refine .next (.gate fun _ => .interior (w.R.div off u.ne')) ?_
  intro right
  refine .next (.gate fun _ => .interior (w.L.div off u.ne')) ?_
  intro left
  have rh := h.fuel.belt.pow hVal
  have near : Matches (e.Near m.p₀)
      (fun p => |p-r.p₀| ≤ (e.raw.belt.pow hVal)^4) :=
    Matches.ball w.p₀ (rh.pow 4) h.near.pos
  refine .and ?_ (.and ?_ ?_)
  -- bends
  · refine .gate fun hm => ?_
    simp only [order_left]
    apply near.all
    intro p hp x hx
    have npos {y} (hy : Window H₀ (y / unitOff e.mag)) : 0 < 2*y :=
      mul_pos (by karith) ((div_pos_iff_of_pos_right u).mp (h.ofWindow hy).pos)
    have right := Matches.abs (.mul (.ofNat 2) w.R) (npos (right hm))
    have left := Matches.ball .pi_const (.mul (.ofNat 2) w.L) (npos (left hm))
    apply (right.or left).all
    intro s _ y hy
    have d := h.fuel.belt.pow P.depth
    have b := h.read_bend (h.more (h.room_wide (h.wide_near hp))) hx hy
    exact .lt (b.sub d).abs (d.div (.pow (.ofNat _) _) (by karith))
  -- bow
  · refine .gate fun _ => near.all ?_
    intro p hp x hx
    simp only [← and_imp]
    apply (Matches.interval .zero sci (by karith : (0:K) < 0.2)).all
    intro s _ y hy
    have vel := h.draw_zs (h.more (h.room_wide (h.wide_near hp))) hx s
    exact .lt ((vel.reads hy).apply 0) rh
  -- rank
  · apply (Matches.ball w.p₀ (h.fuel.belt.pow _) (h.mag.pos _)).all
    intro p hp x hx
    exact .lt (h.fuel.belt.pow _) (h.read_rank (h.more (h.room_wide (h.wide_rank hp))) hx).abs

end

/-!
# Low orders through iteration

Bounds for low positive derivatives, and extra metric bounds needed
for iteration. Here for fields on the tube, band, Gaussian chart.
(We'll handle velocity directly from bounds on orbit data.)

We need the bounds in terms of the scales themselves, not just in price
— the scales may have zero price when repriced for a later step!
We include raw tests to ensure this. The sandwich arguments only quantify
over small sets; in particular we work modulo exact symmetries.

-/

section

local notation "X" => KV 4

/-! ## Derivative tests -/

lemma Matches.pi {ι : Type} [Finite ι] {A R : Type} [Reps A R] {D : A → Prop} {d : Hy (R → Prop)}
    (h : Matches D d) :
    Matches (fun a : ι → A => ∀ i, D (a i)) (fun x => ∀ i, d (x i)) where
  down x e := by
    choose a ha r using fun i => h.down (x i) (e.all i)
    exact ⟨a, ha, r⟩
  up ha := by
    choose x e r using fun i => h.up (ha i)
    exact ⟨fun i => x i, eventually_all.mpr e, r⟩

section
variable [Zoom]
variable {A B R S : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- At positive orders through `j`. -/
def Gauge (rel : K → K → Prop) (j : ℕ) (G : K) (f : A → B) (x : A) : Prop :=
  ∀ n : ℕ, n ∈ Ioc 0 j → ∀ v : Fin n → A, (∀ i, size (v i) ≤ 1) →
    rel (size (iterZ n f x v)) G

variable [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]

def Trial.gauge (j : ℕ) (G : ℝ) (f : R → S) (x : R) : Prop :=
  ∀ n : ℕ, n ∈ Ioc 0 j → ∀ v : Fin n → R, (∀ i, ‖v i‖ ≤ 1) →
    ‖iteratedFDeriv ℝ n f x v‖ < G

variable [Reps A R] [RepsCart A R] [HasSupNorm A R] [RepsSMul K ℝ A R]
variable [Reps B S] [RepsCart B S] [HasSupNorm B S]

lemma Matches.ball_one : Matches (fun a : A => size a ≤ 1) (fun r => ‖r‖ ≤ 1) where
  down x e := by
    obtain ⟨a, ha⟩ := Nav.bounded_reads (A := A) e
    exact ⟨a, ha.size.le .one e, ha⟩
  up {a} ha := by
    have l := Reads.one.max (Reads.rep a).size
    rw [max_eq_left ha] at l
    have h := (l.inv one_ne_zero).smul (.rep a)
    rw [inv_one, one_smul] at h
    refine ⟨_, .of_forall ?_, h⟩
    intro
    have p : 0 < max 1 ‖rep a‖ := zero_lt_one.trans_le (le_max_left ..)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg p.le, inv_mul_le_iff₀ p, mul_one]
    exact le_max_right ..

lemma test_gauge [TransferTheory] {f : A → B} {x : A} {y : Hy R} {g : Hy (R → S)} {G} {L : Hy ℝ}
    (h : DrawsAt f g x) (hy : Reads x y) (hG : Reads G L) (j) :
    Sandwich (Gauge (· < ·) j G f x) (Gauge (· ≤ ·) j G f x) (Trial.gauge j L g y) := by
  obtain ⟨_, hx, m, t⟩ := h
  apply Sandwich.finite (finite_Ioc 0 j)
  intro n _
  apply Matches.ball_one.pi.all
  intro v _ w hw
  exact .lt (m.reads_iterZ t hx hy hw).size hG

end

section
variable [Zoom]
variable {A B R S : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

variable {rel : K → K → Prop} {j : ℕ} {G : K} {f : A → B} {x c : A}

lemma Gauge.congr (h : Gauge rel j G f x) {x'}
    (e : ∀ n ∈ Ioc 0 j, ∀ v, iterZ n f x' v = iterZ n f x v) :
    Gauge rel j G f x' := by
  intro n hn v hv
  rw [e n hn]
  exact h n hn v hv

lemma translated (he : ∀ᶠ y in nhdsZ x, f (y+c) = f y) (n v) :
    iterZ n f (x+c) v = iterZ n f x v := by
  rw [← iterZ_add_const]
  exact iterZ_congr he n v

variable [ArcTheory]

lemma Gauge.shear (h : Gauge rel j G f x) (hf : HolAt f x)
    {b} (he : ∀ᶠ y in nhdsZ x, f (y+c) = f y + b) :
    Gauge rel j G f (x+c) := by
  apply h.congr
  rintro (_|n) hn v
  · exact (lt_irrefl _ hn.1).elim
  · rw [← iterZ_add_const, iterZ_congr he, hf.iterZ_add (.const b),
      iterZ_const_succ, add_zero]

/-- Allowance for a gauge of up to three derivatives on a field costing width w. -/
structure Allow (w : ℝ) (G : K) : Prop where
  nonneg : 0 ≤ w
  bound {x : K} : Price (-4*w) x → x < G

variable [GenericAPI.SizeTheory] {w : ℝ}

lemma Allow.reg (a : Allow w G) (h : Hol f (disc w x))
    (val : ∀ y ∈ disc w x, Price (-w) (f y)) (hj : j ≤ 3) :
    Gauge (· < ·) j G f x := by
  intro n hn v hv
  have pv : Price 0 v := fun i =>
    Cart.price_size.mp (Price.one.of_le (Cart.size_nonneg _) (hv i))
  refine a.bound (Cart.price_size.mpr
    ((h.price_iterZ_disc' val mem_disc_self n pv).mono ?_))
  have l : (n : ℝ) ≤ 3 := by exact_mod_cast (hn.2.trans hj)
  karith [mul_le_mul_of_nonneg_right l a.nonneg]

variable [Reps A R] [Reps B S] {U : Set A}

lemma Allow.rate (a : Allow w G) (h : Rate w U f) (hx : x ∈ U) (hj : j ≤ 3) :
    Gauge (· < ·) j G f x :=
  a.reg (h.hol _ hx) (h.val _ hx) hj

lemma Allow.shift (a : Allow w G) (h : ShiftRate w U f) (hx : x ∈ U) (hj : j ≤ 3) :
    Gauge (· < ·) j G f x := by
  have hol := h.hol _ hx
  have g := a.reg (hol.sub (.const (f x))) (fun y hy =>
    (h.diff _ hx y hy).price.mono (neg_nonpos.mpr a.nonneg)) hj
  rintro (_|n) hn v hv
  · exact (lt_irrefl _ hn.1).elim
  have p := g _ hn v hv
  have hf : HolAt f x := ⟨_, hol⟩
  rwa [hf.iterZ_sub (.const (f x)), iterZ_const_succ, sub_zero] at p

end

/-! ## The low test

At time zero, with longitude and orbit angle bounded. We also
include endpoints of the pitch and normal ranges.
-/

section
variable [Zoom] (b : Spine K) (C L G : K) (rel : K → K → Prop)

def Tight (x : X) : Prop :=
  (∀ n : ℕ, n ≤ 2 → ∀ v : Fin n → X, (∀ i, size (v i) ≤ 1) →
    rel (L^n * size (iterZ n b.gCart x v)) C) ∧
  rel (size ((b.gCart x)⁻¹)) C ∧
  Gauge rel 3 G b.gCart x ∧ Gauge rel 3 G b.pitch x

def LowTest : Prop :=
  (∀ p, |p-b.p₀| ≤ b.wide → ∀ y, |y| ≤ 8 → ∀ s, |s| ≤ 8 →
    Tight b C L G rel (b.chart (vec4 0 y p s)) ∧ Gauge rel 3 G b.chart (vec4 0 y p s)) ∧
  (∀ p, |p-b.p₀| ≤ b.near → ∀ n, |n| ≤ b.near →
    ∀ y, |y| ≤ 8 → ∀ s, |s| ≤ 8 →
      Gauge rel 1 G (uncurry b.gauss) (p, vec4 0 y n s))

end

namespace Trial

variable (b : Spine ℝ) (C L G : ℝ)

def tight (x : V 4) : Prop :=
  (∀ n : ℕ, n ≤ 2 → ∀ v : Fin n → V 4, (∀ i, ‖v i‖ ≤ 1) →
    L^n * ‖iteratedFDeriv ℝ n b.gCart x v‖ < C) ∧
  ‖(b.gCart x)⁻¹‖ < C ∧
  gauge 3 G b.gCart x ∧ gauge 3 G b.pitch x

def low : Prop :=
  (∀ p, |p-b.p₀| ≤ b.wide → ∀ y, |y| ≤ 8 → ∀ s, |s| ≤ 8 →
    tight b C L G (b.chart (vec4 0 y p s)) ∧ gauge 3 G b.chart (vec4 0 y p s)) ∧
  (∀ p, |p-b.p₀| ≤ b.near → ∀ n, |n| ≤ b.near →
    ∀ y, |y| ≤ 8 → ∀ s, |s| ≤ 8 →
      gauge 1 G (uncurry b.gauss) (p, vec4 0 y n s))

end Trial

/-! ## Sufficiency of these tests -/

section
variable [Zoom] {b : Spine K} {w : ℝ}

lemma pitch_near (r : b.Charted w) {x : X} {p d}
    (h : |b.pitch x - p| < d) :
    ∀ᶠ y in nhdsZ x, |b.pitch y - p| < d :=
  (r.pitch_lifts.tendsto (mem_nhdsZ.mp univ_mem)).eventually
    (abs_near (LimZ.id.sub (.const _)) h)

lemma recover (x : X) :
    ∃ y s d, |y| ≤ 8 ∧ |s| ≤ 8 ∧ Deck d ∧
      x = vec4 0 y (x 2) s + d + ![x 0, 0, 0, 0] := by
  obtain ⟨y, u, hu, hy, ey⟩ := fold_turn (x 1)
  obtain ⟨s, v, hv, hs, es⟩ := fold_turn (x 3)
  refine ⟨y, s, ![0, u, 0, v], hy, hs, ⟨rfl, hu, rfl, hv⟩, ?_⟩
  ext i
  fin_cases i
  · change x 0 = 0 + 0 + _
    rw [add_zero, zero_add]; rfl
  · exact ey.trans (add_zero _).symm
  · exact ((add_zero _).trans (add_zero _)).symm
  · exact es.trans (add_zero _).symm

variable [AxK.Theory] {C L G : K} {rel : K → K → Prop}

lemma Tight.time (r : b.Regular w) {x} (hx : x ∈ b.tube)
    (h : Tight b C L G rel x) (t) :
    Tight b C L G rel (AxK.shiftT t x) := by
  have step : ∀ᶠ y in nhdsZ x, b.gCart (y + t • AxK.dt) = b.gCart y :=
    (pitch_near r.toCharted hx).mono fun y hy => by
      rw [← AxK.shiftT_eq_add_smul]
      exact (r.toric hy).time t
  refine ⟨?_, by rw [(r.toric hx).time t]; exact h.2.1, ?_, ?_⟩
  · intro n hn v hv
    rw [AxK.shiftT_eq_add_smul, translated step]
    exact h.1 n hn v hv
  · rw [AxK.shiftT_eq_add_smul]
    exact h.2.2.1.congr (fun n _ v => translated step n v)
  · rw [AxK.shiftT_eq_add_smul]
    refine h.2.2.2.congr (fun n _ v => translated (.of_forall fun y => ?_) n v)
    rw [← AxK.shiftT_eq_add_smul, r.pitch_time]

variable [ArcTheory]

lemma LowTest.band (h : LowTest b C L G rel) (r : b.Regular w)
    {x} (hx : x ∈ b.band) :
    Tight b C L G rel (b.chart x) ∧ Gauge rel 3 G b.chart x := by
  obtain ⟨y, s, d, hy, hs, hd, hx'⟩ := recover x
  let t := x 0
  let z := d + ![t, 0, 0, 0]
  let q := vec4 0 y (x 2) s
  have eq : x = q + z := hx'.trans (add_assoc ..)
  have hq : q ∈ b.band := hx
  have step {v} (hv : v ∈ b.band) :
      b.chart (v+z) = AxK.shiftT t (b.chart v) := by
    have hd' : v+d ∈ b.band := by
      change b.Wide (v 2 + d 2)
      rw [hd.2.2.1, add_zero]
      exact hv
    have period := (r.chart_eq hd' hv).mpr (by rwa [add_sub_cancel_left])
    rw [show v+z = slide t 0 (v+d) from (add_assoc ..).symm, r.chart_slide hd',
      period, AxK.rot_zero]
  obtain ⟨tight, gauge⟩ := h.1 (x 2) (le_of_lt hx) y hy s hs
  rw [eq, step hq]
  refine ⟨tight.time r (r.toCharted.into hq) _,
    gauge.shear ⟨_, r.chart_reg.hol _ hq⟩ (b := t • AxK.dt) ?_⟩
  exact (abs_near ((LimZ.id.apply 2).sub (.const _)) hq).mono fun v hv => by
    rw [step hv, AxK.shiftT_eq_add_smul]

lemma LowTest.tube (h : LowTest b C L G rel) (r : b.Regular w)
    {x} (hx : x ∈ b.tube) : Tight b C L G rel x := by
  obtain ⟨q, hq, rfl⟩ := r.onto hx
  exact (h.band r hq).1

omit [AxK.Theory] in
lemma LowTest.gdom (h : LowTest b C L G rel) (r : b.Regular w)
    {a} (ha : a ∈ b.gdom) : Gauge rel 1 G (uncurry b.gauss) a := by
  obtain ⟨p, x⟩ := a
  obtain ⟨y, s, d, hy, hs, hd, hx⟩ := recover x
  let q := (p, vec4 0 y (x 2) s)
  have hq : q ∈ b.gdom := ha
  have gauge := h.2 p (le_of_lt ha.1) (x 2) ha.2.le y hy s hs
  let t := x 0
  let z := d + ![t, 0, 0, 0]
  have eq : (p, x) = q + (0, z) := Prod.ext (add_zero _).symm (hx.trans (add_assoc ..))
  rw [eq]
  refine gauge.shear ⟨_, r.gauss_reg.hol _ hq⟩ (b := z) ?_
  have near : ∀ᶠ v in nhdsZ q, v ∈ b.gdom :=
    (abs_near (LimZ.id.fst.sub (.const _)) hq.1).and
      (abs_near (LimZ.id.snd.apply 2) hq.2)
  apply near.mono
  intro v hv
  have hd' : (v.1, v.2+d) ∈ b.gdom := by
    refine ⟨hv.1, ?_⟩
    change |v.2 2 + d 2| < _
    rw [hd.2.2.1, add_zero]
    exact hv.2
  change b.gauss (v.1 + 0) (v.2 + z) = _
  rw [add_zero, show v.2 + z = slide t 0 (v.2+d) from (add_assoc ..).symm,
    r.gauss_slide hd', r.gauss_deck hv hd]
  exact add_assoc ..

end

/-! ## Test domains as an engine starts -/

section
variable [Zoom]

lemma read_box {p y s : K} {p' y' s' : Hy ℝ}
    (hp : Reads p p') (hy : Reads y y') (hs : Reads s s') :
    Reads (vec4 0 y p s) (vec4 0 y' p' s') := by
  intro i; fin_cases i
  · exact Reads.zero
  · exact hy
  · exact hp
  · exact hs

lemma pin_near {u : Pin} {q} (hq : q ∈ u.band) : NearZ q u.band :=
  mem_nhdsZ.mp (abs_near ((LimZ.id.apply 2).sub (.const _)) hq)

lemma cabin_near {u : Pin} {q} (hq : q ∈ u.cabin) : NearZ q u.cabin :=
  mem_nhdsZ.mp ((abs_near (LimZ.id.fst.sub (.const _)) hq.1).and
    (abs_near (LimZ.id.snd.apply 2) hq.2))

end

variable [Request] [Design] [Block] [Ridge] [Loop] [Board.Theory]
variable [Wing.Theory] [Belt.Geometry]
variable [Zoom] {P : Pattern} {H t : ℝ} {e : Engine} {m : Mark K}
local notation "a" => e.belt P
local notation "A" => e.form P Mode.final m
local notation "b" => Ann.toSpine A
local notation "H₀" => K.real H

local notation "G" => major e.mag
local notation "L" => (Belt.len a / e.mag.h)

namespace Started
variable (h : Started P H t e .final m)
include h

lemma pitch_chart {q} (hq : q ∈ P.u.band) : (b).chart q ∈ P.u.tube b := by
  change P.u.Range ((b).pitch _)
  rwa [h.home.pitch_chart hq]

lemma patch_near {x} (hx : x ∈ e.patch P) : NearZ x (e.patch P) := by
  obtain ⟨z, hz, s, y, rfl⟩ := hx
  let q := vec4 s y (z 0) (z 1)
  have eq : bot2 q = z := by ext i; fin_cases i <;> rfl
  have f : (a).send4 q = (a).send s y z := by unfold Belt.send4; rw [eq]; rfl
  have sh := (h.geo.box_small ((h.fuel.retreat m).box hz)).le
  have hq : q ∈ Belt.patch := by change size _ ≤ _; rw [eq]; exact sh.trans (by karith)
  rw [← f]
  refine ⟨t * DVal, ?_⟩
  intro x hx
  obtain ⟨v, hv, rfl⟩ := h.geo.send_disc hq hx
  refine ⟨bot2 v, (h.fuel.retreat m).margin hz ?_, _, _, rfl⟩
  rw [← eq]
  change High 0 (v-q) at hv
  change High 0 (bot2 v - bot2 q)
  apply high_pi_iff.mpr
  intro i; fin_cases i
  · exact hv.apply 2
  exact hv.apply 3

lemma patch_det [AxK.Theory] {x} (hx : x ∈ e.patch P) : (e.g x).det ≠ 0 := by
  obtain ⟨z, hz, s, y, rfl⟩ := hx
  have toric (s y) : AxK.ToricAt e.g ((a).send s y z) :=
    (h.fuel.retreat m).symmetries.toric ⟨z, hz, s, y, rfl⟩
  intro hd
  have hub := h.geo.send_shift (-s) (-y) s y z
  rw [add_neg_cancel, add_neg_cancel] at hub
  have time := h.geo.send_shift (-s) 0 s y z
  rw [add_neg_cancel, add_zero, AxK.rot_zero] at time
  rw [← time] at hub
  have hz' : (e.g ((a).send 0 0 z)).det = 0 := by
    rw [hub, (toric 0 y).axial, time, (toric s y).time,
      Matrix.det_mul, Matrix.det_mul, hd, mul_zero, zero_mul]
  have g := (h.fuel.retreat m).det hz
  change (e.boost.pp a e.g z).det < _ at g
  simp only [Boost.pp, Belt.met, Belt.pull, Matrix.det_mul, hz', mul_zero, zero_mul] at g
  karith [g]

/-! ## At positive weight -/

section
variable [ArcTheory] [GenericAPI.SizeTheory]

lemma strict_test (tpos : 0 < t) (sturdy : e.Sturdy P H₀) :
    LowTest b H₀ L G (· < ·) := by
  have nonneg := (h.budget_roll.trans h.budget_input).trans h.budget_board
  have gap : t * (-(s 600 : ℝ)) < -4 * w P t .final := by
    have cost := h.budget_wing.trans h.budget_final
    karith [cost, nonneg, mul_lt_mul_of_pos_left (P.cost_bound .final) tpos]
  have gpos : 0 < G := h.mag.pos _
  have allow : Allow (w P t .final) G := by
    refine ⟨nonneg, ?_⟩
    intro x hx
    have v : |x| < |G| := (hx.high gap).abs_lt (h.mag.exactPrice _).low
    rw [abs_of_pos gpos] at v
    exact lt_of_le_of_lt (le_abs_self _) v
  constructor
  · intro p hp y _ s _
    have hq : vec4 0 y p s ∈ P.u.band := h.range' hp
    have hx := h.patch_chart hq
    exact ⟨⟨sturdy.cart hx, sturdy.inv hx,
      allow.rate ((h.fuel.retreat m).rate.mono h.budget_board) hx le_rfl,
      allow.rate h.home.pitch_ext (h.pitch_chart hq) le_rfl⟩,
      allow.shift h.home.chart_ext hq le_rfl⟩
  · intro p hp n hn y _ s _
    have hn' : (p, vec4 0 y n s) ∈ P.u.cabin := h.cabin hp hn
    exact allow.shift h.home.gauss_ext hn' (by decide)

end

/-! ## Sandwich -/

variable [TransferTheory] [AxK.Theory] {g : Hy MetricR} {r : Hy (Mark ℝ)}
local notation "B" => Ann.toSpine (e.write P g r)
local notation "Lr" => (e.raw.belt.len / e.raw.belt.pow hVal)
local notation "Gr" => e.raw.belt.pow (-(s 600 : ℝ))

lemma trial_low (page : e.Paper P t m g r) :
    Sandwich (LowTest b H₀ L G (· < ·)) (LowTest b H₀ L G (· ≤ ·))
      (Trial.low B H Lr Gr) := by
  have factor : Reads L Lr := h.len_read.div (h.fuel.belt.pow _) (h.mag.pos _).ne'
  have due : Reads G Gr := h.fuel.belt.pow _
  have link := h.ann_link page
  apply Sandwich.and
  · apply (Matches.ball link.p₀ link.wide h.w_pos).all
    intro p hp p' rp
    apply Matches.eight.all
    intro y _ y' ry
    apply Matches.eight.all
    intro s _ s' rs
    have hq : vec4 0 y p s ∈ P.u.band := h.range' hp
    have hx := h.patch_chart hq
    have chart : DrawsAt (b).chart (B).chart (vec4 0 y p s) :=
      ⟨_, pin_near hq, h.fits.chart, h.fits.chart_tame⟩
    have tube : NearZ ((b).chart (vec4 0 y p s)) (P.u.tube b) :=
      mem_nhdsZ.mp (pitch_near h.home.charted (h.pitch_chart hq))
    have pitch : DrawsAt (b).pitch (B).pitch _ :=
      ⟨_, tube, link.pitch.mono (subset_univ _), h.fits.pitch_tame⟩
    have cart : DrawsAt (b).gCart (B).gCart _ :=
      ⟨_, h.patch_near hx, h.metric_model page, page.rate.tame⟩
    have rq := read_box rp ry rs
    have rx := chart.reads rq
    refine .and ?_ (test_gauge chart rq due _)
    refine .and ?_ (.and ?_ (.and (test_gauge cart rx due _) (test_gauge pitch rx due _)))
    · apply Sandwich.finite (finite_Iic 2)
      intro n _
      apply Matches.ball_one.pi.all
      intro v _ w rw
      obtain ⟨_, neigh, model, tame⟩ := cart
      exact .lt ((factor.pow n).mul (model.reads_iterZ tame neigh rx rw).size) (.real _)
    · exact .lt ((cart.matrix_inv (h.patch_det hx)).reads rx).size (.real _)
  · apply (Matches.ball link.p₀ link.near h.near.pos).all
    intro p hp p' rp
    apply (Matches.abs link.near h.near.pos).all
    intro n hn n' rn
    apply Matches.eight.all
    intro y _ y' ry
    apply Matches.eight.all
    intro s _ s' rs
    have hx : (p, vec4 0 y n s) ∈ P.u.cabin := h.cabin hp hn
    exact test_gauge ⟨_, cabin_near hx, h.fits.gauss, h.fits.gauss_tame⟩
      (rp.pair (read_box rn ry rs)) due _

end Started
end

/-!
# Output

Here we chart the estimates for velocity (and mean drift) and
inspect the rates and Wronskian of the frequencies. We also put
together the annulus results and establish the `Motor` contract.

-/

section

local notation "Z" => KV 2
local notation "X" => KV 4

open Deckhouse

/-! ## Velocity and drift -/

section
variable [Zoom]

lemma axes0 (b : Boost K) (v : Z) : (b.axes *ᵥ v) 0 = b.ut * v 0 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change _ + 0 * _ = _
  rw [zero_mul, add_zero]; rfl

lemma axes1 (b : Boost K) (v : Z) : (b.axes *ᵥ v) 1 = b.uz * v 0 + b.vz * v 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rfl

/-- Within a factor two. -/
def both (u v : K) : Prop := u/2 < v ∧ v ≤ 2*u

structure Speed (b : Boost K) (r t z : K) : Prop where
  time : both b.ut t
  lon : both b.uz z
  slope : |3*z/(t/r) - 1| ≤ 0.01

lemma speed {b : Boost K} {r : K}
    (hu : 0 < b.ut) (hz : 0 < b.uz) (slope : |3*r*b.uz - b.ut| ≤ 0.001*b.ut)
    {x d : K} (hx : |x - 1| ≤ 0.01)
    (hd : |d| ≤ 0.001*b.uz) (small : |3*r*d| ≤ 0.001*b.ut) :
    Speed b r (b.ut * x) (b.uz * x + d) := by
  have l : 0.99 ≤ x := by karith [(abs_le.mp hx).1]
  have u : x ≤ 1.01 := by karith [(abs_le.mp hx).2]
  have xp : 0 < x := by karith [l]
  have a := mul_le_mul_of_nonneg_left l hu.le
  constructor
  · have c := mul_le_mul_of_nonneg_left u hu.le
    constructor <;> karith [a, c, hu]
  · have f := mul_le_mul_of_nonneg_left l hz.le
    have g := mul_le_mul_of_nonneg_left u hz.le
    constructor <;> karith [f, g, (abs_le.mp hd).1, (abs_le.mp hd).2, hz]
  · rw [div_div_eq_mul_div, abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
      le_div_iff₀ (mul_pos hu xp), div_le_iff₀ (mul_pos hu xp)]
    have f := mul_le_mul_of_nonneg_right (abs_le.mp slope).1 xp.le
    have g := mul_le_mul_of_nonneg_right (abs_le.mp slope).2 xp.le
    constructor <;> karith [f, g, a, hu, (abs_le.mp small).1, (abs_le.mp small).2]

lemma both.scaled {x y H r l : K} (k : both x y) (h : Window H (x*r/l))
    (u : 0 < H) (v : 0 < r) (w : 0 < l) : Window (2*H) (y*r/l) := by
  constructor
  · have b := mul_le_mul_of_nonneg_right k.1.le v.le
    karith [mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right w).mpr b) u.le, h.1]
  · have b := mul_le_mul_of_nonneg_right k.2 v.le
    karith [(div_le_div_iff_of_pos_right w).mpr b, h.2]

end

variable [Request] [Design] [Block] [Ridge] [Loop] [Board.Theory]
variable [Wing.Theory] [Belt.Geometry]
section

variable [Zoom] {P : Pattern} {H t : ℝ} {k : Mode} {e : Engine} {m : Mark K}
local notation "a" => e.belt P
local notation "A" => e.form P k m
local notation "b" => Ann.toSpine A
local notation "M₀" => K.real P.M
local notation "H₀" => K.real H
local notation "Ω" => K.real (bill P H)

namespace Started

variable (h : Started P H t e k m)
include h

lemma ut_le : |e.boost.ut| ≤ 1 := by
  rw [abs_of_pos h.ut.pos]; exact (h.ut.lt (.one _) (by price [])).le
lemma uz_le : |e.boost.uz| ≤ 1 := by
  rw [abs_of_pos h.uz.pos]; exact (h.uz.lt (.one _) (by price [])).le
lemma vz_le : |e.boost.vz| ≤ 1 := by
  rw [abs_of_pos h.vz.pos]; exact (h.vz.lt (.one _) (by price [])).le

lemma fast {v : Z} (hx : |v 0 - 1| ≤ 0.01) (hy : |v 1| ≤ M₀) :
    Speed e.boost (b).red ((e.boost.axes *ᵥ v) 0) ((e.boost.axes *ᵥ v) 1) := by
  have red : |3*(b).red| ≤ 6 := by
    have p := K.real_strictMono (by rw [Real.sqrt_lt'] <;> norm_num : Real.sqrt 3 < 2)
    rw [map_ofNat] at p
    change (b).red < _ at p
    rw [abs_of_pos (mul_pos (by karith) h.sizes.red_pos)]
    karith [p]
  have d : |e.boost.vz * v 1| ≤ e.boost.vz * Ω := by
    rw [abs_mul, abs_of_pos h.vz.pos]
    exact mul_le_mul_of_nonneg_left (hy.trans h.m_le) h.vz.pos.le
  have low := h.vz.mul h.huge
  rw [axes0, axes1]
  refine speed h.ut.pos h.uz.pos h.spark.slope hx (d.trans ?_) ?_
  · exact (low.lt ((h.num _).mul h.uz) (by price [])).le
  · rw [abs_mul]
    refine (mul_le_mul red d (abs_nonneg _) (by karith)).trans ?_
    exact (((h.num _).mul low).lt ((h.num _).mul h.ut) (by price [])).le

lemma drift_eq {p} (hp : P.u.Room p 0) :
    vec2 ((b).τ p) ((b).dz p) = e.boost.axes *ᵥ e.roll.mean p :=
  h.couple.drift hp

lemma tau {p} (hp : P.u.Room p 0) :
    (b).τ p = e.boost.ut * e.roll.mean p 0 :=
  (congrFun (h.drift_eq hp) 0).trans (axes0 ..)

variable [GenericTheory]

lemma motion {p} (hp : P.u.Room p 0) (s) :
    Speed e.boost (b).red ((b).k p s 0) ((b).k p s 1) := by
  rw [h.couple.k s hp]
  exact h.fast (v := top2 (e.roll.vel p s)) (h.vel hp s) (h.value _ hp)

lemma drift {p} (hp : P.u.Range p) : Speed e.boost (b).red ((b).τ p) ((b).dz p) := by
  have s := h.fast (v := e.roll.mean p) (h.spark.mean (h.box hp)) (h.value _ (h.room hp))
  rw [← h.drift_eq (h.room hp)] at s
  exact s

lemma speed_vel {q} (hq : q ∈ (b).band) :
    Speed e.boost (b).red ((b).vel q 0) ((b).vel q 1) :=
  h.motion (h.room_wide hq) _

end Started

/-- Formula for velocity on the orbit strip (also away
from the center of the normal chart, where its interpretation
isn't needed). -/
def velocity (e : Engine) (x : KV 3) : X :=
  let u := e.roll.val (.vel 0) x
  let v := e.roll.val (.vel 1) x
  vec4 (e.boost.ut * u) (e.boost.uz * u + e.boost.vz * v) 0 1

def pick (x : X) := vec3 (x 2) 0 (x 3)

namespace Started

variable (h : Started P H t e k m)
include h

lemma vel_eq {q} (hq : q ∈ P.u.band) :
    (b).vel q = velocity e (pick q) := by
  rw [Spine.vel, h.couple.k _ (h.room hq)]
  ext i
  fin_cases i
  · exact axes0 ..
  · exact axes1 ..
  · rfl
  · rfl

variable [GenericTheory] [ArcTheory]

lemma velocity_low :
    Sailor.Through 10 (2*Ω) P.u.strip (velocity e) := by
  intro x hx n hn v hv
  have reg i : HolAt (e.roll.val (.vel i)) x := ⟨_, (h.follows.reg _).hol _ hx⟩
  let f (c : K) i y := c * e.roll.val (.vel i) y
  have hol c i : HolAt (f c i) x := (HolAt.const c).mul (reg i)
  have g : HolAt (velocity e) x := holAt_pi_iff.mpr (by
    intro i; fin_cases i
    · exact hol _ _
    · exact (hol _ _).add (hol _ _)
    · exact HolAt.const 0
    · exact HolAt.const 1)
  have low {c : K} (hc : |c| ≤ 1) (i) : |iterZ n (f c i) x v| ≤ Ω := by
    have l := h.fuel.low (.vel i) x (h.more hx) n hn v hv
    rw [Cart.size_k] at l
    change |iterZ n (fun y => c • e.roll.val _ y) _ _| ≤ _
    rw [(reg i).iterZ_const_smul, smul_eq_mul, abs_mul]
    exact (mul_le_mul hc (l.trans h.m_le) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  apply size_bound
  intro i
  rw [← g.iterZ_apply]
  fin_cases i
  · exact (low h.ut_le 0).trans (by karith [h.one])
  · change |iterZ n (fun y => f e.boost.uz 0 y + f e.boost.vz 1 y) _ _| ≤ _
    rw [(hol _ _).iterZ_add (hol _ _), two_mul]
    exact (abs_add_le ..).trans (add_le_add (low h.uz_le _) (low h.vz_le _))
  · change |iterZ n (fun _ => (0 : K)) _ _| ≤ _
    rw [iterZ_const_zero, abs_zero]; karith [h.one]
  · change |iterZ n (fun _ => (1 : K)) _ _| ≤ _
    cases n
    · rw [iterZ_zero, abs_one]; karith [h.one]
    rw [iterZ_const_succ, abs_zero]; karith [h.one]

lemma velocity_band :
    Sailor.Through 10 (2*Ω) (b).band (b).vel := by
  intro x hx n hn v hv
  have vx := mem_nhdsZ.mpr (pin_near (h.band_sub hx))
  have eq : (b).vel =ᶠ[nhdsZ x] (fun y => velocity e (pick y)) :=
    (show ∀ᶠ y in nhdsZ x, y ∈ P.u.band from vx).mono fun _ => h.vel_eq
  have move i y (r : K) : pick (y + r • v i) = pick y + r • pick (v i) := by
    ext j; fin_cases j
    · rfl
    · change 0 = 0 + r * 0
      rw [mul_zero, add_zero]
    · rfl
  rw [iterZ_congr eq, iterZ_change move]
  refine h.velocity_low _ (h.room_wide hx) n hn _ ?_
  intro i
  apply size_bound
  intro j
  fin_cases j
  · exact (entry (v i) 2).trans (hv i)
  · change |(0 : K)| ≤ _; rw [abs_zero]; exact zero_le_one
  exact (entry (v i) 3).trans (hv i)

lemma velocity_value {q} (hq : q ∈ (b).band) : size ((b).vel q) ≤ 2*Ω := by
  have l := h.velocity_band q hq 0 (by decide) 0 (fun i => Fin.elim0 i)
  rwa [iterZ_zero] at l

lemma velocity_der : DerBound 3 (major e.mag) (b).band (b).vel :=
  fun x hx n _ hn v hv =>
    (h.velocity_band x hx n (hn.trans (by decide)) v hv).trans
      (((h.num _).mul h.huge).lt (h.band _) (by price [])).le

end Started

/-! ## Frequencies and inexpensive pose -/

namespace Started
variable (h : Started P H t e k m)
include h

local notation "w₀" => (t * P.rollWidth k)

lemma disc_range {x y} (hx : (b).Wide x) (hy : y ∈ disc w₀ x) : P.u.Range y := by
  have p : 0 < P.u.W/10 := by karith [h.pat.tiny.1]
  have h0 : High 0 (y-x) := disc_anti h.budget_roll hy
  have l := h0.abs_lt (ExactPrice.real p.ne').low
  rw [map_div₀, map_ofNat] at l
  change _ < |P.u.wide / 10| at l
  rw [abs_of_pos (by karith [h.w_pos] : 0 < P.u.wide/10)] at l
  change |x - m.p₀| < P.u.wide at hx
  apply (abs_sub_le y x P.u.ref).trans_lt
  karith [abs_sub_le x m.p₀ P.u.ref, l, hx, h.ref_close, h.w_pos]

variable [ArcTheory]

lemma cyl_rate (f) :
    Rate w₀ (b).cyl (fun x => e.roll.val f (vec3 x.1 0 x.2)) := by
  have shift : ShiftRate 0 (b).cyl (fun x => vec3 x.1 0 x.2) := by
    apply ShiftRate.pi
    intro i; fin_cases i
    · exact (ShiftRate.id le_rfl).fst
    · exact ShiftRate.const _
    · exact (ShiftRate.id le_rfl).snd
  simpa only [zero_add] using (h.fuel.rate f).comp_shift shift
    (fun _ hp => h.more (h.room_wide hp)) le_rfl h.budget_roll

lemma pose_cost :
    Adapted w₀ (b).cyl (uncurry ((b).pose a)) := by
  have ok : Adapted w₀ (b).cyl (fun x => e.roll.z x.1 0 x.2) := by
    apply Adapted.pi
    intro i; fin_cases i <;> exact (h.cyl_rate _).toAdapted
  exact ok.congr fun x hx y hy =>
    (h.home.pose y.2 (h.disc_range hx (High.fst hy))).symm

lemma pitch_rate (f) :
    Rate w₀ (b).pitches (fun p => e.roll.val f (vec3 p 0 0)) := by
  have shift : ShiftRate 0 (b).pitches (fun p => (p, (0:K))) :=
    (ShiftRate.id le_rfl).pair (.const 0)
  simpa only [zero_add] using (h.cyl_rate f).comp_shift shift
    (fun _ hp => hp) le_rfl h.budget_roll

lemma slope (r : (b).Regular (t * P.cost k)) : Slope.Ready b (t * P.cost k) := by
  have l := h.budget_input.trans (h.budget_board.trans (h.budget_wing.trans h.budget_final))
  exact {
    toSizes := r.toSizes
    phi := ((h.pitch_rate .Φ).congr (fun _ hx _ hy =>
      (h.couple.phi (h.room (h.disc_range hx hy))).symm)).mono l
    tau := r.τ_reg
    omega := ((h.pitch_rate .Ω).congr (fun _ hx _ hy =>
      (h.couple.omega (h.room (h.disc_range hx hy))).symm)).mono l
  }

end Started

namespace Driven
variable (h : Driven P H t e k m)
include h

lemma rank {p} (hp : |p - m.p₀| ≤ e.mag.pow (s 460)) {w}
    (hc : t * (s 450 : ℝ) ≤ w) : Slope.Rank b p w := by
  have near : ∀ᶠ x in nhdsZ p, P.u.Room x 0 :=
    (abs_near (LimZ.id.sub (.const _)) (h.wide_rank hp)).mono fun _ => h.room_wide
  have phi : (b).Φ =ᶠ[nhdsZ p] e.roll.Φ := near.mono fun _ => h.couple.phi
  have tau : (b).τ =ᶠ[nhdsZ p] (fun x => e.boost.ut * e.roll.mean x 0) :=
    near.mono fun _ => h.tau
  have om : (b).Ω =ᶠ[nhdsZ p] e.roll.Ω := near.mono fun _ => h.couple.omega
  have wr : Slope.wr (b).Φ (b).τ (b).Ω p = e.wr p := by
    simp only [Engine.wr, Slope.wr, Slope.mat, iterZ_congr phi, iterZ_congr tau,
      iterZ_congr om, difZ_congr phi]
  rw [Slope.Rank, wr]
  exact ((h.mag.exactPrice _).low.of_abs_le (by
    rw [abs_of_pos (h.mag.pos _)]
    exact h.thrust.rank hp)).mono hc

lemma quiet_rank {p} (hp : (b).Quiet p) (hk : k = .final) :
    Slope.Rank b p (t * P.cost k) := by
  have u : (s 460 : ℝ) < P.quiet k := hk.symm ▸ P.quiet_rank
  exact h.rank ((le_of_lt hp).trans (h.mag.anti u).le)
    (mul_le_mul_of_nonneg_left (by price [P.width_cost k, P.quiet_width k, u]) h.wgt)

end Driven

/-! ## Running -/

namespace Started

variable (h : Started P H t e k m)
include h

variable [GenericTheory] [ArcTheory]

lemma low (f) : Wing.LowThree P.u.strip (e.roll.val f) := by
  intro x hx j hj v hv
  exact Skiff.through_limited (h.fuel.low f) (.real _) (h.more hx)
    ⟨_, (h.follows.reg f).hol _ hx⟩ (hj.trans (by decide)) hv

lemma steady : Wing.Steady P.u b e.roll where
  low := h.low
  ell hp := by
    obtain ⟨l, u⟩ := abs_le.mp (h.spark.ell (h.box hp))
    exact ⟨by karith [l], by karith [u]⟩
  vel s hp := let f := h.motion (h.room hp) s; ⟨f.time.1, f.lon.1⟩
  drift hp := let f := h.drift hp; ⟨f.time.1, f.lon.1⟩
  pos s hp :=
    let f := h.positive (h.room hp) s
    let convert {x} (hx : 1 ≤ M₀ * x) :=
      pos_of_mul_pos_right (zero_lt_one.trans_le hx) (zero_le_one.trans h.m_one)
    ⟨convert f.1, convert f.2.2, convert f.2.1⟩

lemma ready : Wing.Ready P.u a b e.roll e.U (w P t k) := by
  have ret := h.fuel.retreat m
  exact {
    retreat := { ret with
      rate := ret.rate.mono h.budget_board
      pp := ret.pp.mono h.budget_board }
    rig := { h.rig with
      sizes := h.sizes.mono h.budget_board
      prices := by
        obtain ⟨t', v, d⟩ := h.rig.prices
        exact ⟨t', v, d.trans h.budget_board⟩ }
    follows := { h.follows with reg := fun f => (h.follows.reg f).mono h.budget_board }
    couple := h.couple
    steady := h.steady
    housing := h.home
    path := h.fuel.path
    orbit := h.fuel.orbit
    normal := h.fuel.normal
    profile := h.fuel.profile
  }

lemma runs : e.Runs P t k m where
  applied := h.applied
  ready := h.ready
  results := Wing.Theory.solve h.ready h.wing
  ut := h.ut_le
  uz := h.uz_le
  vz := h.vz_le
  patch := h.patch

lemma boosted : (b).Boosted (t * P.cost k) :=
  let u := h.runs.results.boosted
  { u with
    frame := u.frame.mono (neg_le_neg h.budget_final)
    frame_inv := u.frame_inv.mono (neg_le_neg h.budget_final) }

end Started

namespace Driven

variable (h : Driven P H t e k m) [GenericTheory] [ArcTheory]
include h

lemma regular : (A).Regular (t * P.cost k) :=
  (h.runs.results.pockets rfl h.bends).1.mono h.budget_final

lemma wider : (A).Wider e.mag := (h.runs.results.pockets rfl h.bends).2

/-! ## Consequences of vacuum -/

omit [ArcTheory] in
lemma anchor {p} (hp : (b).Wide p) :
    Anchor.Bounds P.M ((b).plane p) ∧ Anchor.Fit P.net P.q ((b).plane p) := by
  have u := h.room_wide hp
  rw [h.couple.plane u]
  let dir : KV 3 := vec3 0 0 1
  have d : size dir ≤ 1 := size_bound (by
    intro i; fin_cases i
    · exact show |(0 : K)| ≤ _ by simp
    · exact show |(0 : K)| ≤ _ by simp
    · exact (abs_one (α := K)).le)
  have flag f : Anchor.Bound P.M (fun s => e.roll.val f (vec3 p 0 s)) := by
    intro s j hj
    have l := h.fuel.low f (vec3 p 0 s) (h.more u) j hj (fun _ => dir) (fun _ => d)
    rw [Cart.size_k] at l
    have move (_ : Fin j) x (r : K) :
        vec3 p 0 (x + r • 1) = vec3 p 0 x + r • dir := by
      ext i; fin_cases i
      · change p = p + r * 0; rw [mul_zero, add_zero]
      · change 0 = 0 + r * 0; rw [mul_zero, add_zero]
      · rfl
    rw [iterZ_change (w := fun _ => dir) move]
    exact l
  exact ⟨⟨flag _, flag _, flag _, flag _, flag _, h.positive u⟩,
    h.spark.sample (h.box (h.range hp))⟩

variable {lam : K}

lemma plane (vac : (b).Vacuum lam) {p} (hp : (b).Quiet p) :
    let f := (b).plane p
    f.Valid (Wing.cost (w P t k)) ∧ Half.Both f ∧
    (∀ C, Ω ≤ C → PlaneBound C f) ∧
    (P.Main → Half.Short.Test f 0 (A).offR ∧ Half.Short.Test f K.pi (A).offL) := by
  obtain ⟨bounds, fit⟩ := h.anchor (h.wide_quiet hp)
  obtain ⟨valid, torque, bound, short⟩ :=
    h.pat.net.use (h.runs.results.plane vac p hp) bounds fit
  refine ⟨valid, torque, fun _ hc => bound _ ((h.below ?_).le.trans hc), ?_⟩
  · simp [billList]
  · intro hm
    obtain ⟨r, l⟩ := h.offsets_small hm
    exact ⟨(short hm _ r).1, (short hm _ l).2⟩

lemma flown (vac : (b).Vacuum lam) : (b).Flown (t * P.cost k) :=
  (h.runs.results.flown vac fun _ hp => (h.plane vac hp).1).mono h.budget_final

lemma torque (vac : (b).Vacuum lam) : Half.Ready b :=
  fun _ hp => (h.plane vac hp).2.1

lemma short (vac : (b).Vacuum lam) (hm : P.Main) : Half.Short.Ready A :=
  fun _ hp => (h.plane vac hp).2.2.2 hm

end Driven
end

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

/-! ## The bare annulus -/

section
variable {P : Pattern} {H : ℝ} {e : Engine} {m : Mark K}
local notation "A" => e.form P Mode.bare m
local notation "b" => Ann.toSpine A

lemma bare (h : Driven P H 1 e .bare m)
    (mag : e.mag = .base) (mark : m.pdag = m.p₀)
    (vac : ∀ x ∈ e.patch P, EE.Spot.ricci e.g x = 0) :
    e.Ready P m := by
  have zero : (b).Vacuum 0 := fun _ hp =>
    (vac _ (h.patch (h.wide_quiet hp))).trans (zero_smul ..).symm
  have cost : 1 * P.cost .bare = (s 410 : ℝ) := one_mul _
  have belt : e.belt P = .base P.lane := by rw [Engine.belt, mag]
  have kit : Kit P.lane A := {
    regular := cost ▸ h.regular
    flown := cost ▸ h.flown zero
    half := h.torque zero
    position := belt ▸ h.home.position
    bow hm := by
      have f := h.bow hm
      rw [mag] at f
      exact f
    pose := by
      have q := h.pose_cost
      rw [one_mul, belt] at q
      exact q
    wide := by
      change Limited (K.real P.u.W)⁻¹
      rw [← map_inv₀]
      exact Limited.real _
    quiet := by
      change e.mag.pow (5*hVal) = _
      have l := pow_mul_nat h.mag 5 hVal
      rw [mag]
      rw [mag] at l
      simpa only [Nat.cast_ofNat] using! l
    vacuum := zero
    door := by
      change (if P.Main then _ else _) = _
      simp only [Pattern.Main, mag]
      rfl
    pdag := mark
    dummy_off := h.offsets_disk
  }
  exact {
    kit := kit
    pitch := cost ▸ h.pitch
    slope := (h.slope h.regular.toRegular).mono (by rw [cost]; price [])
    rank := h.rank (by rw [sub_self, abs_zero]; exact (h.mag.pos _).le) (one_mul _).le
  }

end

/-! ## The final annulus -/

def program (P : Pattern) : Program where
  limit H := 2 * bill P H
  test H e g m :=
    Trial.tiny P H e ∧ Trial.spark P H e m ∧ Trial.thrust P H e m ∧
      Trial.low (e.write P g m).toSpine H (e.belt.len / e.belt.pow hVal)
        (e.belt.pow (-(s 600 : ℝ)))

variable [AxK.Theory] [TransferTheory]

section

variable [Zoom] {P : Pattern} {H t : ℝ} {e : Engine} {m : Mark K}
local notation "a" => e.belt P
local notation "A" => e.form P Mode.final m
local notation "b" => Ann.toSpine A
local notation "H₀" => K.real H
local notation "Ω" => K.real (bill P H)

local notation "G" => major e.mag
local notation "L" => (Belt.len a / e.mag.h)
variable {g : Hy MetricR} {r : Hy (Mark ℝ)}

omit [IntegrationTheory] in
lemma passes (hv : P.Valid) (hh : 1 ≤ H) (mag : e.mag = .base)
    (fuel : e.Fueled P 1 .final) (page : e.Paper P 1 m g r)
    (lit : e.Lit P H₀ m.p₀) (thrust : e.Thrust P H₀ m) (sturdy : e.Sturdy P H₀) :
    Ev ((program P).test H e.raw g r) := by
  have h : Started P H 1 e .final m := ignition hv hh mag fuel lit
  have tiny := (trial_tiny (H := H) fuel).passes (tiny_at_base _ _ mag)
  have first := (trial_spark h.toCheck page.mark).passes lit
  have next := (trial_thrust h page.mark).passes thrust
  have low := (h.trial_low page).passes (h.strict_test zero_lt_one sturdy)
  exact tiny.and (first.and (next.and low))

omit [IntegrationTheory] [GenericTheory] [ArcTheory] in
lemma from_test (hv : P.Valid) (hh : 1 ≤ H)
    (fuel : e.Fueled P t .final) (page : e.Paper P t m g r)
    (test : Ev ((program P).test H e.raw g r)) :
    Driven P H t e .final m ∧ LowTest b H₀ L G (· ≤ ·) := by
  simp only [program, ev_and] at test
  obtain ⟨tiny, spark, thrust, low⟩ := test
  have check : Check P H t e .final :=
    ⟨hv, by simpa using K.real_strictMono.monotone hh, fuel, (trial_tiny fuel).solves tiny⟩
  have h : Started P H t e .final m := ⟨check, (trial_spark check page.mark).solves spark⟩
  exact ⟨⟨h, (trial_thrust h page.mark).solves thrust, page.center⟩, (h.trial_low page).solves low⟩

omit [TransferTheory] [IntegrationTheory] in
lemma slim (h : Driven P H t e .final m) {lam} (vac : (b).Vacuum lam)
    (low : LowTest b H₀ L G (· ≤ ·)) {C} (hc : 2*Ω ≤ C) : (b).Slim e.mag C := by
  have bound : Ω ≤ C := by karith [hc, h.one]
  have ub := h.Hle.trans bound
  have book {x} (hx : Window H₀ x) : Between C x :=
    larger (hx.between h.Hpos) h.Hpos ub
  have next {x y} (hx : Window H₀ (x * e.mag.h / (a).len)) (hy : both x y) :
      Between C (y * e.mag.h / (a).len) := by
    have w := hy.scaled hx h.Hpos (h.mag.pos _) h.len.pos
    have u : 0 < 2*H₀ := by karith [h.Hpos]
    exact larger (w.between u) u (by karith [h.Hle, hc])
  have reg := h.regular.toRegular
  exact {
    constant := h.one.trans bound
    p₀ := h.center_bound.trans bound
    wide := larger h.wide_ok h.pos bound
    ut := book h.spark.ut
    uz := book h.spark.uz
    vz := book h.spark.vz
    vel_t hq := next h.spark.ut (h.speed_vel hq).time
    vel_z hq := next h.spark.uz (h.speed_vel hq).lon
    slope hq := (h.speed_vel hq).slope
    vel hq := (h.velocity_value hq).trans hc
    cart hx n hn v hv := le_trans ((low.tube reg hx).1 n hn v hv) ub
    inv hx := le_trans (low.tube reg hx).2.1 ub
    plane hp := (h.plane vac hp).2.2.1 _ bound
    der_cart := fun _ hx n l u => (low.tube reg hx).2.2.1 n ⟨l, u⟩
    der_pitch := fun _ hx n l u => (low.tube reg hx).2.2.2 n ⟨l, u⟩
    der_chart := fun _ hx n l u => (low.band reg hx).2 n ⟨l, u⟩
    der_vel := h.velocity_der
    der_gauss := fun _ hx n l u => low.gdom reg hx n ⟨l, u⟩
  }

variable [Forecast] [Cap]

lemma solves (hv : P.Valid) (hh : 1 ≤ H)
    (fuel : e.Fueled P t .final) (page : e.Paper P t m g r)
    (test : Ev ((program P).test H e.raw g r))
    (limit : (program P).limit H ≤ Cap.C)
    (pad : e.patch P ⊆ (a).areaPad)
    (oracle : Oracle a A (e.write P g r) (t*P.cost .final)) :
    Clears a A (e.write P g r) (t*P.cost .final) := by
  obtain ⟨h, low⟩ := from_test hv hh fuel page test
  have hc : 2*Ω ≤ Cap.limit := by
    change 2*bill P H ≤ Cap.C at limit
    have v := K.real_strictMono.monotone limit
    rwa [map_mul, map_ofNat] at v
  have safe := h.patch.trans pad
  have link := h.ann_link page
  have raw := h.shadow page
  have vac := oracle raw h.regular link h.pitch safe
  exact {
    regular := h.regular
    flown := h.flown vac
    half := h.torque vac
    short := h.short vac
    pad := safe
    position := h.home.position
    slim := slim h vac low hc
    coarse := h.coarse
    signal := h.signal h.runs
    boosted := h.boosted
    wider := h.wider
    quiet := by
      change e.mag.pow (P.quiet .final) = quiet e.mag P.lane
      cases eq : P.lane <;> simp [Pattern.quiet, Pattern.Main, eq, quiet]
    door := by
      change (if P.Main then _ else _) = door e.mag P.lane
      cases eq : P.lane <;> simp [Pattern.Main, eq, door]
    off_main hm := by
      rw [(h.offsets_main hm).1, (h.offsets_main hm).2]
      have c {x} (hx : Window H₀ x) : Between Cap.limit x :=
        larger (hx.between h.Hpos) h.Hpos (by karith [h.one, h.Hle, hc])
      exact ⟨c (h.thrust.right hm), c (h.thrust.left hm)⟩
    off_disk := h.offsets_disk
    vacuum := vac
    link := link
    pitch_raw := h.pitch
    metric_raw := h.metric_rate page
    shadow := raw
    bow := h.bow
    chart := h.fits.chart_tame.mono h.band_sub
    sound := ⟨h.slope h.regular.toRegular, fun hp => h.quiet_rank hp rfl⟩
  }

end

/-! ## Output -/

variable [Forecast]

theorem works (P : Pattern) (hp : P.Valid) : Works P (program P) where
  runs hh mag fuel lit := (ignition hp hh mag fuel lit).runs
  ready hh mag fuel lit thrust eq vac :=
    bare ⟨ignition hp hh mag fuel lit, push_of_thrust thrust,
      by rw [eq, sub_self, abs_zero]; exact div_nonneg (fuel.mag.pos _).le (by karith)⟩
      mag eq vac
  compare m m' h h' _ := comparison m m' h h'
  passes := passes hp
  solves := solves hp

theorem theory : Theory where
  motor P hp := ⟨_, works P hp⟩

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Glide.Motor.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor
