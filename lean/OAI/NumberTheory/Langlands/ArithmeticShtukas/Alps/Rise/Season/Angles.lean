module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Salon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Angles
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Waist
import OAI.NumberTheory.Langlands.Contrast

/-!
# Angles of the paid salon

We apply year results:

* exact sequences cutting a slot into two thinner ones at the same
  endpoint;
* a shortcut through the second endpoint for the inclusion from
  shallow to deep. This uses that a certain scalar kills each item:
  important since the year height can exceed $W$, the width for which
  we have the contact condition.

Assemble these through the era in common length units (Coat.Tower).
Thus obtain weave and crossing of sights. For weaving, first cut
into the thin slots *without* padding; putting padding back uses
invariance on rank tests. And the thin splice itself already has
a direct rank-test comparison.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season

open Tyrol Ruler Splice Wedge

section

/-- Weaving whole sight into unpadded pieces at one endpoint. -/
private lemma weave {A : Ac.{0}} {K : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Heart}
    (v : Span → Sight A) (F : Span → AF A K.C) (T : Span)
    (cost : ∀ a, (v a).Cast K (F a) (a.val / T.val))
    (cut : ∀ a b c : Span, a.val + c.val = b.val → Sight.Cut (F a) (F b) (F c))
    (a b : Span) (n : ℕ) (mul : (n + 1 : ℝ) * b.val = a.val) :
    (v a).Weave (v b) := by
  let piece (i : ℕ) : Span := ⟨(i + 1 : ℝ) * b.val, mul_pos (by positivity) b.2⟩
  have last : piece n = a := Subtype.ext mul
  have first : piece 0 = b := Subtype.ext (by simp [piece])
  refine ⟨K, fun i => F (piece i), n, b.val / T.val, ?_, ?_, ?_⟩
  · beta_reduce; rw [first]; exact cost _
  · beta_reduce; rw [last, ← mul_div_assoc, mul]; exact cost _
  · intro i _
    constructor <;> apply cut <;> simp [piece] <;> ring

end

open LatticeModifications Place Supply PIT Coat Filter Timbral
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {z : Island l y} {c : Cabin}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}

local notation "st" => steady z c I

structure Fan (s : g.Shop) (r : (st).Forms t) where
  U : UFrame I
  H : I → ℝ
  rd : (st).RawD s r
  v : t.Valid
  span : z.Span
  high (i) : z.W ≤ H i

variable {r : (steady z c I).Forms t}

namespace Fan
variable (w : Fan s r)

abbrev j : (st).Season := paid w.H

local notation "T" => deep.span z

abbrev sight := w.j.sight w.U w.rd w.v
abbrev watch (e : Bool) (a : Span) := w.sight (whole c (chart p) e (fun _ => a))

abbrev Pose (e : Bool) (a : Span) :=
  (st).pose w.v (whole c (chart p) e (fun _ => a))

abbrev waist (i : I) : t.Waist where
  Band_ := z.v.a
  base := c
  recabin := c
  r := .id _
  K := (pack c (chart p) T 0).padding t
  w := w.j.level i
  pay := (Cloud.normalize z.W).val
  valid := w.v

abbrev shot (e : Bool) (a : Span) (i) : (w.waist i).Slot :=
  (pack c (chart p) a 0).shoot t w.v z e

lemma time (e a i u) : (w.shot e a i).t u = a.val := by
  change a.val / (↑(0 + 1 : ℕ) : ℝ) = _
  simp

/-- Common units: deep slot. -/
abbrev units := (w.Pose false T).air w.j w.U

@[instance_reducible]
def stage : Tower (w.j.eyes t) (w.j.ridgeAir t w.U) (w.rd.paper w.v w.j.L) w.units (w.j.tick t)
  where book i := (w.waist i).book

@[instance_reducible]
def step (e : Bool) (a : Span) : w.stage.Step where
  slot := w.shot e a
  air := (w.Pose e a).air w.j w.U
  level := ((w.Pose e a).reel w.j w.U w.rd).level
  scale := a.val / (T).val
  pos := div_pos a.2 (T).2
  ratio := by
    refine ⟨_, tendsto_const_nhds, .of_forall fun i => ?_⟩
    change w.j.factor i / (T).val = a.val / (T).val * (w.j.factor i / a.val)
    field_simp [a.2.ne', (T).2.ne']

abbrev K := atrium w.units.plan.cat
abbrev store := w.rd.storage w.v w.j.L
abbrev run (e a) := (w.step e a).run (w.j.lobby w.U w.rd w.v)

lemma cost (e a) :
    (w.watch e a).Cast w.K (w.run e a) (a.val / (T).val) :=
  let b := w.step e a
  ⟨b.pos, b.boost.aisle, b.boost.scales, ⟨AI.refl _⟩⟩

open Coat.Tower.Step

abbrev up (e a b) : Band (w.step e a) (w.step e b) :=
  fun i => (w.waist i).up (w.shot e b i) (w.shot e a i)
abbrev down (e b d) : Band (w.step e b) (w.step e d) :=
  fun i => (w.waist i).down (w.shot e d i) (w.shot e b i)

abbrev put (e a b) : AT (w.run e a) (w.run e b) :=
  atBand w.store _ _ (w.up e a b)
abbrev get (e b d) : AT (w.run e b) (w.run e d) :=
  atBand w.store _ _ (w.down e b d)

lemma short (e) (a b d : Span) (add : a.val + d.val = b.val) (X) :
    ShortExactA ((w.put e a b).app X) ((w.get e b d).app X) :=
  short_band w.store (w.up e a b) (w.down e b d) (.of_forall fun i =>
    Waist.short (s := w.waist i)
      (x := w.shot e d i) (y := w.shot e b i) (z := w.shot e a i)
      ⟨rfl, rfl, fun _ => by rw [time, time, time, add_comm, add]⟩) X

lemma cut (e) (a b d : Span) (add : a.val + d.val = b.val) :
    Sight.Cut (w.run e a) (w.run e b) (w.run e d) :=
  ⟨_, _, w.short e a b d add⟩

include w in
lemma raw (d : Ruler) : (d.span z).val = d.raw z := by
  have a := w.span.pos
  have b := w.span.lt32
  have c := w.span.lt21
  have pos : 0 < d.raw z := by
    cases d
    · exact a
    · exact a.trans b
    · exact (a.trans b).trans c
    · exact sub_pos.mpr (b.trans c)
  rw [Ruler.span, thickness, dite_eq_left pos]

local notation "A" => shallow.span z
local notation "D" => second.span z

lemma via (i) :
    Book.Via (w.up false A T i) (w.shot true D i) := by
  have pos := zero_lt_one.trans_le w.span.wide
  have pay : (w.waist i).pay = z.W := congrArg Subtype.val (Cloud.normalize_pos pos)
  obtain ⟨q, near, one, two⟩ := w.span.close
  have pt (e a u) : (w.shot e a i).z u = z.z e := z.turn_one _
  refine Waist.via (s := w.waist i)
    (x := w.shot false T i) (y := w.shot true D i) (z := w.shot false A i)
    (pay.symm ▸ pos) ?_ rfl ?_ ?_
  · rw [pay]
    change z.W ≤ (Cloud.normalize (w.H i)).val
    rw [Cloud.normalize_pos (pos.trans_le (w.high i))]
    exact w.high i
  · intro u
    rw [w.time, w.time, pt, pt, pay, w.raw, w.raw]
    exact ⟨w.span.lt21.le, .inr ⟨q, near, one.le⟩⟩
  · intro u
    rw [w.time, w.time, pt, pt, pay, w.raw, w.raw]
    exact ⟨w.span.lt32.le, .inr ⟨q, (chart p).close_swap near, two.le⟩⟩

lemma school : Tyrol.Angles z c w.sight where
  weave d n := by
    let a := d.span z
    let b : Span := ⟨a.val / (n + 1 : ℝ), div_pos a.2 (by positivity)⟩
    have mul : (n + 1 : ℝ) * b.val = a.val := mul_div_cancel₀ _ (by positivity)
    exact ⟨whole c (chart p) d.e (fun _ => b),
      weave (w.watch d.e) (w.run d.e) T (w.cost d.e) (w.cut d.e) a b n mul,
      w.j.sight_pad w.U w.v w.rd c (.id _) d.e
        (fun _ => pack c _ b 0) (fun _ => pack c _ a n)
        (fun _ => rfl) (fun _ => funext fun _ => by simp [Pack.time, b])⟩
  thin d := w.j.sight_thin w.U w.v w.rd d.e (fun _ => d.span z)
  cross := by
    obtain ⟨f,g,h⟩ :=
      Tower.Step.via w.store (w.step true D) (w.up false A T) (.of_forall w.via)
    have add : (A).val + (extra.span z).val = (T).val := by
      rw [w.raw, w.raw, w.raw]
      exact add_sub_cancel _ _
    have cast (d : Ruler) :
        (w.sight (d.full (st))).Cast w.K (w.run d.e (d.span z)) (d.scale z) := by
      have eq : d.scale z = (d.span z).val / (T).val := by rw [w.raw, w.raw]
      rw [eq]
      exact w.cost d.e (d.span z)
    refine ⟨_, _, _, w.run false T, _, cast shallow, cast second,
      ?_, cast extra, f, g, w.get false T (extra.span z), ?_⟩
    · rw [← div_self (T).property.ne']
      exact w.cost false T
    · intro X
      erw [h]
      exact w.short false A T (extra.span z) add X

end Fan

/-- Mesh comparisons for paid seasons on this island. -/
public theorem angles (U : UFrame I) (H : I → ℝ) (rd : (st).RawD s r) (v : t.Valid)
    (hz : z.Span) (high : ∀ i, z.W ≤ H i) :
    Tyrol.Angles z c ((paid H).sight U rd v) :=
  Fan.school ⟨U, H, rd, v, hz, high⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season
