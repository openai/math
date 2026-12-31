module

public import OAI.NumberTheory.Langlands.BlochKato.Pad
public import OAI.NumberTheory.Langlands.BlochKato.EngineReplica
public import OAI.NumberTheory.Langlands.BlochKato.Tone.Good.ToneReplica
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic

/-!
# Quantitative stability

Engine-level estimates used for replication.

Two quantitative bounds for every fixed tray with constant L independent
of registers: ordinary continuity measured by all-observations `gap` in fixed
trays; and a version of Slide permitting the rig warmings to slip a bit (even
with unrelated gates over same base, slots not slipping at all). Establish
price convergence for tunable engines (`Modulated.pays`); via chart
decomposition and ordinary continuity, need no sophisticated global
continuity across different trays here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}

omit [Fintype ι] in
lemma Script.Good.pairing {u : ι → Tone U} (hu : Good d u) {v : ι → Tone V} (hv : Good d v) :
    Good d (fun j => (u j).product (v j)) :=
  hu.like fun j => (hu.tone j).product (hv.tone j)

omit [Fintype ι] in
lemma Script.Good.slid {u : ι → Tone U} (hu : Good d u) {v : ι → Tone V} (hv : Good d v)
    {t : ι → Tone (U.prod V)} (ht : ∀ j, (t j).Slide (u j) (v j)) : Good d t := by
  refine hu.like fun j => ?_
  obtain ⟨g, _, e, _⟩ := ht j
  rw [← e]
  exact ((hu.pairing hv).tone j).pull g

variable [Fintype B.Bad]

namespace Remote

variable {X : Geo finiteKit} (R : Remote B X)

def spread (x y : R.Refs A) :=
  ∑ i, ∑ p, dist (x i p) (y i p)

lemma spread_nonneg (x y : R.Refs A) : 0 ≤ R.spread x y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg

lemma le_spread (x y : R.Refs A) (i p) : dist (x i p) (y i p) ≤ R.spread x y := calc
  _ ≤ ∑ q, dist (x i q) (y i q) := Finset.single_le_sum
    (f := fun q => dist (x i q) (y i q)) (fun _ _ => dist_nonneg) (Finset.mem_univ p)
  _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ q, dist (x i q) (y i q))
    (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (Finset.mem_univ i)

@[simp] lemma spread_self (x : R.Refs A) : R.spread x x = 0 := by simp [spread]

lemma continuous_spread (y : R.Refs A) : Continuous (fun x => R.spread x y) := by
  unfold spread
  fun_prop

def route (g : Bool → B.Bad → Gate A U) (x : R.Refs A) : R.Refs U :=
  fun i p => EN.push (g i p) (x i p)

def boost (x : R.Refs A) (T : ℝ) : R.Refs A :=
  fun i p => warm (x i p) T

end Remote

namespace Engine

variable (E)

def gap (t u : ι → Tone A) (x y : E.remote.Refs A) :=
  ∑ j, dist ((t j).state E.X) ((u j).state E.X) + E.remote.spread x y

lemma spread_le_gap (t u : ι → Tone A) (x y : E.remote.Refs A) :
    E.remote.spread x y ≤ E.gap t u x y :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => dist_nonneg)

lemma le_gap (t u : ι → Tone A) (x y : E.remote.Refs A) (j) :
    dist ((t j).state E.X) ((u j).state E.X) ≤ E.gap t u x y :=
  (Finset.single_le_sum (f := fun j => dist ((t j).state E.X) ((u j).state E.X))
    (fun _ _ => dist_nonneg) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_right (E.remote.spread_nonneg ..))

lemma gap_nonneg (t u : ι → Tone A) (x y : E.remote.Refs A) :
    0 ≤ E.gap t u x y :=
  (E.remote.spread_nonneg x y).trans (E.spread_le_gap ..)

@[simp] lemma gap_same (t : ι → Tone A) (x y : E.remote.Refs A) :
    E.gap t t x y = E.remote.spread x y := by simp [gap]

structure Tuned (d : ι → B.D) (L : ℝ) : Prop where
  resonance {A : Lab finiteKit} {t u : ι → Tone A} (ht : Script.Good d t)
    (hu : Script.Good d u) (x y : E.remote.Refs A) :
    let e := E.gap t u x y
    |E.line d t x - E.line d u y| ≤ L * ((e + E.gap u 0 y 0) * e)
  slide_bound {U V : Lab finiteKit} {u : ι → Tone U} {v : ι → Tone V}
    (hu : Script.Good d u) (hv : Script.Good d v)
    {t : ι → Tone (U.prod V)} (ht : ∀ j, (t j).Slide (u j) (v j))
    (x : E.remote.Refs U) (y : E.remote.Refs V)
    (g : Bool → B.Bad → Gate (U.prod V) (U.prod V)) (hg : ∀ i p a, (g i p a).1 = a.1)
    {T : ℝ} (hT : 0 ≤ T) :
    let z := E.remote.tens x y
    let w := E.remote.tens (E.remote.boost x T) y
    let b j := (u j).product (v j)
    let e := E.remote.spread (E.remote.route g w) w
    E.line d t (E.remote.route g z) - E.line d b z ≤ L * ((e + E.gap b 0 z 0) * e)

namespace Tuned

open Topology

variable {E} {L : ℝ} (m : E.Tuned d L)
include m

lemma continuous_line {t : ι → Tone A} (ht : Script.Good d t) :
    Continuous (E.line d t) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have a := (E.remote.continuous_spread y).tendsto y
  apply squeeze_zero (fun _ => dist_nonneg)
    (fun x => show _ ≤ L * ((E.remote.spread x y + E.gap t 0 y 0) * _) from by
      simpa [Real.dist_eq] using m.resonance ht ht x y)
  simpa using (((a.add_const (E.gap t 0 y 0)).mul a).const_mul L)

lemma slide {u : ι → Tone U} (hu : Script.Good d u) {v : ι → Tone V} (hv : Script.Good d v)
    {t : ι → Tone (U.prod V)} (ht : ∀ j, (t j).Slide (u j) (v j))
    {z x y} (hz : ∀ i p, Remote.Slide (z i p) (x i p) (y i p)) :
    E.line d t z ≤ E.line d (fun j => (u j).product (v j)) (E.remote.tens x y) := by
  choose g hg r e using hz
  obtain ⟨T, hT, p⟩ := ((eventually_ge_atTop 0).and
    (eventually_all.mpr fun i => eventually_all.mpr (e i))).exists
  have e1 : E.remote.route g (E.remote.tens x y) = z := funext fun i => funext (r i)
  let w := E.remote.tens (E.remote.boost x T) y
  have e2 : E.remote.route g w = w := funext fun i => funext (p i)
  unfold w at e2
  simpa [e1, e2, sub_nonpos] using m.slide_bound hu hv ht x y g hg hT

end Tuned
end Engine
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Stability and replica prices
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}
  {D : PosReal}

/-- Scaled (quadratic) price/cost passage along the replica ultrafilter. -/
def RevenueLimit (D : PosReal) (s : ℕ → ℝ) (x : ℝ) :=
  Tendsto (fun n => repScale D n ^ 2 * s n) UFrame.omega.f (𝓝 x)

namespace RevenueLimit

variable {s t : ℕ → ℝ} {x y : ℝ}

lemma zero (D : PosReal) : RevenueLimit D (fun _ => 0) 0 := by
  simp [RevenueLimit]

lemma le (a : RevenueLimit D s x) (b : RevenueLimit D t y)
    (h : ∀ n, s n ≤ t n) : x ≤ y :=
  le_of_tendsto_of_tendsto' a b fun n => mul_le_mul_of_nonneg_left (h n) (sq_nonneg _)

lemma eq (a : RevenueLimit D s x) (b : RevenueLimit D t y)
    (h : ∀ n, s n = t n) : x = y :=
  tendsto_nhds_unique a (funext h ▸ b : RevenueLimit D s y)

lemma add (a : RevenueLimit D s x) (b : RevenueLimit D t y) :
    RevenueLimit D (fun n => s n + t n) (x+y) := by
  simpa [RevenueLimit, mul_add] using Tendsto.add a b

lemma sub (a : RevenueLimit D s x) (b : RevenueLimit D t y) :
    RevenueLimit D (fun n => s n - t n) (x-y) := by
  simpa [RevenueLimit, mul_sub] using Tendsto.sub a b

lemma abs (a : RevenueLimit D s x) : RevenueLimit D (fun n => |s n|) |x| := by
  simpa [RevenueLimit, abs_mul] using Tendsto.abs a

lemma loud {e r : ℕ → ℝ} {b m : ℝ}
    (a : Tendsto (fun n => repScale D n * e n) UFrame.omega.f (𝓝 b))
    (c : Tendsto (fun n => repScale D n * r n) UFrame.omega.f (𝓝 m))
    (L : ℝ) :
    RevenueLimit D (fun n => L * ((e n + r n) * e n)) (L * ((b + m) * b)) :=
  (((a.add c).mul a).const_mul L).congr fun _ => by ring

lemma of_close (a : RevenueLimit D s x) {r : ℕ → ℝ} (b : RevenueLimit D r 0)
    (h : ∀ n, |t n - s n| ≤ r n) : RevenueLimit D t x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show RevenueLimit D (fun n => s n - r n) x by simpa using a.sub b)
    (show RevenueLimit D (fun n => s n + r n) x by simpa using a.add b)
    (fun n => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h n)).1]) (sq_nonneg _))
    (fun n => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h n)).2]) (sq_nonneg _))

lemma bounded (a : RevenueLimit D s x) (h : ∀ n, |t n| ≤ s n) :
    ∃ y, RevenueLimit D t y := by
  let u n := repScale D n ^ 2 * t n
  have p : Set.Icc (-(x+1)) (x+1) ∈ UFrame.omega.ultra.map u := by
    change ∀ᶠ n in UFrame.omega.f, u n ∈ _
    filter_upwards [a.eventually (ge_mem_nhds (show x < x+1 by linarith))] with n l
    exact abs_le.mp (by
      rw [show |u n| = _ from abs_mul .., abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (h n) (sq_nonneg _)).trans l)
  obtain ⟨y, _, f⟩ := isCompact_Icc.ultrafilter_le_nhds' _ p
  exact ⟨y, f⟩

end RevenueLimit

namespace Tone

def stack (t : ι → Tone A) (n : ℕ) := fun j => (t j).copies n

omit [Fintype ι] in
@[simp] lemma stack_zero (n : ℕ) : stack (0 : ι → Tone A) n = 0 :=
  funext fun _ => copies_zero n

end Tone

open Tone

omit [Fintype ι] in
lemma Script.Good.stack {t : ι → Tone A} (h : Good d t) (n) :
    Good d (Tone.stack t n) :=
  h.like fun j => (h.tone j).copies _

namespace Remote

variable [ReplicaAPI] {X : Geo finiteKit} (R : Remote B X)

lemma refs_zero (D) (A) : R.RepRefs (fun _ => 0) (0 : (R.repl D).Refs A) :=
  fun _ _ => repTo_zero ..

lemma refs_exists (x : (R.repl D).Refs A) : ∃ v, R.RepRefs v x :=
  ⟨_, fun _ _ => repTo_realizer _⟩

variable {R}

lemma RepRefs.spread [Fintype B.Bad] {x y : (R.repl D).Refs A}
    {u v} (a : R.RepRefs u x) (b : R.RepRefs v y) :
    Tendsto (fun n => repScale D n * R.spread (u n) (v n)) UFrame.omega.f
      (𝓝 ((R.repl D).spread x y)) := by
  simp only [Remote.spread, Finset.mul_sum]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun p _ =>
    (a i p).dist (b i p)

end Remote

namespace Engine

variable {x y : (E.repl D).remote.Refs A}
  {v w : ∀ n, E.remote.Refs (rep n A)}
  {t u : ι → Tone A}

lemma pays_line_iff (ht : Script.Good d t) :
    Tendsto (fun n => repScale D n ^ 2 * E.pay
      ((⟨Script.chart d t, x⟩ : Act _ _).below n (v n))) UFrame.omega.f
      (𝓝 ((E.repl D).line d t x)) ↔
      RevenueLimit D (fun n => E.line d (stack t n) (v n)) ((E.repl D).line d t x) := by
  simp_rw [Act.below, Script.copies_chart ht]
  rfl

lemma Pays.line (p : E.Pays D) (ht : Script.Good d t) (a : E.remote.RepRefs v x) :
    RevenueLimit D (fun n => E.line d (stack t n) (v n)) ((E.repl D).line d t x) :=
  (pays_line_iff ht).mp (p _ ht.valid a)

variable [ReplicaAPI] [Fintype B.Bad]

lemma gap_limit (ht : Script.Good d t) (hu : Script.Good d u)
    (a : E.remote.RepRefs v x) (b : E.remote.RepRefs w y) :
    Tendsto (fun n => repScale D n * E.gap (stack t n) (stack u n) (v n) (w n))
      UFrame.omega.f (𝓝 ((E.repl D).gap t u x y)) := by
  simp only [gap, mul_add, Finset.mul_sum]
  exact (tendsto_finsetSum _ fun j _ =>
    ((ht.tone j).repTo D E.X).dist ((hu.tone j).repTo D E.X)).add (a.spread b)

lemma size_limit (ht : Script.Good d t) (a : E.remote.RepRefs v x) :
    Tendsto (fun n => repScale D n * E.gap (stack t n) 0 (v n) 0)
      UFrame.omega.f (𝓝 ((E.repl D).gap t 0 x 0)) := by
  simpa only [stack_zero] using gap_limit ht (ht.blank A) a (E.remote.refs_zero D A)

structure Modulated (E : Engine B) : Prop where
  zero (A : Lab finiteKit) : E.pay (0 : Act E.remote A) = 0
  tune {ι : Type} [Fintype ι] (d : ι → B.D) : ∃ L, E.Tuned d L

namespace Modulated

variable (m : E.Modulated)
include m

lemma limit_line_exists (ht : Script.Good d t) (a : E.remote.RepRefs v x) :
    ∃ y, RevenueLimit D (fun n => E.line d (stack t n) (v n)) y := by
  obtain ⟨L, o⟩ := m.tune d
  have r : Tendsto (fun n => repScale D n * 0) UFrame.omega.f (𝓝 0) := by simp
  apply (RevenueLimit.loud (size_limit ht a) (r := fun _ => 0) r L).bounded
  intro n
  have z : E.line d (0 : ι → Tone (rep n A)) 0 = 0 := by
    rw [line, Script.chart_blank]
    exact m.zero _
  simpa only [z, gap_same, Remote.spread_self, sub_zero] using
    o.resonance (ht.stack n) (ht.blank _) (v n) 0

lemma limit_line (ht : Script.Good d t) (a : E.remote.RepRefs v x) :
    RevenueLimit D (fun n => E.line d (stack t n) (v n)) ((E.repl D).line d t x) := by
  have b : E.remote.RepRefs (E.remote.refRealizer x) x := fun _ _ => repTo_realizer _
  obtain ⟨z, f⟩ := m.limit_line_exists ht b
  have r : (E.repl D).line d t x = z := by
    change limUnder _ _ = z
    apply Tendsto.limUnder_eq
    simp_rw [Act.below, Script.copies_chart ht]
    exact f
  rw [r]
  obtain ⟨L, o⟩ := m.tune d
  have l := RevenueLimit.loud (a.spread b) (size_limit ht b) L
  rw [Remote.spread_self, mul_zero, mul_zero] at l
  apply f.of_close l
  intro n
  simpa only [gap_same] using
    o.resonance (ht.stack n) (ht.stack n) (v n) (E.remote.refRealizer x n)

lemma pays (D) : E.Pays D := by
  rintro A ⟨s, z⟩ hs v a
  obtain ⟨ι, _, d, t, f, rfl⟩ := show s.Valid from hs
  exact (pays_line_iff f).mpr (m.limit_line f a)

end Modulated
end Engine
end OAI.NumberTheory.Langlands.BlochKato
