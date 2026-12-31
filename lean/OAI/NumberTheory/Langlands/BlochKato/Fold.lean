module

public import OAI.NumberTheory.Langlands.BlochKato.Receipt

/-!
# Tone copies under products

To lift estimates through replication, interleave a few registers and
independent gates for slots/rigs. The Drum helper keeps track of a
sequence of registers modelled as repetitions of a common group (or mere
lab), under a gate which can vary with the repetition index n; Drums are
closed under products. `faint` (bounded on differences) is a test characterizing
tone copies by coordinatewise checks. Thus `Drum.slide` lifts a slot-slide
assumption. `Plays.route` etc normalizes rigs to replica. `duo` gives price
convergence for tensor combinations.
-/

@[expose] public noncomputable section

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

namespace Tone

private def faint (t : Tone A) (x y : A) (r : ℝ) :=
  x ≠ y → t x y ≤ r

private lemma faint_product (t : Tone A) (u : Tone U) (x y : A.prod U) (r : ℝ) :
    faint (t.product u) x y r ↔ faint t x.1 y.1 r ∧ faint u x.2 y.2 r := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  unfold faint
  rw [Ne, show ((a, b) : A.prod U) = (c, d) ↔ a = c ∧ b = d from Prod.mk.injEq .. |>.to_iff]
  by_cases h : a = c <;> by_cases g : b = d <;>
    simp [product, h, g]

private lemma faint_copies (t : Tone A) (n) (x y : rep n A) (r : ℝ) :
    faint (copies n t) x y r ↔ ∀ i, faint t ((rep n).read i x) ((rep n).read i y) r := by
  induction n with
  | zero => exact ⟨fun h _ => h, fun h => h ()⟩
  | succ n ih =>
    refine (faint_product (copies n t) _ x y r).trans ?_
    rw [ih, ih]
    constructor
    · rintro ⟨a, b⟩ ⟨i, (_|_)⟩
      · exact a i
      · exact b i
    · exact fun h => ⟨fun i => h (i, false), fun i => h (i, true)⟩

private lemma faint_ext {t u : Tone A} (ht : t.Good) (hu : u.Good)
    (h : ∀ x y r, faint t x y r ↔ faint u x y r) : t = u := by
  funext x y
  by_cases e : x = y
  · rw [e, ht.self, hu.self]
  exact le_antisymm ((h ..).mpr (fun _ => le_rfl) e) ((h ..).mp (fun _ => le_rfl) e)

end Tone

namespace Assembly

/-- A presentation of all repetition registers. -/
structure Drum (A : Lab finiteKit) where
  lab : ℕ → Lab finiteKit
  gate (n) : Gate (lab n) (rep n A)

namespace Drum

@[instance_reducible]
def flat (A) : Drum A :=
  ⟨_, fun _ => Gate.refl _⟩

variable (P : Drum A) (Q : Drum U)

@[instance_reducible]
def prod : Drum (A.prod U) :=
  ⟨_, fun n => ((P.gate n).prod (Q.gate n)).trans ((rep n).mul ..)⟩

open Tone

def tone (t : Tone A) (n) := (t.copies n).pull (P.gate n)

lemma good {t : Tone A} (ht : t.Good) (n) : (P.tone t n).Good :=
  (ht.copies n).pull _

private lemma faint_tone (t : Tone A) (n x y r) :
    faint (P.tone t n) x y r ↔ ∀ i, faint t
      ((rep n).read i (P.gate n x)) ((rep n).read i (P.gate n y)) r := by
  rw [← faint_copies]
  unfold faint
  rw [(P.gate n).injective.ne_iff]
  rfl

lemma product {t : Tone A} {u : Tone U} (ht : t.Good) (hu : u.Good) (n) :
    (P.prod Q).tone (t.product u) n = (P.tone t n).product (Q.tone u n) := by
  refine faint_ext (Drum.good _ (ht.product hu) _)
    ((P.good ht _).product (Q.good hu _)) ?_
  intro x y r
  rw [faint_product, faint_tone, faint_tone, faint_tone]
  simp only [prod, Gate.trans_apply, KitFun.read_mul, faint_product, forall_and]
  rfl

private lemma faint_shift (t : Tone A) (x y r s) :
    faint (t.shift s) x y r ↔ faint t x y (r-s) := by
  by_cases e : x = y <;> simp [faint, Tone.shift, e, le_sub_iff_add_le]

lemma shift {t : Tone A} (ht : t.Good) (s n) :
    P.tone (t.shift s) n = (P.tone t n).shift s := by
  apply faint_ext (P.good (ht.shift _) _) ((P.good ht _).shift _)
  simp only [faint_shift, faint_tone]
  intros; trivial

@[simp] lemma tone_zero (n) : P.tone 0 n = 0 := by simp [tone]; rfl

def carry (g : Gate A U) (n) :=
  ((P.gate n).trans ((rep n).gate g)).trans (Q.gate n).symm

lemma gate_carry (g : Gate A U) (n x) :
    Q.gate n (P.carry Q g n x) = (rep n).gate g (P.gate n x) := by
  simp [carry]

lemma pull (g : Gate A U) (t : Tone U) (n) :
    P.tone (t.pull g) n = (Q.tone t n).pull (P.carry Q g n) := by
  funext x y
  simp [tone, copies_pull, Tone.pull, gate_carry]

lemma prod_read (n i x) :
    (rep n).read i ((P.prod Q).gate n x) =
      ((rep n).read i (P.gate n x.1), (rep n).read i (Q.gate n x.2)) :=
  (rep n).read_mul _ _

lemma over (g : Gate (A.prod U) (A.prod U)) (h : ∀ x, (g x).1 = x.1) (n x) :
    ((P.prod Q).carry (P.prod Q) g n x).1 = x.1 := by
  refine (P.gate n).injective ((rep n).read_ext fun i => ?_)
  have f := (P.prod Q).gate_carry (P.prod Q) g n x
  apply_fun (rep n).read i at f
  rw [prod_read, KitFun.read_gate, prod_read] at f
  exact (congrArg Prod.fst f).trans (h _)

lemma slide {u : Tone A} {v : Tone U} (hu : u.Good) (hv : v.Good)
    {t} (a : Tone.Slide t u v) (n) :
    Tone.Slide ((P.prod Q).tone t n) (P.tone u n) (Q.tone v n) := by
  obtain ⟨g, h, rfl, e⟩ := a
  refine ⟨_, P.over Q g h n, ?_, e.mono fun T f => ?_⟩
  · rw [← product P Q hu hv, ← pull]
  · rw [← shift P hu, ← product P Q (hu.shift T) hv, ← pull, f]

variable {X : Geo finiteKit} {R : Remote B X}

/-- Remote realization on a drum. -/
def Plays (x : (R.repl D).Refs A) (v : ∀ n, R.Refs (P.lab n)) : Prop :=
  R.RepRefs (fun n => R.push (P.gate n) (v n)) x

lemma plays_flat {x : (R.repl D).Refs A} {v}
    (a : R.RepRefs v x) : (flat A).Plays x v := by
  intro i p
  simpa [flat, Remote.push] using a i p

variable [ReplicaAPI]

lemma plays_zero (D) (R : Remote B X) :
    P.Plays (0 : (R.repl D).Refs A) (fun _ => 0) := by
  intro i p
  simpa [Remote.push] using repTo_zero D (R.H i p) A

lemma plays_exists (x : (R.repl D).Refs A) :
    ∃ v, (flat A).Plays x v :=
  (R.refs_exists x).imp fun _ => plays_flat

namespace Plays

variable {P Q}
  {x y : (R.repl D).Refs A} {z : (R.repl D).Refs U}
  {v w : ∀ n, R.Refs (P.lab n)}
  {r : ∀ n, R.Refs (Q.lab n)}

lemma tens (a : P.Plays x v) (b : Q.Plays z r) :
    (P.prod Q).Plays ((R.repl D).tens x z) (fun n => R.tens (v n) (r n)) := by
  intro i p
  simpa [prod, Remote.tens, Remote.push, repTens, push_trans, push_prod]
    using (a i p).tens (b i p)

lemma boost (a : P.Plays x v) (T : ℝ) :
    P.Plays ((R.repl D).boost x T) (fun n => R.boost (v n) T) := by
  intro i p
  simpa [Remote.boost, Remote.push, push_warm]
    using (a i p).warm (s := fun _ => T) tendsto_const_nhds

lemma route (Q : Drum U) (a : P.Plays x v) (g : Bool → B.Bad → Gate A U) :
    Q.Plays ((R.repl D).route g x)
      (fun n => R.route (fun i p => P.carry Q (g i p) n) (v n)) := by
  intro i p
  simpa [Remote.route, Remote.push, carry, push_trans] using (a i p).push (g i p)

lemma spread [Fintype B.Bad] (a : P.Plays x v) (b : P.Plays y w) :
    Tendsto (fun n => repScale D n * R.spread (v n) (w n)) UFrame.omega.f
      (𝓝 ((R.repl D).spread x y)) := by
  simpa only [Remote.spread, Remote.push, dist_push] using Remote.RepRefs.spread a b

end Plays

variable {x : (E.repl D).remote.Refs A}
  {t : ι → Tone A} {ts : ∀ n, ι → Tone (P.lab n)}
  {v : ∀ n, E.remote.Refs (P.lab n)}

omit [ReplicaAPI] in
lemma line (m : E.Flow) (p : E.Pays D)
    (ht : Script.Good d t) (hs : ∀ n j, P.tone (t j) n = ts n j) (a : P.Plays x v) :
    RevenueLimit D (fun n => E.line d (ts n) (v n)) ((E.repl D).line d t x) := by
  refine Tendsto.congr (fun n => ?_) (p.line ht a)
  dsimp
  rw [← m.relabel (ht.stack n) _ (P.gate n).symm]
  congr 2
  · exact funext (hs n)
  · funext i b
    simp [Remote.push]

lemma size [Fintype B.Bad]
    (ht : Script.Good d t) (hs : ∀ n j, P.tone (t j) n = ts n j) (a : P.Plays x v) :
    Tendsto (fun n => repScale D n * E.gap (ts n) 0 (v n) 0) UFrame.omega.f
      (𝓝 ((E.repl D).gap t 0 x 0)) := by
  simp only [Engine.gap, mul_add, Finset.mul_sum, Pi.zero_apply, state_zero]
  refine (tendsto_finsetSum _ fun j _ => ?_).add (a.spread (P.plays_zero D _))
  refine (((ht.tone j).repTo D E.X).dist (repTo_zero D _ _)).congr fun n => ?_
  rw [← hs, tone, state_pull _ _ ((ht.tone j).copies n), dist_push_zero]

lemma duo (m : E.Flow) (p : E.Pays D)
    (ht : Script.Good d t) {u : ι → Tone U} (hu : Script.Good d u)
    {y : (E.repl D).remote.Refs U} {w}
    (a : P.Plays x v) (b : Q.Plays y w) :
    RevenueLimit D (fun n => E.line d (fun j => (P.tone (t j) n).product (Q.tone (u j) n))
      (E.remote.tens (v n) (w n))) ((E.repl D).line d (fun j => (t j).product (u j))
        ((E.repl D).remote.tens x y)) :=
  (P.prod Q).line m p (ht.pairing hu) (fun n j => P.product Q (ht.tone j) (hu.tone j) n) (a.tens b)

end Drum
end Assembly
end OAI.NumberTheory.Langlands.BlochKato
