module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Clad
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Gap

/-!
# Uniform bounds on coefficient modifications
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {E : Point}

variable (D : Day K E)

abbrev Day.climb (x a c J d j) : Cells (D.bulb x a) J d j ⟶t Cells (D.bulb x c) J d j :=
  ((D.ascend x a c J).map (add_zero _).le).H j

structure Dawn (q : Floor K) (k : ℝ) : Prop where
  prime : D.p.Prime
  pos : 0 < k
  bulb (x) {c} : 0 ≤ c → Clad D.p q (hem x (k*c)) (D.bulb x c)
  base : Clad D.p q 0 D.base
  climb (x) {a c} : 0 ≤ a → a ≤ c → ∀ d m, Injective ((D.climb x a c ∅ d 0).f m)

variable {D} {q : Floor K} {k : ℝ}

/-- Sufficiently wide except on the y-axis which has negative width. -/
structure Pier (b : Boom K) (q : Floor K) (k : ℝ) (x y : ℕ) (d : Paint K) (c : ℝ) : Prop
    extends Space b q x y (hem x (k*c)) d where
  nonneg : 0 ≤ c
  cold : q.w d y < 0

variable {x y : ℕ} {b : Boom K} {d : Paint K} {a c : ℝ}
section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]
lemma Pier.lower {l} (h : Pier b q k x y d c) (nn : 0 ≤ a) (le : l*a ≤ k*c) :
    Pier b q l x y d a := ⟨h.toSpace.mono (fun i _ => hem_mono x le i),nn,h.cold⟩

lemma Pier.nil (h : Pier b q k x y d c) : Pier .nil q k x y d c :=
  ⟨h.lit.nil h.ne,h.nonneg,h.cold⟩

lemma Pier.zero (h : Pier b q k x y d c) (pk : 0 < k) :
    Space b q x y 0 d :=
  h.mono (fun _ _ => hem_nonneg _ (mul_nonneg pk.le h.nonneg) _)

lemma Pier.room_x (h : Pier b q k x y d c) : k*c ≤ q.w d x := by
  simpa using h.lit.hot x h.ne

end

namespace Dawn
variable (u : Dawn D q k)
include u

lemma smaller (h : Pier b q k x y d c) (nn : 0 ≤ a) (le : a ≤ c) :
    Pier b q k x y d a :=
  h.lower nn (mul_le_mul_of_nonneg_left le u.pos.le)

lemma cork (h : Pier b q k x y d c) (g : Clove K (-q.w d y)) (m) :
    Cork ((D.bulb x c).F m) (b.cuts x) (mark y g.a) (mark y g.b) (d + g.total y) d :=
  g.cork' h.toSpace ((u.bulb x h.nonneg).woven _) (hem_away h.ne.symm _) (by simp)

lemma tepid (h : Pier b q k x y d c) (m) :
    (((D.bulb x c).F m).slot (b.cuts x) d).Pure 1 ∧
    Off ((D.bulb x c).F m) ∅ (b.cuts x) d 1 :=
  ((u.bulb x h.nonneg).woven _).boom_tepid h.legal h.out h.rect
    (by simpa [h.ne.symm] using h.cold.le) h.room

lemma clear (h : Pier b q k x y d c) : Clear D.p (Cells (D.bulb x c) (b.cuts x) d 1) :=
  (u.bulb x h.nonneg).clear h.legal.tree.forest (u.tepid h _).1

lemma inject (h : Pier .nil q k x y d c) (nn : 0 ≤ a) (le : a ≤ c) (m) :
    Injective ((D.climb x a c ∅ d 1).f m) := by
  obtain ⟨g⟩ := clove_exists (K:=K) (neg_pos.mpr h.cold)
  have p := u.cork (u.smaller h nn le) g m
  have r := u.cork h g m
  let f := (D.ascend x a c ∅).op m
  intro w z eq
  obtain ⟨w,rfl⟩ := p.iso.surjective w
  obtain ⟨z,rfl⟩ := p.iso.surjective z
  refine congrArg p.iso (u.climb x nn le _ m (r.iso.injective ?_))
  exact ((p.op r f (add_zero _).le (add_zero _).le w).trans eq).trans
    (p.op r _ _ _ z).symm

variable (T : Zoom E)

lemma raise_inj (h : Pier .nil q k x y d c) (nn : 0 ≤ a) (le : a ≤ c) :
    Injective (D.raise T x a c ∅ d 1) :=
  twice_inj (f:=fun i => (D.climb x a c ∅ d 1).f (height D.p i)) T
    (fun _ => u.inject h nn le _)

lemma inlay_surj (h : Pier b q k x y d c) :
    Surjective (inlay T (D.lit x c) (Set.empty_subset (b.cuts x)) d 1) := by
  apply twice_epi
  exact fun _ => (u.tepid h _).2.epi

lemma stone (h : Pier b q k x y d c) : Earth T.target (D.room T x c (b.cuts x) d 1) :=
  (u.clear h).stone T

lemma length (h : Pier b q k x y d c) : mlen T.target (D.room T x c (b.cuts x) d 1) ≠ ⊤ :=
  letI : Fact D.p.Prime := ⟨u.prime⟩
  (u.clear h).length T

end Dawn

open scoped _root_.Topology

/-- Continuity from below for a room's length. -/
def Day.Regular (D : Day K E) (T : Zoom E) (x : ℕ) (d : Paint K) (c : ℝ) : Prop :=
  ContinuousWithinAt (fun a => mlen T.target (D.room T x a ∅ d 1)) (Set.Iio c) c

lemma Dawn.regular (u : Dawn D q k) (T : Zoom E) (x y : ℕ) (d : Paint K) :
    {c | 0 < c ∧ Pier .nil q k x y d c ∧ ¬D.Regular T x d c}.Countable := by
  let S := {c | Pier .nil q k x y d c}
  have g : MonotoneOn (fun c => mlen T.target (D.room T x c ∅ d 1)) S := by
      intro a ha c hc le
      change Pier .nil q k x y d a at ha
      change Pier .nil q k x y d c at hc
      exact T.target.length_le_of_injective (D.raise T x a c ∅ d 1)
        (u.raise_inj T hc ha.nonneg le)
  apply g.countable_not_continuousWithinAt.mono
  rintro c ⟨n,h,p⟩
  exact ⟨h,fun t => p (t.mono_of_mem_nhdsWithin (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds n)] with a ha na
    exact u.smaller h (le_of_lt na) (le_of_lt ha)))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
