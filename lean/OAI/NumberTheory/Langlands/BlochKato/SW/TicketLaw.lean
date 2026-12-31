module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Tape
public import OAI.NumberTheory.Langlands.BlochKato.SW.Life
public import OAI.NumberTheory.Langlands.BlochKato.SW.Trade

/-!
# Local ticket seam

Ignoring the rest of the engine, suppose:

* ordinary responses give a leak with indicated pointwise shape (including
  vanishing off life on cross-cable blocks);
* at rays any reasonable request gets a response with the monitor
  conditions at dots.

Then local tickets can be cashed. This file states the lemma.

Given a desk scalar response mechanism, the clearing desk pulls ordinary
responses and sounds to the beams.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Probability.Langlands

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

abbrev Return (n : ℕ) (T : Type) [Fintype T] := Herm (ReelIx n T)

def segment {n T} (X : Matrix (ReelIx n T) (ReelIx n T) ℂ)
    (c d : Cable T) : Box n := X.submatrix (c, ·) (d, ·)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B}

structure Shadow (H : Hall B T) (W : Wave B) [Fintype T] where
  leak : Leak H W
  R : W.Air (Return n T)

variable [Fintype T]

namespace Shadow

/-- Shape constraints per patch instance. -/
structure Shape (H : Hall B T) {k : ℕ} (a : Patch) (z : a.X B.C k)
    (R : Return n T) (d : T → Box n) : Prop where
  zero (c e) : (z ∉ (H.seat c.1).life a ∨ z ∉ (H.seat e.1).life a) →
    segment R.val c e = 0
  cross (s i j) : i ≠ j → segment R.val (s,i) (s,j) = 0
  diag (s i) : segment R.val (s,i) (s,i) = H.temps a z s • 1 -
    if i then 0 else (H.seat s).cost H.gear (a.y z) • d s
  tr (c) : 0 ≤ tr (segment R.val c c)

structure Valid (S : Shadow H W) : Prop where
  nice : S.leak.Nice
  tight : H.Tight S.R
  shape (a i z) : Shape H a z (S.R a i z) (fun s => S.leak.d s a i z)

end Shadow

/-- Tone eligible for a reaction. -/
structure Requests {k} (t : Tone (Tape B T k)) : Prop where
  good : t.Good
  pos (x y) : 0 ≤ t x y
  shift (x y v) : t (x.1,x.2 + v) (y.1,y.2 + v) = t x y

/-- Clearing mechanism for one prime. -/
structure Till (W : Wave B) (p : Nat.Primes) (T : Type) [Fintype T] where
  rate : W.I → Lab finiteKit → ℝ
  read : ∀ i, W.Ray p i → ℝ → Tone (Tape B T (W.k i)) → Return n T → ℝ

def Wave.gather (W : Wave B) {E : Type} [AddCommMonoid E] [SMul ℝ E]
    (f : W.Air E) {p} (r : ℝ) (i : W.I) (z : W.Ray p i) :=
  ∑ᶠ b, W.contact b i z r • W.atBeam f b i z

namespace Till

variable {p : Nat.Primes} (D : Till W p T)

def desk (S : Shadow H W) : Desk W.U (W.leg p) (fun i => Tape B T (W.k i)) (Return n T) where
  rate := D.rate
  base i z b := H.sound (patch p b) (W.pull b i z)
  mul i z b := W.contact b i z
  read := D.read
  pull := W.gather S.R

structure Valid [NeZero n] (S : Shadow H W) : Prop where
  good : (D.desk S).Good
  rate : ∀ᶠ i in W.U.f, D.rate i (Speaker B (W.k i)) = block n
  respond {r} : 0 < r → ∀ t, Soft t → (∀ i z, Requests (t i z)) →
    ∃ R, Calm R ∧ (D.desk S).Rated r t R ∧
      ∀ w : W.Dot p, Monitor H.panel (W.circuit w) (fun z => t z.1 z.2) (w.eval R)

end Till

def Wave.Unit (W : Wave B) : Prop :=
  ∀ i z, IsUnit (W.pick i z)

/-- Local ticket theorem to be proved. -/
def TicketLaw : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n : ℕ} {B : Movie K n 1}
    [NeZero n] {T : Type} [Fintype T] {H : Hall B T} {W : Wave B}
    {S : Shadow H W} {p : Nat.Primes} {D : Till W p T},
    B.SW → H.Sound → W.Unit → S.Valid → p ∈ H.primes → D.Valid S →
    ∀ {w : W.Dot p} {v}, S.leak.Backed w v → (D.desk S).Hits w v

namespace Deck.Tight

variable {D : Deck} {p : Nat.Primes} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f : W.Air E}

omit [NormedSpace ℝ E] in
lemma beam_off (h : D.Tight f) {b} (hb : b ∉ D.beams p) (i) (z : W.Ray p i) :
    W.atBeam f b i z = 0 :=
  h.off _ _ _ fun hz => hb (D.beam_mem W hz)

lemma gather (h : D.Tight f) (r i) (z : W.Ray p i) :
    W.gather f r i z =
      ∑ b ∈ D.beams p, W.contact b i z r • W.atBeam f b i z :=
  finsum_eq_sum_of_support_subset _ (fun _ hb =>
    by_contra fun e => hb (by dsimp; rw [h.beam_off e, smul_zero]))

lemma calm_gather (h : D.Tight f) (r) :
    Calm (W.gather f (p:=p) r) := by
  simp only [show W.gather f (p:=p) r =
    fun i z => ∑ b ∈ D.beams p, W.contact b i z r • W.atBeam f b i z from
      by funext; rw [h.gather]]
  exact Calm.sum (x:=fun b i z => W.contact b i z r • W.atBeam f b i z) _
    fun _ _ => (W.calm_contact ..).comp₂ (W.calm_beam f h.calm _) continuous_smul

open scoped RealInnerProductSpace in
lemma inner_gather {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x : W.Air V} (h : D.Tight x) (r i) (z : W.Ray p i) (y : V) :
    ⟪W.gather x r i z, y⟫ =
      ⟪W.atBeam x .h i z, y⟫ + r * ⟪W.atBeam x .v i z, y⟫ +
      ∑ᶠ l, W.contact (.leg l) i z r * ⟪W.atBeam x (.leg l) i z, y⟫ := by
  rw [h.gather, sum_inner]
  simp_rw [real_inner_smul_left]
  rw [beams, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_image (by simp [Set.InjOn])]
  rw [show W.contact .h i z r = 1 from rfl, one_mul,
    show W.contact .v i z r = r from rfl, ← add_assoc]
  congr 1
  symm
  refine finsum_eq_sum_of_support_subset _ (fun l hl => by_contra fun e => hl ?_)
  have t : l ∉ reelSet p D.span := e
  have : Beam.leg l ∉ D.beams p := by simp [beams,t]
  simp [h.beam_off this]

end Deck.Tight

end OAI.NumberTheory.Langlands.BlochKato.SW
