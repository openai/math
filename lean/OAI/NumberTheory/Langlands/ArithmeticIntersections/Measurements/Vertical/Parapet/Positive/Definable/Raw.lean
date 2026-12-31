module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Positive.Definable.Rules
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldSight

/-!
# Positive definitions of standard raw conditions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Positive

open Oscillator Filter
open scoped NNRat
open MvPolynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {I J : Type}

namespace Definable

variable (p N)

lemma sight (S : Set ℝ) (T : Term I) :
    Definable p N I (fun c X => c.w.Sight S (aeval X T)) := by
  refine (all fun k : ℕ => atom (p := p) (N := N)
    ⟨.live {t ∈ S | |t| ≤ k},T⟩).iff ?_
  simp [Atom.Holds, Kind.Holds, Kind.Test, World.Sight]

lemma liveAt (t : ℝ) (T : Term I) :
    Definable p N I (fun c X => c.w.LiveAt t (aeval X T)) := by
  refine (atom ⟨.live {t},T⟩).iff ?_
  simp [Atom.Holds, Kind.Holds, Kind.Test, World.LiveAt]

lemma afford (A : Resource N) (d : ℝ) (T : Term I) :
    Definable p N I (fun c X => c.w.Afford
      (fun n => A.basket (c.D.c n) ((aeval X T) n)) d) := by
  refine (all fun q : {q : ℚ // d < q} => atom (p := p) ⟨.charge A q,T⟩).iff ?_
  intro c X
  refine ⟨fun h r hr => ?_,fun h q => h _ q.property⟩
  obtain ⟨q,l,k⟩ := exists_rat_btwn hr
  exact Eventually.mono (h ⟨q,l⟩) fun _ g => Charge.mono g k.le

variable [Process] [Literal.Helpers]

lemma read (x : Book N) (b : ℝ) (T : Term I) :
    Definable p N I (fun c X => c.w.Read x (aeval X T) b) := by
  refine (all fun d : {q : ℚ // (q : ℝ) < b} =>
    all fun r => afford p N (.step x d r) 0 T).iff ?_
  intro c X
  refine ⟨fun h d hd r => ?_,fun h q => h _ q.property⟩
  obtain ⟨q,l,k⟩ := exists_rat_btwn hd
  exact World.Has.step_lower (h ⟨q,k⟩ r) l.le

lemma full (x : Book N) (b : ℝ) (T : Term I) :
    Definable p N I (fun c X => c.w.Full x (aeval X T) b) := by
  refine (all fun d : {q : ℚ // (q : ℝ) < b} =>
    afford p N (.full x d) 0 T).iff ?_
  intro c X
  refine ⟨fun h d hd => ?_,fun h q => h _ q.property⟩
  obtain ⟨q,l,k⟩ := exists_rat_btwn hd
  exact World.Has.full_lower (h ⟨q,k⟩) l.le

lemma val (t b : ℝ) (T : Term I) :
    Definable p N I (fun c X => c.w.Val t (aeval X T) b) :=
  ((liveAt p N t T).and (full p N (0,t) b T)).iff fun _ _ => World.val_iff.symm


lemma null (t : ℝ) (T : Term I) :
    Definable p N I (fun c X => c.w.Null t (aeval X T)) := by
  refine (all fun k : ℕ => val p N t k T).iff ?_
  intro c X
  exact ⟨fun h r =>
    ⟨(h ⌈r⌉₊).live,(h ⌈r⌉₊).read.mono (Nat.le_ceil r)⟩,fun h _ => h _⟩

end Definable

end Parapet.Positive

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
