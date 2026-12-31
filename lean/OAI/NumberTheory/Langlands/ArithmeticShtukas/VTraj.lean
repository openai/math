module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj.Mist

/-!
# Vertical trajectories: lag, width, disk point

We attach a vertical trajectory after a sequence of outer choices.
Choose separated lags, then draw a width, then a point on the disk
near the parent lag. This is for splitting off one packet among the
high axes from another high axis. There isn't a separate case for
horizontal lags here; instead we reuse the index layout `Draw.Ix`
to ease the width synchronization with horizontal travel in the long
and thin wedge comparisons.

For vertical travel one includes the Stage angles last among
the outer choices. The year-dependent contact-scale multiplier `ν`
is typically fixed even before that angle. Then at vertical duration
`d`, a horizontal width multiplier `c` with `d = ν * c` gives actual
width `W = Q * d`. The sampling here is independent of `d`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj

open Filter

variable {p : ℕ} [Fact p.Prime] {J I I' : Type}

abbrev LIx (J I : Type) := Sigma fun _ : I => J → ℤ
abbrev QIx (J I : Type) := Draw.Ix (LIx J I)
abbrev Ix (p : ℕ) [Fact p.Prime] (J I : Type) :=
  Sigma fun _ : QIx J I => Cyc.Pt p

@[instance_reducible] def root (s : Ix p J I) : I := s.1.1.1
@[instance_reducible] def lag (s : Ix p J I) : J → ℤ := s.1.1.2
@[instance_reducible] def z (s : Ix p J I) : Cyc.Pt p := s.2


def qRadius (a : Multiplier) (n : ℕ) : ℝ := Draw.q n / a.val

/-- Nominal contact. -/
def Q (ν : I → Multiplier) (s : Ix p J I) : ℝ :=
  qRadius (ν (root s)) s.1.2

/-- Actual width. -/
abbrev W (c : I → Multiplier) (s : Ix p J I) : ℝ :=
  Draw.width (c ∘ Sigma.fst) s.1

lemma Q_pos (ν : I → Multiplier) (s : Ix p J I) : 0 < Q ν s :=
  div_pos (Draw.q_pos _) (ν _).2

lemma W_pos (c : I → Multiplier) (s : Ix p J I) : 0 < W c s :=
  Draw.width_pos _ _

lemma W_eq (c ν : I → Multiplier) (s : Ix p J I) {d : ℝ}
    (h : d = (ν (root s)).val * (c (root s)).val) :
    W c s = Q ν s * d := by
  rw [h, ← mul_assoc, Q, qRadius, div_mul_cancel₀ _ (ν _).2.ne']
  exact mul_comm _ _

@[instance_reducible] def lagMap (f : I' → I) (s : LIx J I') : LIx J I :=
  ⟨f s.1, s.2⟩
@[instance_reducible] def map (f : I' → I) (s : Ix p J I') : Ix p J I :=
  ⟨Draw.map (lagMap f) s.1, s.2⟩


section
variable (p)

/-- Distribution of the last coordinate, varying with the Draw sample. -/
def last (x : J) (ν : I → Multiplier) (s : QIx J I) : UFrame (Cyc.Pt p) :=
  mist p (s.1.2 x) (qRadius (ν s.1.1) s.2)

end

variable [Finite J]
section
variable (J)

def jet : Lags J := Classical.ofNonempty

abbrev lagFrame (U : UFrame I) : UFrame (LIx J I) :=
  U.bind fun _ => (jet J).u

abbrev beforeDraw (U : UFrame I) : U.Branch (lagFrame J U) :=
  .left _ _

abbrev throughDraw (U : UFrame I) : U.Branch (Draw.frame (lagFrame J U)) :=
  (beforeDraw J U).trans (Draw.after _)

end
section
variable (p)

/-- Full trajectory. -/
abbrev frame (x : J) (U : UFrame I) (ν : I → Multiplier) : UFrame (Ix p J I) :=
  (Draw.frame (lagFrame J U)).bind (last p x ν)

/-- Branch following horizontal draws. -/
abbrev pastDraw (x : J) (U : UFrame I) (ν : I → Multiplier) :
    (Draw.frame (lagFrame J U)).Branch (frame p x U ν) :=
  .left _ _

/-- Branch following outer data.
`(after p x U ν).base s` is definitionally `root s`. -/
abbrev after (x : J) (U : UFrame I) (ν : I → Multiplier) :
    U.Branch (frame p x U ν) :=
  (throughDraw J U).trans (pastDraw p x U ν)


lemma throughDraw_bridges (U : UFrame I) (V : UFrame I') (f : I' → I) :
    (throughDraw J U).Bridges (throughDraw J V) f (Draw.map (lagMap f)) := by
  have h : (beforeDraw J U).Bridges (beforeDraw J V) f (lagMap f) :=
    .left (fun _ => (jet J).u) (fun _ => (jet J).u) f (g := fun _ => id) (fun _ => tendsto_id)
  exact h.seq (Draw.bridges _ _ _)

lemma bridges (x : J) (U : UFrame I) (V : UFrame I') (f : I' → I) (ν : I → Multiplier) :
    (after p x U ν).Bridges (after p x V (ν ∘ f)) f (map f) := by
  have h : (pastDraw p x U ν).Bridges (pastDraw p x V (ν ∘ f)) (Draw.map (lagMap f)) (map f) :=
    .left (last p x ν) (last p x (ν ∘ f)) (Draw.map (lagMap f)) (g := fun _ => id) (fun _ => tendsto_id)
  exact (throughDraw_bridges _ _ _).seq h

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj

