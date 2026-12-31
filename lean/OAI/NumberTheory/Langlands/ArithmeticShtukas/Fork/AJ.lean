module

public import OAI.NumberTheory.Langlands.Sb.BoxPlus
public import OAI.NumberTheory.Langlands.Profile.Thin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.Tone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile

/-!
# Features required of both AJ (scalar) tapes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {B E : Base} {r : Reversal B.R E.R}

variable {L : ℝ}

abbrev K (t : Tape B.P L) (w : ℝ) (i : Box L) : (t.T w).Cut :=
  (t.evG i w).ker

/-- Germ sharp inclusion test. -/
def Through {A : B.R.Bundle} (X Y : A.Cut) (i : Box L) : Prop :=
  ∀ (γ : ReturnGerm B.P) (u : TimeGroup Unit), ∀ {b : ℝ}, 0 < b →
    b < scale (u * γ.theta (sm B)) * i.profile u →
    γ.directed A b (fun _ => (sm B).act A (u * γ.theta (sm B)) X)
      (fun n => (sm B).act A (tauBack n) Y) = 0

/-- Clean join: visible and specializes cleanly. -/
structure Clean {C : B.R.Bundle} (U V : C.Cut) : Prop where
  left : C.Visible U
  right : C.Visible V
  both : C.Visible (U ⊔ V)
  join (p a b) : B.P.sp p a b C (U ⊔ V) = B.P.sp p a b C U ⊔ B.P.sp p a b C V

/-- Clear separator between pairs of slots in opposite orientations. -/
structure Separator {C D : B.R.Bundle} (X Y : C.Cut) (F T : D.Cut)
    (ε : ℝ) (Z : (C.tensor D).Cut) : Prop where
  clear : (C.tensor D).Clear Z
  le : Z ≤ X.boxPlus F
  clean : Clean Z ((tLeft C.gen).sub T)
  dist_le : dist (Z ⊔ (tLeft C.gen).sub T) (Y.boxPlus T) ≤ ε * (D.rank - rk T)

structure AJ (t : Tape B.P L) : Prop where
  neutral {w} : 0 ≤ w → (t.T w).Neutral
  rank {w i} : i.mass ≤ w → (t.T w).rank - rk (K t w i) = i.mass
  anti {w} : 0 ≤ w → Antitone (K t w)
  move {w} : 0 ≤ w → ∀ i : Box L, (sm B).IsCoreFamily (t.T w)
    (fun z => K t w (i.shift z.1.toAdd))
  rat {w} : 0 ≤ w → ∀ i, (t.T w).Rational (K t w i)
  cross {w i j} : i.mass ≤ w → j.mass ≤ w → ∀ {p n a b}, Cross p n i j a b →
    B.P.sp p a b _ (K t w i) ≤ B.P.sp p a b _ (K t w j)
  pulse {C X Y Y'} : (sm B).Core C X → (sm B).Core C Y → (sm B).Code C Y' →
    ∀ {ε}, dist Y Y' < ε →
    ∃ U ∈ 𝓝 (1 : TimeGroup Unit), ∃ c : ℝ, 0 < c ∧
      ∀ (i j : Box L), j.profile.Thin U c 1 → Through Y' X i →
        ∃ w, i.mass < w ∧ j.mass < w ∧ ∃ Z, Separator X Y (K t w i) (K t w j) ε Z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
