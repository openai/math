module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Laws
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Quiet
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Range

/-!
# Reading on a batch of moves

We use the test of acting on a single score by a fork, which is a batch
of move elements in the zoom (including representative moves at each
slot). We check some basic rules for reading after acting, at possibly
varying prefix levels.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Width
open Concerto Scale Amp

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {E : Point} (C : Concerto E Amp.w)
  {U : Zoom E} {I : ℕ → Type} (m : Fork U I)

private abbrev prefixTrack (y : C.Score) (x : ℕ) (k : ℕ → ℕ) :
    C.PulseTrack U I x k :=
  (m.act fun _ => y).pre x k

/-- The reading of the forked score at prefix levels k. -/
abbrev strike (y : C.Score) (x : ℕ) (k : ℕ → ℕ) : C.Pulse U I x k :=
  C.pre x k (m.act fun _ => y).val

theorem strike_add (y z : C.Score) (x k) :
    strike C m (y + z) x k = strike C m y x k + strike C m z x k := by
  symm
  refine eq_sub_iff_add_eq.mp ((prefixTrack C m y x k).val_sub
    (prefixTrack C m (y + z) x k) (prefixTrack C m z x k) (.of_forall fun s => ?_))
  exact eq_sub_iff_add_eq.mpr (smul_add (m s) (y x _) (z x _)).symm

theorem strike_zero {y : C.Score} {x} (h : y x = 0) (k) :
    strike C m y x k = 0 := by
  refine (prefixTrack C m y x k).val_zero (.of_forall fun s => ?_)
  change m s • (y x _) = 0
  rw [h]
  exact smul_zero _

theorem strike_map (D : Concerto E Amp.w) {x} (f : ∀ i, C.X x i →ₗ[E.R] D.X x i)
    {y : C.Score} {z : D.Score} (h : ∀ i, z x i = f i (y x i)) (k) :
    strike D m z x k = row U I (fun n => f (k n)) (strike C m y x k) := by
  refine (prefixTrack D m z x k).eq_of ((prefixTrack C m y x k).map (fun n => f (k n)))
    (.of_forall fun s => ?_)
  change m s • (z x _) = f _ (m s • _)
  rw [h]
  exact (E.equivar_linearMap (f _) (m s) _).symm

theorem strike_low [∀ n, Finite (I n)] {x a} {y : C.Score}
    (h : y x ∈ (C.line x).ball a) {k} (fine : Fine k) :
    C.Low room (strike C m y x k) := by
  have p := (prefixTrack C m y x k).low (r := fun n => Amp.w (k n) * a)
    (.of_forall fun s => (C.voice x _).stable _ (m s) (h _))
  rw [vol_mul, mul_comm] at p
  exact (p.cancel.mono fine.W_le_hush).relax

end OAI.NumberTheory.Langlands.BlochKato.TP.Width
