module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Propagation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Voyage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Via
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Endpoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.PerfectPitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Harmonics
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Verse.Coda
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Rings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call.Load.Ascent

/-!
# The arithmetic torsion theorem

This is where the arithmetic graph reduction, the folded determinant
argument, the archimedean computation and the global ascent meet.
Start with a quorum and a call; take any reduction (`k : Load`).

* `sonorous`: fullness after local augmentation at one prime
  gives fullness after marking in the rational category.
* `volume`: under fullness, the torsion shifts at all places
  together represent exactly the key of the local Lie frames.
* `torsion`: with nonzero period, compare the analytic torsion
  to that period with the archimedean shift.
* `quorum_tether`: compatibility with external tensor.

The finite-place computation attaches separately; it supplies initial
fullness and computes the finite shifts.
-/

set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph

open _root_.CategoryTheory CategoryTheory P3 P3.Raw Rec Filter Depth

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι] (Q : Quorum B Y ι)

namespace Quorum

open Nest P3.Vol Lambda

/-- Coordinating the local frames. -/
private def axis : Path (source B ι).toQ (target B Y).toQ
  | .infinite _ => Q.high
  | .finite p => Q.pitch p

private lemma axis_key : Q.axis.key = Q.basis.key := by
  refine Q.basis.key_read (Sheet.flame _) (clutchFrame B ι) _ ?_ ?_
  · intro i
    exact congrArg Ban.Hom.hom (Q.clef_col i)
  · intro p i
    exact Q.pitch_read p i

namespace Call.Load

variable {Q} {s : Soundings} {S : Finset Nat.Primes} {h : Q.Call s S} (k : h.Load)

/-- Global ascent. -/
theorem sonorous (ℓ : Nat.Primes) (a : (k.whistle ℓ).Heard) :
    k.verse.Sonorous :=
  k.through_wake ℓ a

/-- The placewise torsion shifts represent exactly the key of the
Lie frame. This records the arithmetic determinant path, and implies
the product formula `cl shifts = λ`. -/
theorem volume (good : k.verse.Sonorous) :
    Key.entry (both (fun p => (k.whistle p).shift) k.listen.shift) =
      Q.basis.key := by
  rw [← axis_key, ← k.verse.frequency_key good]
  congr 1
  funext v
  cases v with
  | infinite _ =>
    rw [listen_eq]
    rfl
  | finite => rfl

/-- The archimedean fold is acyclic. -/
lemma arrived (good : k.verse.Sonorous) : k.listen.Returned := by
  rw [listen_eq]
  exact k.verse.returned good _ _

/-- Archimedean acyclicity and torsion formula at center. -/
theorem torsion (good : k.verse.Sonorous) [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hm : M.det ≠ 0) (hr : Q.Readout M) (w : Speed) :
    Dyad.Acyclic (h.cx w) ∧ Dyad.τ (h.cx w) =
      2 * (k.listen.shift + Real.log |M.det|) :=
  h.toll hm hr k (k.arrived good) w

end Call.Load
end Quorum

open Nest Lambda EchoChamber

variable {Q} {s : Soundings} {S : Finset Nat.Primes} (h : Q.Call s S)

private def Fixture.single {C : Type*} [Category* C] [Preadditive C]
    {X Y : C} (b : Fixture ι X Y) [Unique ι] : Y ≅ X where
  hom := b.row default
  inv := b.col default
  hom_inv_id := by simpa using b.total
  inv_hom_id := b.col_row_self _

/-- In the one-mark case, fullness on the default reduction gives
a path between arithmetic unit and Lie compatible with external tensor. -/
theorem quorum_tether [Unique ι] (good : h.defaultLoad.verse.Sonorous) :
    Tether B.R.W B.R.W (target B Y) := by
  refine (h.defaultLoad.verse.tether good h.defaultLoad_ringers).left
    (B.R.W.evalA.mapIso ((clutchFrame B ι).single ≪≫ Sheet.flame _) ≪≫ tileIso _) (.self _) ?_
  refine (Natural.evalA _).comp ?_
  exact Natural.evalProj _ (Log.Raw.unit _) (fun _ _ => B.R.W.integral_actA _) ()

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph
