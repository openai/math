module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Restricted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Plant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Retract.Portrait
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.RapidBounds.RapidBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FoldSector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Grid

/-!
# Restricted-lane central value

We take the actual restricted lanes, as in `P8.Restriction`.
This proves the validity of the torsion prescription at 0 in the
specification; thus we get the restricted-lane central value
used for the projected modulus.

* `restricted'`: on the folded lens. Use the potential theorem to
  obtain regularity of the pivots at a.e. parameter; that supplies
  approximants for the torsion prescription even when dealing with
  a singular pivot at the origin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports _root_.CategoryTheory CategoryTheory

open Depth P3 P3.Vol Fold P8.Retract
open MeasureTheory Filter

namespace RestrictedBridge

open Jensen Dyad Restricted

variable (C : Context) {Q : Panel C.R.P.up} {b : Q ⟶ Q} (L : Lens b .unit)

private theorem rapid :
    RapidSeries (foldPair L.K) :=
  ⟨L.rapid.fold_nSeries, fun t i r => (L.rapid.fold_strong t i).rapid r⟩

private theorem fixed (n) :
    Fixed (D := dock C) (b.f n) (L.pin.fix n).ι := by
  refine ⟨(L.pin.paper n).series 0,?_,⟨rfl,(Category.id_comp _).symm⟩,
    fun _ _ _ => Iff.rfl⟩
  have e : SD.Play (𝟙 _ - b.f n)
      (ball .unit .base n _) (ball .unit .high n _) (L.pin.paper n) :=
    L.pin.paper_spec n
  rw [ball_unit,ball_unit] at e
  rw [← one_mul (2 : ℝ)]
  exact e.emits.coeff 0

private theorem row (u : Paired.Tag) (n : ℤ) :
    Read (promote (dock C) Q) (fun n => (L.pin.fix n).ι)
      rfl ((Offset.tag u).compat n)
      (Q.blocks.get u n) ((L.restricted 0).blocks.get u n) := by
  refine ⟨(L.pin.full.map (Entire.eval (0 : ℂ))).blocks.get u n, ?_, ?_⟩
  · rw [Paired.Pair.map_blocks,Paired.Blocks.map_get]
    erw [show (Entire.eval (0 : ℂ)).map (L.pin.full.blocks.get u n) =
      (L.pin.full.blocks.get u n).series 0 from Formal.eval_zero _]
    have e := L.amb.play .base u n
    rw [ball_unit,ball_unit] at e
    exact e.emits.coeff 0
  · have w := (L.pin.inter.map (Entire.eval (0 : ℂ))).get u n
    rw [L.pin.incl_eval,L.pin.incl_eval] at w
    have g := ((L.rapid.steps_eval 0).get u).comm_assoc n n rfl (L.pin.fix _).ι
    exact g.trans (congrArg (_ ≫ ·) w.symm)

theorem main
    (z : Acyclic (L.restricted 0)) :
    Restricted (promote (dock C) Q) b.f (τ (L.restricted 0)) := by
  refine ⟨_, fun n => (L.pin.fix n).ι, fixed C L, grid C (L.restricted 0), ?_,
    hasTorsion C _ (rapid C L) L.rapidBounds.ae_iso 0 z⟩
  intro n
  exact ⟨row C L .p n, row C L .a n, row C L .b n, row C L .c n⟩

end RestrictedBridge

open OpenPort Common Relative Dyad
open scoped TensorProduct

variable (B : Basin) {S : Finset Nat.Primes} (hs : Guarded S)
variable {Y : GS ℚ} [Y.IsSplitSemiAV] (hy : Entry S Y.primary)
variable {b : ℂ ⊗[ℤ] End Y} (hb : IsIdempotentElem b)

theorem restricted' (h : Acyclic ((prism B hs hy hb).restricted 0)) :
    Restricted ((plant B S hs).ambient (present Y hy))
      ((plant B S hs).lane (present Y hy) (present Y hy) (cofTensor (endAsHom b)))
      (τ ((prism B hs hy hb).restricted 0)) :=
  RestrictedBridge.main B.toContext (prism B hs hy hb) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
