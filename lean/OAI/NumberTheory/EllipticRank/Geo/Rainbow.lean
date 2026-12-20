module

public import OAI.NumberTheory.EllipticRank.Geo.Select
public import OAI.NumberTheory.EllipticRank.SAM.Spec
public import OAI.NumberTheory.EllipticRank.HX.Tel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

open IPred

@[internal] def oneSlice (r : Stories p) (j : Steps p) : Stories p :=
  ★(r.slice j)

@[internal] private def cut (r : Stories p) (s : IPred (Steps p)) : Stories p :=
  ★(r.filter fun y => s y.step)

/-- Sum of slices: contribution for step j comes from its labels,
here acting on f. -/
theorem split_run (r : Stories p) (f : Steps p) [G.Small (Steps p)] :
    a.run r f = ∑ₕ j, a.run (oneSlice r j) f := by
  have e := Hom.sum_of_steps (fun s => a.run (cut r s) f)
    (fun j => a.run (oneSlice r j) f)
    (fun s j h => a.run_add f (by
      standardize with h
      unfold Recipe.slice
      apply Recipe.plus (e:=fun _ => Iff.rfl)
      intro y E
      exact E.symm ▸ h))
  have z : a.run (cut r emptyP) f = 0 :=
    a.play_zero (by standardize; exact Recipe.empty ..)
  rw [← a.run_congr f (r:=cut r fullP) (t:=r) (by standardize; exact r.full),e,z,add_zero]

@[internal] def num (p : ★(Stage)) : Steps p ⟶ᵢ fixed ℕ :=
  ★(fun f => (Fintype.equivFin (Step p) f).val)

theorem num_inj (i j : Steps p) : num p i = num p j → i = j := by
  standardize; exact fun h => (Fintype.equivFin _).injective (Fin.ext h)

private theorem num_lt (i : Steps p) : (num p i : ℝˢ) < hcard (Steps p) := by
  standardize
  rw [Nat.card_eq_fintype_card, Nat.cast_lt]
  exact Fin.isLt _

/-- Parabolic tint of slices. -/
@[internal] def rainbow {n : ℕˢ} (r : Stories p) (x y : HFin n) : Stories p :=
  ★[ν := num p](r.tint fun i => (x.val : ℤ)*(ν i) + (y.val : ℤ)*(ν i : ℤ)^2)

@[internal] def tapestry (t : Steps p ⟶ᵢ Verses p) : Stories p := ★(mural t)

/-- Own-slice action before tint agrees with single-step amplification. -/
theorem diagonal (t : Steps p ⟶ᵢ Verses p) (f) :
    a.run (oneSlice (tapestry t) f) f = a.sing f (t f) :=
  a.run_congr f (by standardize; exact slice_mural ..)

variable [track : Track p G]
open scoped Track SAM.Clock

theorem num_rate (i : Steps p) :
    (num p i : ℝˢ) ≼ₐ[((meter p G).q : ℝˢ)] 1 := by
  trop only [num_lt i,Track.link p G]

/-- Action of tinted recipe as phase-shifted operator sum. -/
theorem rainbow_run (r : Stories p) (f) (x y : HFin (meter p G).N) :
    a.run (rainbow r x y) f = SAM.echo a.beat (num p)
      (fun j => a.run (oneSlice r j) f) x y := by
  rw [a.split_run,SAM.echo]
  apply Hom.sum_congr
  intro j
  apply a.phase f
  unfold SAM.phaseShift
  standardize
  exact Recipe.slice_tint ..

end Console
end OAI.NumberTheory.EllipticRank.Geo
