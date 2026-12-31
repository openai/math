module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aisle
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.CartTrack
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ThresholdIso

/-!
# Cartage across static palette incidence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aisle

open LatticeModifications Supply Emission Lab

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {I : Type} {U : UFrame I}
    {L : Ac.{0}} [Tensor L]
    [Serre.Available.{0}]
    {R : RGov g K L}

open scoped MotionKit

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {κ : TFun N L} {m : Seal.Mode} {q : Fuel}
    [MotionKit] [BareLaw] [DriveLaw N] [CurtainLaw N]

variable (d : Aisle R q (bareDepot L m)) (h : R.year.Hum κ) {p : AbsPlan g K}
    {x y : Swatch g} {n : ℕ} {i j : R.Pad mainU}

include d

open Loop

lemma aisleCart (hi : R.Seat p n x i) (hj : R.Seat p n y j) (le : x ≤ y) :
    (R.rail h m x.shape i).Cartage (R.rail h m y.shape j) mainU
      (R.around (bareDepot L m) p x.shape x i) (R.around (bareDepot L m) p y.shape y j)
      (R.absInc (bareDepot L m) p (x.palette mainU) (y.palette mainU) i j) := by
  have := StandardLaw.main_valid.ci
  have mono := Swatch.mono le mainU
  have mat := d.matinee hi.ok mainU
  have single := mat.pair hi.pal hj.pal mono
  have double := (d.matinee hi.ok (two mainU)).pair
    (Swatch.Glow.static hi.pal _) (Swatch.Glow.static hj.pal _) (Swatch.mono le _)
  rw [d.up.around_expand hi.ok d.law hi.canvas hj.canvas le hi.apt hi.canvas.nonempty le_rfl]
  have ring := d.up.ringing hi.ok hj.canvas hi.canvas.nonempty le.1
  have e := hi.tempo.trans hj.tempo.symm
  have i' : R.wellSeated p x.shape y i :=
    mat.expand hi.canvas hj.canvas mono hi.apt
  have j' : R.wellSeated p y.shape y j := hj.apt
  have j'' : R.wellSeated p x.shape y j := fits_narrow le.1 j'
  have cart := cartWalk h m ring i' j'' e.le ((ring.once.tracks d.law.toBasicLaw).iso i' j'' e)
  exact cart.trans (cartEnter (A := R.backdrop p y) (p := R.buttons)
    h single double j' (d.window hi hj le) (single.iso d.plus hj.apt))

omit [BareLaw] [CurtainLaw N] in
lemma warmed (hi : R.Seat p n x i) :
    (R.rail h m x.shape i).Warm := by
  have r := d.up.ringing hi.ok hi.canvas hi.canvas.nonempty le_rfl
  have := r.ci
  exact (r.once.grown hi.apt).warm (fun _ => h) m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aisle
