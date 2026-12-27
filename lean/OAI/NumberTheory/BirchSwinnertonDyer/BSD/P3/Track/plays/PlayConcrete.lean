module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Framem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Play
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MarketDay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalOrd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FinMetric

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat
open scoped RootOrder

variable (R : Realization) [R.World] {I : Type} [Finite I]

public theorem plays.impl (m : ℕ) [NeZero m] (p : Nat.Primes) (B : AxBlock ℝ (Option I)) :
    Plays p R.b ((R.framem m).mat B) R.ref
      (Real.log m / R.b ^ Nat.card I) (R.apply m (R.paletteMod m B.s)) := by
  classical
  let := Fintype.ofFinite I
  let := (Fintype.equivFin I).linearOrder
  let c := Real.log m / R.b ^ Fintype.card (Option I)
  have he : Real.log m / R.b ^ Nat.card I = c * R.b := by
    rw [Nat.card_eq_fintype_card]
    simp only [c, Fintype.card_option, pow_succ]
    field_simp [R.b_pos.ne']
  rw [he]
  refine Stage.plays (a := (atlas Pole).rays _ Seam) ?_ p
  exact {
    pos := R.b_pos
    eq := R.mass_ref
    sh := (R.framem m).isSheaf B
    priced := R.framem_priced m B
    repr := fun hw => ⟨_, ⟨((R.framem m).wideIso B hw).symm⟩⟩
    probe := R.probe_paletteMod _ _
    reflect := R.apply_reflects }

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
