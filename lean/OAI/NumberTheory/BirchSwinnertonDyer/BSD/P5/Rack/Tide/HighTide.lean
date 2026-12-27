module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.FixedBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Digit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HighTideImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Siphon

/-!
# Sharp estimates at a fixed band
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack

open P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Slice.Test

open Ribbon
variable {C : Context} {I : Type} {u : I → ℝ} {r : I → Rack} {p : I → Nat.Primes}
variable {M : I → Type} {d : ∀ i, M i → Paddle C.R.b} {k l : I → ℝ}

lemma Tide.quick (t : Tide C u p d k l)
    (g : ∀ i, Dock C (r i) (p i) (d i)) :
    Quick u C.R.b (fun i => (g i).fixed 1 (k i) (l i)) := by
  exact t.quick_aux g

variable (t : Tide C u p d k l) (g : ∀ i, Dock C (r i) (p i) (d i))
    (spare : ∀ i m, (d i m).place = (Place.finite (p i)).spare)

include t in
lemma Tide.irrigated :
    Irrigated u (fun i => (g i).aquifer 1 (k i) (l i) (spare i)) := by
  exact t.irrigated_aux g spare

@[expose] noncomputable def Tide.rapid :
    Rapid u C.R.b (fun i => (g i).fixed 1 (k i) (l i)) where
  aq i := (g i).aquifer 1 (k i) (l i) (spare i)
  quick f := (t.comp f).quick (fun j => g (f j))
  irrigated f := (t.comp f).irrigated (fun j => g (f j)) (fun j => spare (f j))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack
