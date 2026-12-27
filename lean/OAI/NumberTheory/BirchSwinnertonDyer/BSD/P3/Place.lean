module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.PlaceImpl.PlaceImpl

/-!
# The place of a phase, and reading via places

`Phase.place` is characterized by the absolute value formula. Choose also a
continuous section over places, `PhasePlace.transport`. This gives a reader
from time and place to phases; it need not cover all phases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory

namespace BSD.P3
open P2

abbrev PhasePlace (p : Nat.Primes) :=
  {w : AbsPlace // w.base = .finite (ratPlace p)}

namespace Phase

open scoped LocalNorm

theorem exists_place (p : Nat.Primes) :
    ∃ (f : Phase p → PhasePlace p) (g : PhasePlace p → GQ),
      (∀ (x : TimeAxis) (a : Qbar),
        (f (of p x)).1.abs a = ‖(ratPlace p).prolong (x.g⁻¹ a)‖) ∧
      Continuous f ∧
      MeasurePreserving (fun q => (f q).1) volume
        (AbsPlace.μ.restrict {w | w.base = .finite (ratPlace p)}) ∧
      Continuous g ∧
      ∀ t w, f (of p ⟨t, g w⟩) = w := by
  exact PlaceImpl.exists_place p

variable {p : Nat.Primes}

def place : Phase p → PhasePlace p := (exists_place p).choose

lemma place_abs (x : TimeAxis) (a : Qbar) :
    (place (of p x)).1.abs a = ‖(ratPlace p).prolong (x.g⁻¹ a)‖ :=
  (exists_place p).choose_spec.choose_spec.1 x a

@[fun_prop] lemma continuous_place : Continuous (place (p := p)) :=
  (exists_place p).choose_spec.choose_spec.2.1

@[fun_prop] lemma measurable_place : Measurable (place (p := p)) :=
  continuous_place.measurable

lemma measurePreserving_absPlace :
    MeasurePreserving (fun q : Phase p => q.place.1) volume
      (AbsPlace.μ.restrict {w | w.base = .finite (ratPlace p)}) :=
  (exists_place p).choose_spec.choose_spec.2.2.1

end Phase

namespace PhasePlace

variable {p : Nat.Primes}

def transport : PhasePlace p → GQ :=
  (Phase.exists_place p).choose_spec.choose

@[fun_prop] lemma continuous_transport : Continuous (transport (p := p)) :=
  (Phase.exists_place p).choose_spec.choose_spec.2.2.2.1

@[simp] lemma place_transport (w : PhasePlace p) (t : ℝ) :
    (Phase.of p ⟨t, w.transport⟩).place = w :=
  (Phase.exists_place p).choose_spec.choose_spec.2.2.2.2 t w

end PhasePlace

namespace Phase

variable {p : Nat.Primes}

def read : ℝ × PhasePlace p → Phase p := fun x => of p ⟨x.1, x.2.transport⟩

lemma read_apply (x : ℝ × PhasePlace p) : read x = of p ⟨x.1, x.2.transport⟩ := rfl

@[simp] lemma place_read (x : ℝ × PhasePlace p) : (read x).place = x.2 :=
  PhasePlace.place_transport x.2 x.1

@[fun_prop] lemma continuous_read : Continuous (read (p := p)) :=
  continuous_of.comp (TimeType.continuous_mk continuous_fst
    (PhasePlace.continuous_transport.comp continuous_snd))

lemma place_surjective : Function.Surjective (place (p := p)) :=
  fun w => ⟨read (0, w), place_read _⟩

end Phase

lemma PhasePlace.compactSpace (p : Nat.Primes) : CompactSpace (PhasePlace p) :=
  Phase.place_surjective.compactSpace Phase.continuous_place

end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
