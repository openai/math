module
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.Cone.Price

/-!
# Validity of devices

We allow *approximate* shears in raw probes, and assume the body can
always be made locally from taps.
-/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι}

/-- Device hypotheses on a single laboratory with an explicit shear error. -/
structure Good {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (b : Body K X) (ε : ℝ) : Prop where
  sep : b.Sep
  taps : ∃ s, b ≤ Body.taps K s id
  neg : (b.comap (fun x => -x)).FrameLE b ε
  shear :
    (b.comap Prod.fst + b.comap (fun p : X × X => p.1 + p.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε

/-- Valid device sequence: arbitrary positive tolerances attained eventually. -/
@[expose] def Valid (L : Series u) {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, Good (b i) ε

end OAI.NumberTheory.Beal.ProbeCalculus
