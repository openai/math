module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Buoy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Burn
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Summer
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Headwind

/-!
# The furnace

A price appointment at all priced tasks powers every parcel.
Needs right-leg radiance and meter validity. On matching
dimension it also yields readiness of the summer grid.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo

open LatticeModifications Supply PIT Emission Stereo Cache Sweep Probe

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {A : Theme I} {U : UFrame I} {c : Crew K A} {m : A.Records}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {t : Twin} {o : Thermo t}
    {g : Bids (Worth.Mask S) c U m} {r : Meter} {k : Knapsack}
    [MintLaw] [DG.RoofLaw] [PricingAPI] [BurnLaw]

lemma Buoy.blazing {τ} {b : Grant (Worth.Mask S) c.years U m}
    (h : o.Buoy S c U m b τ r) (rad : Radiant c.years U m t.fy)
    (ok : r.OK) (fit : k.Sound) :
    o.Blazing (k.perch c U t m) b τ r :=
  let show_ := (h.alpine.base h.right.access k fit).showing
  BurnLaw.blaze (Permit.of_license h.alpine.toLicense fit.toFits) rad ok
    (h.right k fit) (fun _ => show_.drum) show_

namespace Afloat

variable (h : o.Afloat S c U m g r) (rad : Radiant c.years U m t.fy)
    (ok : r.OK)
include h rad ok

lemma blazing (fit : k.Sound) {τ : Task (Worth.Mask S)} (p : τ.Priced S) :
    o.Blazing (k.perch c U t m) (g τ) τ r :=
  (h _ p).blazing rad ok fit

lemma grid (fit : k.Sound) (dim : o.d = S.clock.totalDim) :
    S.summerGrid.ready (heights (k.X.dial c U o.X m)) := by
  obtain ⟨_,p⟩ := (S.headwind_priced 0).exists
  apply standardGrid_ready
  rw [←dim]
  exact (h.blazing rad ok fit p).x

/-- Allow restriction to any pricing domain, including empty. -/
lemma kiln (dim : o.d = S.clock.totalDim) (exp : r.g ≤ S.summerGrid.g)
    {D} (priced : D ⊆ {τ : Task (Worth.Mask S) | τ.Priced S}) :
    Kiln o c U m g S.summerGrid D r :=
  fun _ fit => ⟨h.grid rad ok fit dim, fun _ p => (h.blazing rad ok fit (priced p)).powered, exp⟩

end Afloat

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo
