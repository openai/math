module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Mast
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Copper
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Nation
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Breeze.Rustle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LongBlocks
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Gear

/-!
# The catalyst criterion
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale MUL

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}


variable (K) in
/-- The lower-bound catalyst step. -/
class CatalystAPI : Prop where
  mast {E : Point} {I : Batch} {D ι : Type} [Fintype D] [Fintype ι]
      [DecidableEq D] [DecidableEq ι]
      {p : Panel K} {π : I.Blocks} {S : Finset (Place ℚ)}
      {U P X : Hull E I K} {dock : Dock U P X}
      {q : ℕ} [Fact q.Prime] {l : LieQuotient K}
      (ok : p.OK) (nation : Nation p dock) (out : ∀ v, Place.infinite v ∈ S)
      (long : LongBlocks π)
      (mp : Roll P.F (D × ι)) (g : Fleet X.F) (r : Rotor K q (D × ι))
      (sound : r.Sound) (lesser : r.Lesser l) (awake : r.Awake)
      (w : Wind ι) (breeze : Breeze S w)
      (pl : mp.League S P.spin) (pt : mp.Traverses S P.spin w)
      (xl : (g.roll r).League S X.spin) (xt : (g.roll r).Traverses S X.spin w)
      (wallet : Wallet X.F) (valid : wallet.Valid p)
      (m : Mask X.F) {coef : Aqp I →+* X.F.Op X.F ∅ 0} (pays : m.Pays coef)
      (copper : m.Copper p wallet coef) (guides : m.Guides l S g) :
    Mast p S π dock mp (g.roll r)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
