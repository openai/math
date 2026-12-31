module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendPose
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRaster
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamScene

/-!
# Signed emission and raster laws

These are coarse laws (for wave assembly); they do not concern
proper fields or demodulation. The estimates are global.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

variable [Epoch]

/-- Estimates on one ideal signed field; `isD` for the bound field.
Price removed; both fields taken in Eulerian coordinates. -/
structure GleamLaw (isD : Bool) (c : Tint) (s : ℋ Spot)
    (n : ℋ ℤ) (sign : ℋ Bool) : Prop where
  sym {v : ℋ Low} (hv : Low.Good v) (x : ℋ (X 4)) :
    K.Sym c.x 8500 (gleamField isD v s n sign) x

  support {v : ℋ Low} (hv : Low.Good v) (x : ℋ (X 4))
      (h : ¬ K.Negl (gleamField isD v s n sign x)) :
    K.Bd (-1.5 * r) (toPrint c.sender n x - s.center)

  plots {k : PlotKind} {v : ℋ (ℝ → Low)}
      (hv : ∀ t : ℋ ℝ, K.PlotDom k t → Low.Good (v t))
      (hp : Low.Plots k v) :
    K.Plots k (fun t => gleamField isD (v t) s n sign)

  sync {v v' : ℋ Low}
      (hv : Low.Good v) (hv' : Low.Good v')
      {τ : RefTime} (hn : τ.has (mark n))
      (lf : τ.Agrees lfView v.lf v'.lf)
      (drive : c = .act → LowDrive.Sync τ v.drive v'.drive)
      (x : ℋ (X 4)) :
    K.Negl (gleamField isD v s n sign x -
      gleamField isD v' s (n + τ.epochs) sign (x + τ.offset))

  drive_smul (hc : c = .act) {v v' : ℋ Low}
      (hv : Low.Good v) (hv' : Low.Good v')
      (he : Ev (v'.lf = v.lf))
      {z : ℋ ℂ} (hz : K.Modt z)
      (hd : K.Similar (v'.drive (s.loom.beam true).spout n)
        (z • v.drive (s.loom.beam true).spout n)) :
    K.Similar (gleamField isD v' s n sign)
      (star z • gleamField isD v s n sign)

  drive_add (hc : c = .act) {v v' w : ℋ Low}
      (hv : Low.Good v) (hv' : Low.Good v') (hw : Low.Good w)
      (h : Ev (w.lf = v.lf)) (h' : Ev (w.lf = v'.lf))
      (hd : K.Similar (w.drive (s.loom.beam true).spout n)
        (v.drive (s.loom.beam true).spout n + v'.drive (s.loom.beam true).spout n)) :
    K.Similar (gleamField isD w s n sign)
      (gleamField isD v s n sign + gleamField isD v' s n sign)

  superpose {v : ℋ Low} (hv : Low.Good v) (b : Bool)
      {ι : Type} (T : ℋ (Finset ι))
      (ht : K.Modt (Nat.cast (R := ℝ) T.card))
      (z : ℋ (ι → ℂ)) (S : ℋ (ι → Spot))
      (hz : ∀ j : ℋ ι, Ev (j ∈ T) → K.Modt (z j))
      (hs : ∀ j : ℋ ι, Ev (j ∈ T) → Spot.Ready c (S j))
      (hfix : Ev (∀ j ∈ T, (S j).loom = s.loom ∧ (S j).center = s.center))
      (hg : K.Similar (s.glyph b) (∑ j ∈ T, z j • (S j).glyph b))
      (hg' : ∀ j : ℋ ι, Ev (j ∈ T) → K.Similar (s.glyph (!b)) ((S j).glyph (!b))) :
    K.Similar (gleamField isD v s n sign)
      (∑ j ∈ T, (if sign || b then z j else star (z j)) • gleamField isD v (S j) n sign)

/-- Signed-field laws for any admissible spot. -/
class GleamKit : Prop where
  law (isD : Bool) {c : Tint} {s : ℋ Spot} (hs : Spot.Ready c s)
      (n : ℋ ℤ) (sign : ℋ Bool) :
    GleamLaw isD c s n sign

/-- Rough aggregate bounds after restoring price. `supportAt`
is stated for an album on just one of the senders. -/
class RasterKit : Prop where
  band {a : ℋ Album} (ha : Album.Valid a) {v : ℋ Low} (hv : Low.Good v) :
    (View.all K (X 4)).Band 0 p (-theta) (raster a v)
  bandAt {a : ℋ Album} (ha : Album.Valid a) {v : ℋ Low} (hv : Low.Good v) (n : ℋ ℤ) :
    (View.all K (X 4)).Band 0 p (-theta) (rasterAt a v n)
  byEpoch {a : ℋ Album} (ha : Album.Valid a) {v : ℋ Low} (hv : Low.Good v) (n : ℋ ℤ) :
    ByEpoch (View.all K (X 4)) n (rasterAt a v n)
  supportAt {a : ℋ Album} (ha : Album.Valid a) {v : ℋ Low} (hv : Low.Good v) (n : ℋ ℤ)
      (x : ℋ (X 4)) (hne : ¬ K.Negl (rasterAt a v n x))
      {k : Bool} (hk : Ev (∀ s ∈ a, s.loom.sender = k)) :
    K.Bd (-l) (x - (Cell.print k n).loc) ∧ ∃ p : ℋ Port, Ev ((Cell.print k n).Has p)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
