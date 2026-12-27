module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.SkyData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.SkyBuild

/-!
# Sky interface

For a Flower of positive even dimension 2n, `nonempty_sky` realizes an
arithmetic seed by taking the anti-invariant part of Betti cohomology
under the deck involution and applying the Tate twist by n.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

/-- All assertions realizing the Sky. Abstract here for compilation,
as statements include large foundations like Galois transport. -/
def SkyData.Valid {L : Latch} {n : ℕ} {F : Flower L (2*n)}
    {t : Tip L.U} {a : Arc t.base L.one} (D : SkyData F t a) : Prop := by
  exact D.Laws

/-- Sky over a Flower. Exhibits this geometric family as a marked
seed with coordinate evaluations by paths; see also:

* [SkyMotion](Sky/SkyMotion.lean) parallel transport
* [SkyVolume](Sky/SkyVolume.lean) top class
* [SkyTangent](Sky/SkyTangent.lean) tangential Galois
* [SkyEstimate](Sky/SkyEstimate.lean) Kähler application to frame columns -/
structure Sky {L : Latch} {n : ℕ} (F : Flower L (2*n))
    (t : Tip L.U) (a : Arc t.base L.one) extends SkyData F t a where
  valid : toSkyData.Valid

theorem nonempty_sky {L : Latch} {n : ℕ} (hn : 0 < n) (F : Flower L (2*n))
    (t : Tip L.U) (a : Arc t.base L.one) :
    Nonempty (Sky F t a) := by
  exact (sky_build hn F t a).elim fun D h => ⟨⟨D,h⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
