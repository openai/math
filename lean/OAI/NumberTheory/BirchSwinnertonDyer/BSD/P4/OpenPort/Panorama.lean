module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.AtollLite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Tags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.WidthReset

/-!
# Panorama of wider stars for a long-window endpoint

For the low-lane, second estimate of P5. Each endpoint star
is enlarged by window extension with a clip isomorphism onto
a sector (frill), then by reset to critical width at 2.
We will enlarge the perturbation to this panorama of bigger
stars in degree n, exactly (`Reef`), in an intertwining
way, compatible with arithmetic coefficients.

Here the PM-arrow formulas. `entry` is the widened matrix.
`up down` are comparison maps, also one slot at a time.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Rope
open P5.Transfer.Atoll

abbrev Panorama.base (B : Basin) (d : Port) (n : ℤ) (i : Center n) :
    (full B d).Test :=
  ((d.setting B).cell n i).incl (d.cove_le B)

structure Panorama (B : Basin) (d : Port) (n : ℤ) where
  jewel (i : Center n) : (full B d).Test
  frill (i) : Frill (Panorama.base B d n i) (jewel i)

namespace Panorama

variable {B : Basin} {d : Port} {n : ℤ} (p : Panorama B d n)
  (U : Entries d.S)

abbrev start (i : Center n) : Ribbon :=
  B.rock ((d.haven B).bay (p.jewel i))

lemma valid_start (i) : (p.start i).Valid B.toContext := B.rock_valid _

abbrev crown (i : Center n) : Ribbon :=
  (p.start i).adjust Place.two

lemma valid (i) : (p.crown i).Valid B.toContext :=
  (p.valid_start i).adjust Place.two

lemma reset (i) : Ribbon.Reset (p.start i) (p.crown i) Place.two :=
  Ribbon.Reset.adjust ..

/-- The wider seat. -/
abbrev seat (i : Center n) : WetCat B.R :=
  flash d.S ((p.valid i).calm U.obj)

abbrev mid (i : Center n) : WetCat B.R :=
  ((d.haven B).pmY U).obj (p.jewel i)

abbrev small (B : Basin) (d : Port) {n} (U : Entries d.S) (i : Center n) : WetCat B.R :=
  ((d.cove B).pmY U).obj ((d.setting B).cell n i)

/-- Width-change legs. -/
def inflate (i) : p.mid U i ⟶ p.seat U i :=
  flashMap d.S ((p.valid i).dropBack (p.valid_start i) (p.reset i).symm U.obj)

def deflate (i) : p.seat U i ⟶ p.mid U i :=
  flashMap d.S ((p.valid_start i).dropBack (p.valid i) (p.reset i) U.obj)

def enter (i : Center n) : small B d U i ⟶ p.mid U i :=
  (Expr.single (p.frill i).enter).eval ((d.haven B).pmY U).val

def leave (i : Center n) : p.mid U i ⟶ small B d U i :=
  (Expr.single (p.frill i).leave).eval ((d.haven B).pmY U).val

def up (i : Center n) : small B d U i ⟶ p.seat U i :=
  p.enter U i ≫ p.inflate U i

def down (i : Center n) : p.seat U i ⟶ small B d U i :=
  p.deflate U i ≫ p.leave U i

/-- Raw, widened endpoint operation. -/
def entry (i j : Center n) : p.seat U i ⟶ p.seat U j :=
  p.down U i ≫
    ((d.setting B).whole n i j).eval ((d.cove B).pmY U).val ≫
    p.up U j

def ration {U V : Entries d.S} (f : U ⟶ V) (i) :
    p.seat U i ⟶ p.seat V i :=
  flashMap d.S ((p.valid i).coeff f.hom)

end Panorama
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
