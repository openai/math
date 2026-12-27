module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ReelSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.WakeSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.API

/-!
# Marked lifts and descent on the bundled cone
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category
namespace BSD.P4.Basin

open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C]
variable (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)


lemma bundle_ses {U : Primary} (u : p.Admits U)
    {f : Y ⟶ Z} {g : Z ⟶ U} (h : Coeff.Designated f.hom g.hom) :
    Trine.SES (B.bundleMap J y z f) (B.bundleMap J z u g) :=
  (B.stitching J p).bundle_ses y z u h

variable (m : Marking Y) (e : p.Admits m.E) (u : p.Admits Primary.unit)

lemma reed_ses :
    Trine.SES (B.bundleMap J y e m.ι) (B.bundleMap J e u m.π) :=
  B.bundle_ses J y e u m.designated

variable {m} (t : B.Trace m (B.cape 0))

abbrev Reed :=
  (B.leaf J m e).Descent (B.bundleMap J y e m.ι) (B.bud J e t)

include u in
lemma reed_exists : Nonempty (B.Reed J y e t) :=
  Trine.Leaf.exists_descent (B.reed_ses J y m e u) (by
    rw [bud_unit]
    exact B.leaf_above ..)

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
