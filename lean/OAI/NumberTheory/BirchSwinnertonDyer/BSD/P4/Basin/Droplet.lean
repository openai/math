module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Swipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Crystal

/-!
# Marked rim columns on bundled side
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

abbrev haze := mist (Air.lee J)
abbrev wink := flash (Air.lee J)

abbrev wickLamp := (B.haze J).obj B.taper

@[instance_reducible] def wickToMint : B.wickLamp J ⟶ B.mint J :=
  Marking.glossPath B.blank (Air.lee J)

instance : IsIso (B.wickToMint J) :=
  inferInstanceAs (IsIso (Marking.glossPath B.blank (Air.lee J)))

abbrev rimι (s : B.Rim) (q) {a} (h : Support p.S a) :
    (B.wink J).obj ((B.rimSea Y s).Γ q a) ⟶ (B.rimX J y).obj s :=
  (B.rimSea Y s).ι (Air.lee J) q h

instance (s : B.Rim) : Mono ((B.rimI J y).app s) :=
  inferInstanceAs (Mono ((B.rimSea Y s).merBetti (Air.lee J) p.S))

omit [Abelian C] [J.Additive] in
lemma rimB_map {s t : B.Rim} (h : s ≤ t) :
    (B.rimB J y).map (homOfLE h) =
      (B.wink J).map ((B.crag_valid s).ferry (B.crag_valid t) (B.crag_via h) Y).betti := rfl

omit [Abelian C] [J.Additive] in
lemma rimBMap_app (f : Y ⟶ Z) (s) :
    (B.rimBMap J y z f).app s =
      (B.wink J).map ((B.crag_valid s).coeff f).carry.betti := rfl

variable (m : Marking Y) (e : p.Admits m.E) (u : p.Admits Primary.unit)

def dew (s) : B.wickLamp J ⟶ (B.rimX J u).obj s :=
  Marking.whiteMer B.blank (B.crag_valid s) (Air.lee J) p.S

omit [J.Additive] in
lemma dew_eq (s) :
    B.dew J u s =
      (B.wink J).map (B.blank.whiteΓ (B.crag_valid s) 0) ≫ B.rimι J u s 0 Support.zero := rfl

omit [J.Additive] in
@[reassoc] lemma dew_i (s) :
    B.dew J u s ≫ (B.rimI J u).app s =
      (B.wink J).map (B.blank.whiteΓ (B.crag_valid s) 0 ≫ (B.rimSea .unit s).β 0 0) :=
  Marking.whiteMer_betti ..

omit [Abelian C] [J.Additive] in
lemma wink_comp {A D E} {f : A ⟶ D} {g : D ⟶ E} {h}
    (eq : f ≫ g = h) :
    (B.wink J).map f ≫ (B.wink J).map g = (B.wink J).map h := by rw [← Functor.map_comp, eq]

def vapor : B.Shoreline (B.rimX J u) (B.wickLamp J) where
  go := B.dew J u
  across {s t} h := by
    rewrite [← cancel_mono ((B.rimI J u).app t), assoc, NatTrans.naturality,
      dew_i_assoc, dew_i]
    exact B.wink_comp J
      ((assoc ..).trans (B.blank.whiteΓ_beta_ferry (B.crag_valid s) (B.crag_valid t)
        (B.crag_via h) (B.crag_base s) (B.crag_base t) 0 0))

def color : B.Shoreline (B.rimB J e) (B.wickLamp J) where
  go s := (B.wink J).map (m.inkB B.blank (B.crag_valid s))
  across {s t} h :=
    B.wink_comp J (m.inkB_ferry B.blank (B.crag_valid s) (B.crag_valid t) (B.crag_via h)
      (B.crag_base s) (B.crag_base t))

omit [J.Additive] in
lemma color_unit (s) :
    (B.color J m e).go s ≫ (B.rimBMap J e u m.π).app s =
      B.dew J u s ≫ (B.rimI J u).app s := by
  rewrite [dew_i]
  exact B.wink_comp J (m.inkB_pi B.blank (B.crag_valid s) 0)

def smear : B.Shoreline (B.rimN J e) (B.wickLamp J) where
  go s := B.wickToMint J ≫ (B.swipeB J m e).go s
  across h := by rw [assoc, (B.swipeB J m e).across]

lemma smear_go (s) :
    (B.smear J m e).go s = B.wickToMint J ≫ (B.swipeB J m e).go s := rfl

lemma smear_unit (s) :
    (B.smear J m e).go s ≫ (B.rimNMap J e u m.π).app s =
      B.dew J u s ≫ (B.rimJ J u).app s :=
  B.rimπ_ext _ _ fun v => by
    rw [assoc, assoc, rimJ_π, smear_go, assoc, swipeB_unit]
    exact (Marking.whiteMer_local B.blank (B.crag_valid s) (Air.lee J) v p.S).symm

abbrev Trace (s : B.Rim) := m.Contact B.blank (B.crag_valid s)

lemma trace_exists (s) : Nonempty (B.Trace m s) :=
  (m.exists_contact B.blank (B.crag_valid s) (B.crag_base s) ∅ 0).nonempty

variable {m} {s : B.Rim} (t : B.Trace m s)

def drib : B.wickLamp J ⟶ (B.rimX J e).obj s := t.mer (Air.lee J) p.S

omit [J.Additive] in
lemma drib_eq :
    B.drib J e t = (B.haze J).map t.y ≫ B.rimι J e s 0 Support.zero := rfl

omit [J.Additive] in
lemma drib_unit :
    B.drib J e t ≫ (B.rimXMap J e u m.π).app s = B.dew J u s :=
  t.mer_pi (Air.lee J) p.S ((B.coastCoeff e u m.π).app s).mem

lemma drib_sub :
    B.drib J e t ≫ (B.rimI J e).app s - (B.color J m e).go s =
      (B.haze J).map (t.b ≫ (fog B.R).map ((B.crag_valid s).coeff m.ι).carry.betti) :=
  t.mer_sub (Air.lee J) p.S

lemma drib_head (v : p.S) (l) (h : t.Matches v l) :
    B.drib J e t ≫ (B.rimJ J e).app s ≫ B.rimπ J e s v ≫ (B.rimReel J m.E s v).headπ l =
      (B.smear J m e).go s ≫ B.rimπ J e s v ≫ (B.rimReel J m.E s v).headπ l := by
  rw [rimJ_π_assoc, smear_go, assoc, swipeB_π_assoc]
  exact t.mer_head (Air.lee J) v p.S l h

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
