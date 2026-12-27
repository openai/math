module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Billboard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Frame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category


/-! # Exactness on the arithmetic residue cochains -/

namespace BSD.P4.Basin.Patina

open Wide Headers Rec Rect Shore SharedCat

variable {B : Basin} {C : Type*} [Category.{1} C] [Abelian C]
  {J : Air B.R ⥤ C} [J.Additive] {p : Site} {g : ∀ Y, B.Song Y}
  (z : B.Patina J p g) {X Y Z : Primary}

@[instance_reducible]
def receiver (a : p.Admits X) (i) :
    Receiver (B := B) (Billed.eval i ⋙ glaze (Air.lee J)) X ((z.screen a).Z.X i) where
  ι s := (z.screen a).u s i
  comm h := (z.screen a).slide h i
  ext _ _ e := (z.screen a).ext e
  desc _ h := (z.screen a).universal i _ (fun _ _ e => h e)

variable {f : X ⟶ Y}

lemma map_splits {h : Y ⟶ Z} (ses : Coeff.Designated f.hom h.hom)
    (a : p.Admits X) (b : p.Admits Y) (c : p.Admits Z) (i) :
    Splits ((z.map a b f).f i) ((z.map b c h).f i) :=
  (z.receiver a i).splits (z.receiver b i) (z.receiver c i) ses _ _
    (fun s => z.u_map a b f s i) (fun s => z.u_map b c h s i)

lemma isIso_map {h : Y ⟶ Primary.unit} (ses : Coeff.Designated f.hom h.hom)
    (a : p.Admits X) (b : p.Admits Y) (i) : IsIso ((z.map a b f).f i) :=
  (z.receiver a i).isIso (z.receiver b i) ses _ (fun s => z.u_map a b f s i)

end BSD.P4.Basin.Patina

end OAI.NumberTheory.BirchSwinnertonDyer
