module

public import OAI.NumberTheory.Langlands.HeartDef
public import OAI.NumberTheory.Langlands.Cuts.Trunc

/-!
# The cohomology functor for a cut system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cuts

open CategoryTheory Limits

variable {C : TriCat.{0}} (P : Cuts C) (p : ℝ) {X Y Z : C}

/-- Cohomology object. -/
def H (X : C) : P.heart p :=
  ⟨P.piece p (p+1) X, P.piece_ioc _ _ _⟩

/-- Map on cohomology objects. -/
def Hmap (f : X ⟶ Y) : Mor (P.H p X) (P.H p Y) :=
  .heart (P.pieceMap p (p+1) f)

/-- Cohomology additive functor to the heart. -/
def coh : AF C.ac (P.heart p) where
  obj X := P.H p (C.unpack X)
  map f := P.Hmap p f.untri
  map_aid X := P.pieceMap_id p (p+1) (C.unpack X)
  map_seq f g := P.pieceMap_comp p (p+1) f.untri g.untri
  map_add f g := P.pieceMap_add p (p+1) f.untri g.untri

/-- Projection from the upper truncation. -/
def Hproj (X : C) : P.upper p X ⟶ (P.H p X).1 :=
  P.proj (p+1) _

@[reassoc]
lemma Hproj_nat (f : X ⟶ Y) :
    P.Hproj p X ≫ (P.Hmap p f).unheart = P.upperMap p f ≫ P.Hproj p Y :=
  P.proj_lowerMap (p+1) _

lemma Hproj_ext (h : P.Low (p+1) Y) {f g : (P.H p X).1 ⟶ Y}
    (eq : P.Hproj p X ≫ f = P.Hproj p X ≫ g) : f = g :=
  P.proj_ext _ h eq

lemma Hproj_iso (h : P.Low (p+1) X) : IsIso (P.Hproj p X) :=
  P.proj_iso _ ((P.cut p X).low_A h)

lemma H_zero_low (h : P.Low p X) : aid (P.H p X) = 0 :=
  (P.piece_zero_low (p+1) h).eq_of_src (𝟙 _) 0

lemma H_zero_high (h : P.High (p+1) X) : aid (P.H p X) = 0 :=
  (P.piece_zero_high p h).eq_of_src (𝟙 _) 0

open scoped Ac

@[simp] lemma Hmap_id (X : C) : P.Hmap p (𝟙 X) = aid _ := P.pieceMap_id _ _ X
@[simp] lemma Hmap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.Hmap p (f ≫ g) = P.Hmap p f ≫ₐ P.Hmap p g :=
  P.pieceMap_comp _ _ f g
lemma Hmap_add (f g : X ⟶ Y) : P.Hmap p (f+g) = P.Hmap p f + P.Hmap p g :=
  P.pieceMap_add _ _ f g

@[simp] lemma Hmap_zero : P.Hmap p (0 : X ⟶ Y) = 0 :=
  add_left_cancel ((P.Hmap_add p 0 0).symm.trans (by simp))

/-- Cohomology of a heart object. -/
def Hiso (X : P.heart p) : IsoA X (P.H p X.1) :=
  have := P.inc_iso p X.2.1
  have := P.Hproj_iso p X.2.2
  .heart ((asIso (P.inc p X.1)).symm ≪≫ asIso (P.Hproj p X.1))

@[reassoc]
lemma inc_Hiso (X : P.heart p) :
    P.inc p X.1 ≫ (P.Hiso p X).hom.unheart = P.Hproj p X.1 := by
  have := P.inc_iso p X.2.1
  exact IsIso.hom_inv_id_assoc _ _

lemma Hiso_nat {X Y : P.heart p} (f : Mor X Y) :
    f ≫ₐ (P.Hiso p Y).hom = (P.Hiso p X).hom ≫ₐ P.Hmap p f.unheart := by
  have := P.inc_iso p X.2.1
  apply Mor.unheart_inj
  rw [← cancel_epi (P.inc p X.1), Mor.unheart_seq, Mor.unheart_seq,
    ← P.upperMap_inc_assoc, inc_Hiso, inc_Hiso_assoc, Hproj_nat]

def heartCoh : AI (AF.id _) ((P.heartIncl p).seq (P.coh p)) where
  app := P.Hiso p
  natural := P.Hiso_nat p

end OAI.NumberTheory.Langlands.Cuts
