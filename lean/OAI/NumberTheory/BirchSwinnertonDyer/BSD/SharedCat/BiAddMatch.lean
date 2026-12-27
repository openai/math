module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Tracking biadditive comparisons

A basic predicate `Tracks` that a morphism is carried to a morphism
along specified isomorphisms.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Category

variable {A A' : Type*} [Category* A] [Category* A']
  {P : A ⥤ A'} {a b c : A} {x y z : A'}

/-- `f` maps under P to `f'`, comparing source and target via
`u : x ≅ P.obj a`, `v : y ≅ P.obj b`. -/
def Tracks (u : x ≅ P.obj a) (v : y ≅ P.obj b) (f : a ⟶ b) (f' : x ⟶ y) : Prop :=
  f' ≫ v.hom = u.hom ≫ P.map f

namespace Tracks

variable {u : x ≅ P.obj a} {v : y ≅ P.obj b} {w : z ≅ P.obj c}
  {f : a ⟶ b} {f' : x ⟶ y}

@[reassoc]
lemma square (h : Tracks u v f f') :
    f' ≫ v.hom = u.hom ≫ P.map f := h

lemma id (u : x ≅ P.obj a) : Tracks u u (𝟙 _) (𝟙 _) := by simp [Tracks]

lemma comp {g : b ⟶ c} {g' : y ⟶ z} (hf : Tracks u v f f') (hg : Tracks v w g g') :
    Tracks u w (f ≫ g) (f' ≫ g') := by
  unfold Tracks
  rw [assoc, hg.square, hf.square_assoc, P.map_comp]

lemma eq {g : a ⟶ b} {g' : x ⟶ y}
    (hf : Tracks u v f f') (hg : Tracks u v g g') (h : f = g) :
    f' = g' := by
  rw [← cancel_mono v.hom, hf.square, hg.square, h]

lemma reflect [P.Faithful] {g : a ⟶ b} {g' : x ⟶ y}
    (hf : Tracks u v f f') (hg : Tracks u v g g') (h : f' = g') :
    f = g := by
  apply P.map_injective
  rw [← cancel_epi u.hom, ← hf.square, ← hg.square, h]

variable (u v)

/-- Arrow tracked. -/
def out (f : a ⟶ b) : x ⟶ y := u.hom ≫ P.map f ≫ v.inv

lemma out_tracks (f : a ⟶ b) : Tracks u v f (out u v f) := by simp [Tracks, out]

noncomputable def back [P.Full] (f' : x ⟶ y) : a ⟶ b :=
  P.preimage (u.inv ≫ f' ≫ v.hom)

lemma back_tracks [P.Full] (f' : x ⟶ y) : Tracks u v (back u v f') f' := by
  simp [Tracks, back]

variable [Limits.HasZeroMorphisms A] [Limits.HasZeroMorphisms A']
  [P.PreservesZeroMorphisms]

lemma zero : Tracks u v 0 0 := by simp [Tracks]

end Tracks

namespace BiAdd.Compare

variable {B B' D D' : Type*} [Category* B] [Category* B'] [Category* D] [Category* D']
  [Preadditive A] [Preadditive A'] [Preadditive B] [Preadditive B']
  [Preadditive D] [Preadditive D']
  {Q : B ⥤ B'} {R : D ⥤ D'} {F : BiAdd B A D} {F' : BiAdd B' A' D'}
  (e : Compare F F' Q P R)
  {i j : B} {m n : B'}

/-- Juxtapose two identifications. -/
def pair (u : m ≅ Q.obj i) (v : x ≅ P.obj a) :
    F'.obj m x ≅ R.obj (F.obj i a) :=
  F'.iso u v ≪≫ e.app i a

lemma tracks
    {u : m ≅ Q.obj i} {u' : n ≅ Q.obj j} {v : x ≅ P.obj a} {v' : y ≅ P.obj b}
    {f : i ⟶ j} {f' : m ⟶ n} {g : a ⟶ b} {g' : x ⟶ y}
    (hf : Tracks u u' f f') (hg : Tracks v v' g g') :
    Tracks (e.pair u v) (e.pair u' v') (F.map f g) (F'.map f' g') := by
  simp only [Tracks, pair, Iso.trans_hom, iso_hom]
  rw [comp_map_assoc, hf.square, hg.square, F'.map_comp, assoc, e.naturality, assoc]

variable {C C' E E' J J' : Type*} [Category* C] [Category* C'] [Category* E] [Category* E']
  [Category* J] [Category* J'] [Preadditive C] [Preadditive C']
  [Preadditive E] [Preadditive E'] [Preadditive J] [Preadditive J']
  {T : C ⥤ C'} {S : E ⥤ E'} {U : J ⥤ J'}
  {G : BiAdd A C E} {G' : BiAdd A' C' E'} {H : BiAdd D C J} {H' : BiAdd D' C' J'}
  {K : BiAdd B E J} {K' : BiAdd B' E' J'}

/-- Compatibility of biadditive comparisons with associativity. -/
def Coherent (eG : G.Compare G' P T S) (eH : H.Compare H' R T U)
    (eK : K.Compare K' Q S U) (σ : F.Assoc G H K) (σ' : F'.Assoc G' H' K') : Prop :=
  ∀ i a p, (σ'.app _ _ _).hom ≫ K'.map (𝟙 _) (eG.app a p).hom ≫
      (eK.app i (G.obj a p)).hom =
    H'.map (e.app i a).hom (𝟙 _) ≫ (eH.app (F.obj i a) p).hom ≫ U.map (σ.app i a p).hom

variable {e} {eG : G.Compare G' P T S} {eH : H.Compare H' R T U}
  {eK : K.Compare K' Q S U} {σ : F.Assoc G H K} {σ' : F'.Assoc G' H' K'}
  {p : C} {q : C'}

lemma Coherent.tracks (h : e.Coherent eG eH eK σ σ')
    (u : m ≅ Q.obj i) (v : x ≅ P.obj a) (w : q ≅ T.obj p) :
    Tracks (eH.pair (e.pair u v) w) (eK.pair u (eG.pair v w))
      (σ.app i a p).hom (σ'.app m x q).hom := by
  simp only [Tracks, pair, Iso.trans_hom, iso_hom]
  conv_lhs =>
    rw [← comp_id u.hom, K'.map_comp, assoc, ← σ'.naturality_assoc, h]
  rw [comp_map_assoc, comp_id]
  simp only [assoc]

end BiAdd.Compare

namespace Tracks

noncomputable section
open HomologicalComplex

variable [Preadditive A] [Preadditive A'] [P.Additive]
  {X Y : CochainComplex A ℤ} {X' Y' : CochainComplex A' ℤ}

/-- Compare complexes after mapping. -/
abbrev Replace (P : A ⥤ A') [P.Additive] (X : CochainComplex A ℤ) (X' : CochainComplex A' ℤ) :=
  X' ≅ (P.mapHomologicalComplex _).obj X

namespace Replace

def term (u : Replace P X X') (i : ℤ) : X'.X i ≅ P.obj (X.X i) :=
  (eval _ _ i).mapIso u

lemma tracks_d (u : Replace P X X') (i j) :
    Tracks (u.term i) (u.term j) (X.d i j) (X'.d i j) :=
  (u.hom.comm i j).symm

def ofTerm (u : ∀ i, X'.X i ≅ P.obj (X.X i))
    (h : ∀ i, Tracks (u i) (u (i+1)) (X.d i (i+1)) (X'.d i (i+1))) :
    Replace P X X' :=
  HomologicalComplex.Hom.isoOfComponents u (by rintro i _ rfl; exact (h i).square.symm)

end Replace

variable {u : Replace P X X'} {v : Replace P Y Y'}
  {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

lemma of_term (h : ∀ i, Tracks (u.term i) (v.term i) (f.f i) (f'.f i)) :
    Tracks u v f f' := by
  unfold Tracks
  ext i
  exact h i

lemma term (h : Tracks u v f f') (i) :
    Tracks (u.term i) (v.term i) (f.f i) (f'.f i) :=
  congrArg (fun (k : X' ⟶ (P.mapHomologicalComplex _).obj Y) => k.f i) h.square

lemma send_homotopy (hf : Tracks u v f f') (hg : Tracks u v g g')
    (h : Nonempty (Homotopy f g)) : Nonempty (Homotopy f' g') := by
  obtain ⟨h⟩ := h
  have k := ((P.mapHomotopy h).compLeft u.hom).compRight v.inv
  rw [← hf.square, ← hg.square] at k
  simpa using Nonempty.intro k

lemma reflect_homotopy [P.Full] [P.Faithful]
    (hf : Tracks u v f f') (hg : Tracks u v g g')
    (h : Nonempty (Homotopy f' g')) : Nonempty (Homotopy f g) := by
  obtain ⟨h⟩ := h
  have k := (h.compRight v.hom).compLeft u.inv
  rw [hf.square, hg.square, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at k
  exact ⟨P.preimageHomotopy k⟩

end
end Tracks
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
