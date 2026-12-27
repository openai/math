module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Bar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Eval

/-!
# Single letter
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

namespace Bar.Reader
open Dia

variable {C C' : Type*} [Category C] [Category C'] [ProdCat C] [ProdCat C']
variable {B X B' X' : C}
variable (S : Reader B X) {T : Reader B' X'}

def stem : S.W 0 ⟶ᵈ of B := ofHom (S.p Ar.empty)

def readOne : S.Z 0 ⟶ᵈ of X := ofHom (S.q (.succ Ar.empty) 0)

lemma f_readOne :
    S.f 0 ≫ᵈ S.readOne = S.stem ≫ᵈ ofHom S.z := by
  exact congrArg ofHom (S.map_q (Ar.η.app Ar.empty) 0)

lemma g_readOne :
    S.u 0 ≫ᵈ S.g 0 ≫ᵈ S.readOne = S.stem ≫ᵈ ofHom S.a := by
  have he : S.e 0 = S.root.id := Hom.map_id ..
  erw [g_def, he, u_zero, Hom.id_post, Hom.id_post]
  exact S.reset.f_readOne

/-- Arrow for a constant. -/
def beacon : S.W 1 ⟶ᵈ of B := S.i 0 ≫ᵈ S.stem

/-- Letter matrix of degree minus one. -/
def letter : DMat (S.W 1).X (of X).X := S.k 0 ≫ₘ S.readOne.mat

lemma deg_letter : S.letter.Deg (S.W 1).deg (of X).deg (-1) :=
  (S.kdeg 0).seq S.readOne.deg

lemma δ_letter :
    (S.W 1).δ ≫ₘ S.letter = (S.beacon ≫ᵈ (ofHom S.z - ofHom S.a)).mat := by
  unfold letter
  have ez : (S.Z 0).δ = 0 := rfl
  rw [← DMat.seq_assoc, δk, ez, DMat.seq_zero, sub_zero, ← Hom.mat_post]
  simp only [beacon, Hom.post_assoc, Hom.sub_post, Hom.post_sub, f_readOne, g_readOne]

/-- The letter is a diagram morphism for loops. -/
@[instance_reducible] def chord (h : S.a = S.z) : (S.W 1).Hom (of X) (-1) where
  mat := S.letter
  deg := S.deg_letter
  closed := by simp [δ_letter, h, show (of X).δ = 0 from rfl]

lemma map_chord (h : S.a = S.z) (F : C ⥤ C') (hF : ProdCat.Preserves F) :
    (S.chord h).map F = (S.map F hF).chord (congrArg F.map h) := by
  apply Hom.ext
  exact DMat.map_seq (S.k 0) S.readOne.mat F

namespace Link
variable {S} (L : S.Link T)

lemma beacon_b :
    S.beacon ≫ᵈ ofHom L.b = L.w 1 ≫ᵈ T.beacon := by
  unfold beacon
  erw [Hom.post_assoc, ← Hom.post_assoc (L.w _), ← L.i_w, Hom.post_assoc]
  exact congrArg (fun f => S.i 0 ≫ᵈ ofHom f) (L.nat_p Ar.empty).symm

lemma k_zz (d : ℕ) :
    S.k d ≫ₘ (L.zz d).mat = (L.w (d+1)).mat ≫ₘ T.k d :=
  DMat.naturality (spans d).step.k L.nat

lemma letter_x :
    S.letter ≫ₘ (ofHom L.x).mat = (L.w 1).mat ≫ₘ T.letter := by
  have : S.readOne ≫ᵈ ofHom L.x = L.zz 0 ≫ᵈ T.readOne :=
    congrArg ofHom (L.nat_q (.succ Ar.empty) 0).symm
  rw [letter, DMat.seq_assoc, ← Hom.mat_post, this, Hom.mat_post,
    ← DMat.seq_assoc, L.k_zz, DMat.seq_assoc, letter]

end Link

variable (A : Theory C)

/-- Cochain primitive of the endpoint difference. -/
def fillLetter (c : A.obj X) : (S.W 1).eval A :=
  (S.W 1).pull (of X) A S.letter c

lemma d_fillLetter (c : A.obj X) (hc : (A.obj X).Cycle c) :
    ((S.W 1).eval A).d (S.fillLetter A c) =
      S.beacon.eval A (A.pull S.z c - A.pull S.a c) := by
  have h : ((of X).eval A).d c = 0 := hc
  rw [fillLetter, d_pull _ _ _ S.deg_letter, δ_letter, show (of X).δ = 0 from rfl,
    DMat.seq_zero, smul_zero, sub_zero, h, map_zero, tw_zero, zero_add,
    ← Hom.eval_apply, Hom.eval_post, Hom.eval_sub]
  rfl

variable {S}

lemma Link.fillLetter (L : S.Link T) (c : A.obj X') :
    (L.w 1).eval A (T.fillLetter A c) = S.fillLetter A (A.pull L.x c) := by
  rw [Reader.fillLetter, Hom.eval_apply, ← pull_seq, ← L.letter_x, pull_seq]
  rfl

lemma Link.beacon (L : S.Link T) (c : A.obj B') :
    (L.w 1).eval A (T.beacon.eval A c) = S.beacon.eval A (A.pull L.b c) := by
  have := congrArg (fun f => f.eval A c) L.beacon_b
  erw [Hom.eval_post, Hom.eval_post (L.w 1) T.beacon] at this
  exact this.symm

end Bar.Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
