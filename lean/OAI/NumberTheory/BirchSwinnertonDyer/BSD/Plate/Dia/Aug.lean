module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramBasic
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Integral augmentations

`Dia.bare` forgets all object/arrow data leaving a complex of free abelian groups.
We still view this as a diagram, now on the terminal category.
`D.Coda n` is then a degree-n arrow to the one-object singleton, i.e. cocycle
(an augmentation for n=0); `D.Intro n` goes the other way, a cycle in degree −n.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

open CategoryTheory
open scoped Classical

variable {C C' : Type*} [Category* C] [Category* C']
variable {D E : Dia C} {k : ℤ}

/-- Singleton on the terminal category. -/
abbrev click : Dia (Discrete Unit) :=
  of (Discrete.mk ())

/-- Underlying bare complex, forgetting all object/arrow labels.
Applying a functor first gives the same result definitionally. -/
@[instance_reducible] def bare (D : Dia C) : Dia (Discrete Unit) :=
  D.map ((Functor.const C).obj (Discrete.mk ()))

/-- Underlying chain map. -/
@[instance_reducible] def Hom.bare (f : D.Hom E k) : D.bare.Hom E.bare k :=
  f.map ((Functor.const C).obj (Discrete.mk ()))

/-- Integral cocycle of degree k on the underlying bare complex.
An augmentation for k=0. -/
abbrev Coda (D : Dia C) (k : ℤ) := D.bare.Hom click k

/-- Integral cycle in degree −k. -/
abbrev Intro (D : Dia C) (k : ℤ) := click.Hom D.bare k

namespace Coda

variable (a : D.Coda k)

@[instance_reducible] def tag (F : C ⥤ C') : (D.map F).Coda k := a

def val (i : D.I) : ℤ := (a.mat i).run (fun _ => 1)

lemma deg_val (i : D.I) (h : a.val i ≠ 0) : D.deg i = k := by
  by_contra ne
  exact h ((a.deg i).run_zero (fun _ hi =>
    False.elim (ne (hi.trans (zero_add k)))))

lemma closed_val (i : D.I) :
    (D.δ i).run (fun e => a.val e.1) = 0 := by
  change ((D.bare.δ ≫ₘ a.mat) i).run (fun _ => (1:ℤ)) = _
  rw [a.closed, show click.δ = 0 from rfl, DMat.seq_zero, smul_zero]
  rfl

private lemma row_unique {A : Type} (w : Word A) (e : A) (he : ∀ b, b = e) :
    w = ((w.run (fun _ => 1) : ℤ) • Word.single e) := by
  induction w using Word.induction_on with
  | single a => rw [Word.run_single, he a, one_smul]
  | zero => simp
  | add x y ih kh => rw [Word.run_add, add_smul, ← ih, ← kh]
  | neg x ih => rw [Word.run_neg, neg_smul, ← ih]

lemma mat_apply (i : D.I) :
    a.mat i = a.val i • Word.single ⟨(),𝟙 _⟩ := by
  apply row_unique
  rintro ⟨⟨⟩,u⟩
  congr

lemma ext (a b : D.Coda k) (h : ∀ i, a.val i = b.val i) : a = b := by
  apply Hom.ext
  funext i
  rw [a.mat_apply, b.mat_apply, h]

/-- Explicit cocycle. -/
def ofVal (z : D.I → ℤ) (hg : ∀ i, z i ≠ 0 → D.deg i = k)
    (hd : ∀ i, (D.δ i).run (fun e => z e.1) = 0) : D.Coda k :=
  .quick (fun i => z i • Word.single ⟨(),𝟙 _⟩)
    (fun i => by
      by_cases h : z i = 0
      · dsimp only
        rw [h, zero_smul]; exact .zero
      · exact Word.All.of_forall (fun _ => (hg i h).trans (zero_add k).symm)) <| by
    rw [show click.δ = 0 from rfl, DMat.seq_zero, smul_zero]
    funext i
    refine (row_unique _ ⟨(),𝟙 _⟩ (by rintro ⟨⟨⟩,u⟩; rfl)).trans ?_
    change ((D.δ i).run (fun e => z e.1 • (1:ℤ))) • _ = 0
    simp [hd]

lemma ofVal_val (z : D.I → ℤ) (hg : ∀ i, z i ≠ 0 → D.deg i = k) (hd) (i : D.I) :
    (ofVal z hg hd).val i = z i :=
  mul_one (z i)

/-- Collapse to one vertex, constancy version. -/
@[instance_reducible] def atObj (X : C') :
    (D.map ((Functor.const C).obj X)).Hom (of X) k :=
  a.map ((Functor.const (Discrete Unit)).obj X)

lemma atObj_mat (X : C') (i : D.I) :
    (a.atObj X).mat i = a.val i • Word.single ⟨(),𝟙 _⟩ := by
  change (a.mat i).map _ = _
  rw [a.mat_apply]; rfl

variable {X Y : C'} {F G : C ⥤ C'}

lemma atObj_natural (f : X ⟶ Y) :
    a.atObj X ≫ᵈ ofHom f = (a.atObj Y).pre (D.nat ((Functor.const C).map f)) :=
  naturality a ((Functor.const _).map f)

/-- Collapse to one vertex via a natural transformation. -/
@[instance_reducible] def send (π : F ⟶ (Functor.const C).obj X) :
    (D.map F).Hom (of X) k :=
  (a.atObj X).pre (D.nat π)

lemma send_mat (π : F ⟶ (Functor.const C).obj X) (i : D.I) :
    (a.send π).mat i = a.val i • Word.single ⟨(),π.app (D.X i)⟩ := by
  rw [send, Hom.mat_pre]
  change ((a.atObj X).mat i).map (fun t =>
    (⟨t.1, π.app (D.X i) ≫ t.2⟩ : Σ j, F.obj (D.X i) ⟶ (of X).X j)) = _
  rw [a.atObj_mat, Word.map_zsmul, Word.map_single]
  erw [Category.comp_id]

lemma send_comp (η : F ⟶ G) (π : G ⟶ (Functor.const C).obj X) :
    a.send (η ≫ π) = (a.send π).pre (D.nat η) := by
  apply Hom.ext
  simp only [send, nat_comp, Hom.mat_pre, Hom.mat_post, DMat.seq_assoc]

lemma send_post (π : F ⟶ (Functor.const C).obj X) (f : X ⟶ Y) :
    a.send π ≫ᵈ ofHom f = a.send (π ≫ (Functor.const C).map f) := by
  rw [send_comp, send, send, ← atObj_natural]
  apply Hom.ext
  simp

@[instance_reducible] def fetch (f : E ⟶ᵈ D) : E.Coda k :=
  a.pre f.bare

lemma fetch_val (f : E ⟶ᵈ D) (i : E.I) :
    (a.fetch f).val i = (f.mat i).run (fun e => a.val e.1) := rfl

lemma fetch_atObj (f : E ⟶ᵈ D) (X : C') :
    (a.fetch f).atObj X = (a.atObj X).pre (f.map ((Functor.const C).obj X)) :=
  Hom.ext (DMat.map_seq ..)

lemma fetch_send (f : E ⟶ᵈ D) (π : F ⟶ (Functor.const C).obj X) :
    (a.fetch f).send π = (a.send π).pre (f.map F) := by
  rw [send, fetch_atObj, send]
  apply Hom.ext
  simp only [Hom.mat_pre, ← DMat.seq_assoc]
  rw [← Hom.mat_post, ← naturality₀ f π, Hom.mat_post]

end Coda

namespace Intro

variable (z : D.Intro k)

@[instance_reducible] def tag (F : C ⥤ C') : (D.map F).Intro k := z

/-- Underlying integral combination of vertices. -/
def word : Word D.I :=
  (z.mat ()).map Sigma.fst

lemma mat_apply :
    z.mat () = z.word.map (fun i => ⟨i,𝟙 _⟩) := rfl

lemma word_deg : z.word.All (fun i => D.deg i = -k) :=
  (z.deg ()).map fun _ h => (eq_neg_of_add_eq_zero_left h.symm)

lemma word_closed : z.word.bind (fun i => (D.δ i).map Sigma.fst) = 0 := by
  change ((z.mat ≫ₘ D.bare.δ) ()).map Sigma.fst = _
  rw [z.closed', show click.δ = 0 from rfl, DMat.zero_seq, smul_zero]
  rfl

lemma ext (z z' : D.Intro k) (h : z.word = z'.word) : z = z' := by
  apply Hom.ext
  funext i
  rcases i with ⟨⟩
  rw [z.mat_apply, z'.mat_apply, h]

/-- Constructor from a cycle. -/
@[instance_reducible] def ofWord (w : Word D.I) (h : w.All (fun i => D.deg i = -k))
    (hd : w.bind (fun i => (D.δ i).map Sigma.fst) = 0) : D.Intro k :=
  .quick (fun _ => w.map (fun i => ⟨i,𝟙 _⟩))
    (fun _ => h.map fun i hi => show 0 = D.deg i + k by simp [hi]) (by
      rw [show click.δ = 0 from rfl, DMat.zero_seq]
      funext i
      change 0 = sg k • ((w.bind (fun j => (D.δ j).map Sigma.fst)).map (fun j =>
        (⟨j,𝟙 _⟩ : Σ j, click.X i ⟶ D.bare.X j)))
      rw [hd, Word.map_zero, smul_zero])

lemma ofWord_word (w : Word D.I) (h : w.All (fun i => D.deg i = -k)) (hd) :
    (ofWord w h hd).word = w := rfl

@[instance_reducible] def atObj (X : C') :
    (of X).Hom (D.map ((Functor.const C).obj X)) k :=
  z.map ((Functor.const (Discrete Unit)).obj X)

lemma atObj_mat (X : C') :
    (z.atObj X).mat () = z.word.map (fun i => ⟨i,𝟙 _⟩) := rfl

lemma atObj_natural {X Y : C'} (f : X ⟶ Y) :
    z.atObj X ≫ᵈ D.nat ((Functor.const C).map f) = (z.atObj Y).pre (ofHom f) :=
  naturality z ((Functor.const _).map f)

@[instance_reducible] def push (f : D ⟶ᵈ E) : E.Intro k :=
  z ≫ᵈ f.bare

lemma push_word (f : D ⟶ᵈ E) :
    (z.push f).word = z.word.bind (fun i => (f.mat i).map Sigma.fst) := rfl

lemma push_atObj (f : D ⟶ᵈ E) (X : C') :
    (z.push f).atObj X = z.atObj X ≫ᵈ f.map ((Functor.const C).obj X) :=
  Hom.ext (DMat.map_seq ..)

end Intro

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
