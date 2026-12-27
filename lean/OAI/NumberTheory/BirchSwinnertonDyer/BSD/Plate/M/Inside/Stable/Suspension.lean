module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.LandAssoc

/-!
# Suspensions

Suspensions are objects related to the unit by a graded iso
of diagrams. These will give our shift lines (pads of weight zero).

A suspension tensor factor can be stripped from the left.
We check the coherence needed for embedding raw arrows of arbitrary
degree into the stable calculus. For equalities among composites
of graded arrows, we work with the underlying matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

variable {X Y Z S T U : Obj} {i j k : ℤ}

lemma mat_eq_right {f : X.Hom Y i} {g : X.Hom Y j} (e : f.mat = g.mat) (Z) :
    (f.tensorRight Z).mat = (g.tensorRight Z).mat := by simp [e]

/-- Graded isomorphism. -/
structure Jump (X Y : Obj) (i : ℤ) where
  up : X.Hom Y i
  down : Y.Hom X (-i)
  ud : up.mat ≫ₘ down.mat = DMat.id _
  du : down.mat ≫ₘ up.mat = DMat.id _

namespace Jump

variable (s : Jump X Y i)

lemma right_cancel {P : Type} {p : P → QP ℚ} {a b : DMat p X.X}
    (e : a ≫ₘ s.up.mat = b ≫ₘ s.up.mat) : a = b := by
  simpa [DMat.seq_assoc,s.ud] using congrArg (· ≫ₘ s.down.mat) e

def thenJump (t : Jump Y Z j) (h : i+j=k) : Jump X Z k where
  up := (s.up.seq t.up).rez k h
  down := (t.down.seq s.down).rez _ (by omega)
  ud := by
    simp only [Dia.Hom.mat_rez, Dia.Hom.mat_seq]
    rw [DMat.seq_assoc,← DMat.seq_assoc t.up.mat,t.ud,DMat.id_seq,s.ud]
  du := by
    simp only [Dia.Hom.mat_rez, Dia.Hom.mat_seq]
    rw [DMat.seq_assoc,← DMat.seq_assoc s.down.mat,s.du,DMat.id_seq,t.du]

def right (Z : Obj) : Jump (X ⊗ Z) (Y ⊗ Z) i where
  up := s.up.tensorRight Z
  down := s.down.tensorRight Z

  ud := by
    rw [← Dia.Hom.mat_seq,← Dia.Hom.seq_tensorRight,
      mat_eq_right (g := X.id) s.ud,Dia.Hom.tensorRight_id]
    rfl
  du := by
    rw [← Dia.Hom.mat_seq,← Dia.Hom.seq_tensorRight,
      mat_eq_right (g := Y.id) s.du,Dia.Hom.tensorRight_id]
    rfl

def ofIso (e : X.Iso Y) : Jump X Y 0 where
  up := e.hom
  down := e.inv
  ud := congrArg Dia.Hom.mat e.hom_inv
  du := congrArg Dia.Hom.mat e.inv_hom

lemma bij : Bijective (Raw.b s.up) := by
  have a : ((s.up.seq s.down).rez 0 (by omega)) = X.id := Dia.Hom.ext s.ud
  have b : ((s.down.seq s.up).rez 0 (by omega)) = Y.id := Dia.Hom.ext s.du
  refine ⟨LeftInverse.injective (g := Raw.b s.down) (fun y => ?_),
    fun x => ⟨Raw.b s.down x,?_⟩⟩
  · simpa using DFunLike.congr_fun (congrArg Raw.b b) y
  · simpa using DFunLike.congr_fun (congrArg Raw.b a) x

lemma natural_right {t : Jump S T j} {a : X.Hom S k} {l} {b : Y.Hom T l}
    (e : a.mat ≫ₘ t.up.mat = s.up.mat ≫ₘ b.mat) (Z) :
    (a.tensorRight Z).mat ≫ₘ (t.right Z).up.mat =
    (s.right Z).up.mat ≫ₘ (b.tensorRight Z).mat := by
  have := mat_eq_right (f := a.seq t.up) (g := s.up.seq b) e Z
  rw [Dia.Hom.seq_tensorRight,Dia.Hom.seq_tensorRight] at this
  exact this

end Jump

abbrev Suspension (S : Obj) (i : ℤ) := Jump S (𝟙_ Obj) i

namespace Suspension

def unit : Suspension (𝟙_ Obj) 0 := Jump.ofIso (Dia.Iso.refl _)

def shift (i : ℤ) : Suspension ((𝟙_ Obj).raise i) i where
  up := (𝟙_ Obj).up i
  down := (𝟙_ Obj).down i
  ud := congrArg Dia.Hom.mat ((𝟙_ Obj).up_down i)
  du := congrArg Dia.Hom.mat ((𝟙_ Obj).down_up i)

variable (s : Suspension S i)

def π (X : Obj) : Jump (S ⊗ X) X i :=
  (s.right X).thenJump (Jump.ofIso (Dia.leftUnitor term X)) (add_zero _)

lemma π_eq (X : Obj) :
    (s.π X).up = s.up.tensorRight X ≫ᵈ (Dia.leftUnitor term X).hom := rfl

def oneMap : Coat 0 ⇒ᶜ H (𝟙_ Obj) :=
  ⟨LinearMap.toSpanSingleton ℚ _ one,
    ((QP.trivial ℚ).cordBQOne.hom).comp (Cord.over_twist_zero _)⟩

lemma oneMap_one : oneMap (1 : ℚ) = one := one_smul ℚ _

def line : Line S i 0 where
  thread := Raw.b s.up ⊚ oneMap
  bij := s.bij.comp QP.trivial_bqOne
  degree := by
    rw [CM.comp_apply,oneMap_one,Raw.b_apply]
    simpa only [zero_add] using s.up.BQ.ofDeg one_grade

lemma gen_line : s.line.gen = Raw.b s.up one :=
  congrArg (Raw.b s.up) oneMap_one

lemma gen_unit : unit.line.gen = one := by
  rw [gen_line,show unit.up = (𝟙_ Obj).id from rfl,Raw.b_id,CM.id_apply]

lemma b_π (X : Obj) (x) :
    Raw.b (s.π X).up x = pair S X s.line.gen x := by
  rw [π_eq,Raw.b_post,CM.comp_apply,← see_put (Dia.leftUnitor ..).hom,put_lu]
  erw [see_lu,Raw.b_right,gen_line]
  exact CM.right_cross ..

def tensor (t : Suspension T j) : Suspension (S ⊗ T) (i+j) :=
  (s.π T).thenJump t rfl

lemma gen_tensor (t : Suspension T j) :
    (s.tensor t).line.gen = pair S T s.line.gen t.line.gen := by
  rw [gen_line,show (s.tensor t).up = (s.π T).up.seq t.up from rfl,
    Raw.b_seq, CM.comp_apply,b_π,gen_line t]

lemma natural (f : X ⟶ᵈ Y) :
    (f.tensorLeft S).mat ≫ₘ (s.π Y).up.mat = (s.π X).up.mat ≫ₘ f.mat := by
  have e : (f.tensorLeft S).mat ≫ₘ (s.up.tensorRight Y).mat =
      (s.up.tensorRight X).mat ≫ₘ (f.tensorLeft (𝟙_ Obj)).mat := by
    rw [← Dia.Hom.mat_seq _ (f.tensorLeft _),Dia.Hom.tensorRight_seq_tensorLeft]
    simpa using congrArg Dia.Hom.mat (Dia.Hom.tensorLeft_seq_tensorRight s.up f)
  rw [π_eq,π_eq, Dia.Hom.mat_post,Dia.Hom.mat_post,
    ← DMat.seq_assoc,e,DMat.seq_assoc,DMat.seq_assoc,
    ← Dia.Hom.mat_post (f.tensorLeft _)]
  erw [Dia.leftUnitor_natural, Dia.Hom.mat_post]

lemma assoc (X Y : Obj) :
    (Dia.associator S X Y).hom.mat ≫ₘ (s.π (X ⊗ Y)).up.mat =
     ((s.π X).up.tensorRight Y).mat := by
  have e : (Dia.associator S X Y).hom.mat ≫ₘ (s.up.tensorRight (X ⊗ Y)).mat =
      ((s.up.tensorRight X).tensorRight Y).mat ≫ₘ
       (Dia.associator (𝟙_ Obj) X Y).hom.mat := by
    have := DMat.tensor_assocMat (𝟙_ Obj).deg X.deg 0 0 s.up.mat (DMat.id X.X) (DMat.id Y.X)
    rw [DMat.tensor_id] at this
    exact this.symm
  rw [π_eq,π_eq,Dia.Hom.post_tensorRight,Dia.Hom.mat_post,Dia.Hom.mat_post,
    ← DMat.seq_assoc,e,DMat.seq_assoc]
  exact congrArg (_ ≫ₘ ·) (congrArg Dia.Hom.mat (Dia.Land.assoc_pr₂ (QP.trivial ℚ) X Y))

lemma π_tensor (t : Suspension T j) (X : Obj) :
    ((s.tensor t).π X).up.mat =
    (Dia.associator S T X).hom.mat ≫ₘ (s.π (T ⊗ X)).up.mat ≫ₘ (t.π X).up.mat := by
  rw [← DMat.seq_assoc,assoc,π_eq, t.π_eq,
    show (s.tensor t).up = (s.π T).up.seq t.up from rfl,Dia.Hom.seq_tensorRight,
    Dia.Hom.mat_post,Dia.Hom.mat_post,Dia.Hom.mat_seq,DMat.seq_assoc]

end Suspension

namespace Jump

variable (s : Jump S X i) (t : Jump T Y j)

/-- Between objects identified by graded isos, rectify
a graded arrow into one of degree zero. -/
def wrap (h : i+k=j) : X.Hom Y k →+ (S ⟶ᵈ T) :=
  AddMonoidHom.mk' (fun f => ((s.up.seq f).seq t.down).rez 0 (by omega))
    (by intros; apply Dia.Hom.ext; simp)

lemma wrap_mat (h : i+k=j) (f : X.Hom Y k) :
    (s.wrap t h f).mat ≫ₘ t.up.mat = s.up.mat ≫ₘ f.mat := by
  simp [wrap,DMat.seq_assoc,t.du]

lemma wrap_unique (h : i+k=j) (f : X.Hom Y k) (g : S ⟶ᵈ T)
    (e : g.mat ≫ₘ t.up.mat = s.up.mat ≫ₘ f.mat) :
    s.wrap t h f = g :=
  Dia.Hom.ext (t.right_cancel ((s.wrap_mat ..).trans e.symm))

lemma wrap_b (h : i+k=j) (f : X.Hom Y k) :
    Raw.b (s.wrap t h f) ⊚ Raw.b t.up = Raw.b s.up ⊚ Raw.b f := by
  have e : (((s.wrap t h f).seq t.up).rez _ (by omega)) = s.up.seq f :=
    Dia.Hom.ext (s.wrap_mat ..)
  simpa using congrArg Raw.b e

lemma wrap_seq {l m} (u : Jump U Z l)
    (f : X.Hom Y k) (g : Y.Hom Z m) (h : i+k=j) (h' : j+m=l) :
    s.wrap u (by omega : i+(k+m)=l) (f.seq g) =
      s.wrap t h f ≫ᵈ t.wrap u h' g := by
  apply wrap_unique
  rw [Dia.Hom.mat_post,DMat.seq_assoc,wrap_mat,← DMat.seq_assoc,wrap_mat,
    Dia.Hom.mat_seq,DMat.seq_assoc]

end Jump

namespace Suspension

variable (s : Suspension S i) (t : Suspension T j)

/-- Comparison of suspensions of equal degree. -/
def swap (h : i = j) : S ⟶ᵈ T :=
  s.wrap t (by omega : i+0=j) (𝟙_ Obj).id

lemma swap_gen (h : i = j) :
    see (put (s.swap t h)) t.line.gen = s.line.gen := by
  rw [gen_line,gen_line,see_put,← CM.comp_apply,swap,Jump.wrap_b,Raw.b_id,CM.comp_id]

include s t in
lemma rel (h : i = j) : Nonempty (S ≅ T) := by
  have := see_iso (s.line.see_bij_of_gen t.line _ (s.swap_gen t h))
  exact ⟨asIso (put (s.swap t h))⟩

lemma swap_π (h : i = j) (X : Obj) :
    ((s.swap t h).tensorRight X).mat ≫ₘ (t.π X).up.mat = (s.π X).up.mat := by
  have e : (s.swap t h).mat ≫ₘ t.up.mat = s.up.mat := by
    rw [swap,Jump.wrap_mat]; simp
  rw [π_eq,π_eq,Dia.Hom.mat_post, Dia.Hom.mat_post, ← DMat.seq_assoc,
      ← Dia.Hom.mat_seq,← Dia.Hom.seq_tensorRight,mat_eq_right (g := s.up) e]
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Suspension
