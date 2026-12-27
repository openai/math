module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Sketch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Hom.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chern

/-!
Weaving insertions and augmentations for product evaluation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate.Dia

universe u v u' v'

variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {D : Dia C} {E : Dia J} {d e : ℤ}

@[instance_reducible]
def Ink.skew (w : E.Ink e) (D : Dia C) :
    D.Hom ((D.box E).map (CategoryTheory.Prod.fst C J)) (-e) :=
  ((w.boxLeft D).pre (D.boxOf (Discrete.mk ())).inv).map (CategoryTheory.Prod.fst C _)

@[instance_reducible]
def Ends.shear (b : D.Ends) (E : Dia J) :
    (D.box E).map (CategoryTheory.Prod.snd C J) ⟶ᵈ E :=
  ((b.boxRight E) ≫ᵈ (ofBox (Discrete.mk ()) E).hom).map (CategoryTheory.Prod.snd _ J)

variable (z : D.Ink d) (w : E.Ink e) (b : D.Ends) (c : E.Ends)

-- Matrix formulas after forgetting labels

theorem Ink.skew_mat (i : D.I) :
    (w.skew D).bare.mat i = sg (e * D.deg i) •
      w.word.map (fun j => ⟨(i,j),𝟙 _⟩) := by
  rw [skew,Hom.bare,Hom.mat_map,DMat.map_apply,Hom.mat_map,DMat.map_apply,Hom.mat_pre,
    DMat.seq_apply,boxOf_inv,Word.single_bind,Hom.mat_boxLeft,DMat.box_id_left,neg_mul,sg_neg]
  rfl

theorem Ends.shear_mat (i : D.I) (j : E.I) :
    (b.shear E).bare.mat (i,j) = b.val i • Word.single ⟨j,𝟙 _⟩ := by
  rw [shear,Hom.bare,Hom.mat_map,DMat.map_apply,Hom.mat_map,DMat.map_apply,Hom.mat_post,
    DMat.seq_apply,Hom.mat_boxRight,DMat.box_id_right,b.mat_apply]
  rfl

theorem Ink.weave_eq :
    z.weave w = (z.seq (w.skew D).bare).rez _ (neg_add ..).symm := by
  apply Intro.ext
  rw [word_weave]
  change _ = z.word.bind (fun i => ((w.skew D).bare.mat i).map Sigma.fst)
  rw [← Word.bind_zsmul]
  apply z.degree.bind_congr
  intro i hi
  rw [skew_mat,show D.deg i = d from hi]; rfl

theorem Ends.weave_eq :
    b.weave c = (b.shear E).bare ≫ᵈ c := by
  apply Coda.ext
  rintro ⟨i,j⟩
  rw [val_weave]
  change _ = ((b.shear E).bare.mat (i,j)).run (fun a => c.val a.1)
  rw [shear_mat]; rfl

theorem Ink.skew_shear :
    (w.skew D).bare ≫ᵈ (b.shear E).bare = w.pre b := by
  apply Hom.ext
  funext i
  rw [Hom.mat_post,DMat.seq_apply,skew_mat,Hom.mat_pre,DMat.seq_apply,b.mat_apply,
    Word.zsmul_bind,Word.bind_map]
  simp_rw [Ends.shear_mat,Word.map_zsmul,Word.bind_zsmul]
  by_cases h : b.val i = 0
  · simp [h]
  rw [b.deg_val i h,mul_zero,sg_zero,one_smul]
  rfl

variable (S : QP ℚ)

section
variable {A B K : Dia C}

abbrev Hom.pin (f : A.Hom B d) (S : QP ℚ) : M (A.here S) (B.here S) :=
  (f.here S).m

namespace Hom

theorem pure_pin (f : A.Hom B d) : (f.pin S).Pure d 0 :=
  (f.here S).pure_m

theorem pin_rez (f : A.Hom B d) (h : d = e) :
    (f.rez _ h).pin S = f.pin S := by cases h; rfl

theorem pin_seq (f : A.Hom B d) (g : B.Hom K e) :
    (f.seq g).pin S = f.pin S ≫ᵐ g.pin S := by
  rw [pin,here,map_seq,m_seq]

theorem pin_post (f : A.Hom B d) (g : B ⟶ᵈ K) :
    (f ≫ᵈ g).pin S = f.pin S ≫ᵐ g.pin S := by
  rw [pin,here,map_post,m_post]

theorem pin_pre (f : A ⟶ᵈ B) (g : B.Hom K e) :
    (g.pre f).pin S = f.pin S ≫ᵐ g.pin S := by
  rw [pin,here,map_pre,m_pre]

theorem pin_add (f g : A.Hom B d) :
    (f+g).pin S = f.pin S + g.pin S := by
  rw [pin,here,map_add,m_add]

theorem over_pin (f : A.Hom B d) :
    (A.land (𝟙 ((Functor.const C).obj S))).OverM (B.land (𝟙 _)) (f.pin S) :=
  (land_map _ _).m

end Hom
end

theorem Ink.pin_weave :
    (z.weave w).pin S = z.pin S ≫ᵐ (w.skew D).pin S := by
  rw [weave_eq,Hom.pin_rez,Hom.pin_seq]; rfl

theorem Ends.pin_weave :
    (b.weave c).pin S = (b.shear E).pin S ≫ᵐ c.pin S := by
  rw [weave_eq,Hom.pin_post]; rfl

theorem Ink.pin_interchange :
    (w.skew D).pin S ≫ᵐ (b.shear E).pin S = b.pin S ≫ᵐ w.pin S := by
  have h := congrArg (fun a => a.pin S) (skew_shear w b)
  rwa [Hom.pin_post,Hom.pin_pre] at h

variable {S} {T : QP ℚ}

theorem Intro.pin_natural (y : D.Intro d) (f : S ⟶ T) :
    y.pin S ≫ᵐ D.mStep ((Functor.const C).map f) = M.of f ≫ᵐ y.pin T := by
  have h := congrArg Hom.m (y.atObj_natural f)
  rwa [Hom.m_post,Hom.m_pre] at h

theorem Coda.pin_top (a : D.Coda d) (S : QP ℚ) :
    a.pin S ≫ᵐ M.top S = a.outro ((Functor.const C).obj S) := by
  have h := a.send_top (𝟙 ((Functor.const C).obj S))
  rwa [send,nat_id,Hom.pre_id] at h

theorem Ink.pin_fades (h : z.Fades) (S : QP ℚ) : z.pin S = 0 := by
  obtain ⟨v,p,t⟩ := h
  apply Hom.m_null (z.atObj S) (fun _ => sg (-d) • v.map (fun i => ⟨i,𝟙 _⟩))
  · intro a
    apply Word.All.zsmul
    apply p.map
    intro i hi
    change D.deg i = _ at hi
    change 0 = D.deg i + _
    omega
  rw [δ_of,DMat.zero_seq,zero_add]
  funext ⟨⟩
  rw [Intro.atObj_mat,← t]
  change _ = sg (-d) • sg (-d) •
      (D.eraseWord v).map (fun i => (⟨i,𝟙 _⟩ : Σ i, (of S).X () ⟶ (D.here S).X i))
  rw [smul_smul,sg_mul_self,one_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
