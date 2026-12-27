module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cells

/-!
# Applying a pair-valued functor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Plate CategoryTheory Dia DMat

namespace Banner

variable {A C : Type*} [Category A] [Category C] {H Q : A ⥤ C} (η : H ⟶ Q)
variable {D E F : Dia A} {k l : ℤ}

abbrev hull (D : Dia A) := (D.nat η).cone
abbrev v (D : Dia A) := (D.nat η).view

def liftM (m : DMat D.X E.X) (k : ℤ) : DMat (hull η D).X (hull η E).X :=
  (v η D).toBiprod.block (v η E).toBiprod (sg k • m.map H) (m.map Q)

lemma inl (m : DMat D.X E.X) (k) :
    (v η D).inl ≫ₘ liftM η m k = sg k • m.map H ≫ₘ (v η E).inl := by simp [liftM]

lemma inr (m : DMat D.X E.X) (k) :
    (v η D).inr ≫ₘ liftM η m k = m.map Q ≫ₘ (v η E).inr := by simp [liftM]

lemma liftM_seq (m : DMat D.X E.X) (n : DMat E.X F.X) (k l) :
    liftM η m k ≫ₘ liftM η n l = liftM η (m ≫ₘ n) (k+l) := by
  apply (v η D).toBiprod.ext
  · rw [after (inl η m k)]
    simp [inl,inl η n l,sg_add,mul_smul]
  · rw [after (inr η m k)]
    simp [inr,inr η n l]

lemma liftM_add (m n : DMat D.X E.X) (k) :
    liftM η m k + liftM η n k = liftM η (m+n) k := by
  apply (v η D).toBiprod.ext <;> simp [inl,inr,smul_add]

lemma liftM_id (D : Dia A) : liftM η (.id D.X) 0 = .id _ := by
  apply (v η D).toBiprod.ext <;> simp [inl,inr]

lemma liftM_zero (D E : Dia A) (k) : liftM η (0 : DMat D.X E.X) k = 0 := by
  apply (v η D).toBiprod.ext <;> simp [inl,inr]

lemma deg {m : DMat D.X E.X} (h : m.Deg D.deg E.deg k) :
    (liftM η m k).Deg (hull η D).deg (hull η E).deg k :=
  (v η D).toBiprod.deg_descend (v η D).fst_deg (v η D).snd_deg
    ((((h.map H).zsmul _).seq (v η E).inl_deg).of_eq (by omega))
    (((h.map Q).seq (v η E).inr_deg).of_eq (by omega))

lemma shift (m : DMat D.X E.X) (k) :
    (hull η D).δ ≫ₘ liftM η m k - sg k • liftM η m k ≫ₘ (hull η E).δ =
      liftM η (D.δ ≫ₘ m - sg k • m ≫ₘ E.δ) (k+1) := by
  apply (v η D).toBiprod.ext
  · rw [seq_sub, after (v η D).inl_δ]
    simp [inl,inr, after (inl η m k), (v η E).inl_δ,
      smul_add, smul_sub]
    rw [after (DMat.naturality m η),DMat.seq_assoc,add_sub_add_right_eq_sub,sub_neg_eq_add]
    rfl
  · rw [seq_sub, after (v η D).inr_δ]
    simp [inr, after (inr η m k),(v η E).inr_δ]
    rfl

def map (f : D.Hom E k) : (hull η D).Hom (hull η E) k :=
  .quick _ (deg η f.deg) (by rw [← sub_eq_zero,shift,f.closed,sub_self,liftM_zero])

lemma seq (f : D.Hom E k) (g : E.Hom F l) :
    (map η f).seq (map η g) = map η (f.seq g) :=
  Hom.ext (liftM_seq ..)

lemma add (f g : D.Hom E k) : map η f + map η g = map η (f+g) :=
  Hom.ext (liftM_add ..)

lemma zero (D E : Dia A) (k) : map η (0 : D.Hom E k) = 0 :=
  Hom.ext (liftM_zero ..)

lemma id (D : Dia A) : map η D.id = (hull η D).id :=
  Hom.ext (liftM_id ..)

lemma rez (f : D.Hom E k) (l) (h : k = l) :
    (map η f).rez l h = map η (f.rez l h) := by cases h; rfl

lemma post (f : D.Hom E k) (g : E ⟶ᵈ F) :
    map η f ≫ᵈ map η g = map η (f ≫ᵈ g) := by
  rw [Hom.post,seq,rez]; rfl

lemma pre (f : D ⟶ᵈ E) (g : E.Hom F k) :
    (map η g).pre (map η f) = map η (g.pre f) := by
  rw [Hom.pre,seq,rez]; rfl

lemma mat (f : D.Hom E k) : (map η f).mat = liftM η f.mat k := rfl

lemma ses {f : D ⟶ᵈ E} {g : E ⟶ᵈ F} (h : SES f g) : SES (map η f) (map η g) where
  zero := by rw [post,h.zero,zero]
  split := by
    obtain ⟨r,s,a,b,e,v,t⟩ := h.split
    rw [mat,mat]
    exact ⟨liftM η r 0, liftM η s 0,deg η a,deg η b,
      by rw [liftM_seq,e,add_zero,liftM_id], by rw [liftM_seq,v,add_zero,liftM_id],
      by rw [liftM_seq,liftM_seq,liftM_add,t,add_zero,liftM_id]⟩

lemma through (f : D.Hom E k) :
    (map η f).pre (v η D).ι = f.map Q ≫ᵈ (v η E).ι :=
  Hom.ext (inr ..)

lemma through₀ (f : D ⟶ᵈ E) : (v η D).ι ≫ᵈ map η f = f.map Q ≫ᵈ (v η E).ι :=
  through η f

@[instance_reducible] def view {f : D ⟶ᵈ E} (b : ConeView f F) :
    ConeView (map η f) (hull η F) where
  inl := liftM η b.inl (-1)
  inr := liftM η b.inr 0
  fst := liftM η b.fst 1
  snd := liftM η b.snd 0
  inl_fst := by rw [liftM_seq,b.inl_fst]; exact liftM_id ..
  inl_snd := by rw [liftM_seq,b.inl_snd,liftM_zero]
  inr_fst := by rw [liftM_seq,b.inr_fst,liftM_zero]
  inr_snd := by rw [liftM_seq,b.inr_snd]; exact liftM_id ..
  total := by
    rw [liftM_seq,liftM_seq,add_zero,add_neg_cancel,liftM_add,b.total,liftM_id]
  inl_deg := deg η b.inl_deg
  inr_deg := deg η b.inr_deg
  fst_deg := deg η b.fst_deg
  snd_deg := deg η b.snd_deg
  inl_δ := by
    have h := shift η b.inl (-1)
    simp only [sg_neg,sg_one,neg_smul,one_smul,sub_neg_eq_add, b.inl_δ,add_neg_cancel_left] at h
    rw [mat,liftM_seq,eq_neg_add_iff_add_eq,h,neg_add_cancel,add_zero]
  inr_δ := (map η b.ι).closed₀.symm

end Banner
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
