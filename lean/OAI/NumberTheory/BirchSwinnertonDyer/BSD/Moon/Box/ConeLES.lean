module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExactDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawMap.Closed.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Ops

/-!
# Existence of homogeneous periodic long exact sequences
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X : Land} {A B C : Box X} {u : A.raw B} {v : B.raw C} {w : C.raw A}

/-! ## Transfer from K -/

namespace KExact

variable {f : (A.raw B).H} {g : (B.raw C).H} (s : KExact f g)
include s

private theorem pre_toD_inj {I : Box X} (h : I.Inj) :
    Function.Exact (Box.pre (C:=I) (toD g)) (Box.pre (toD f)) :=
  (add_exact_equiv toD toD toD (by simp) (by simp)
    (h.bij_toD _) (h.bij_toD _) (h.bij_toD _)).mp (s.pre I)

theorem pre_toD (T : Box X) :
    Function.Exact (Box.pre (C:=T) (toD g)) (Box.pre (toD f)) :=
  (add_exact_equiv _ _ _ (by simp) (by simp)
    (bij_post _ (dcl T.embed)) (bij_post _ (dcl T.embed)) (bij_post _ (dcl T.embed))).mpr
      (s.pre_toD_inj T.inj_resolve)

theorem exact_inj (a : A.Inj) (b : B.Inj) (c : C.Inj) :
    Exact (toD f) (toD g) where
  pre := s.pre_toD
  post T := (add_exact_equiv toD toD toD (by simp) (by simp)
    (a.bij_toD _) (b.bij_toD _) (c.bij_toD _)).mp (s.post T)

end KExact

theorem RawCone.les_inj (r : RawCone u v w) (a : A.Inj) (b : B.Inj) :
    LES (dcl u) (dcl v) (dcl w) := by
  have c := r.inj a b
  exact ⟨by simpa using r.kleft.exact_inj c a b,
    by simpa using r.kmiddle.exact_inj a b c, by simpa using r.kright.exact_inj b c a⟩

/-! ## Presentation by an arrow between injective complexes -/

theorem exists_shift (A : Box X) (i : ℤ) :
    ∃ (B : Box X) (s : A ⟶ B), Deg i s ∧ IsIso s := by
  exact ⟨_, _, (A.closed_raiser i).deg_dcl, ((A.closed_raiser i).qi_of_bij (A.bij_raiser i)).iso⟩

variable {i : ℤ} {f : A ⟶ B}

/-- Any homogeneous map is equivalent, via homogeneous isomorphisms,
to a raw degree-zero chain map between termwise injective complexes. -/
theorem Deg.std (df : Deg i f) :
    ∃ (I J : Box X) (a : A ⟶ I) (b : B ⟶ J) (u : I.raw J),
      I.Inj ∧ J.Inj ∧ IsIso a ∧ IsIso b ∧ Deg i a ∧ Deg 0 b ∧
      u.Closed 0 ∧ f ≫ b = a ≫ dcl u := by
  obtain ⟨S,s,ds,is⟩ := exists_shift A i
  have da := ds.compR (deg_dcl_embed S)
  obtain ⟨u,cu,e⟩ := ((da.inv.comp df).cast (neg_add_cancel i)).exists_rep
  exact ⟨_,_,_,_,u, S.inj_resolve, B.inj_resolve,
    inferInstance, inferInstance, da, deg_dcl_embed B, cu,
    by rw [e, Category.assoc _ f, IsIso.hom_inv_id_assoc]⟩

theorem RawCone.exists_les (df : Deg i f) (j k : ℤ) (e : i+j+k = 1) :
    ∃ (C : Box X) (g : B ⟶ C) (h : C ⟶ A), Deg j g ∧ Deg k h ∧ LES f g h := by
  obtain ⟨I,J,a,b,u,hI,hJ,ia,ib,da,db,cu,ef⟩ := df.std
  obtain ⟨S,v,w,r⟩ := cu.exists_rawCone
  obtain ⟨C,c,dc,ic⟩ := exists_shift S j
  refine ⟨_, _, _, db.compL (r.cv.deg_dcl.compL dc),
    (dc.inv.comp (r.cw.deg_dcl.comp da.inv)).cast (by omega), ?_⟩
  exact (les_equiv a b (inv c) ef (by simp) (by simp)).mpr (r.les_inj hI hJ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
