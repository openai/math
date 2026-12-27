module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Knife

/-! # Transport for the high tail, crack and repair -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Rec.Deck

variable {C : Type*} [Category* C] [Preadditive C]
variable {r : Radii} {X K X' K' : CochainComplex C ℤ} (D : Deck r X K) (D' : Deck r X' K')

/-- Transport on the scanned terms, commuting with tail readings. -/
structure Transport where
  x : X ⟶ X'
  rise (i) : D.A i ⟶ D'.A i
  p i : (D.s i).p ≫ rise i = x.f i ≫ (D'.s i).p
  tail i t : (D.s i).tail t ≫ rise i = rise i ≫ (D'.s i).tail t

variable {D D'}

namespace Transport

variable (a : Transport D D')

attribute [reassoc] p tail

@[reassoc] lemma band (i t u) :
    (D.s i).band t u ≫ a.rise i = a.rise i ≫ (D'.s i).band t u := by
  simp [Trim.band,tail]

@[reassoc] lemma matrix (i) :
    D.m i ≫ a.rise (i+1) = a.rise i ≫ D'.m i := by
  rw [← cancel_epi (D.s i).p,p_m_assoc,tail,p_assoc,p_assoc,p_m,a.x.comm_assoc]

def high (i) : D.Y.X i ⟶ D'.Y.X i :=
  (D.high i).map (D'.high i) (a.rise i)

@[reassoc] lemma high_ι (i) :
    a.high i ≫ (D'.high i).ι = (D.high i).ι ≫ a.rise i :=
  ((D.high i).comm _ _ (a.tail _ _)).i.symm

@[reassoc] lemma d (i) :
    D.Y.d i (i+1) ≫ a.high (i+1) = a.high i ≫ D'.Y.d i (i+1) := by
  rw [← cancel_mono (D'.high _).ι,assoc,high_ι,assoc,Y_d,d_ι_assoc,Y_d,d_ι,matrix,high_ι_assoc]

end Transport

variable {Cpt L Cpt' L' : CochainComplex C ℤ} {P : D.Optic Cpt} {P' : D'.Optic Cpt'}

namespace Optic.Repair

variable {H H' : Head C} (S : P.Repair L H) (S' : P'.Repair L' H')

/-- Square data for the ray and low readings. -/
structure Linkage where
  base : Transport D D'
  sea : Cpt ⟶ Cpt'
  film (i) : L.X i ⟶ L'.X i
  cap (i) : H.val i ⟶ H'.val i
  ray t i : P.ray t i ≫ base.rise i = sea.f i ≫ P'.ray t i
  low i : S.low.f i ≫ film i = sea.f i ≫ S'.low.f i
  v i : S.col.v.f i ≫ cap i = film i ≫ S'.col.v.f i
  j i : S.col.j.f i ≫ film i = cap i ≫ S'.col.j.f i
  h i : S.col.h.hom (i+1) i ≫ film i = film (i+1) ≫ S'.col.h.hom (i+1) i

namespace Linkage
variable {S S'} (a : Linkage S S')

attribute [reassoc] low v j h

@[reassoc] lemma aim (i) : P.aim i ≫ a.base.high i = a.sea.f i ≫ P'.aim i := by
  rw [← cancel_mono (D'.high _).ι,assoc,Transport.high_ι,aim_ι_assoc,assoc,aim_ι,ray]

@[reassoc] lemma crack (i) :
    S.crack.e i ≫ a.base.high (i+1) = a.film i ≫ S'.crack.e i := by
  have := S.crack.epi i
  rw [← cancel_epi (S.low.f i),Crack.factor_assoc,sub_comp,assoc,Transport.d,aim_assoc,assoc,
    aim,low_assoc,Crack.factor,comp_sub,a.sea.comm_assoc]

@[reassoc] lemma cross (i) :
    S.cross i ≫ a.base.high (i+1) = a.cap i ≫ S'.cross i := by
  rw [Repair.cross,neg_comp,assoc,crack,j_assoc,Repair.cross,comp_neg]

@[reassoc] lemma mend (i) :
    S.mend i ≫ a.base.high i = a.film i ≫ S'.mend i := by
  obtain ⟨k,rfl⟩ : ∃ k, i=k+1 := ⟨i-1,by simp⟩
  rw [mend_add,assoc,crack,h_assoc,mend_add]

/-- Transport through the repair. -/
def map : S.cx ⟶ S'.cx :=
  CochainComplex.ofHom (fun i => (S.sum i).map (S'.sum i) (a.cap i) (a.base.high i)) (by
    intro i
    rw [cx_d,cx_d]
    apply (S.sum i).hom_ext'
    · rw [BinSum.inl_map_assoc,inl_diff,inl_diff_assoc,BinSum.inr_map,cross_assoc]
    · rw [BinSum.inr_map_assoc,inr_diff,inr_diff_assoc,BinSum.inr_map,Transport.d_assoc])

@[reassoc] lemma map_fst (i) :
    a.map.f i ≫ (S'.sum i).fst = (S.sum i).fst ≫ a.cap i :=
  BinSum.map_fst ..

@[reassoc] lemma map_snd (i) :
    a.map.f i ≫ (S'.sum i).snd = (S.sum i).snd ≫ a.base.high i :=
  BinSum.map_snd ..

@[reassoc] lemma map_toA (i) :
    a.map.f i ≫ S'.toA i = S.toA i ≫ a.base.rise i := by
  rw [toA,map_snd_assoc,Transport.high_ι,toA,assoc]

lemma patch : S.patch ≫ a.map = a.sea ≫ S'.patch := by
  ext i
  simp only [HomologicalComplex.comp_f]
  apply (S'.sum i).hom_ext
  · rw [assoc,map_fst,patch_fst_assoc,assoc,patch_fst,v,low_assoc]
  · rw [assoc,map_snd,patch_snd_assoc,add_comp,assoc,mend,low_assoc,aim,assoc,patch_snd,comp_add]

lemma tap (w : ∀ i, X.X i ⟶ H.val i) (w' : ∀ i, X'.X i ⟶ H'.val i)
    (i) (hw : w i ≫ a.cap i = a.base.x.f i ≫ w' i) :
    S.tap w i ≫ a.map.f i = a.base.x.f i ≫ S'.tap w' i :=
  S'.hom_ext _ _ (by rw [assoc,map_fst,tap_fst_assoc,assoc,tap_fst,hw])
    (by rw [assoc,map_toA,tap_toA_assoc,Transport.tail,Transport.p_assoc,assoc,tap_toA])

end Linkage
end Optic.Repair

namespace Optic.Repair.Linkage

variable {R R' : Stack C} {S : P.Repair L R.head} {S' : P'.Repair L' R'.head}
    (a : S.Linkage S') (T : D.Knife R) (T' : D'.Knife R')

structure Stages where
  cell (s i) : (R.slot s).term i ⟶ (R'.slot s).term i
  fromCap s i : R.slide R.base s i ≫ cell s i = a.cap i ≫ R'.slide R'.base s i
  toCap s i : R.slide s R.base i ≫ a.cap i = cell s i ≫ R'.slide s R'.base i
  view s i : T.view s i ≫ cell s i = a.base.rise i ≫ T'.view s i

namespace Stages

variable {a T T'} (b : Stages a T T')

attribute [reassoc] toCap

@[reassoc] lemma flow (s i) :
    T.flow s i ≫ a.base.rise i = b.cell s i ≫ T'.flow s i := by
  rw [← T.supported,assoc,Transport.band,← T'.see, ← reassoc_of% (b.view s i),Knife.rt_assoc,
      Stack.slide_id,sub_comp,id_comp,assoc,reassoc_of% (b.fromCap s i),Knife.flow_zero,
      comp_zero,comp_zero,sub_zero]

@[reassoc] lemma into (s i) :
    S.into T s i ≫ a.map.f i = b.cell s i ≫ S'.into T' s i :=
  S'.hom_ext _ _ (by rw [assoc,map_fst,into_fst_assoc,toCap,assoc,into_fst])
    (by rw [assoc,map_toA,into_toA_assoc, b.flow,assoc,into_toA])

@[reassoc] lemma out (s i) :
    S.out T s i ≫ b.cell s i = a.map.f i ≫ S'.out T' s i := by
  rw [Repair.out,add_comp,assoc,assoc,fromCap,view,Repair.out,comp_add,map_fst_assoc,map_toA_assoc]

lemma cut (s i) :
    S.cut T s i ≫ b.cell s (i+1) = b.cell s i ≫ S'.cut T' s i := by
  rw [Repair.cut,assoc,assoc,out,← cx_d, ← a.map.comm_assoc,b.into_assoc,cx_d,Repair.cut]

end Stages
end Optic.Repair.Linkage
end BSD.P4.Rec.Deck

end OAI.NumberTheory.BirchSwinnertonDyer
