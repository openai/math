module

public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingCone.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Attach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Embedding.ClosedMap
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.ConeLES

/-!
# Peeling off an initial cell

Suppose we remove a cell v of degree -1 without incoming incidence.
There is an augmentation from the value at v into the remaining total.
The original total is the cone on this augmentation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

variable {I J : Type*} [Preorder I] [Preorder J]

structure Opening (c : Cell I) (d : Cell J) where
  v : I
  deg : c.deg v = -1
  noInc : ∀ i, c.inc i v = 0
  e : d.Embedding c
  range : ∀ i, i ∈ Set.range e ↔ i ≠ v

namespace Opening

variable {c : Cell I} {d : Cell J} (u : c.Opening d)

lemma upper : u.e.Upper := by
  intro i k h _
  refine (u.range k).mpr ?_
  rintro rfl
  exact h (u.noInc _)

lemma outside : u.v ∉ Set.range u.e := fun h => (u.range _).mp h rfl

lemma ne (j : J) : u.e j ≠ u.v := (u.range _).mp ⟨_,rfl⟩

variable {C : Type*} [Category* C]

section
variable [Preadditive C]
  [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C]
  (X : ChDiagram I C)

omit [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C] in
lemma cocycle (j) : d.δ (u.e.pull X) (fun a => c.edge X u.v (u.e a)) j = 0 := by
  rw [← u.e.δ X (c.edge X u.v)]
  · exact c.sum_edge ..
  · intro i _ hi
    rw [u.range,not_ne_iff] at hi
    subst i
    exact c.edge_zero X (u.noInc _)

section
omit [HasLimitsOfShape (Discrete I) C]

/-- Augmentation. -/
def aug : X.obj u.v ⟶ d.total (u.e.pull X) :=
  d.attach _ (fun a => c.edge X u.v (u.e a)) (fun j _ => u.cocycle X j)

@[reassoc]
lemma aug_π (n j) :
    (u.aug X).f n ≫ d.totalπ (u.e.pull X) n n j = (c.edge X u.v (u.e j)).f n := by
  by_cases h : d.deg j = 0
  · rw [aug,attach_π _ _ _ _ _ _ h]
  · have : c.inc u.v (u.e j) = 0 := by
      by_contra g
      have := c.step g
      rw [u.deg,← u.e.deg] at this
      omega
    rw [d.totalπ_zero _ (by omega),comp_zero,c.edge_zero X this,HomologicalComplex.zero_f]

@[reassoc]
lemma aug_π_zero (n q j) (h : n ≠ q) :
    (u.aug X).f n ≫ d.totalπ (u.e.pull X) n q j = 0 := by
  rw [aug,attach_π_zero _ _ _ _ _ _ _ h]

variable {X} in
@[reassoc]
lemma aug_nat {Y : ChDiagram I C} (a : X ⟶ Y) :
    a.app u.v ≫ u.aug Y = u.aug X ≫ d.totalMap (u.e.pullMap a) := by
  unfold aug
  exact d.attach_naturality _ _ _ _ _ (u.e.pullMap a) _ (fun j _ => (c.edge_naturality a ..).symm)
end

open Preadditive HomologicalComplex

abbrev fst (n) := c.totalπ X n (n+1) u.v
abbrev inl (n) := c.totalι X n (n+1) u.v
abbrev snd (n) := u.e.totalResTerm X n
abbrev inr := u.e.totalIncl X u.upper

omit [HasLimitsOfShape (Discrete J) C] in
@[reassoc]
lemma inl_fst (n) : u.inl X n ≫ u.fst X n = 𝟙 _ :=
  c.totalι_totalπ _ (by rw [u.deg];omega)

@[reassoc]
lemma inl_snd (n) : u.inl X n ≫ u.snd X n = 0 :=
  u.e.totalι_totalResTerm_zero X n _ _ u.outside

@[reassoc]
lemma inr_fst (n) : (u.inr X).f n ≫ u.fst X n = 0 :=
  u.e.totalIncl_totalπ_zero X u.upper n _ _ u.outside

@[reassoc]
lemma inr_snd (n) : (u.inr X).f n ≫ u.snd X n = 𝟙 _ :=
  u.e.totalInclTerm_totalResTerm X n

lemma extTo (n) {A : C} {a b : A ⟶ (c.total X).X n}
    (ha : a ≫ u.fst X n = b ≫ u.fst X n)
    (hb : a ≫ u.snd X n = b ≫ u.snd X n) : a = b := by
  apply totalπ_ext; intro q i hi
  obtain rfl | h := eq_or_ne i u.v
  · have : q = n+1 := by rw [u.deg] at hi; omega
    rwa [this]
  · obtain ⟨j,rfl⟩ := (u.range _).mpr h
    rw [← u.e.totalResTerm_totalπ, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) hb

lemma split (n) :
    (u.fst X n ≫ u.inl X n) + (u.snd X n ≫ (u.inr X).f n) = 𝟙 _ := by
  apply u.extTo
  · rw [add_comp,Category.assoc,Category.assoc,inl_fst,inr_fst]
    simp
  · rw [add_comp,Category.assoc,Category.assoc,inl_snd,inr_snd]
    simp

lemma extFrom (n) {A : C} {a b : (c.total X).X n ⟶ A}
    (ha : u.inl X n ≫ a = u.inl X n ≫ b)
    (hb : (u.inr X).f n ≫ a = (u.inr X).f n ≫ b) : a = b := by
  rw [← Category.id_comp a,← Category.id_comp b,← u.split X,
    add_comp,add_comp,Category.assoc,Category.assoc,ha,hb]
  simp only [Category.assoc]

omit [HasLimitsOfShape (Discrete J) C] in
lemma d_fst (n) :
    (c.total X).d n (n+1) ≫ u.fst X (n+1) =
      -(u.fst X n ≫ (X.obj u.v).d (n+1) (n+1+1)) := by
  have : c.δRow X (n+1+1) (c.totalπ X n (n+1+1)) u.v = 0 :=
    c.δ_zero _ _ _ (fun _ hi => (hi (u.noInc _)).elim)
  rw [fst,d_totalπ' _ _ _ _ (n+1) _ _ rfl rfl,this,u.deg]
  simp [fst]

lemma d_snd (n) :
    (c.total X).d n (n+1) ≫ u.snd X (n+1) =
      (u.fst X n ≫ (u.aug X).f (n+1)) +
      (u.snd X n ≫ (d.total _).d n (n+1)) := by
  apply u.extFrom
  · rw [comp_add,inl_fst_assoc,inl_snd_assoc,zero_comp,add_zero]
    apply totalπ_ext; intro q j _
    rw [Category.assoc,Category.assoc,snd,Embedding.totalResTerm_totalπ,inl]
    obtain rfl | h := eq_or_ne (n+1) q
    · rw [aug_π,totalι_d_totalπ_horiz _ _ (by rw [u.deg]; omega)]
    · rw [aug_π_zero _ _ _ _ _ h,totalι_d_totalπ_other _ _ _ _ (u.ne j).symm h]
  · rw [Hom.comm_assoc,inr_snd,comp_add,inr_fst_assoc,inr_snd_assoc]
    simp

open _root_.CochainComplex CochainComplex mappingCone

variable [HasBinaryBiproducts C]

def lift : c.total X ⟶ mappingCone (u.aug X) :=
  mkLift _ _ _ _ (u.d_fst X) (u.d_snd X)

@[reassoc]
lemma lift_fst (n) : (u.lift X).f n ≫ fstX _ n = u.fst X n := by rw [lift,mkLift_fstX]
@[reassoc]
lemma lift_snd (n) : (u.lift X).f n ≫ sndX _ n = u.snd X n := by rw [lift,mkLift_sndX]

def liftBack (n) :=
  (fstX (u.aug X) n ≫ u.inl X n) + (sndX (u.aug X) n ≫ (u.inr X).f n)

lemma liftBack_fst (n) : u.liftBack X n ≫ u.fst X n = fstX _ n := by
  rw [liftBack,add_comp,Category.assoc,Category.assoc,inl_fst,inr_fst]; simp
lemma liftBack_snd (n) : u.liftBack X n ≫ u.snd X n = sndX _ n := by
  rw [liftBack,add_comp,Category.assoc,Category.assoc,inl_snd,inr_snd]; simp

instance : IsIso (u.lift X) := by
  have : ∀ n, IsIso ((u.lift X).f n) := fun n => ⟨u.liftBack X n,
    u.extTo X n (by rw [Category.assoc,liftBack_fst,lift_fst,Category.id_comp])
      (by rw [Category.assoc,liftBack_snd,lift_snd,Category.id_comp]),
    ext_toX _ _ (by rw [Category.assoc,lift_fst,liftBack_fst,Category.id_comp])
      (by rw [Category.assoc,lift_snd,liftBack_snd,Category.id_comp])⟩
  exact Hom.isIso_of_components _

/-- Total is the augmentation cone. -/
def isoCone : c.total X ≅ mappingCone (u.aug X) := asIso (u.lift X)

lemma isoCone_hom : (u.isoCone X).hom = u.lift X := rfl

@[reassoc]
lemma inr_isoCone : u.inr X ≫ (u.isoCone X).hom = mappingCone.inr _ := by
  ext n
  rw [comp_f,isoCone_hom]
  exact ext_toX _ _ (by rw [Category.assoc,lift_fst,inr_fst,inr_f_fstX])
    (by rw [Category.assoc,lift_snd,inr_snd,inr_f_sndX])

variable {X} in
@[reassoc]
lemma isoCone_nat {Y : ChDiagram I C} (a : X ⟶ Y) :
    c.totalMap a ≫ (u.isoCone Y).hom =
      (u.isoCone X).hom ≫ mappingCone.map _ _ _ _ (u.aug_nat a).symm := by
  ext n
  rw [comp_f,comp_f,isoCone_hom,isoCone_hom]
  apply ext_toX
  · rw [Category.assoc,Category.assoc,lift_fst,map_fstX,lift_fst_assoc]
    exact c.totalMap_totalπ ..
  · rw [Category.assoc,Category.assoc,lift_snd,map_sndX,lift_snd_assoc]
    exact u.e.totalResTerm_naturality ..

end

variable [Abelian C] [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C]
  (X : ChDiagram I C)

lemma quasiIso_iff : QuasiIso (u.aug X) ↔ (c.total X).Acyclic :=
  ((CochainComplex.mappingCone.les _).quasiIso_f_iff).trans
    (forall_congr' (fun n => exactAt_iff_of_quasiIsoAt (u.isoCone X).inv n))

end Opening
end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
