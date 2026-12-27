module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingCone.Cone

/-!
# Slot as cone

On a single cut, restriction identifies with the second inclusion into
the cone of the twist increase. Also for extending a list by one cut.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open _root_.CochainComplex CochainComplex mappingCone HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C]

namespace Cell

variable {I : Type*} [Preorder I] (c : Cell I)

/-- A cell structure corresponding to a cone. -/
structure MinusOne where
  left : I
  right : I
  all : ∀ i, i = left ∨ i = right
  left_deg : c.deg left = -1
  inc : c.inc left right = 1

namespace MinusOne

variable {c} (m : c.MinusOne)

lemma nonzero : c.inc m.left m.right ≠ 0 := by rw [m.inc]; exact one_ne_zero
lemma right_deg : c.deg m.right = 0 := by rw [← c.step m.nonzero,m.left_deg]; rfl
lemma ne : m.left ≠ m.right := by
  intro h
  exact m.nonzero (by rw [h,inc_self])

lemma inc_right (i) : c.inc m.right i = 0 := by
  by_contra h; have := c.step h
  rcases m.all i with rfl|rfl <;> simp [m.left_deg,m.right_deg] at this

def step : m.left ⟶ m.right := homOfLE (c.le m.nonzero)

variable [HasLimitsOfShape (Discrete I) C] (X : ChDiagram I C)

lemma d_left (n) :
    (c.total X).d n (n+1) ≫ c.totalπ X (n+1) (n+1+1) m.left =
      -(c.totalπ X n (n+1) m.left ≫ (X.obj m.left).d (n+1) (n+1+1)) := by
  erw [d_totalπ' _ _ _ _ (n+1) _ _ rfl rfl,δRow,δ_zero,zero_add,m.left_deg]
  · simp
  · intro i hi
    exact (hi (by rcases m.all i with rfl|rfl; exact inc_self ..; exact m.inc_right _)).elim

lemma d_right (n) :
    (c.total X).d n (n+1) ≫ c.totalπ X (n+1) (n+1) m.right =
      (c.totalπ X n (n+1) m.left ≫ (X.map m.step).f (n+1)) +
      (c.totalπ X n n m.right ≫ (X.obj m.right).d n (n+1)) := by
  rw [d_totalπ' _ _ _ _ n _ _ rfl rfl,δRow,δ_single _ _ _ m.left,edge_of_le _ _ m.step.le,
    m.inc, one_smul, m.right_deg, Int.negOnePow_zero,Units.val_one,one_smul]
  · rfl
  · intro i hi
    obtain rfl := (m.all i).resolve_left hi
    exact c.totalπ_zero X (by rw [m.right_deg]; omega)

variable [HasBinaryBiproducts C]

def hom : c.total X ⟶ mappingCone (X.map m.step) :=
  mkLift _ _ (fun n => c.totalπ X n (n+1) m.left) (fun n => c.totalπ X n n m.right)
    (m.d_left X) (m.d_right X)

@[reassoc] lemma hom_fst (n) :
    (m.hom X).f n ≫ fstX _ n = c.totalπ X n (n+1) m.left := by
  rw [hom, mkLift_fstX]

@[reassoc] lemma hom_snd (n) :
    (m.hom X).f n ≫ sndX _ n = c.totalπ X n n m.right := by
  rw [hom, mkLift_sndX]

def rev (n) : (mappingCone (X.map m.step)).X n ⟶ (c.total X).X n :=
  (fstX _ n ≫ c.totalι X n (n+1) m.left) + (sndX _ n ≫ c.totalι X n n m.right)

@[reassoc] lemma rev_left (n) :
    m.rev X n ≫ c.totalπ X n (n+1) m.left = fstX _ n := by
  rw [rev,Preadditive.add_comp,Category.assoc,Category.assoc,
    totalι_totalπ _ _ (by rw [m.left_deg,sub_neg_eq_add]),
    totalι_totalπ_ne _ _ _ _ _ (Ne.symm m.ne),comp_zero,add_zero,Category.comp_id]

@[reassoc] lemma rev_right (n) :
    m.rev X n ≫ c.totalπ X n n m.right = sndX _ n := by
  rw [rev,Preadditive.add_comp,Category.assoc,Category.assoc,
    totalι_totalπ_ne _ _ _ _ _ m.ne,comp_zero,zero_add,
    totalι_totalπ _ _ (by rw [m.right_deg,sub_zero]),Category.comp_id]

def termIso (n) : (c.total X).X n ≅ (mappingCone (X.map m.step)).X n where
  hom := (m.hom X).f n
  inv := m.rev X n
  inv_hom_id := by
    apply ext_toX
    · rw [Category.assoc,hom_fst,rev_left,Category.id_comp]
    · rw [Category.assoc,hom_snd,rev_right,Category.id_comp]
  hom_inv_id := by
    apply totalπ_ext
    rintro _ i rfl
    rw [Category.assoc,Category.id_comp]
    rcases m.all i with rfl|rfl
    · rw [m.left_deg,sub_neg_eq_add,rev_left,hom_fst]
    · rw [m.right_deg,sub_zero,rev_right,hom_snd]

def iso : c.total X ≅ mappingCone (X.map m.step) :=
  Hom.isoOfComponents (m.termIso X) (fun i j _ => (m.hom X).comm i j)

lemma iso_hom : (m.iso X).hom = m.hom X := rfl

@[reassoc] lemma send_hom :
    c.send₀ X m.right m.right_deg m.inc_right ≫ m.hom X = inr _ := by
  ext n; rw [comp_f,send₀_f]
  apply ext_toX
  · rw [inr_f_fstX,Category.assoc,hom_fst,totalι_totalπ_ne _ _ _ _ _ (Ne.symm m.ne)]
  · rw [inr_f_sndX,Category.assoc,hom_snd,totalι_totalπ _ _ (by rw [m.right_deg,sub_zero])]

variable {X} in
@[reassoc] lemma naturality {Y : ChDiagram I C} (a : X ⟶ Y) :
    c.totalMap a ≫ m.hom Y =
    m.hom X ≫ mappingCone.map _ _ (a.app m.left) (a.app m.right) (a.naturality m.step) := by
  ext n; rw [comp_f,comp_f]
  apply ext_toX
  · rw [Category.assoc,Category.assoc,hom_fst,map_fstX,hom_fst_assoc,totalMap_totalπ]
  · rw [Category.assoc,Category.assoc,hom_snd,map_sndX,hom_snd_assoc,totalMap_totalπ]

end MinusOne
end Cell

namespace Slot

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] (p : Cut T)

/-- Twist subtraction. -/
def minus : T ⥤ T :=
  (show Monotone (fun t : T => t - p.val) from fun _ _ h => sub_le_sub_right h _).functor

def up (t) : t - p.val ⟶ t := homOfLE (sub_le_self t p.property)

lemma up_square {A : Type*} [Category* A] (q : Cut T)
    (R : T ⥤ A) {s t : T} (f : s ⟶ t) (g : s-p.val ⟶ t-q.val) :
    R.map (up p s) ≫ R.map f = R.map g ≫ R.map (up q t) := by
  rw [← R.map_comp,← R.map_comp]
  exact congrArg R.map (Subsingleton.elim _ _)

def below {s t : T} (f : s ⟶ t) : s-p.val ⟶ t-p.val := (minus p).map f

def rise {A : Type*} [Category* A] (R : T ⥤ A) : minus p ⋙ R ⟶ R where
  app t := R.map (up p t)
  naturality _ _ _ := by
    erw [Functor.comp_map,← R.map_comp, ← R.map_comp]
    congr 1


def minusOne : (slotFormal [p]).cell.MinusOne where
  left := index [p] {⟨0,by simp⟩}
  right := index [p] ∅
  left_deg := by simp
  inc := inc_one ..
  all i := by
    obtain ⟨s,rfl⟩ : ∃ s,index [p] s = i := ⟨_,rfl⟩
    obtain h|h := s.eq_empty_or_nonempty
    · exact Or.inr (by rw [h])
    · left; congr 1
      obtain ⟨j,hj⟩ := h
      have eq (a b : Fin [p].length) : a = b := @Subsingleton.elim (Fin 1) _ _ _
      ext k
      exact ⟨fun _ => Finset.mem_singleton.mpr (eq ..),fun _ => (eq j k) ▸ hj⟩

lemma left_eq (t) : t + (slotFormal [p]).weight (minusOne p).left = t - p.val := by
  simp only [minusOne,weight_singleton]
  rw [sub_eq_add_neg]; rfl

lemma right_eq (t) : t + (slotFormal [p]).weight (minusOne p).right = t :=
  ((point [p]).eq t).symm

variable [HasFiniteBiproducts C] [HasBinaryBiproducts C] (ps : List (Cut T)) (R : ChDiagram T C)

def oneAt (t) : ((slot [p]).obj R).obj t ≅ mappingCone (R.map (up p t)) :=
  (minusOne p).iso (((slotFormal [p]).corners.obj R).obj t) ≪≫
    mappingCone.iso _ _ (R.mapIso (eqToIso (left_eq p t)))
      (R.mapIso (eqToIso (right_eq p t))) (by
        change R.map _ ≫ R.map _ = R.map _ ≫ R.map _
        rw [← R.map_comp, ← R.map_comp]
        congr 1)

@[reassoc]
lemma oneAt_fst (t n) :
    (oneAt p R t).hom.f n ≫ fstX _ n =
      (slotFormal [p]).π R t n (n+1) (minusOne p).left ≫
        (R.map (eqToHom (left_eq p t))).f (n+1) := by
  erw [oneAt,Iso.trans_hom,Cell.MinusOne.iso_hom,mappingCone.iso_hom,comp_f,Category.assoc,
    map_fstX,Cell.MinusOne.hom_fst_assoc]; rfl

@[reassoc]
lemma oneAt_snd (t n) :
    (oneAt p R t).hom.f n ≫ sndX _ n =
      (slotFormal [p]).π R t n n (minusOne p).right ≫
        (R.map (eqToHom (right_eq p t))).f n := by
  erw [oneAt,Iso.trans_hom,Cell.MinusOne.iso_hom,mappingCone.iso_hom,comp_f,Category.assoc,
    map_sndX,Cell.MinusOne.hom_snd_assoc]; rfl

@[reassoc]
lemma res_oneAt (t) :
    (res [p] R).app t ≫ (oneAt p R t).hom = inr _ := by
  change ((point [p]).incl R).app t ≫ _ = _
  ext n; rw [comp_f]; apply ext_toX
  · erw [Category.assoc,oneAt_fst,inr_f_fstX,Formal.Point.incl_π_ne_assoc _ _ _ _ _ (minusOne p).ne,
      zero_comp]
  · erw [Category.assoc,oneAt_snd,inr_f_sndX,Formal.Point.incl_π_assoc (point [p]),
      ← comp_f,← R.map_comp,eqToHom_trans,eqToHom_refl,R.map_id,id_f]

@[reassoc]
lemma map_oneAt {s t : T} (f : s ⟶ t) :
    ((slot [p]).obj R).map f ≫ (oneAt p R t).hom =
    (oneAt p R s).hom ≫ mappingCone.map _ _ (R.map (below p f)) (R.map f)
      (up_square p p R f (below p f)) := by
  ext n
  rw [comp_f,comp_f]
  apply ext_toX
  · rw [Category.assoc,Category.assoc,oneAt_fst,map_fstX,oneAt_fst_assoc]
    unfold slot
    rw [Formal.map_π_assoc,← comp_f, ← comp_f,← R.map_comp, ← R.map_comp]
    congr 3
  · rw [Category.assoc,Category.assoc,oneAt_snd,map_sndX,oneAt_snd_assoc]
    unfold slot
    rw [Formal.map_π_assoc,← comp_f, ← comp_f,← R.map_comp, ← R.map_comp]
    congr 3

def one : (slot [p]).obj R ≅ mappingCone.diagram (rise p R) :=
  NatIso.ofComponents (fun t => oneAt p R t) (fun f => map_oneAt p R f)

@[reassoc]
lemma res_one : res [p] R ≫ (one p R).hom = diagramInr _ :=
  NatTrans.ext (funext (res_oneAt p R))

variable {R} in
@[reassoc]
lemma oneAt_naturality {S : ChDiagram T C} (a : R ⟶ S) (t) :
    ((slot [p]).map a).app t ≫ (oneAt p S t).hom =
    (oneAt p R t).hom ≫ mappingCone.map _ _ (a.app (t - p.val)) (a.app t) (a.naturality _) := by
  ext n
  rw [comp_f,comp_f]
  apply ext_toX
  · rw [Category.assoc,Category.assoc,oneAt_fst,map_fstX,oneAt_fst_assoc]
    unfold slot
    rw [Formal.act_map_π_assoc,← comp_f,← comp_f,a.naturality]
  · rw [Category.assoc,Category.assoc,oneAt_snd,map_sndX,oneAt_snd_assoc]
    unfold slot
    rw [Formal.act_map_π_assoc,← comp_f,← comp_f,a.naturality]

/-- Restrict by prepending a cut. -/
def addCut : (slot ps).obj R ⟶ (slot (p :: ps)).obj R := restrict [p] ps R

def cons : (slot (p :: ps)).obj R ≅ mappingCone.diagram (rise p ((slot ps).obj R)) :=
  appendIso [p] ps R ≪≫ one p ((slot ps).obj R)

omit [HasBinaryBiproducts C] in
@[reassoc]
lemma res_addCut :
    res ps R ≫ addCut p ps R = res (p :: ps) R :=
  res_restrict [p] ps R

omit [HasBinaryBiproducts C] in
variable {R} in
@[reassoc]
lemma addCut_naturality {S : ChDiagram T C} (a : R ⟶ S) :
    (slot ps).map a ≫ addCut p ps S = addCut p ps R ≫ (slot (p :: ps)).map a :=
  restrict_naturality [p] ps a

@[reassoc]
lemma addCut_cons : addCut p ps R ≫ (cons p ps R).hom = diagramInr _ := by
  change restrict [p] ps R ≫ (appendIso [p] ps R).hom ≫ (one p ((slot ps).obj R)).hom = _
  rw [restrict_appendIso_assoc,res_one]

def consAt (t) :
    ((slot (p :: ps)).obj R).obj t ≅ mappingCone (((slot ps).obj R).map (up p t)) :=
  (cons p ps R).app t

@[reassoc]
lemma addCut_consAt (t) :
    (addCut p ps R).app t ≫ (consAt p ps R t).hom = inr _ :=
  NatTrans.congr_app (addCut_cons p ps R) t

end Slot
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
