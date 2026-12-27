module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotCone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ConeModel

/-!
# SES calculus of slots

* `les`, `consLES` : cohomology sequences of a slot and restriction
* `trans`: functoriality of the single slot in both twists of its interval
* `shrink`: restriction along a sub-cut
* `mapNull`: on any slot, any increase by a cut of the slot is nullhomotopic
* `addLES`: cohomology sequence associated to adding cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace LES

variable {D : Type*} [Category* D] [Abelian D]
  {A B C W : ℤ → D} {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ C i}
  (l : LES f g)

include l

lemma ses_of_mono (h : ∀ i, Mono (f i)) (i) : IsSES (f i) (g i) :=
  ⟨l.exact₂ i,h _, (l.exact₃ i).epi_iff.mpr ((l.exact₁ i).mono_iff.mp (h _))⟩

lemma isIso_lift (r : ∀ i, B i ⟶ W i) (h : ∀ i, IsIso (f i ≫ r i)) (i) :
    IsIso (biprod.lift (r i) (g i)) := by
  have hf (j) : Mono (f j) := mono_of_mono _ (r j)
  have e := l.ses_of_mono hf i
  have e' : IsSES (biprod.inl : W i ⟶ W i ⊞ C i) biprod.snd :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct ..).shortExact.ses
  refine e.isIso_middle e' (f i ≫ r i) _ (𝟙 _) ?_ (by simp)
  ext <;> simp [e.zero]

end LES

namespace Slot

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C : Type*} [Category* C] (p q r : Cut T) (ps : List (Cut T))

section add

variable [Preadditive C] [HasFiniteBiproducts C] [HasBinaryBiproducts C] (R : ChDiagram T C)

def model (t) : ConeModel (R.map (up p t)) ((res [p] R).app t) :=
  ⟨oneAt p R t,res_oneAt ..⟩

def consModel (t) :
    ConeModel (((slot ps).obj R).map (up p t)) ((addCut p ps R).app t) :=
  ⟨consAt p ps R t,addCut_consAt ..⟩

section trans
variable {s t : T} (f : s ⟶ t) (g : s - p.val ⟶ t - q.val)

/-- Transition along increases of both twists. -/
def trans :
    ((slot [p]).obj R).obj s ⟶ ((slot [q]).obj R).obj t :=
  (model p R s).map (model q R t) (R.map g) (R.map f) (up_square ..)

@[reassoc]
lemma res_trans :
    (res [p] R).app s ≫ trans p q R f g = R.map f ≫ (res [q] R).app t :=
  ConeModel.comp_map ..

@[reassoc]
lemma trans_comp {u : T} (f' : t ⟶ u) (g' : t - q.val ⟶ u - r.val) :
    trans p q R f g ≫ trans q r R f' g' = trans p r R (f ≫ f') (g ≫ g') := by
  simp [trans, ConeModel.map_comp]

lemma trans_self (k : s - p.val ⟶ t - p.val) :
    trans p p R f k = ((slot [p]).obj R).map f := by
  obtain rfl : k = below p f := Subsingleton.elim ..
  apply ConeModel.map_eq
  exact map_oneAt ..

lemma map_eq_trans : ((slot [p]).obj R).map f = trans p p R f (below p f) :=
  (trans_self ..).symm

def transNull (h : s ≤ t - q.val) : Homotopy (trans p q R f g) 0 :=
  ConeModel.mapNull _ _ _ _ _ (R.map (homOfLE h))
    (by rw [← R.map_comp]; exact congrArg R.map (Subsingleton.elim ..))
    (by rw [← R.map_comp]; exact congrArg R.map (Subsingleton.elim ..))

end trans

variable {R}

lemma map_app_eq {S : ChDiagram T C} (a : R ⟶ S) (s) :
    ((slot [p]).map a).app s = (model p R s).map (model p S s)
      (a.app (s - p.val)) (a.app s) (a.naturality _) :=
  (ConeModel.map_eq _ _ _ _ _ _ (oneAt_naturality p a s)).symm

@[reassoc]
lemma trans_naturality {S : ChDiagram T C} (a : R ⟶ S)
    {s t : T} (f : s ⟶ t) (g : s - p.val ⟶ t - q.val) :
    trans p q R f g ≫ ((slot [q]).map a).app t =
    ((slot [p]).map a).app s ≫ trans p q S f g := by
  rw [map_app_eq,map_app_eq,trans,trans,ConeModel.map_comp,ConeModel.map_comp]
  exact ConeModel.map_congr _ _ _ _ _ (a.naturality _) (a.naturality _)

variable (R)

section shrink
variable {p q r} (h : p ≤ q)

/-- Restriction to a sub-cut. -/
def shrink : (slot [q]).obj R ⟶ (slot [p]).obj R where
  app t := trans q p R (𝟙 t) (homOfLE (sub_le_sub_left (show p.val ≤ q.val from h) t))
  naturality := by
    intro s t f
    rw [map_eq_trans,map_eq_trans,trans_comp,trans_comp]
    congr 1

lemma shrink_app (t) :
    (shrink R h).app t = trans q p R (𝟙 t) (homOfLE (sub_le_sub_left (show p.val ≤ q.val from h) t)) := rfl

@[reassoc]
lemma res_shrink : res [q] R ≫ shrink R h = res [p] R := by
  ext1; funext t; rw [NatTrans.comp_app,shrink_app,res_trans,R.map_id,Category.id_comp]

lemma shrink_refl : shrink R (le_refl p) = 𝟙 _ := by
  ext1; funext t; rw [shrink_app,trans_self,CategoryTheory.Functor.map_id,NatTrans.id_app]

@[reassoc]
lemma shrink_comp (h' : q ≤ r) : shrink R h' ≫ shrink R h = shrink R (h.trans h') := by
  ext1; funext t; rw [NatTrans.comp_app,shrink_app,shrink_app,shrink_app,trans_comp]
  congr 1

variable {R} in
@[reassoc]
lemma shrink_naturality {S : ChDiagram T C} (a : R ⟶ S) :
    shrink R h ≫ (slot [p]).map a = (slot [q]).map a ≫ shrink S h := by
  ext1; funext t
  exact trans_naturality ..

@[reassoc]
lemma shrink_trans {s t : T} (f : s ⟶ t) (g : s - p.val ⟶ t - q.val) :
    (shrink R h).app s ≫ trans p q R f g = ((slot [q]).obj R).map f := by
  rw [shrink_app,trans_comp,trans_self,Category.id_comp]

@[reassoc]
lemma trans_shrink {s t : T} (f : s ⟶ t) (g : s - p.val ⟶ t - q.val) :
    trans p q R f g ≫ (shrink R h).app t = ((slot [p]).obj R).map f := by
  rw [shrink_app,trans_comp,trans_self,Category.comp_id]

end shrink

def transportNull {R S : ChDiagram T C} (e : R ≅ S) {s t} {f : s ⟶ t}
    (H : Homotopy (S.map f) 0) : Homotopy (R.map f) 0 :=
  let k := (H.compRight (e.inv.app t)).compLeft (e.hom.app s)
  (Homotopy.ofEq (by rw [← Category.assoc, ← e.hom.naturality,Category.assoc,
    Iso.hom_inv_id_app,Category.comp_id])).trans (k.trans (Homotopy.ofEq (by simp)))

def oneNull {s t : T} (f : s ⟶ t) (h : s ≤ t - p.val) :
    Homotopy (((slot [p]).obj R).map f) 0 :=
  (Homotopy.ofEq (map_eq_trans p R f)).trans (transNull p p R f _ h)

/-- An increase containing a cut of the slot acts nullhomotopically. -/
def mapNull (hp : p ∈ ps) {s t : T} (f : s ⟶ t) (h : s ≤ t - p.val) :
    Homotopy (((slot ps).obj R).map f) 0 := by
  classical
  exact transportNull ((perm (List.perm_cons_erase hp)).app R ≪≫ appendIso [p] (ps.erase p) R)
    (oneNull p ((slot (ps.erase p)).obj R) f h)


lemma sub_add_eq (h : p + q = r) (t) : t - q.val - p.val = t - r.val := by
  rw [sub_sub,add_comm,← h]; rfl

open scoped Cut
lemma le_l (h : p + q = r) : p ≤ r := h ▸ le_self_add
lemma le_r (h : p + q = r) : q ≤ r := h ▸ le_add_self

/-- Include a shifted slot into a thicker slot. -/
def expand (h : p + q = r) (t) :
    ((slot [p]).obj R).obj (t - q.val) ⟶ ((slot [r]).obj R).obj t :=
  trans p r R (up q t) (eqToHom (sub_add_eq p q r h t))

@[reassoc]
lemma expand_shrink (h : p + q = r) (t) :
    expand p q r R h t ≫ (shrink R (le_l p q r h)).app t =
    ((slot [p]).obj R).map (up q t) :=
  trans_shrink ..

def down (h : p ≤ q) (t) : t - q.val ⟶ t - p.val :=
  homOfLE (sub_le_sub_left (show p.val ≤ q.val from h) t)

lemma shrink_eq (h : p ≤ q) (t) :
    (shrink R h).app t = (model q R t).map (model p R t)
      (R.map (down p q h t)) (𝟙 _) (by
        rw [Category.comp_id,← R.map_comp]; exact congrArg R.map (Subsingleton.elim ..)) := by
  rw [shrink_app,trans]
  exact ConeModel.map_congr _ _ _ _ _ rfl (R.map_id t)

end add

section abelian
variable [Abelian C] [HasFiniteBiproducts C] (R : ChDiagram T C)

def les (t) : ComplexLES (R.map (up p t)) ((res [p] R).app t) :=
  (model p R t).les

def consLES (t) :
    ComplexLES (((slot ps).obj R).map (up p t)) ((addCut p ps R).app t) :=
  (consModel p ps R t).les

lemma trans_ladder {s t : T} (f : s ⟶ t) (g : s - p.val ⟶ t - q.val) :
    (les p R s).ComplexLadder (les q R t) (R.map g) (R.map f) (trans p q R f g) :=
  (model p R s).ladder ..

lemma map_ladder {s t : T} (f : s ⟶ t) :
    (les p R s).ComplexLadder (les p R t) (R.map (below p f)) (R.map f)
      (((slot [p]).obj R).map f) := by
  rw [map_eq_trans]; exact trans_ladder ..

variable {R} in
lemma les_naturality {S : ChDiagram T C} (a : R ⟶ S) (t) :
    (les p R t).ComplexLadder (les p S t) (a.app (t - p.val)) (a.app t)
      (((slot [p]).map a).app t) := by
  rw [map_app_eq]; exact ConeModel.ladder ..

lemma acyclic_one_iff (t) :
    (((slot [p]).obj R).obj t).Acyclic ↔ QuasiIso (R.map (up p t)) :=
  (les p R t).quasiIso_f_iff.symm

lemma acyclic_cons_iff (t) :
    (((slot (p :: ps)).obj R).obj t).Acyclic ↔
      QuasiIso (((slot ps).obj R).map (up p t)) :=
  (consLES p ps R t).quasiIso_f_iff.symm

/-- LES from composition. -/
def addLES (h : p + q = r) (t) :
    ComplexLES (expand p q r R h t) ((shrink R (le_r p q r h)).app t) := by
  rw [shrink_eq]
  exact (model p R (t - q.val)).composeLES' (model r R t) (model q R t)
    (R.mapIso (eqToIso (sub_add_eq p q r h t))) (up_square ..) _
    (by
      change R.map _ ≫ R.map _ = _
      rw [← R.map_comp]
      exact congrArg R.map (Subsingleton.elim ..))

variable {ps}

lemma acyclic_perm {qs} (h : ps.Perm qs) (t) :
    (((slot ps).obj R).obj t).Acyclic ↔ (((slot qs).obj R).obj t).Acyclic :=
  let e := ((perm h).app R).app t
  forall_congr' (fun n => exactAt_iff_of_quasiIsoAt e.hom n)

open HomologicalComplex

lemma crt_isIso (h : p + q = r) (t) (ha : (((slot [p,q]).obj R).obj t).Acyclic)
    (n) :
    IsIso (biprod.lift (homologyMap ((shrink R (le_l p q r h)).app t) n)
      (homologyMap ((shrink R (le_r p q r h)).app t) n)) := by
  have : QuasiIso (((slot [p]).obj R).map (up q t)) :=
    (acyclic_cons_iff ..).mp ((acyclic_perm R (.swap ..) t).mp ha)
  refine (addLES p q r R h t).isIso_lift
    (fun i => homologyMap ((shrink R (le_l p q r h)).app t) i) (fun i => ?_) n
  rw [← homologyMap_comp,expand_shrink]
  infer_instance

/-- Chinese remainders on cohomology. -/
def crt (h : p + q = r) (t) (ha : (((slot [p,q]).obj R).obj t).Acyclic) (n) :
    (((slot [r]).obj R).obj t).homology n ≅
      (((slot [p]).obj R).obj t).homology n ⊞ (((slot [q]).obj R).obj t).homology n :=
  @asIso _ _ _ _ _ (crt_isIso p q r R h t ha n)

end abelian
end Slot
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
