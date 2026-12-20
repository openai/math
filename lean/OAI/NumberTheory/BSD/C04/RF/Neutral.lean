module
public import OAI.NumberTheory.BSD.C04.RF.Strong
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear
public import OAI.NumberTheory.BSD.Cat.ExactCriteria

/-!
# Restriction families and neutrals

* `rfN V w`: exact tape functor valued in neutrals.
* `X.rfTen M`, `f.rfTen g`: tensoring with neutrals.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.BSD OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor] [A.RFExact] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
variable {X Y Z : (rfStage V).Obj} {M N P : A.N.Obj}

namespace OAI.NumberTheory.BSD

variable (V) (w : ℝ)

@[implicit_reducible]
def rfN : AddFun (rfStage V) A.N where
  obj X := (X.rf.tape w).nobj (X.rfFull.tape_neutral w)
  map f := A.ofNbMap _ _ (f.rf.tape w)
  map_id _ := A.nbMap_injective (by simp)
  map_comp g f := A.nbMap_injective (by simp)
  map_add f g := A.nbMap_injective (by simp)

@[acproj] theorem nb_rfN_obj (X) : A.nb ((rfN V w).obj X) = X.rf.tape w := rfl

theorem nG_comp_rfN : A.nG.comp (rfN V w) = rfG V (.tape w) := rfl

instance : (rfN V w).Exact := by
  apply AddFun.Exact.of_comp A.nG
  rw [nG_comp_rfN]
  infer_instance

theorem rfN_scales : (rfN V w).Scales (max w 0) :=
  ⟨le_max_right _ _, (rfG_scales V (.tape w)).vol_obj⟩

theorem rfN_faithful (hw : 0 < w) : (rfN V w).Faithful :=
  (rfN_scales V w).faithful (lt_of_lt_of_le hw (le_max_left _ _)).ne'

instance : (rfN V 1).Faithful := rfN_faithful _ _ zero_lt_one

variable {V}

theorem nbMap_rfN (f : X ⟶ₒ Y) :
    A.nbMap ((rfN V w).map f) = f.rf.tape w :=
  A.nbMap_ofNbMap _

theorem nC_map_rfN (f : X ⟶ₒ Y) :
    A.nC.map ((rfN V w).map f) = (f.rf.tape w).obj :=
  A.nC_map_ofNbMap _

end OAI.NumberTheory.BSD

variable [A.Ntensor]

namespace OAI.NumberTheory.BSD

abbrev rfTenRight (V : PlaceEnv A pr) (M : A.N.Obj) :
    AddFun (rfStage V) (rfStage V) :=
  ((A.nb M).rfRten V (A.nb_neutral M)).rf

theorem rfTenRight_scales (V : PlaceEnv A pr) (M : A.N.Obj) :
    (rfTenRight V M).Scales M.vol :=
  (A.nb M).rfRten_scales _ _

end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

@[implicit_reducible]
def rfTen (X : (rfStage V).Obj) (M : A.N.Obj) : (rfStage V).Obj :=
  (rfTenRight V M).obj X

@[acproj] theorem rfTen_rf (X : (rfStage V).Obj) (M : A.N.Obj) :
    (X.rfTen M).rf = X.rf.rten (A.nb M) := rfl

@[simp] theorem vol_rfTen (X : (rfStage V).Obj) (M : A.N.Obj) :
    (X.rfTen M).vol = X.vol * M.vol :=
  ((rfTenRight_scales V M).vol_obj X).trans (mul_comm _ _)

namespace Hom

def rfTen (f : X ⟶ₒ Y) (g : M ⟶ₒ N) : X.rfTen M ⟶ₒ Y.rfTen N :=
  ofRFHom _ _ (f.rf.rten (A.nbMap g))

@[simp] theorem rfTen_rf (f : X ⟶ₒ Y) (g : M ⟶ₒ N) :
    (f.rfTen g).rf = f.rf.rten (A.nbMap g) :=
  rf_ofRFHom _ _ _

@[simp] theorem id_rfTen_id (X : (rfStage V).Obj) (M : A.N.Obj) :
    X.id.rfTen M.id = (X.rfTen M).id :=
  rf_injective (by simp; rfl)

@[simp] theorem rfTen_comp_rfTen (f' : Y ⟶ₒ Z) (g' : N ⟶ₒ P)
    (f : X ⟶ₒ Y) (g : M ⟶ₒ N) :
    f'.rfTen g' ∘ₒ f.rfTen g = (f' ∘ₒ f).rfTen (g' ∘ₒ g) :=
  rf_injective (by simp [acproj])

theorem add_rfTen (f f' : X ⟶ₒ Y) (g : M ⟶ₒ N) :
    (f + f').rfTen g = f.rfTen g + f'.rfTen g :=
  rf_injective (by simp [acproj, BDiag.Hom.add_rten])

theorem rfTen_add (f : X ⟶ₒ Y) (g g' : M ⟶ₒ N) :
    f.rfTen (g + g') = f.rfTen g + f.rfTen g' :=
  rf_injective (by simp [acproj, BDiag.Hom.rten_add])

end Hom

namespace Iso

def rfTen (e : X ≅ₒ Y) (d : M ≅ₒ N) : X.rfTen M ≅ₒ Y.rfTen N :=
  ofRFIso _ _ (e.rf.rten (A.nbIso d))

@[simp] theorem rfTen_rf (e : X ≅ₒ Y) (d : M ≅ₒ N) :
    (e.rfTen d).rf = e.rf.rten (A.nbIso d) :=
  rf_ofRFIso _ _ _

@[simp] theorem rfTen_hom (e : X ≅ₒ Y) (d : M ≅ₒ N) :
    (e.rfTen d).hom = e.hom.rfTen d.hom := rfl

@[simp] theorem refl_rfTen_refl (X : (rfStage V).Obj) (M : A.N.Obj) :
    (refl X).rfTen (refl M) = .refl (X.rfTen M) :=
  ext_hom (by simp)

@[simp] theorem rfTen_trans_rfTen (e : X ≅ₒ Y) (d : M ≅ₒ N)
    (e' : Y ≅ₒ Z) (d' : N ≅ₒ P) :
    (e.rfTen d).trans (e'.rfTen d') = (e.trans e').rfTen (d.trans d') :=
  ext_hom (by simp [trans_hom])

@[simp] theorem rfTen_symm (e : X ≅ₒ Y) (d : M ≅ₒ N) :
    (e.rfTen d).symm = e.symm.rfTen d.symm := by
  rw [← refl_trans (e.symm.rfTen _), ← symm_trans_self (e.rfTen d), trans_assoc,
    rfTen_trans_rfTen, trans_symm, trans_symm, refl_rfTen_refl, trans_refl]

end Iso
end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

theorem rfTenRight_map (M : A.N.Obj) (f : X ⟶ₒ Y) :
    (rfTenRight V M).map f = f.rfTen M.id := by
  apply Hom.rf_injective
  rw [Hom.rfTen_rf, A.nbMap_id]
  exact (A.nb M).rfRten_map_rf _ _ _

@[implicit_reducible]
def rfTenLeft (X : (rfStage V).Obj) :
    AddFun A.N (rfStage V) where
  obj M := X.rfTen M
  map g := X.id.rfTen g
  map_id _ := Hom.id_rfTen_id _ _
  map_comp g f := by simp
  map_add g f := Hom.rfTen_add _ _ _

theorem rfTenLeft_scales (X : (rfStage V).Obj) : (rfTenLeft X).Scales X.vol :=
  ⟨X.vol_nonneg, X.vol_rfTen⟩

theorem rfC_rfTen (i : RV) (f : X ⟶ₒ Y) (g : M ⟶ₒ N) :
    (rfC V i).map (f.rfTen g) = ((rfC V i).map f).tens (A.nC.map g) := by
  change ((f.rfTen g).rf.app i).obj = _
  rw [Hom.rfTen_rf]
  rfl

theorem rfG_rfTen (i : RV) (f : X ⟶ₒ Y) (g : M ⟶ₒ N) :
    (rfG V i).map (f.rfTen g) = ((rfG V i).map f).tens (A.nG.map g) := by
  change ((f.rfTen g).rf.app i).fiber = _
  rw [Hom.rfTen_rf]
  rfl

@[implicit_reducible]
def rfTenLeft_sqG (X : (rfStage V).Obj) (i : RV) :
    AddFun.Square (rfTenLeft X) ((rfG V i).obj X).tensLeft A.nG (rfG V i) where
  app _ := .refl _
  naturality f := by
    simp only [Iso.refl_hom, Hom.id_comp, Hom.comp_id]
    symm
    change (rfG V i).map (X.id.rfTen f) = _
    rw [rfG_rfTen, AddFun.map_id]
    rfl

instance (X : (rfStage V).Obj) : (rfTenLeft X).Exact :=
  AddFun.Exact.of_comp (rfG V (.tape 1)) (rfTenLeft_sqG X (.tape 1)).toNatIso.exact

theorem rfN_rfTen (w : ℝ) (f : X ⟶ₒ Y) (g : M ⟶ₒ N) :
    (rfN V w).map (f.rfTen g) = ((rfN V w).map f).tens g := by
  apply A.nG.injective_map
  exact rfG_rfTen (.tape w) f g

end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

def rfAssoc (X : (rfStage V).Obj) (M N : A.N.Obj) :
    (X.rfTen M).rfTen N ≅ₒ X.rfTen (M ⊗ₒ N) :=
  ofRFIso _ _ (X.rf.rAssoc (A.nb M) (A.nb N))

def rfUnit (X : (rfStage V).Obj) :
    X.rfTen A.N.unit ≅ₒ X :=
  ofRFIso _ _ X.rf.rUnit

@[simp] theorem rfAssoc_rf (X : (rfStage V).Obj) (M N : A.N.Obj) :
    (X.rfAssoc M N).rf = X.rf.rAssoc (A.nb M) (A.nb N) :=
  rf_ofRFIso _ _ _

@[simp] theorem rfUnit_rf (X : (rfStage V).Obj) :
    X.rfUnit.rf = X.rf.rUnit := rf_ofRFIso _ _ _

theorem rfAssoc_nat {M' N' : A.N.Obj}
    (f : X ⟶ₒ Y) (g : M ⟶ₒ M') (h : N ⟶ₒ N') :
    (Y.rfAssoc M' N').hom ∘ₒ (f.rfTen g).rfTen h =
    f.rfTen (g.tens h) ∘ₒ (X.rfAssoc M N).hom := by
  apply Hom.rf_injective
  rw [Hom.rf_comp, Hom.rf_comp, ← Iso.rf_hom, ← Iso.rf_hom,
    rfAssoc_rf, rfAssoc_rf, Hom.rfTen_rf, Hom.rfTen_rf, Hom.rfTen_rf, AC.nbMap_tens]
  exact BDiag.rAssoc_nat _ _ _

theorem rfUnit_nat (f : X ⟶ₒ Y) :
    Y.rfUnit.hom ∘ₒ f.rfTen A.N.unit.id =
    f ∘ₒ X.rfUnit.hom := by
  apply Hom.rf_injective
  rw [Hom.rf_comp, Hom.rf_comp, ← Iso.rf_hom, ← Iso.rf_hom,
    rfUnit_rf, rfUnit_rf, Hom.rfTen_rf, AC.nbMap_id]
  exact BDiag.rUnit_nat _

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.AC.KLin

variable {K : Type*} [Semiring K] (k : A.KLin K) (V)

theorem linear_rfN (w : ℝ) : (rfN V w).Linear (k.rf V) k.N.toScalars := by
  intro X r
  apply A.nG.injective_map
  rw [k.nG_linear]
  exact k.linear_rfG V (.tape w) _ _

theorem linear_rfTenRight (M : A.N.Obj) :
    (rfTenRight V M).Linear (k.rf V) (k.rf V) := by
  intro X r
  apply (rfN V 1).injective_map
  rw [k.linear_rfN, rfTenRight_map, rfN_rfTen, k.linear_rfN]
  exact (k.N.map_tens _ _ _).symm

variable {V}

theorem linear_rfTenLeft (X : (rfStage V).Obj) :
    (rfTenLeft X).Linear k.N.toScalars (k.rf V) := by
  intro M r
  change X.id.rfTen _ = (k.rf V).map (X.rfTen M) r
  apply (rfN V 1).injective_map
  rw [k.linear_rfN, rfN_rfTen, AddFun.map_id]
  exact (k.N.map_tens' _ _ _).symm

end OAI.NumberTheory.BSD.AC.KLin

namespace OAI.NumberTheory.BSD.AC.Map.RFAction

variable {B : AC} [B.Tensor] [B.RFExact] [B.Ntensor] {V' : PlaceEnv B pr}
variable {F : Map A B} [F.PresNeutral] [F.Monoidal] (s : F.RFAction V V')
variable {x y : (rfStage V').Obj} {m n : B.N.Obj}

@[implicit_reducible]
def tenLink (l : s.rf.Link X x) (k : F.N.Link M m) :
    s.rf.Link (X.rfTen M) (x.rfTen m) :=
  s.link ((s.dlink l).rten (F.nbLink k))

@[simp] theorem dlink_tenLink (l : s.rf.Link X x) (k : F.N.Link M m) :
    s.dlink (s.tenLink l k) = (s.dlink l).rten (F.nbLink k) :=
  s.dlink_link _

variable {l : s.rf.Link X x} {k : F.N.Link M m}
variable {l' : s.rf.Link Y y} {k' : F.N.Link N n}

theorem rel_rfTen {f : X ⟶ₒ Y} {g : M ⟶ₒ N} {f' : x ⟶ₒ y} {g' : m ⟶ₒ n}
    (hf : l.relHom l' f f') (hg : k.relHom k' g g') :
    (s.tenLink l k).relHom (s.tenLink l' k') (f.rfTen g) (f'.rfTen g') := by
  rw [s.dlink_relHom, dlink_tenLink, dlink_tenLink, Hom.rfTen_rf, Hom.rfTen_rf]
  exact ((s.dlink_relHom _ _ _ _).mp hf).rten (F.nbLink_relHom _ _ hg)

theorem rel_iso_rfTen {f : X ≅ₒ Y} {g : M ≅ₒ N} {f' : x ≅ₒ y} {g' : m ≅ₒ n}
    (hf : l.relIso l' f f') (hg : k.relIso k' g g') :
    (s.tenLink l k).relIso (s.tenLink l' k') (f.rfTen g) (f'.rfTen g') :=
  s.rel_rfTen hf.hom hg.hom

variable (l k l' k')

theorem tenLink_map (f : X ⟶ₒ Y) (g : M ⟶ₒ N) :
    (s.tenLink l k).map (s.tenLink l' k') (f.rfTen g) =
      (l.map l' f).rfTen (k.map k' g) :=
  s.rel_rfTen rfl rfl

end OAI.NumberTheory.BSD.AC.Map.RFAction
