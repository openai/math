module
public import OAI.NumberTheory.BSD.C04.RF.Defs
public import OAI.NumberTheory.BSD.C04.BDiag.Stage
import OAI.NumberTheory.BSD.C03.TFree

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Function OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}

namespace OAI.NumberTheory.BSD

open BDiag

class AC.RFExact (A : AC) [A.Tensor] : Prop where
  closed {pr : Set Nat.Primes} (V : PlaceEnv A pr) :
    Closed (fun X => X.Full V) (.tape 1)

theorem PlaceEnv.closed [A.RFExact] (V : PlaceEnv A pr) :
    Closed (fun X => X.Full V) (.tape 1) :=
  AC.RFExact.closed V

omit [A.Tensor] in
private theorem rk_zero (B : A.Bundle) (h : Subsingleton B.fiber) : B.rank = 0 := by
  have e : (⊤ : B.fiber.Cut) = ⊥ :=
    bot_unique fun _ _ => Obj.Cut.mem_bot.mpr (h.elim _ _)
  rw [AC.Bundle.rank,Obj.vol,e,Obj.Cut.len_bot]

omit [A.Tensor] in
private theorem subsing (B : A.Bundle) (h : B.rank = 0) :
    Subsingleton B.obj ∧ Subsingleton B.fiber := by
  have hx : Subsingleton B.obj := B.free.subsingleton (B.vol_obj.trans h)
  have e : B.id = 0 := by ext; apply hx.elim
  have hy (a : B.fiber) : a = 0 := congrArg (fun f => f.fiber a) e
  exact ⟨hx,⟨fun a b => (hy a).trans (hy b).symm⟩⟩

theorem PlaceEnv.detect (V : PlaceEnv A pr) (i : RV) (hi : 0 < i.mass) :
    Detect (fun X => X.Full V) i := by
  intro X hx h j
  have hr := rk_zero (X.obj i) h
  rw [hx.toPre.rank] at hr
  apply subsing
  rw [hx.toPre.rank,(mul_eq_zero.mp hr).resolve_right hi.ne',zero_mul]

variable [A.RFExact] (V : PlaceEnv A pr)

@[implicit_reducible] def rfStage : Stage := V.closed.stage

instance : (rfStage V).Strict := by unfold rfStage; infer_instance

instance : (rfStage V).Bounded := by unfold rfStage; infer_instance

end OAI.NumberTheory.BSD

variable [A.RFExact] {V : PlaceEnv A pr} {X Y Z : (rfStage V).Obj}

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

@[implicit_reducible]
def rf (X : (rfStage V).Obj) : RDiag A pr := V.closed.diag X

theorem rfFull (X : (rfStage V).Obj) : X.rf.Full V := V.closed.good X

theorem rfPre (X : (rfStage V).Obj) : X.rf.Pre V := X.rfFull.toPre

@[simp] theorem rf_rho (X : (rfStage V).Obj) : X.rf.rho = X.vol :=
  V.closed.rank_eq X

theorem rf_rank (X : (rfStage V).Obj) (i) :
    (X.rf.obj i).rank = X.vol * i.mass := by rw [X.rfPre.rank,rf_rho]

def Hom.rf (f : X ⟶ₒ Y) : X.rf ⟶ᴰ Y.rf := V.closed.hom f

theorem Hom.rf_injective : Injective (rf (X := X) (Y := Y)) := V.closed.hom_injective

@[simp] theorem rf_id : X.id.rf = X.rf.id := V.closed.hom_id

@[simp] theorem Hom.rf_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    (g.comp f).rf = g.rf ∘ᴰ f.rf := V.closed.hom_comp g f

@[simp] theorem Hom.rf_add (f g : X ⟶ₒ Y) : (f + g).rf = f.rf + g.rf :=
  V.closed.hom_add f g

def rfAdd (X Y : (rfStage V).Obj) : (X ⟶ₒ Y) →+ (X.rf ⟶ᴰ Y.rf) :=
  AddMonoidHom.mk' Hom.rf Hom.rf_add

@[simp] theorem Hom.rf_zero : (0 : X ⟶ₒ Y).rf = 0 := map_zero (rfAdd X Y)

@[simp] theorem Hom.rf_neg (f : X ⟶ₒ Y) : (-f).rf = -f.rf := map_neg (rfAdd X Y) _

@[simp] theorem Hom.rf_sub (f g : X ⟶ₒ Y) : (f - g).rf = f.rf - g.rf :=
  map_sub (rfAdd X Y) _ _

@[simp] theorem Hom.rf_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ₒ Y)) :
    (∑ k ∈ s, f k).rf = ∑ k ∈ s, (f k).rf := map_sum (rfAdd X Y) f s

def Iso.rf (e : X ≅ₒ Y) : X.rf ≅ᴰ Y.rf := V.closed.iso e

@[simp] theorem Iso.rf_hom (e : X ≅ₒ Y) : e.rf.hom = e.hom.rf := rfl

theorem Iso.rf_injective : Injective (rf (X := X) (Y := Y)) := by
  intro e e' h
  have he : e.hom = e'.hom := Hom.rf_injective (congrArg BDiag.Iso.hom h)
  ext x
  exact DFunLike.congr_fun he x

@[simp] theorem Iso.rf_refl : (refl X).rf = .refl _ :=
  BDiag.Iso.hom_injective rf_id

@[simp] theorem Iso.rf_trans (e : X ≅ₒ Y) (e' : Y ≅ₒ Z) :
    (e.trans e').rf = e.rf.trans e'.rf :=
  BDiag.Iso.hom_injective (e'.hom.rf_comp e.hom)

@[simp] theorem Iso.rf_symm (e : X ≅ₒ Y) : e.symm.rf = e.rf.symm := by
  rw [← e.symm.rf.trans_refl, ← e.rf.trans_symm, ← BDiag.Iso.trans_assoc,
    ← rf_trans]
  simp

section
variable (X Y)

@[acproj] theorem rf_prod : (X ×ₒ Y).rf = (X.rf ×ᴰ Y.rf) := rfl

@[simp] theorem rf_fst : (X.fst Y).rf = X.rf.fst Y.rf :=
  V.closed.hom_fst X Y

@[simp] theorem rf_snd : (X.snd Y).rf = X.rf.snd Y.rf :=
  V.closed.hom_snd X Y

@[simp] theorem rf_inl : (X.inl Y).rf = X.rf.inl Y.rf :=
  V.closed.hom_inl X Y

@[simp] theorem rf_inr : (X.inr Y).rf = X.rf.inr Y.rf :=
  V.closed.hom_inr X Y

variable {ι : Type} [Finite ι] (U : ι → (rfStage V).Obj)

@[acproj] theorem rf_pi :
    ((rfStage V).pi U).rf = BDiag.pi (fun k => (U k).rf) := rfl

@[simp] theorem rf_eval (k) : (eval U k).rf = BDiag.piEval (fun j => (U j).rf) k :=
  V.closed.hom_eval U k

end
end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

@[implicit_reducible]
def BDiag.rfObj (x : RDiag A pr) (h : x.Full V) : (rfStage V).Obj :=
  V.closed.obj x h

@[acproj] theorem BDiag.rfObj_rf (x : RDiag A pr) (h : x.Full V) :
    (x.rfObj h).rf = x := rfl

@[simp] theorem BDiag.rfObj_vol (x : RDiag A pr) (h : x.Full V) : (x.rfObj h).vol = x.rho := rfl

def ofRFHom (X Y : (rfStage V).Obj) (f : X.rf ⟶ᴰ Y.rf) : X ⟶ₒ Y :=
  V.closed.ofHom X Y f

def ofRFIso (X Y : (rfStage V).Obj) (e : X.rf ≅ᴰ Y.rf) : X ≅ₒ Y :=
  V.closed.ofIso X Y e

@[simp] theorem ofRFIso_hom (X Y : (rfStage V).Obj) (e : X.rf ≅ᴰ Y.rf) :
    (ofRFIso X Y e).hom = ofRFHom X Y e.hom := rfl

@[simp] theorem rf_ofRFHom (X Y : (rfStage V).Obj) (f : X.rf ⟶ᴰ Y.rf) :
    (ofRFHom X Y f).rf = f :=
  V.closed.hom_ofHom f

@[simp] theorem rf_ofRFIso (X Y : (rfStage V).Obj) (e : X.rf ≅ᴰ Y.rf) :
    (ofRFIso X Y e).rf = e :=
  BDiag.Iso.hom_injective (rf_ofRFHom X Y e.hom)

@[simp] theorem ofRFHom_rf (f : X ⟶ₒ Y) : ofRFHom X Y f.rf = f :=
  Obj.Hom.rf_injective (rf_ofRFHom ..)

@[simp] theorem ofRFIso_rf (e : X ≅ₒ Y) : ofRFIso X Y e.rf = e :=
  Obj.Iso.rf_injective (rf_ofRFIso ..)

/-! ## Exact vertex functors -/

variable (V)

@[implicit_reducible]
def rfC (i : RV) : AddFun (rfStage V) A.C := V.closed.vertexC i

instance (i) : (rfC V i).Exact := by
  change (V.closed.vertexC i).Exact
  infer_instance

theorem rfC_faithful (i : RV) (hi : 0 < i.mass) : (rfC V i).Faithful :=
  V.closed.vertexC_faithful i (V.detect i hi)

@[implicit_reducible]
def rfG (i : RV) : AddFun (rfStage V) A.G := V.closed.vertexG i

instance (i) : (rfG V i).Exact := by
  change (V.closed.vertexG i).Exact
  infer_instance

theorem rfG_faithful (i : RV) (hi : 0 < i.mass) : (rfG V i).Faithful :=
  V.closed.vertexG_faithful i (V.detect i hi)

variable {V}

@[acproj] theorem rfC_obj (i) (X : (rfStage V).Obj) :
    (rfC V i).obj X = (X.rf.obj i).obj := rfl

theorem rfC_map (i) (f : X ⟶ₒ Y) :
    (rfC V i).map f = (f.rf.app i).obj := rfl

theorem rfC_mapIso (i) (e : X ≅ₒ Y) :
    (rfC V i).mapIso e = (e.rf.app i).obj := rfl

@[acproj] theorem rfG_obj (i) (X : (rfStage V).Obj) :
    (rfG V i).obj X = (X.rf.obj i).fiber := rfl

theorem rfG_map (i) (f : X ⟶ₒ Y) :
    (rfG V i).map f = (f.rf.app i).fiber := rfl

theorem rfG_mapIso (i) (e : X ≅ₒ Y) :
    (rfG V i).mapIso e = (e.rf.app i).fiber := rfl

variable (V)

instance : (rfC V (.tape 1)).Faithful :=
  rfC_faithful V _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

instance (B : Box) (w) : (rfC V (.slot B w)).Faithful :=
  rfC_faithful V _ B.m_pos

instance : (rfG V (.tape 1)).Faithful :=
  rfG_faithful V _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

instance (B : Box) (w) : (rfG V (.slot B w)).Faithful :=
  rfG_faithful V _ B.m_pos

end OAI.NumberTheory.BSD
