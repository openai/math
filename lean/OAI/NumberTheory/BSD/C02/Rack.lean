module
public import OAI.NumberTheory.BSD.C02.Slot
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C02

structure Catalog (S : Type) where
  kind : Type
  alphabet : kind → Slot
  site : kind → S

structure Rack {S : Type} (C : Catalog S) where
  Pos : Type
  [fin : Fintype Pos]
  kind : Pos → C.kind
  slot : Slot
  decode : slot ≃ ((i : Pos) → C.alphabet (kind i))

attribute [instance] Rack.fin

namespace Rack

variable {S : Type} {C : Catalog S}

instance : CoeSort (Rack C) Type := ⟨fun R => R.slot⟩

def get (R : Rack C) (x : R) (i : R.Pos) : Σ k : C.kind, C.alphabet k :=
  ⟨_, R.decode x i⟩

theorem get_injective (R : Rack C) : Function.Injective R.get := fun _ _ h =>
  R.decode.injective (funext fun i => eq_of_heq (Sigma.mk.inj (congrFun h i)).2)

theorem get_eq_get (R : Rack C) (x y : R) (i : R.Pos) :
    R.get x i = R.get y i ↔ R.decode x i = R.decode y i := by
  simp only [get, Sigma.mk.inj_iff, true_and, heq_eq_eq]

@[implicit_reducible] def single (k : C.kind) : Rack C where
  Pos := Unit
  kind _ := k
  slot := C.alphabet k
  decode := (Equiv.funUnique Unit (C.alphabet k)).symm

instance : One (Rack C) := ⟨{
  Pos := Empty
  kind := Empty.elim
  slot := 1
  decode := ⟨fun _ i => Empty.elim i, fun _ => (), fun _ => rfl,
    fun _ => funext fun i => Empty.elim i⟩
}⟩

instance : Mul (Rack C) := ⟨fun R T => {
  Pos := R.Pos ⊕ T.Pos
  kind := Sum.elim R.kind T.kind
  slot := R.slot * T.slot
  decode := (R.decode.prodCongr T.decode).trans
    (Equiv.sumPiEquivProdPi fun i => C.alphabet (Sum.elim R.kind T.kind i)).symm
}⟩

@[implicit_reducible] def pi {I : Type} [Fintype I] [DecidableEq I] (R : I → Rack C) :
    Rack C where
  Pos := Σ i, (R i).Pos
  kind i := (R i.1).kind i.2
  slot := .of ((i : I) → R i)
  decode := (Equiv.piCongrRight fun i => (R i).decode).trans
    (Equiv.piCurry fun i j => C.alphabet ((R i).kind j)).symm

variable {R T V W : Rack C}

@[simp] theorem get_single (k : C.kind) (x : single k) (i) :
    (single k).get x i = ⟨k,x⟩ := rfl

@[simp] theorem get_mul_inl (x : ↥(R*T)) (i) :
    (R*T).get x (Sum.inl i) = R.get x.1 i := rfl

@[simp] theorem get_mul_inr (x : ↥(R*T)) (i) :
    (R*T).get x (Sum.inr i) = T.get x.2 i := rfl

@[simp] theorem get_pi {I : Type} [Fintype I] [DecidableEq I] (R : I → Rack C)
    (x : pi R) (j) : (pi R).get x j = (R j.1).get (x j.1) j.2 := rfl

structure Iso (R T : Rack C) where
  pos : R.Pos ≃ T.Pos
  kind_eq : ∀ i, T.kind (pos i) = R.kind i
  perm : R ≃ T
  comm : ∀ x i, T.get (perm x) (pos i) = R.get x i

namespace Iso

attribute [simp] kind_eq comm

theorem pos_injective : Function.Injective (@pos _ _ R T) := by
  rintro ⟨p,k,e,h⟩ ⟨p',k',e',h'⟩ hpos
  change p = p' at hpos
  subst p'
  have : e = e' := by
    apply Equiv.ext
    intro x
    apply T.get_injective
    funext j
    obtain ⟨i,rfl⟩ := p.surjective j
    exact (h x i).trans (h' x i).symm
  subst e'
  rfl

@[ext (iff := false)] theorem ext {e f : R.Iso T} (h : ∀ i, e.pos i = f.pos i) : e = f :=
  pos_injective (Equiv.ext h)

instance : Fintype (R.Iso T) := by
  classical
  exact Fintype.ofInjective (fun e => ⇑e.pos) fun _ _ h => ext (congrFun h)

def ofPos (pos : R.Pos ≃ T.Pos) (kind_eq : ∀ i, T.kind (pos i) = R.kind i) :
    R.Iso T where
  pos := pos
  kind_eq := kind_eq
  perm := R.decode.trans ((pos.piCongr fun i =>
    Equiv.cast (by rw [kind_eq i])).trans T.decode.symm)
  comm := by
    intro x i
    simp only [Equiv.trans_apply, get, Equiv.apply_symm_apply, Equiv.piCongr_apply_apply]
    exact Sigma.mk.inj_iff.mpr ⟨kind_eq i, cast_heq _ _⟩

@[simp] theorem ofPos_pos (pos : R.Pos ≃ T.Pos) (kind_eq) :
    (ofPos (R := R) (T := T) pos kind_eq).pos = pos := rfl

def refl (R : Rack C) : R.Iso R :=
  ⟨.refl _, fun _ => rfl, .refl _, fun _ _ => rfl⟩

def trans (e : R.Iso T) (f : T.Iso V) : R.Iso V :=
  ⟨e.pos.trans f.pos, fun _ => (f.kind_eq _).trans (e.kind_eq _), e.perm.trans f.perm,
    fun _ _ => (f.comm _ _).trans (e.comm _ _)⟩

def symm (e : R.Iso T) : T.Iso R where
  pos := e.pos.symm
  kind_eq i := by rw [← e.kind_eq, Equiv.apply_symm_apply]
  perm := e.perm.symm
  comm x i := by rw [← e.comm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def prod (e : R.Iso T) (f : V.Iso W) : (R*V).Iso (T*W) where
  pos := e.pos.sumCongr f.pos
  kind_eq := by rintro (i|i); exact e.kind_eq i; exact f.kind_eq i
  perm := e.perm.prodCongr f.perm
  comm := by rintro x (i|i); exact e.comm x.1 i; exact f.comm x.2 i

def assoc (R T V : Rack C) : (R*T*V).Iso (R*(T*V)) where
  pos := .sumAssoc _ _ _
  kind_eq := by rintro ((_|_)|_) <;> rfl
  perm := .prodAssoc _ _ _
  comm := by rintro _ ((_|_)|_) <;> rfl

def leftUnit (R : Rack C) : (1*R).Iso R where
  pos := .emptySum Empty R.Pos
  kind_eq := by rintro (_|_); contradiction; rfl
  perm := .punitProd R
  comm := by rintro _ (_|_); contradiction; rfl

def rightUnit (R : Rack C) : (R*1).Iso R where
  pos := .sumEmpty R.Pos Empty
  kind_eq := by rintro (_|_); rfl; contradiction
  perm := .prodPUnit R
  comm := by rintro _ (_|_); rfl; contradiction

def swap (R T : Rack C) : (R*T).Iso (T*R) where
  pos := .sumComm _ _
  kind_eq := by rintro (_|_) <;> rfl
  perm := .prodComm _ _
  comm := by rintro _ (_|_) <;> rfl

variable {I : Type} [Fintype I] [DecidableEq I] {A B : I → Rack C}

def pi (e : ∀ i, (A i).Iso (B i)) : (Rack.pi A).Iso (Rack.pi B) where
  pos := .sigmaCongrRight fun i => (e i).pos
  kind_eq p := (e p.1).kind_eq p.2
  perm := .piCongrRight fun i => (e i).perm
  comm x p := (e p.1).comm (x p.1) p.2

@[simp] theorem refl_pos (R : Rack C) :
    (refl R).pos = Equiv.refl _ := rfl

@[simp] theorem refl_perm (R : Rack C) :
    (refl R).perm = Equiv.refl _ := rfl

@[simp] theorem symm_pos (e : R.Iso T) :
    (symm e).pos = e.pos.symm := rfl

@[simp] theorem symm_perm (e : R.Iso T) :
    (symm e).perm = e.perm.symm := rfl

@[simp] theorem trans_pos (e : R.Iso T) (f : T.Iso V) :
    (trans e f).pos = e.pos.trans f.pos := rfl

@[simp] theorem trans_perm (e : R.Iso T) (f : T.Iso V) :
    (trans e f).perm = e.perm.trans f.perm := rfl

@[simp] theorem prod_pos_apply (e : R.Iso T) (f : V.Iso W) (x) :
    (prod e f).pos x = e.pos.sumCongr f.pos x := rfl

@[simp] theorem prod_pos_symm_apply (e : R.Iso T) (f : V.Iso W) (x) :
    (prod e f).pos.symm x = (e.pos.sumCongr f.pos).symm x := rfl

@[simp] theorem prod_perm_apply (e : R.Iso T) (f : V.Iso W) (x) :
    (prod e f).perm x = e.perm.prodCongr f.perm x := rfl

@[simp] theorem prod_perm_symm_apply (e : R.Iso T) (f : V.Iso W) (x) :
    (prod e f).perm.symm x = (e.perm.prodCongr f.perm).symm x := rfl

@[simp] theorem assoc_pos_apply (R T V : Rack C) (x) :
    (assoc R T V).pos x = Equiv.sumAssoc R.Pos T.Pos V.Pos x := rfl

@[simp] theorem assoc_pos_symm_apply (R T V : Rack C) (x) :
    (assoc R T V).pos.symm x = (Equiv.sumAssoc R.Pos T.Pos V.Pos).symm x := rfl

@[simp] theorem assoc_perm_apply (R T V : Rack C) (x) :
    (assoc R T V).perm x = Equiv.prodAssoc R T V x := rfl

@[simp] theorem assoc_perm_symm_apply (R T V : Rack C) (x) :
    (assoc R T V).perm.symm x = (Equiv.prodAssoc R T V).symm x := rfl

@[simp] theorem leftUnit_pos_apply (R : Rack C) (x) :
    (leftUnit R).pos x = Equiv.emptySum Empty R.Pos x := rfl

@[simp] theorem leftUnit_pos_symm_apply (R : Rack C) (x) :
    (leftUnit R).pos.symm x = (Equiv.emptySum Empty R.Pos).symm x := rfl

@[simp] theorem leftUnit_perm_apply (R : Rack C) (x) :
    (leftUnit R).perm x = Equiv.punitProd R x := rfl

@[simp] theorem leftUnit_perm_symm_apply (R : Rack C) (x) :
    (leftUnit R).perm.symm x = (Equiv.punitProd R).symm x := rfl

@[simp] theorem rightUnit_pos_apply (R : Rack C) (x) :
    (rightUnit R).pos x = Equiv.sumEmpty R.Pos Empty x := rfl

@[simp] theorem rightUnit_pos_symm_apply (R : Rack C) (x) :
    (rightUnit R).pos.symm x = (Equiv.sumEmpty R.Pos Empty).symm x := rfl

@[simp] theorem rightUnit_perm_apply (R : Rack C) (x) :
    (rightUnit R).perm x = Equiv.prodPUnit R x := rfl

@[simp] theorem rightUnit_perm_symm_apply (R : Rack C) (x) :
    (rightUnit R).perm.symm x = (Equiv.prodPUnit R).symm x := rfl

@[simp] theorem swap_pos_apply (R T : Rack C) (x) :
    (swap R T).pos x = Equiv.sumComm R.Pos T.Pos x := rfl

@[simp] theorem swap_pos_symm_apply (R T : Rack C) (x) :
    (swap R T).pos.symm x = (Equiv.sumComm R.Pos T.Pos).symm x := rfl

@[simp] theorem swap_perm_apply (R T : Rack C) (x) :
    (swap R T).perm x = Equiv.prodComm R T x := rfl

@[simp] theorem swap_perm_symm_apply (R T : Rack C) (x) :
    (swap R T).perm.symm x = (Equiv.prodComm R T).symm x := rfl

@[simp] theorem pi_pos_apply (e : ∀ i, (A i).Iso (B i)) (x) :
    (pi e).pos x = Equiv.sigmaCongrRight (fun i => (e i).pos) x := rfl

@[simp] theorem pi_pos_symm_apply (e : ∀ i, (A i).Iso (B i)) (x) :
    (pi e).pos.symm x = (Equiv.sigmaCongrRight (fun i => (e i).pos)).symm x := rfl

@[simp] theorem pi_perm_apply (e : ∀ i, (A i).Iso (B i)) (x) :
    (pi e).perm x = Equiv.piCongrRight (fun i => (e i).perm) x := rfl

@[simp] theorem pi_perm_symm_apply (e : ∀ i, (A i).Iso (B i)) (x) :
    (pi e).perm.symm x = (Equiv.piCongrRight (fun i => (e i).perm)).symm x := rfl

@[simp] theorem symm_symm (e : R.Iso T) : e.symm.symm = e := rfl

@[simp] theorem trans_refl (e : R.Iso T) : e.trans (refl _) = e := rfl

@[simp] theorem refl_trans (e : R.Iso T) : (refl _).trans e = e := rfl

theorem trans_assoc (e : R.Iso T) (f : T.Iso V) (g : V.Iso W) :
    (e.trans f).trans g = e.trans (f.trans g) := rfl

@[simp] theorem trans_symm (e : R.Iso T) : e.trans e.symm = refl _ := by ext; simp

@[simp] theorem symm_trans (e : R.Iso T) : e.symm.trans e = refl _ := by ext; simp

end Iso

abbrev Aut (R : Rack C) := R.Iso R

instance : Group (R.Iso R) where
  one := .refl R
  mul e f := f.trans e
  inv := Iso.symm
  one_mul := Iso.trans_refl
  mul_one := Iso.refl_trans
  mul_assoc _ _ _ := rfl
  inv_mul_cancel := Iso.trans_symm

namespace Iso

@[simp] theorem one_pos : (1 : R.Aut).pos = .refl _ := rfl
@[simp] theorem one_perm : (1 : R.Aut).perm = .refl _ := rfl

@[simp] theorem mul_pos (e f : R.Aut) : (e*f).pos = f.pos.trans e.pos := rfl

@[simp] theorem mul_perm (e f : R.Aut) : (e*f).perm = f.perm.trans e.perm := rfl

@[simp] theorem inv_pos (e : R.Aut) : e⁻¹.pos = e.pos.symm := rfl

@[simp] theorem inv_perm (e : R.Aut) : e⁻¹.perm = e.perm.symm := rfl

end Iso
end Rack
end OAI.NumberTheory.BSD.C02
