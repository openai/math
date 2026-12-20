module
public import OAI.NumberTheory.BSD.C04.RF.Stage
public import OAI.NumberTheory.BSD.Central.Arith.KLin

/-!
# Scalars on restriction families

For `k : A.KLin K`:

* `k.diag X` action by endomorphisms.
* `k.rf V` scalar system on `rfStage V`. Vertex functors linear.

Also includes endomorphism rings of diagrams (analogously to those of
bundles).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.BSD

variable {A : AC} {I : Type} {E : I → I → Type} {pr : Set Nat.Primes}
variable {K K' : Type*} [Semiring K] [Semiring K']

namespace OAI.NumberTheory.BSD.BDiag
variable (X : BDiag A E)

abbrev End := X ⟶ᴰ X

instance : One X.End := ⟨X.id⟩
instance : Mul X.End := ⟨Hom.comp⟩

instance : Ring X.End where
  mul_assoc := Hom.comp_assoc
  one_mul := Hom.id_comp
  mul_one := Hom.comp_id
  left_distrib := Hom.comp_add
  right_distrib := Hom.add_comp
  mul_zero := Hom.comp_zero
  zero_mul := Hom.zero_comp

def appEnd (i) : X.End →+* (X.obj i).End where
  toFun f := f.app i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem appEnd_apply (i) (f : X.End) : X.appEnd i f = f.app i := rfl

variable {X}

theorem Hom.one_def : (1 : X.End) = X.id := rfl

theorem Hom.mul_def (f g : X.End) : f * g = f ∘ᴰ g := rfl

@[simp] theorem Hom.one_app (i) : (1 : X.End).app i = 1 := rfl

@[simp] theorem Hom.mul_app (f g : X.End) (i) :
    (f * g).app i = f.app i * g.app i := rfl

@[simp] theorem Hom.pow_app (f : X.End) (n : ℕ) (i) :
    (f ^ n).app i = f.app i ^ n := map_pow (X.appEnd i) f n

@[simp] theorem Hom.natCast_app (n : ℕ) (i) :
    (n : X.End).app i = n := map_natCast (X.appEnd i) n

@[simp] theorem Hom.intCast_app (n : ℤ) (i) :
    (n : X.End).app i = n := map_intCast (X.appEnd i) n

end OAI.NumberTheory.BSD.BDiag

variable [A.Tensor]

namespace OAI.NumberTheory.BSD.AC.KLin

variable (k : A.KLin K) (X : BDiag A E)

def diag : K →+* X.End where
  toFun r := {
    app i := k.map (X.obj i) r
    natural e := (k.comm (X.map e) r).symm
  }
  map_zero' := BDiag.Hom.ext fun i => map_zero (k.map (X.obj i))
  map_one' := BDiag.Hom.ext fun i => map_one (k.map (X.obj i))
  map_add' r s := BDiag.Hom.ext fun i => map_add (k.map (X.obj i)) r s
  map_mul' r s := BDiag.Hom.ext fun i => map_mul (k.map (X.obj i)) r s

@[simp] theorem diag_app (r : K) (i) : (k.diag X r).app i = k.map (X.obj i) r := rfl

@[simp] theorem restrict_diag (φ : K' →+* K) :
    (k.restrict φ).diag X = (k.diag X).comp φ := rfl

variable {X} {Y : BDiag A E}

theorem diag_comm (f : X ⟶ᴰ Y) (r : K) :
    f ∘ᴰ k.diag X r = k.diag Y r ∘ᴰ f :=
  BDiag.Hom.ext fun i => k.comm (f.app i) r

end OAI.NumberTheory.BSD.AC.KLin

variable [A.RFExact]

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {V : PlaceEnv A pr} {X : (rfStage V).Obj}

def rfEnd (X : (rfStage V).Obj) : X.End ≃+* X.rf.End where
  toFun := Hom.rf
  invFun := ofRFHom X X
  left_inv := ofRFHom_rf
  right_inv := rf_ofRFHom X X
  map_mul' := Hom.rf_comp
  map_add' := Hom.rf_add

@[simp] theorem rfEnd_apply (f : X.End) : X.rfEnd f = f.rf := rfl

@[simp] theorem rfEnd_symm_apply (f : X.rf.End) :
    X.rfEnd.symm f = ofRFHom X X f := rfl

@[simp] theorem Hom.rf_one : (1 : X.End).rf = 1 := map_one X.rfEnd

@[simp] theorem Hom.rf_mul (f g : X.End) : (f * g).rf = f.rf * g.rf :=
  map_mul X.rfEnd f g

@[simp] theorem Hom.rf_pow (f : X.End) (n : ℕ) : (f ^ n).rf = f.rf ^ n :=
  map_pow X.rfEnd f n

@[simp] theorem Hom.rf_natCast (n : ℕ) : (n : X.End).rf = n := map_natCast X.rfEnd n

@[simp] theorem Hom.rf_intCast (n : ℤ) : (n : X.End).rf = n := map_intCast X.rfEnd n

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.AC.KLin

variable (k : A.KLin K) (V : PlaceEnv A pr)

/-- Scalars on the restriction family stage. -/
def rf : (rfStage V).Scalars K where
  map X := X.rfEnd.symm.toRingHom.comp (k.diag X.rf)
  comm {X Y} f r := by
    apply Hom.rf_injective
    change (f.comp (ofRFHom X X (k.diag X.rf r))).rf =
      ((ofRFHom Y Y (k.diag Y.rf r)).comp f).rf
    simp [diag_comm]

@[simp] theorem restrict_rf (φ : K' →+* K) :
    (k.restrict φ).rf V = (k.rf V).restrict φ := rfl

@[simp] theorem rf_map_rf (X : (rfStage V).Obj) (r : K) :
    ((k.rf V).map X r).rf = k.diag X.rf r :=
  rf_ofRFHom X X _

theorem linear_rfC (i) : (rfC V i).Linear (k.rf V) k.C.toScalars := by
  intro X r
  rw [rfC_map, rf_map_rf]
  rfl

theorem linear_rfG (i) : (rfG V i).Linear (k.rf V) k.G.toScalars := by
  intro X r
  rw [rfG_map, rf_map_rf]
  rfl

end OAI.NumberTheory.BSD.AC.KLin
