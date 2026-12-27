module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval

/-!
# Vector-unit evaluation with torsion coefficients at finite modulus

To evaluate a matrix over End(W mod m) at any coefficient group killed by m, use
additive generators. This agrees with the ordinary eval on integral matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 Log SharedCat

variable {M : ModuleCat.{0} ℤ} {m : ℕ} (k : m • 𝟙 M = 0)

namespace Mic

section
variable {C : Type*} [Category* C] [Abelian C]
variable (F : ModuleCat.{0} ℤ ⥤ C) [F.Additive] [PreservesColimitsOfSize.{0,0} F]

open CoeffMod

open Preadditive

def π (m) : EW.Z ⟶ cyc m := CoeffMod.cast (dvd_zero m)

instance (m) : Epi (π m) := inferInstanceAs (Epi (CoeffMod.cast (dvd_zero m)))

include k

lemma eq_zero (x : M) : (seq (dvd_zero m)).f ≫ EW.elt x = 0 := by
  suffices (m • 𝟙 EW.Z) ≫ EW.elt x = 0 by exact this
  rw [nsmul_comp, Category.id_comp]
  simpa [comp_nsmul] using congrArg (EW.elt x ≫ ·) k

def bar (x : M) : cyc m ⟶ M := (seq_exact _).desc _ (eq_zero k x)

@[reassoc] lemma π_bar (x : M) : π m ≫ bar k x = EW.elt x :=
  (seq_exact _).g_desc ..

lemma bar_add (x y : M) : bar k (x+y) = bar k x + bar k y := by
  rw [← cancel_epi (π m), comp_add,π_bar,π_bar,π_bar,map_add]

lemma bar_end (x : M) (f : M ⟶ M) : bar k x ≫ f = bar k (f x) := by
  rw [← cancel_epi (π m), π_bar_assoc, π_bar, EW.elt_comp]

omit [PreservesColimitsOfSize.{0,0} F] in
@[reassoc] lemma map_bar (x : M) : F.map (π m) ≫ F.map (bar k x) = EW.gen F x := by
  rw [← F.map_comp, π_bar]; rfl

lemma ext {A} {a b : F.obj M ⟶ A}
    (h : ∀ x : M, F.map (bar k x) ≫ a = F.map (bar k x) ≫ b) : a = b :=
  EW.ext F a b fun x => by rw [← map_bar k F x, Category.assoc,Category.assoc,h]

def run (a : End (F.obj (cyc m))) : M →+ (F.obj EW.Z ⟶ F.obj M) :=
  AddMonoidHom.mk' (fun x => F.map (π m) ≫ a ≫ F.map (bar k x))
    (by simp [bar_add, comp_add])

def useEnd (a : End (F.obj (cyc m))) : F.obj M ⟶ F.obj M := EW.desc F (run k F a)

@[reassoc] lemma bar_use (a : End (F.obj (cyc m))) (x : M) :
    F.map (bar k x) ≫ useEnd k F a = a ≫ F.map (bar k x) := by
  rw [← cancel_epi (F.map (π m)), map_bar_assoc]
  exact EW.gen_desc ..

def op : End (F.obj (cyc m)) →+* End (F.obj M) where
  toFun := useEnd k F
  map_zero' := ext k F (fun x => by rw [bar_use]; exact (zero_comp ..).trans (comp_zero ..).symm)
  map_add' a b := ext k F (fun x => by
    change _ = _ ≫ (useEnd k F a + useEnd k F b)
    rw [bar_use,comp_add,bar_use,bar_use]; exact add_comp ..)
  map_one' := ext k F (fun x => by rw [bar_use]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
  map_mul' a b := ext k F (fun x => by
    change _ = _ ≫ useEnd k F b ≫ useEnd k F a
    rw [bar_use_assoc,bar_use,bar_use]
    exact Category.assoc ..)

lemma comm (a : End (F.obj (cyc m))) (f : M ⟶ M) :
    op k F a ≫ F.map f = F.map f ≫ op k F a := by
  change useEnd k F a ≫ _ = _ ≫ useEnd k F a
  refine ext k F fun x => ?_
  rw [bar_use_assoc, ← F.map_comp_assoc, ← F.map_comp, bar_end, bar_use]

end

variable (R : Realization)
include k

lemma reduce (a : R.A) :
    op k R.coeff (R.reduce m a) = R.act M a :=
  ext k R.coeff fun _ => (bar_use ..).trans (R.act_naturality ..).symm

abbrev signal : Raw (End (R.Wmod m)) ⥤ R.sat.RAb :=
  Raw.baseChange (op k R.coeff) ⋙ Raw.evaluate _

@[instance_reducible]
def cell (X : Raw (End (R.Wmod m))) : Raw.Frame (op k R.coeff) X where
  __ := Raw.evaluateFrame ((Raw.baseChange (op k R.coeff)).obj X)

def trans (f : M ⟶ M) : signal k R ⟶ signal k R :=
  Raw.Frame.natTrans (cell k R) (cell k R) (R.coeff.map f) (fun _ => comm ..)

lemma trans_app (f : M ⟶ M) (X) :
    (trans k R f).app X = (cell k R X).transport (cell k R X) (R.coeff.map f) := rfl

@[reassoc] lemma incl_trans (f : M ⟶ M) (X i) :
    (cell k R X).incl i ≫ (trans k R f).app X =
      R.coeff.map f ≫ (cell k R X).incl i :=
  Raw.Frame.incl_transport _ _ _ (fun _ _ => comm ..) _

lemma trans_add (f g : M ⟶ M) :
    trans k R (f + g) = trans k R f + trans k R g :=
  NatTrans.ext (funext fun X => (cell k R X).incl_ext (fun i => by
    rw [incl_trans]
    change _ = _ ≫ ((trans k R f).app X + (trans k R g).app X)
    erw [Preadditive.comp_add,incl_trans,incl_trans]
    rw [R.coeff.map_add]; exact Preadditive.add_comp ..))

lemma trans_id :
    trans k R (𝟙 M) = 𝟙 _ :=
  NatTrans.ext (funext fun X => by rw [trans_app,R.coeff.map_id, Raw.Frame.transport_id]; rfl)

lemma trans_comp (f g : M ⟶ M) :
    trans k R (f ≫ g) = trans k R f ≫ trans k R g :=
  NatTrans.ext (funext fun X => by
    rw [NatTrans.comp_app,trans_app,trans_app,trans_app,R.coeff.map_comp]
    exact Raw.Frame.transport_comp _ _ _ _ _ (fun _ _ => comm ..))

abbrev into := Raw.baseChange (R.reduce m)

@[instance_reducible]
def earth (X : Raw R.A) : Raw.Frame ((op k R.coeff).comp (R.reduce m)) X where
  __ := cell k R ((into R).obj X)

def line : R.eval.obj M ≅ into R ⋙ signal k R :=
  Raw.Frame.natIso (R.evalFrame M) (earth k R) (Iso.refl _) (fun a => by
    simp [reduce])

@[reassoc] lemma incl_line (X i) :
    (R.evalFrame M X).incl i ≫ (line k R).hom.app X =
      (cell k R ((into R).obj X)).incl i :=
  ((R.evalFrame M X).incl_transport (earth k R X) (𝟙 _) (fun _ _ => by simp [reduce]) i).trans
   (Category.id_comp _)

lemma line_trans (f : M ⟶ M) (X) :
    (line k R).hom.app X ≫ (trans k R f).app ((into R).obj X) =
      (R.eval.map f).app X ≫ (line k R).hom.app X :=
  (R.evalFrame M X).incl_ext (fun i => by
    erw [incl_line_assoc,incl_trans,R.eval_incl_map_assoc,incl_line])

end Mic
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
