module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.AssaySupply
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Deck.DeckRows

/-!
# Assembling the shuffle category
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Deck

open scoped Ac Classical

/-- Expressions for stages (for universe control). -/
inductive Expr (B : Type)
| zero
| plus (x y : Expr B)
| unit
| tensor (x y : Expr B)
| reg
| bath (b : B)

variable {B : Type}

def model : Expr B → Stage B :=
  Expr.rec Stage.zero (fun _ _ => Stage.plus) Stage.unit (fun _ _ => Stage.tensor)
    Stage.reg Stage.bath

variable (F : Type) [Field F]

/-- Additive category. -/
def ac (B : Type) : Ac where
  Carrier := Expr B
  Hom x y := Arrow F (model x) (model y)
  id x := Arrow.id (model x)
  seq := Arrow.seq
  id_seq _ := Arrow.inj (by funext K; simp)
  seq_id _ := Arrow.inj (by funext K; simp)
  seq_assoc _ _ _ := Arrow.inj (by funext K; simp [Matrix.mul_assoc])
  add_seq _ _ _ := Arrow.inj (by funext K; simp [Matrix.mul_add])
  seq_add _ _ _ := Arrow.inj (by funext K; simp [Matrix.add_mul])
  zero := .zero
  id_zero := Arrow.ext (fun _ i => Empty.elim i)
  plus := .plus
  fst {x y} := (Arrow.inl (model x) (model y)).transpose
  snd {x y} := (Arrow.inr (model x) (model y)).transpose
  inl {x y} := Arrow.inl (model x) (model y)
  inr {x y} := Arrow.inr (model x) (model y)
  inl_fst x y := Arrow.inl_inl F (model x) (model y)
  inl_snd x y := Arrow.inl_inr F (model x) (model y)
  inr_fst x y := Arrow.inr_inl F (model x) (model y)
  inr_snd x y := Arrow.inr_inr F (model x) (model y)
  total x y := Arrow.total F (model x) (model y)

variable {F}

def Perm.iso {x y : ac F B} (p : Perm (model x) (model y)) : IsoA x y where
  hom := p.hom F
  inv := p.symm.hom F
  hom_inv := p.cancel
  inv_hom := p.symm.cancel

def interpret {x y : ac F B} (a : Mor x y) : Arrow F (model x) (model y) := a

instance : Tensor (ac F B) where
  tObj := Expr.tensor
  tMap a b := (interpret a).tensor (interpret b)
  tMap_aid x y := Arrow.tensor_id (model x) (model y)
  tMap_seq a a' b b' :=
    (interpret a).tensor_seq (interpret b) (interpret a') (interpret b')
  add_tMap a a' b := (interpret a).add_tensor (interpret b) (interpret a')
  tMap_add a b b' := (interpret a).tensor_add (interpret b) (interpret b')
  tAssoc x y z := Perm.iso (Perm.assoc (model x) (model y) (model z))
  tAssoc_nat a b c := Perm.assoc_nat (interpret a) (interpret b) (interpret c)
  tPentagon w x y z := Perm.pentagon F (model x) (model y) (model z) (model w)
  tBraid x y := Perm.iso (Perm.braid (model x) (model y))
  tBraid_nat a b := Perm.braid_nat (interpret a) (interpret b)
  tSymmetry x y := (Perm.braid (model x) (model y)).cancel
  tHexagon x y z := Perm.hexagon F (model x) (model y) (model z)
  tUnit := Expr.unit
  tLUnit x := Perm.iso (Perm.lunit (model x))
  tRUnit x := Perm.iso (Perm.runit (model x))
  tLUnit_nat a := Perm.lunit_nat (interpret a)
  tRUnit_nat a := Perm.runit_nat (interpret a)
  tTriangle x y := Perm.triangle F (model x) (model y)

variable [NumberField F]

instance : QLinear (ac F B) where
  isIso_nsmul_aid x n hn := Arrow.rational F (model x) n hn

instance : Rows (ac F B) where
  Grade := Grade B
  Active g x := Active (model x) g
  active_one := unit_data.1
  active_mul x y := (tensor_data x y).1
  active_sum x y := (plus_data x y).1
  dim g x := dim (model x) g
  dim_pos := Active.dim_pos
  dim_one := unit_data.2
  dim_mul x y := (tensor_data x y).2
  dim_sum x y := (plus_data x y).2
  dim_iso _ _ e := dim_iso (interpret e.hom) (interpret e.inv) e.hom_inv e.inv_hom

lemma active (A : Row (ac F B)) : Active (model A.obj) A.grade := A.active
lemma pure (A : Row (ac F B)) : Pure (model A.obj) A.grade := (active A).pure

variable (F B)

/-- The shuffle model satisfies the assay axioms. -/
def assay : Assay F B where
  C := ac F B
  Bare g := mass g = 0
  bare_one := rfl
  bare_mul := bare_mul
  reg := ⟨Expr.reg,red,reg_data.1⟩
  bare_reg := rfl
  dim_reg := reg_data.2
  bath b := ⟨Expr.bath b,letter b,(bath_data b).1⟩
  dim_bath b := (bath_data b).2
  dim_nat A := (active A).dim_nat
  generate := grade_induction

  I x := (model x).I
  ev a := (interpret a).ev
  inj := fun h => Arrow.inj h
  bd a := (interpret a).bd
  full {A D} h := (pure A).full (pure D) h
  ev_zero _ _ _ := rfl
  ev_aid x K := Arrow.ev_id (model x) K
  ev_seq a b := (interpret a).ev_seq (interpret b)
  ev_add _ _ _ := rfl

  size x := (model x).limited_I.2
  base := base
  card A := (active A).count
  regI := regI
  bathI := Stage.bathI
  oneI := oneI

  bipI x y := Stage.plusI (model x) (model y)
  ev_inl x y := Arrow.ev_inl F (model x) (model y)
  ev_inr x y := Arrow.ev_inr F (model x) (model y)
  ev_fst x y K i j := (Arrow.ev_inl F (model x) (model y) K j i).trans
    (if_congr eq_comm rfl rfl)
  ev_snd x y K i j := (Arrow.ev_inr F (model x) (model y) K j i).trans
    (if_congr eq_comm rfl rfl)

  Mix := Sh
  uniqueMix := Mix.unique
  assocMix := assoc
  swapMix g h := Mix.swap (mass g) (mass h)

  mulI A D := (pure A).mulI (pure D)
  ev_tMap {A D A' D'} gx hy a b K :=
    (pure A).ev_tensor (K := K) (pure D) (pure A') (pure D') gx hy (interpret a) (interpret b)
  ev_tAssoc A D E K n m :=
    (pure A).ev_assoc (K := K) F (pure D) (pure E) n m _ _ (assoc_matches n m)
  ev_tBraid A D K := (pure A).ev_braid (K := K) F (pure D)
  ev_tLUnit A K := (pure A).ev_lunit (K := K) F
  ev_tRUnit A K := (pure A).ev_runit (K := K) F

  Tape := Tape
  uniqueTape p {_} h := uniqueTape p h
  bathTape := bathTape
  mulTape p {_ _} m := join p m
  tape_assoc p {_ _ _} n m := tape_assoc p n m _ _ (assoc_matches n m)
  tape_swap p {_ _} m := tape_swap p m
  tape_left p {_} m := tape_left p m
  tape_right p {_} m := tape_right p m

  Pos := Pos
  label i := i.val.1
  posBare := pos_bare
  posBath := pos_letter
  labelBath := label_letter
  mulPos := mulPos
  labelL _ _ := rfl
  labelR _ _ := rfl
  readTape _ := .refl _
  readBath := readBath
  readL p {_ _} m := readL p m
  readR p {_ _} m := readR p m

end Deck

public theorem assaySupply : AssaySupply :=
  fun F _ _ B => ⟨Deck.assay B F, inferInstanceAs (IsLeftCancelMul (Deck.Grade B))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
