module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.TensorPP.InsertPP
public import OAI.NumberTheory.Langlands.TensorPP.OfCategory
public import OAI.NumberTheory.Langlands.TensorPP.PPPull
public import Mathlib.Data.Finset.Lattice.Fold
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Ctx.Coherence

/-! Positional insertion in generic cuts of arithmetic bundles. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ctx

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {α β : Type*} {x y z : Ctx α}

/-- Evaluation in bundles (definitionally `x.eval (C := R.B)`, unfolded). -/
abbrev evalA (x : Ctx α) (B : α → R.Bundle) : R.Bundle :=
  x.shape.fold R.unit Arith.Bundle.tensor (fun i => B (x.lab i))

lemma evalA_one (B : α → R.Bundle) : one.evalA B = R.unit := rfl
lemma evalA_leaf (B : α → R.Bundle) (a : α) : (leaf a).evalA B = B a := rfl
lemma evalA_pair (B : α → R.Bundle) :
    (x.pair y).evalA B = (x.evalA B).tensor (y.evalA B) := rfl

def Iso.cohObj (e : x.Iso y) (B : α → R.Bundle) :
    IsoA (x.evalA B).obj (y.evalA B).obj :=
  R.obj.iso (e.coh (C := R.B) B)

def Iso.cohGen (e : x.Iso y) (B : α → R.Bundle) :
    IsoA (x.evalA B).gen (y.evalA B).gen :=
  (x.evalA B).mapIso (y.evalA B) (e.cohObj B)

namespace Iso
open Arith
variable (B : α → R.Bundle)

lemma cohGen_integral (e : x.Iso y) :
    (x.evalA B).Integral (y.evalA B) (e.cohGen B).hom :=
  Bundle.integral_map _ _ _

lemma cohGen_inv_integral (e : x.Iso y) :
    (y.evalA B).Integral (x.evalA B) (e.cohGen B).inv :=
  Bundle.integral_map _ _ _

lemma cohGen_refl : (refl x).cohGen B = .refl _ := by
  unfold cohGen cohObj
  erw [coh_refl]
  exact IsoA.ext (Bundle.map_aid _)

lemma cohGen_trans (e : x.Iso y) (f : y.Iso z) :
    (e.trans f).cohGen B = (e.cohGen B).trans (f.cohGen B) := by
  unfold cohGen cohObj
  erw [coh_trans]
  exact IsoA.ext (Bundle.map_seq _ (y.evalA B) _ _ _)

lemma cohGen_pair {w : Ctx α} (e : x.Iso y) (f : z.Iso w) :
    (e.pair f).cohGen B = (e.cohGen B).tensor (f.cohGen B) := by
  unfold cohGen cohObj
  erw [coh_pair]
  exact IsoA.ext (Bundle.map_tensor (x.evalA B) (z.evalA B) (y.evalA B) (w.evalA B)
    (e.cohObj B).hom (f.cohObj B).hom)

lemma cohGen_assoc :
    (assoc x y z).cohGen B =
      tAssoc (x.evalA B).gen (y.evalA B).gen (z.evalA B).gen := by
  unfold cohGen cohObj
  erw [coh_assoc]
  exact IsoA.ext (Bundle.map_tAssoc_hom (x.evalA B) (y.evalA B) (z.evalA B))

lemma cohGen_braid :
    (braid x y).cohGen B = tBraid (x.evalA B).gen (y.evalA B).gen := by
  unfold cohGen cohObj
  erw [coh_braid]
  exact IsoA.ext (Bundle.map_tBraid_hom (x.evalA B) (y.evalA B))

lemma cohGen_lunit : (lunit x).cohGen B = tLUnit (x.evalA B).gen := by
  unfold cohGen cohObj
  erw [coh_lunit]
  exact IsoA.ext (Bundle.map_tLUnit_hom (x.evalA B))

lemma cohGen_runit : (runit x).cohGen B = tRUnit (x.evalA B).gen := by
  unfold cohGen cohObj
  erw [coh_runit]
  exact IsoA.ext (Bundle.map_tRUnit_hom (x.evalA B))

lemma cohGen_relabel (e : x.Iso y) (f : α → β) (C : β → R.Bundle) :
    (e.relabel f).cohGen C = e.cohGen (fun a => C (f a)) := by
  unfold cohGen cohObj
  erw [coh_relabel]

lemma cohGen_symm (e : x.Iso y) : e.symm.cohGen B = (e.cohGen B).symm := by
  unfold cohGen cohObj
  erw [coh_symm]
  rfl

end Iso

namespace Emb

local notation "pp" => TensorPP.pull (TensorPP.ofCategory R.G) R.genT

/-- Cylinder a generic subobject along a positional embedding. -/
def insertA (e : x.Emb y) (B : α → R.Bundle) (X : (x.evalA B).Cut) : (y.evalA B).Cut :=
  (pp).insert e B X

variable (B : α → R.Bundle)

lemma insertA_refl (X : (x.evalA B).Cut) : (refl x).insertA B X = X :=
  (pp).insert_refl x B X

lemma insertA_trans (e : x.Emb y) (f : y.Emb z) (X : (x.evalA B).Cut) :
    (e.trans f).insertA B X = f.insertA B (e.insertA B X) :=
  (pp).insert_trans e f B X

lemma insertA_relabel (e : x.Emb y) (f : α → β) (C : β → R.Bundle)
    (X : ((x.relabel f).evalA C).Cut) :
    (e.relabel f).insertA C X = e.insertA (fun a => C (f a)) X :=
  (pp).insert_relabel e f C X

lemma insertA_iso (e : x.Iso y) (X : (x.evalA B).Cut) :
    e.emb.insertA B X = (e.cohGen B).hom.push X :=
  (pp).insert_iso e B X

lemma insertA_inl (X : (x.evalA B).Cut) :
    (inl x y).insertA B X = (tRight (y.evalA B).gen).sub X :=
  ((pp).insert_inl x y B X).trans (Mor.aid_push ((tRight (y.evalA B).gen).sub X))

lemma insertA_inr (X : (y.evalA B).Cut) :
    (inr x y).insertA B X = (tLeft (x.evalA B).gen).sub X := by
  have h : inr x y = (inl y x).trans (Iso.braid y x).emb := rfl
  rw [h, insertA_trans, insertA_inl, insertA_iso, Iso.cohGen_braid,
    ← Sb.tensor_top, Sb.braid_push_tensor, Sb.top_tensor]

variable (e : x.Emb y) (X Y : (x.evalA B).Cut)

lemma insertA_mono : Monotone (e.insertA B) :=
  (pp).insert_mono e B

@[simp] lemma insertA_top : e.insertA B ⊤ = ⊤ :=
  (pp).insert_top e B

@[simp] lemma insertA_bot : e.insertA B ⊥ = ⊥ :=
  (pp).insert_bot e B

@[simp] lemma insertA_inf :
    e.insertA B (X ⊓ Y) = e.insertA B X ⊓ e.insertA B Y :=
  (pp).insert_inf e B X Y

@[simp] lemma insertA_sup :
    e.insertA B (X ⊔ Y) = e.insertA B X ⊔ e.insertA B Y :=
  (pp).insert_sup e B X Y

lemma insertA_split (s : e.Split) :
    e.insertA B X = (s.iso.cohGen B).hom.push ((tRight (s.rest.evalA B).gen).sub X) := by
  rw [← insertA_iso, ← insertA_inl, ← insertA_trans]
  have h : (inl x s.rest).trans s.iso.emb = e := ext s.spec
  rw [h]

@[simp] lemma insertA_finset_inf {ι : Type*} (s : Finset ι) (f : ι → (x.evalA B).Cut) :
    e.insertA B (s.inf f) = s.inf fun i => e.insertA B (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all

@[simp] lemma insertA_finset_sup {ι : Type*} (s : Finset ι) (f : ι → (x.evalA B).Cut) :
    e.insertA B (s.sup f) = s.sup fun i => e.insertA B (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all

end Emb

abbrev space (c : Ctx R.Bundle) := c.evalA (fun A => A)

end OAI.NumberTheory.Langlands.Ctx
