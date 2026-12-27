module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Specs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dress.Peel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlainGlue

/-!
# Plain rectangle gauges

We realize the explicit scalar rectangle matrices as gauges on
corresponding cells. Here we spell out compatibility with the spectator
isomorphisms and derive their unit law. Compatibility with increases
and the local capture formula go in separate files.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4
open Log P2

namespace Context
variable (C : Context)

noncomputable def plainGauge (D : C.R.Rect) : C.PlainGauge D := by
  exact PlainBasis.gauge C D

/-- Plain scalar rectangle cell with the explicit gauge. -/
@[expose, instance_reducible] def plain (D : C.R.Rect) : Dress C :=
  Dress.as (C.plainCell D) D.live (C.plainGauge D)

variable {C} {D E F : C.R.Rect}

namespace Plain

theorem valid (hd : C.Plain D) : (C.plain D).Valid := by
  exact PlainBasis.valid hd

theorem glue_vec (hd : C.Plain D) (he : C.Plain E) (h : D.Glue E F) (i j) :
    (Dress.peel (C.plain D) (C.plain E) (C.plain F)).vec
      ((C.plain D).raw.dot i) ((C.plain E).raw.dot j) =
      (C.plain F).raw.dot (h.physical.pair i j) := by
  exact PlainBasis.glue_vec hd he h i j

theorem peel (hd : C.Plain D) (he : C.Plain E) (h : D.Glue E F) :
    Dress.Peel (C.plain D) (C.plain E) (C.plain F) := by
  refine ⟨hd.valid, he.valid, (hd.glue he h).valid, h.disjoint, rfl, TCell.ext rfl (add_zero _).symm ?_⟩
  rw [← h.plus_eq]
  change LegTwist.rectangle (D.pole + E.pole - fun _ => C.R.ref) =
    (LegTwist.rectangle D).boxplus C.R.ref (LegTwist.rectangle E)
  rw [add_sub_assoc, map_add, map_sub, LegTwist.boxplus_eq]
  rfl

@[expose] def label (hd : C.Plain D) (he : C.Plain E) (h : D.Glue E F) :
    (Dress.peel (C.plain D) (C.plain E) (C.plain F)).Label :=
  (hd.peel he h).tight.label h.physical.equiv
    (fun _ _ => C.specs_glue_proj h ..) (hd.glue_vec he h)

end Plain

variable (C)

/-- Empty scalar cell. -/
abbrev bare : Dress C := C.plain Box.base

theorem bare_valid : C.bare.Valid := Plain.base.valid

theorem bare_support : C.bare.support = ∅ := Box.live_base

theorem bare_cell : C.bare.cell = TCell.nominal C.R.ref := rfl

end Context

private theorem idempotent {R : Type*} [Ring R] {X Y : Raw R} {K : Knot X Y X}
    (t : K.Tight) [Subsingleton Y.shape] (e : ∀ j k, Y.proj j k = 1) (j : Y.shape)
    (h : ∀ i k, K.vec (K.vec (X.dot i) (Y.dot k)) (Y.dot j) = K.vec (X.dot i) (Y.dot k))
    (v : Vec X) : K.vec v (Y.dot j) = v := by
  let pair : X.shape ≃ (X.shape × Y.shape) :=
    ⟨(·,j),Prod.fst,fun _ => rfl,fun _ => Prod.ext rfl (Subsingleton.elim ..)⟩
  let f : X ⟶ X := Raw.hom (Matrix.of fun x i => K.hom.matrix x (pair i))
    (by
      ext x i
      have r := congrArg (fun f => f.matrix x (pair i)) t.grid_hom
      erw [Proj.Hom.matrix_comp, Matrix.mul_apply, ← Equiv.sum_comp pair] at r
      simpa [pair,e,Matrix.mul_apply] using r)
    (Matrix.ext fun x i => congrArg (· x (pair i)) K.hom.left_matrix)
  have m (w : Vec X) : K.vec w (Y.dot j) = w.ap f := by
    refine Vec.ext (Proj.Hom.ext_matrix (Matrix.ext fun x _ => ?_))
    change (K.hom.matrix * mkron w.hom.matrix (Y.dot j).hom.matrix) x ((),()) =
      (f.matrix * w.hom.matrix) x ()
    erw [Matrix.mul_apply, ← Equiv.sum_comp pair]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change f.matrix x i * (_ * Y.proj j j) = _
    rw [e, mul_one]
    rfl
  rw [m, show f = 𝟙 _ from t.detect (fun i k => by rw [← m,h,Vec.ap_id]), Vec.ap_id]

namespace Dress.Valid
variable {C : Context} {X : Dress C}

theorem bare (h : X.Valid) : Peel X C.bare X :=
  ⟨h, C.bare_valid, h, by simp [C.bare_support], rfl, by simp [C.bare_cell]⟩

theorem bare_vec (h : X.Valid) (v : Vec X.raw) (j) :
    (peel X C.bare X).vec v (C.bare.raw.dot j) = v := by
  let : Unique C.bare.raw.shape := C.specs_base_unique
  refine idempotent h.bare.tight C.specs_base_proj j (fun i k => ?_) v
  rw [h.bare.rotates C.bare_valid.bare h.bare h.bare h.bare.disjoint]
  have l : (peel C.bare C.bare C.bare).Label :=
    Context.Plain.base.label .base (Box.glue_base _)
  rw [l.vec_dot, Subsingleton.elim (l.e _) k]

@[expose] def bareLabel (h : X.Valid) : (peel X C.bare X).Label := by
  letI : Unique C.bare.raw.shape := C.specs_base_unique
  let e : X.raw.shape × C.bare.raw.shape ≃ X.raw.shape :=
    ⟨Prod.fst,(·,default),fun _ => Prod.ext rfl (Subsingleton.elim ..),fun _ => rfl⟩
  refine h.bare.tight.label e ?_ (fun i j => bare_vec h _ j)
  intro p q
  rw [show C.bare.raw.proj _ _ = 1 from C.specs_base_proj _ _, mul_one]
  rfl

end Dress.Valid
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
