module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.HarpMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate.CrateTensor

/-!
# Old tensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

@[instance_reducible] def duet (s) (c : Chord p A) (d : Chord p A') :
    h.glassOn L s (L.inclR.row A * L.inclR.row A') :=
  (h.glass L s (c s)).tensor (h.glass L s (d s))

lemma duet_clear (s) (c : Chord p A) (d : Chord p A') :
    (h.duet L s c d).Clear 0 := by
  have p := (h.glass_clear L s (c s)).tensor (h.glass_clear L s (d s))
  rw [add_zero] at p
  exact p

lemma duet_patch (s) (c : Chord p A) (d : Chord p A') :
    ((h.lyre L c).mul (h.lyre L d)).patch s =
      (h.duet L s c d).patch := by
  let x := h.duet L s c d
  let a := ((h.film L).proj s).space (L.inclR.row A * L.inclR.row A')
  change x.patch.act (Mat.id a) (Mat.id a) = x.patch
  rw [Patch.act, Mat.seq_id, Mat.id_seq]


lemma bound_id {R : Arith} (v : R.Place) [v.Central] {A : R.Bundle}
    (c d : Crate v A) (hle : c.x ≤ d.x) :
    v.HasBound (c.thread d (v.atL.map (aid _))) 0 := by
  rw [AF.map_aid, Crate.thread_aid, Crate.bound_connector, shift_zero]
  exact hle

lemma move_tensor {c : Chord p A} {d : Chord p A'} {e : Chord p (A*A')}
    (hc : ∀ᶠ s in haze.f, (c s).Good) (hd : ∀ᶠ s in haze.f, (d s).Good)
    (he : ∀ᶠ s in haze.f, (e s).Good)
    (heq : ∀ᶠ s in haze.f, (c s).x.tensor (d s).x = (e s).x) :
    ((h.lyre L c).mul (h.lyre L d)).Move (L.inclR.mulIso A A').hom (h.lyre L e) ∧
    (h.lyre L e).Move (L.inclR.mulIso A A').inv ((h.lyre L c).mul (h.lyre L d)) := by
  let f := aid (A*A').obj
  let r := GA.rUnit (Shelf D).one
  constructor
  · refine ⟨1, ?_⟩
    change ∀ᶠ s in haze.f, _
    filter_upwards [hc,hd,he,heq] with s hc hd he heq
    rw [duet_patch, lyre_patch]
    refine h.glass_move L (X := L.inclR.row A * L.inclR.row A')
      (Y := L.inclR.row (A*A')) (h.duet_clear L s c d) (h.glass_clear L s (e s))
      (Bundle.BoundedSlopes.tensor hc hd) he r f (a := 0) (by simp) ?_
    exact bound_id _ ((c s).tensor (d s)) (e s) heq.le

  · refine ⟨1, ?_⟩
    change ∀ᶠ s in haze.f, _
    filter_upwards [hc,hd,he,heq] with s hc hd he heq
    rw [duet_patch, lyre_patch]
    refine h.glass_move L (X := L.inclR.row (A*A'))
      (Y := L.inclR.row A * L.inclR.row A') (h.glass_clear L s (e s)) (h.duet_clear L s c d)
      he (Bundle.BoundedSlopes.tensor hc hd) r.inv f (a := 0) (by simp) ?_
    exact bound_id _ (e s) ((c s).tensor (d s)) heq.ge

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
