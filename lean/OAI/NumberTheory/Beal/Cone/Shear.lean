module
public import OAI.NumberTheory.Beal.Cone.Limit
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X : Type} [Finite X] [AddCommGroup X]

/-- The shear lets one compare increments when adding a tap at `p`,
without and with backs. -/
private theorem incr (b : Body L X) (R : Rows X) (p : Plane) (ε : ℝ)
    (hz : Holds b (tap L 0 id))
    (hshear : (b.comap Prod.fst + b.comap (fun x : X × X => x.1 + x.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε) :
    (b + tap L p id).cost R.env - b.cost R.env ≤
      (b + tap L p id).ord - b.ord + ε := by
  have hb := hz.sep (sep_tap _)
  refine le_of_tendsto (tendsto_delta R (hb.add_right _) hb) (.of_forall fun r => ?_)
  let d := view L (R.backs r)
  have hd : d.Sep := sep_view (R.backs_separates r)
  have m := mixing (b.sep_backed R r) hz id p
  have h := hshear id _ (hd.prod (sep_tap (L := L) (X := X) p))
  rw [comap_id,comap_id] at h
  have e (y : Body L (X × X)) :
      d.comap Prod.fst + (tap L p id).comap Prod.snd + (b.comap Prod.fst + y) =
      (b.backed R r).comap Prod.fst + y + (tap L p id).comap Prod.snd := by
    rw [show b.backed R r = b+d from rfl,comap_add]; ac_rfl
  rw [e,e, add_assoc _ (b.comap Prod.snd), ← comap_add,
    ord_prod (b.sep_backed R r) (hb.add_right _), comap_tap,Function.id_comp] at h
  have k := m.trans h
  rw [backed, add_right_comm, ← backed]
  linear_combination k

theorem cost_ge_ord (b : Body L X) (I : Sector) (p : Plane) (ε : ℝ)
    (hzero : b + tap L 0 id ≤ b)
    (hle : b ≤ tap L 0 id + tap L p id)
    (hshear : (b.comap Prod.fst + b.comap (fun x : X × X => x.1 + x.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε) :
    b.ord ≤ b.cost (.atom I X) +
      (dist 0 p - I.w {0, p}) * Real.log (Nat.card X) + ε := by
  have he : b + tap L p id = taps L {0,p} id := by
    rw [taps_insert,taps_singleton]
    refine le_antisymm ?_ (add_le_add ((le_add_of_nonneg_left b.nonneg).trans hzero) le_rfl)
    refine (add_le_add hle le_rfl).trans ?_
    rw [add_assoc,tap_add_self]
  have hs : ({0,p} : Finset Plane).Nonempty := Finset.insert_nonempty ..
  have h := incr b (Rows.atom I X) p ε hzero hshear
  rw [he,Rows.env_atom,cost_atom L X I hs, ord_taps L X hs,Flat.Cap.width_pair] at h
  linear_combination h

end OAI.NumberTheory.Beal.Cone.Proof
