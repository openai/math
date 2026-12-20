module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Plot
import OAI.NumberTheory.BSD.RADCOM.C05.Post.PP

/-! The lift formula for a record, in terms of prior images and a
coefficient cut, is a PP term. -/

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

public theorem tapeTerms : TapeTerms where
  fresh {T} _ {C} _ _ _ _ _ _ _ _ _ {W} _ {Λ} _ {R M X π a} h r {U} hu := by
    have base := (h.u r).tgt
    have prev := Term.sup_finset (a := Finset.univ.filter fun q => q < r)
      base (fun q _ => (h.u q).im)
    have coeff : Term W M.axes (plain X.total).single
        (fun t F A => U * (W.X t F A).full) := by
      have pt : W.At M.axes ∅ 0 := (Carrier.valid_single.mp base).point
      refine (Mat.coeff pt (X.total.incl_on U)).im.congr ?_
      intro t F A _
      rw [Arr.im_mul, Ob.im_incl hu, Ob.im_id, Finset.empty_union, zero_add]
    exact (((prev.sup coeff).comap (h.u r)).map (h.v r)).clamp

end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
