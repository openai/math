module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Roof
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub
public import OAI.NumberTheory.BSD.RADCOM.Cat.StrictZero

/-!
# Criteria for strict sub- and quotient objects in normal form

If a surjection is known to have prescribed kernel, to identify it
with the chosen quotient projection it suffices to check:
* canonical generic image;
* compatibility with the roofs (when the target is not a bundle).

Similarly for inclusions.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob

variable (W : Coh) [W.Strict] {A B : W.C.Ob} {p : W.C.Arr} {U : W.C.Cut}

/-- Identify an arrow with the quotient projection. -/
theorem force_proj (hp : p :ₒ A ⟶ B) (e : p.Epi) (k : p.ker = U)
    (g : W.η.arr p = (W.η.ob A).proj (W.η.cut U))
    (r : ¬ W.Bundle B → W.roof B = p ⊚ W.roof A) :
    p = A.proj U := by
  have u : U ≤ A.full := by rw [← k]; wt
  have k' : (A.proj U).ker = p.ker := (ker_proj u).trans k.symm
  have q : (A.proj U).outOf p :ₒ B ⟶ A.quot U := by wt
  have iso := iso_outOf (epi_proj ..) e (by wt) k'
  have sq := outOf_comp e (by wt) k'.ge
  rw [W.compare q iso, id_comp hp.tgt] at sq
  · exact sq
  · apply (W.η.epi_arrT e).cancel (by wt) (by wt)
    rwₒ [← W.η.arr_compT, sq, W.η.arr_projT, id_comp, g]
  · intro h
    rw [r h, ← comp_assoc, sq, W.roof_quot u ((W.bundle_iso q iso).not.mp h)]

/-- For torsion targets the generic requirement is automatic. -/
theorem force_proj_tor (hp : p :ₒ A ⟶ B) (e : p.Epi) (k : p.ker = U)
    (t : W.Tor B)
    (r : ¬ W.Bundle B → W.roof B = p ⊚ W.roof A) :
    p = A.proj U := by
  apply W.force_proj hp e k _ r
  rw [← k, W.η.cut_kerT, t.eta_arr_zero hp.tgt, hp.src, ker_zero, proj_full]

/-- `compare` with target-side generic assertion and conclusion. -/
theorem compare_tgt (hp : p :ₒ A ⟶ B) (i : p.Iso)
    (e : W.η.arr p = (W.η.ob B).id)
    (sq : ¬ W.Bundle A → p ⊚ W.roof A = W.roof B) :
    p = B.id := by
  have a : W.η.ob A = W.η.ob B := by
    simpa only [W.η.src_arr, hp.src, src_id] using congrArg Arr.src e
  have t := W.compare hp i (by rwa [a]) sq
  rw [← hp.tgt, t, tgt_id]

/-- Identify an arrow with the subobject inclusion. -/
theorem force_incl (hp : p :ₒ A ⟶ B) (m : p.Mono) (k : p.im = U)
    (g : W.η.arr p = (W.η.ob B).incl (W.η.cut U))
    (r : ¬ W.Bundle A →
      p ⊚ W.roof A = W.roof B ⊚ (W.roof B).src.incl ((W.roof B).comap U)) :
    p = B.incl U := by
  have u : U ≤ B.full := by rw [← k]; wt
  have k' : p.im = (B.incl U).im := k.trans (im_incl u).symm
  have q : (B.incl U).into p :ₒ B.sub U ⟶ A := by wt
  have iso := iso_into (mono_incl ..) m (by wt) k'.symm
  have sq := comp_into m (by wt) k'.ge
  rw [W.compare_tgt q iso, comp_id hp.src] at sq
  · exact sq
  · apply (W.η.mono_arrT m).cancel (by wt) (by wt)
    rwₒ [← W.η.arr_compT, sq, W.η.arr_inclT, comp_id, g]
  · intro h
    apply m.cancel (by wt) (by wt)
    rw [← comp_assoc, sq, W.roof_sub u h, r ((W.bundle_iso q iso).not.mp h)]

end OAI.NumberTheory.BSD.RADCOM.Coh
