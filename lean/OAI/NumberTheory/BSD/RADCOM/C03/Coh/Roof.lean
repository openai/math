module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Roofs

API for the presentations in normal form. Two objects are equal if
their roofs match on source, kernel and image by η (`roof_detect`).
For a torsion object, the roof is literally the quotient projection
of its bundle source by the kernel.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}
variable [W.Strict]

@[simp,wt] theorem roof_tgt (A) : (W.roof A).tgt = A := Strict.roof_tgt A

theorem roof_on (A) : W.roof A :ₒ (W.roof A).src ⟶ A := by wt

@[wt] theorem roof_src (A) : W.Bundle (W.roof A).src := Strict.roof_src A

@[wt] theorem roof_epi (A) : (W.roof A).Epi := Strict.roof_epi A

theorem roof_id (h : W.Bundle A) : W.roof A = A.id := Strict.roof_id h

theorem rename {i : W.G.Arr} (hf : f :ₒ A ⟶ B)
    (e : f.Epi) (a : W.Bundle A) (h : i.Iso) (s : i.src = W.η.ob B) :
    ∃ g : W.C.Arr, g.src = B ∧ g.Iso ∧ W.η.arr g = i ∧
      (¬ W.Bundle B → g ⊚ f = W.roof g.tgt) := by
  obtain ⟨rfl,rfl⟩ := hf
  exact Strict.rename e a h s

theorem compare (hf : f :ₒ A ⟶ B) (i : f.Iso) (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → f ⊚ W.roof A = W.roof B) :
    f = A.id := by
  obtain ⟨rfl,rfl⟩ := hf
  exact Strict.compare i e sq

theorem compare_ob (hf : f :ₒ A ⟶ B) (i : f.Iso) (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → f ⊚ W.roof A = W.roof B) :
    A = B := by
  rw [← hf.tgt, W.compare hf i e sq, Ob.tgt_id]

theorem roof_mul (h : ¬ W.Bundle (A * B)) :
    W.roof (A * B) = W.roof A * W.roof B := Strict.roof_mul h

theorem roof_plus (A B) : W.roof (A ⊞ B) = W.roof A ⊞ W.roof B :=
  Strict.roof_plus A B

theorem roof_tag (A : W.C.Ob) (r : ℝ) :
    (W.roof (A.tag r)).src = (W.roof A).src.tag r ∧
      W.roof (A.tag r) ⊚ (W.roof A).src.enter r = A.enter r ⊚ W.roof A :=
  Strict.roof_tag A r

theorem roof_quot (u : U ≤ A.full) (h : ¬ W.Bundle (A.quot U)) :
    W.roof (A.quot U) = A.proj U ⊚ W.roof A :=
  Strict.roof_quot u h

theorem roof_sub (u : U ≤ A.full) (h : ¬ W.Bundle (A.sub U)) :
    A.incl U ⊚ W.roof (A.sub U) = W.roof A ⊚ (W.roof A).src.incl ((W.roof A).comap U) :=
  Strict.roof_sub u h

theorem roof_sub_src (u : U ≤ A.full) (h : ¬ W.Bundle (A.sub U)) :
    (W.roof (A.sub U)).src = (W.roof A).src.sub ((W.roof A).comap U) := by
  simpa using congrArg Arr.src (W.roof_sub u h)

theorem roof_detect (s : (W.roof A).src = (W.roof B).src)
    (k : (W.roof A).ker = (W.roof B).ker)
    (e : W.η.arr (W.roof A) = W.η.arr (W.roof B)) : A = B := by
  have i := Arr.iso_outOf (W.roof_epi _) (W.roof_epi _) s.symm k.symm
  have sq := Arr.outOf_comp (W.roof_epi _) s.symm k.le
  apply W.compare_ob (by wt) i _ (fun _ => sq)
  apply (W.η.epi_arrT (W.roof_epi A)).cancel (by wt) (by wt)
  rwₒ [← W.η.arr_compT, sq, Arr.id_comp, e]

theorem proj_eq_roof (e : W.η.arr ((W.roof A).src.proj (W.roof A).ker) =
    W.η.arr (W.roof A)) :
    (W.roof A).src.proj (W.roof A).ker = W.roof A := by
  have eq := Ob.ker_proj (W.roof A).ker_le_full
  have iso := Arr.iso_outOf (Ob.epi_proj _ _) (W.roof_epi A) (by wt) eq
  have sq := Arr.outOf_comp (W.roof_epi A) (by wt) eq.ge
  let B := (W.roof A).src.quot (W.roof A).ker
  have on : ((W.roof A).src.proj (W.roof A).ker).outOf (W.roof A) :ₒ A ⟶ B := by
    unfold B; wt
  rw [W.compare on iso, Arr.id_comp (by wt)] at sq
  · exact sq.symm
  · apply (W.η.epi_arrT (W.roof_epi A)).cancel (by wt) (by wt)
    rwₒ [← W.η.arr_compT, sq, Arr.id_comp, e]
  · intro n
    have nb := (W.bundle_iso on iso).not.mp n
    rwₒ [sq, show B = (W.roof A).src.quot (W.roof A).ker from rfl,
      W.roof_quot (W.roof A).ker_le_full nb, W.roof_id (W.roof_src A), Arr.comp_id]

namespace Tor
variable {W}

omit [W.Strict] in
theorem eta_arr_zero (h : W.Tor A) (t : f.tgt = A) :
    W.η.arr f = (W.η.ob f.src).zero 0 := by
  rw [← h.eta]
  rwₒ [Arr.eq_zero_iff_im]
  have := (W.η.arr f).im_le_full
  rwa [W.η.tgt_arr, t, h.eta, Ob.full_zero, le_bot_iff] at this

theorem proj_roof (h : W.Tor A) :
    (W.roof A).src.proj (W.roof A).ker = W.roof A := by
  have i := Arr.iso_outOf (Ob.epi_proj _ _) (W.roof_epi A)
    (by wt) (Ob.ker_proj (W.roof A).ker_le_full)
  have b : W.Tor ((W.roof A).src.quot (W.roof A).ker) :=
    h.of_epi (by wt) i.epi
  apply W.proj_eq_roof
  rw [b.eta_arr_zero (Ob.tgt_proj ..), h.eta_arr_zero (W.roof_tgt A), Ob.src_proj]

theorem quot_roof (h : W.Tor A) :
    (W.roof A).src.quot (W.roof A).ker = A := by
  simpa using congrArg Arr.tgt h.proj_roof

end Tor

end OAI.NumberTheory.BSD.RADCOM.Coh
