module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-!
# Kernels, images and isomorphisms of factorizations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr

variable {C : Sheet} {f i p : C.Arr}

theorem ker_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    (f.into i).ker = f.ker := by rw [← m.ker_comp (tgt_into f i), comp_into m t h]
theorem im_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    (f.into i).im = i.comap f.im := by
  have k : (f.into i).im ≤ i.src.full := by simpa using (f.into i).im_le_full
  have a := m.comap_map k
  rw [← im_comp, comp_into m t h] at a
  exact a.symm

theorem im_outOf (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    (f.outOf p).im = f.im := by rw [← e.im_comp (src_outOf f p).symm, outOf_comp e s h]
theorem ker_outOf (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    (f.outOf p).ker = p.map f.ker := by
  have k : (f.outOf p).ker ≤ p.tgt.full := by simpa using (f.outOf p).ker_le_full
  have a := e.map_comap k
  rw [← ker_comp (src_outOf f p).symm, outOf_comp e s h] at a
  exact a.symm

theorem mono_into (a : f.Mono) (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    (f.into i).Mono := by rw [Mono, ker_into m t h, a.ker]
theorem epi_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im = i.im) :
    (f.into i).Epi := by rw [Epi, im_into m t h.le, h, comap_im, tgt_into]
theorem iso_into (a : f.Mono) (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im = i.im) :
    (f.into i).Iso := ⟨mono_into a m t h.le, epi_into m t h⟩

theorem mono_outOf (e : p.Epi) (s : f.src = p.src) (h : f.ker = p.ker) :
    (f.outOf p).Mono := by rw [Mono, ker_outOf e s h.ge, h, map_ker]
theorem epi_outOf (a : f.Epi) (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    (f.outOf p).Epi := by rw [Epi, im_outOf e s h, a.im, tgt_outOf]
theorem iso_outOf (a : f.Epi) (e : p.Epi) (s : f.src = p.src) (h : f.ker = p.ker) :
    (f.outOf p).Iso := ⟨mono_outOf e s h, epi_outOf a e s h.ge⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
