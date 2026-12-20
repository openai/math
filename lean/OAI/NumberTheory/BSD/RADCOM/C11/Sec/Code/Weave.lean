module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-! Arrows intertwining evaluations; in particular lifting maps in the centralizer. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SectCode
open Sheet

variable {C : Sheet} {T : Type} {V : C.Ob} (s : SectCode V T)

open Ob Hom

def Intertwines (z : SectCode V T) (p : V.End) (f : s.obj.Hom z.obj) : Prop :=
  ∀ t, z.eval t ⊚ₜ f = p ⊚ₜ s.eval t

variable {s} {z : SectCode V T} {p : V.End}

namespace Intertwines
variable {f : s.obj.Hom z.obj} (h : s.Intertwines z p f)
include h

theorem ev (t) : z.ev t ⊚ f.arr = p.arr ⊚ s.ev t := congrArg arr (h t)

theorem ev_apply (t x) : z.ev t (f.arr x) = p.arr (s.ev t x) :=
  congrArg (fun g : C.Arr ↦ g x) (h.ev t)

variable [C.Length] [C.Complete]

theorem im_le : f.arr.im ≤ z.through p.arr.im := by
  apply (z.le_through_iff _).mpr
  refine ⟨by simpa using f.arr.im_le_full, fun t ↦ ?_⟩
  rw [← Arr.im_comp, h.ev, Arr.im_comp]
  exact Arr.map_le_im ..

theorem map_through (Y : C.Cut) :
    f.arr.map (s.through Y) ≤ z.through (p.arr.map Y) := by
  apply (z.le_through_iff _).mpr
  refine ⟨by simpa using f.arr.map_le_full (s.through Y), fun t ↦ ?_⟩
  rw [← Arr.map_comp, h.ev, Arr.map_comp]
  exact p.arr.map_mono (s.map_through _ t)


theorem comap_through (Y : C.Cut) :
    f.arr.comap (z.through Y) = s.through (p.arr.comap Y) := by
  refine le_antisymm ((s.le_through_iff _).mpr ⟨?_, fun t ↦ ?_⟩) ?_
  · simpa using f.arr.comap_le_full (z.through Y)
  · apply Arr.map_le_iff.mpr
    intro x hx
    refine Arr.mem_comap.mpr ⟨by simpa using (s.ev t).apply_mem x, ?_⟩
    rw [← h.ev_apply]
    exact z.ev_mem_through _ t (Arr.mem_comap.mp hx).2
  · rw [← Arr.map_le_iff_le_comap (by rw [src_arr]; exact s.through_le_full _)]
    exact (h.map_through _).trans (z.through_mono (by rw [Arr.map_comap]; exact inf_le_right))

end Intertwines


variable {K W : Type} [Field K] [C.Linear K]
  {B : (W → K) →ₐ[K] V.End}
  {ρ : T → V.End}
  {D : W → Submodule K (T → K)}

namespace IsModel
variable (h : s.IsModel B ρ D)
include h

theorem exists_intertwines (hb : ∀ a, Commute p (B a))
    (hr : ∀ t, Commute p (ρ t)) :
    ∃ f, s.Intertwines s p f := by
  apply h.lift
  intro u _ g hg
  refine ⟨g ⊚ₜ p, fun t ↦ ?_⟩
  rw [← comp_assoc, comp_assoc p, hg t]
  exact ((hr t).mul_right (hb _)).eq.symm

variable [C.Length] [C.Complete] {f : s.obj.End}

theorem fix_through (hf : s.Intertwines s p f) (hp : p * p = p)
    {x} (hx : x ∈ s.through p.arr.im) : f.arr x = x := by
  have hproj : p.arr.Proj V := ⟨p.on, congrArg arr hp⟩
  apply h.detects.ext (by simpa using f.arr.apply_mem x) (s.through_le_full _ hx)
  intro t _
  rw [hf.ev_apply]
  exact hproj.fix (s.ev_mem_through _ t hx)

theorem through_eq_im (hf : s.Intertwines s p f) (hp : p * p = p) :
    s.through p.arr.im = f.arr.im := by
  refine le_antisymm (fun x hx ↦ ?_) hf.im_le
  rw [← h.fix_through hf hp hx]
  exact f.arr.apply_mem_im x

end IsModel
end OAI.NumberTheory.BSD.RADCOM.C11.SectCode
