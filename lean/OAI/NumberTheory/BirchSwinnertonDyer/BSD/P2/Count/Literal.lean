module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Length
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Test

/-!
# Convenience imports for literal list calculations
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter _root_.CategoryTheory CategoryTheory SharedCat

namespace Count

open CountCat

variable {σ : Scale}
variable (c : Coords σ) (F : Level) (p : Pole) (v : Place F) (h d : ℝ)

theorem len_room :
    len (room c F p) = c.volume * F.degree * p.width⁺ := by
  have := c.volume_nonneg
  rw [len_eq, weight_room, ENNReal.toReal_ofReal (by positivity)]

theorem len_slot :
    len (slot c F v h d) = c.volume * v.localDegree * d⁺ := by
  have := c.volume_nonneg
  rw [len_eq, weight_slot, ENNReal.toReal_ofReal (by positivity)]

variable {h d} {h' d' : ℝ}

theorem slotComp_mono (hc : h ≤ h') (hp : h-d = h'-d') :
    Mono (slotComp c F v h d h' d') := by
  apply mono_of_app
  intro I x y e
  obtain ⟨x,hx,rfl⟩ := slotRead_surj x
  obtain ⟨y,hy,rfl⟩ := slotRead_surj y
  rw [slotRead_eq hx hy, hp]
  rw [slotComp_read hc hp.le hx, slotComp_read hc hp.le hy,
    slotRead_eq (hx.mono hc) (hy.mono hc)] at e
  exact e

theorem slotComp_epi (hd : d' ≤ d) :
    Epi (slotComp c F v h d h d') := by
  apply epi_of_app
  intro I x
  obtain ⟨x,hx,rfl⟩ := slotRead_surj x
  exact ⟨slotRead c F v h d I x, slotComp_read le_rfl (by linarith) hx⟩

open Limits

variable {c F v}

theorem in_image_slotComp (hc : h ≤ h') (hp : h-d ≤ h'-d') (h0 : h'-d' ≤ h)
    {I : Index} {x : Lists I c v.Completion} (hx : LocalBB σ h' x) :
    In (slotRead c F v h' d' I x) (imageSubobject (slotComp c F v h d h' d')) ↔ Near σ h x := by
  rw [in_image]
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨y,hy,rfl⟩ := slotRead_surj y
    rw [slotComp_read hc hp hy, slotRead_eq (hy.mono hc) hx] at e
    simpa using (Near.of_bound hy).sub (e.mono h0)
  · rintro ⟨y,hy,e⟩
    refine ⟨slotRead c F v h d I y, ?_⟩
    rw [slotComp_read hc hp hy, eq_comm, slotRead_eq hx (hy.mono hc)]
    exact Near.of_cost e

theorem kernel_slotComp (hc : h ≤ h') (hp : h-d ≤ h'-d') (h0 : h'-d' ≤ h) :
    kernelSubobject (slotComp c F v h d h' d') =
      imageSubobject (slotComp c F v (h'-d') (h'-d' - (h-d)) h d) := by
  apply eq_of_in
  intro I x
  obtain ⟨x,hx,rfl⟩ := slotRead_surj x
  rw [in_kernel, slotComp_read hc hp hx, slotRead_eq_zero (hx.mono hc),
    in_image_slotComp h0 (by linarith) hp hx]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
