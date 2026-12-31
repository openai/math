module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.ClawsLaw
public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Paw.Tight.Cave
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios
import OAI.NumberTheory.Langlands.Tensor.Scale

/-!
# Gluing the arithmetic pricing room
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price
open Tensor

public theorem claws_of (h : WhiskersAPI) (hr : TwoPositions.Realization) :
    Claws := by
  intro X p hp C _ _ _ _ _ x y w ne pos full
  let s : Set X := {y, x}
  let j : s := ⟨x, by simp [s]⟩
  let i : s := ⟨y, by simp [s]⟩
  obtain ⟨H, q, tight, prof⟩ := paired C hr (x := j) (y := i) ne.symm rfl pos
  -- Full activation in the category implies play inequalities
  -- for arbitrary coupons of the pair room.
  have play : Play p H j i := by
    intro I U V _ _ _ F t r b a g f sig
    obtain ⟨Z, f', g', b', a', hf, hg, sig'⟩ := tight.arrow pos sig
    have k := wexp_le_wexp.mpr (full F t r b' a' g' f' sig')
    rw [wexp_add, wexp_add, wexp_coe_mul, wexp_coe_mul,
      wexp_wlog ((len C).rk_nonneg _), wexp_wlog ((len C).rk_nonneg _), hf, hg] at k
    exact k
  have cover : ∀ z : s, z = j ∨ z = i := by
    rintro ⟨z, hz⟩
    simpa [i, j, or_comm] using (show z = y ∨ z = x from hz)
  obtain ⟨D, ⟨g⟩, cost⟩ := h p hp H j i q.m.ne.symm cover play
  exact ⟨D, cost, q.bigger g, pays C pos, prof.ge.trans g.pass.dominates⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
