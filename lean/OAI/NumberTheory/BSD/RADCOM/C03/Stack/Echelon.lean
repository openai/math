module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Echelon
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Defs

/-! Pinching by integral projectors preserves regularity and cannot decrease degree. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
variable {W : Coh} {A : W.C.Ob} {U : W.G.Cut}

theorem Integral.pinch {p : W.G.Arr} {X : W.G.Ob} (h : W.Integral A A p)
    (hp : p.Proj X) (hu : W.Reg A U) :
    W.Reg A (p.pinch U) ∧ W.deg A U ≤ W.deg A (p.pinch U) := by
  have h₁ : W.Reg A (U ⊓ p.ker) := hu.inf (h.reg_comap h.right.reg_bot)
  have h₂ := h.reg_map hu
  refine ⟨h₁.sup h₂, ?_⟩
  have step : W.deg A U ≤ W.deg A (U ⊓ p.ker) + W.deg A (p.map U) := by
    obtain ⟨j, hj, rfl⟩ := h.lift
    simpa [h.right.deg_bot] using W.map_supermod hj hu h.right.reg_bot
  refine step.trans ?_
  simpa [Arr.pinch, (hp.pinch_disjoint U).eq_bot, h.right.deg_bot] using W.supermod h₁ h₂

variable {ι : Type*} [Finite ι] {s : W.G.Stack ι} {a : ι → W.C.Ob}

theorem echelon_of_integral (h : ∀ i, W.Integral A A (s.proj i)) (hu : W.Reg A U) :
    W.Reg A (s.echelon U) ∧ W.deg A U ≤ W.deg A (s.echelon U) := by
  refine s.echelon_induction (fun V => W.Reg A V ∧ W.deg A U ≤ W.deg A V)
    ⟨hu, le_rfl⟩ fun i V hv => ?_
  have k := (h i).pinch (s.proj_proj i) hv.1
  exact ⟨k.1, hv.2.trans k.2⟩

theorem Stable.echelon (hs : W.Stable s a A) (hu : W.Reg A U) :
    W.Reg A (s.echelon U) ∧ W.deg A U ≤ W.deg A (s.echelon U) :=
  echelon_of_integral (fun i => (hs.inc i).comp (hs.pr i)) hu

end OAI.NumberTheory.BSD.RADCOM.Coh
