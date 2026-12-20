module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Absorb
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Embedding after stabilization
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Sat

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.ProductLength]
  [UPTheory] [C.Reg] [C.Sat] [C.Biexact]

theorem embed_small (supply : ∀ r : ℝ, 0 < r → ∃ X : C.Ob, X.rk = r)
    {ι : Type*} [Small.{0} ι] (X : ι → C.Ob) (hX : ∀ i, (X i).rk ≤ 1) :
    ∃ U : C.Ob, U.rk = 1 ∧ ∀ i, ∃ f, (f :ₒ X i * U ⟶ U) ∧ f.Mono := by
  have pad i : ∃ Y : C.Ob, (X i ⊞ Y).rk = 1 := by
    rcases (hX i).eq_or_lt with h|h
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨Y,hY⟩ := supply _ (sub_pos.mpr h)
      exact ⟨Y, by simp [hY]⟩
  choose Y hY using pad
  obtain ⟨U,hr,hU⟩ := absorb supply (fun i => X i ⊞ Y i) hY
  refine ⟨U,hr, fun i => ?_⟩
  obtain ⟨f,hf,hi⟩ := hU i
  refine ⟨f ⊚ ((X i).inl (Y i) * U.id), by wt, hi.mono.comp ?_ (by wt)⟩
  exact (Ob.mono_inl ..).mul (Ob.mono_id _)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Sat
