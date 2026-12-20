module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Basic

/-!
# Fixed series
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La

variable (p : ℕ) [Fact p.Prime]

lemma fixed_φk (x : k p) : φk p x = x ↔ ∃ y, ck p y = x := by
  constructor
  · intro h
    have e : x ^ p = x := ((ak p).symm_apply_eq.mp h).symm
    have := (Subfield.mem_bot_iff_pow_eq_self _ p).mpr e
    exact (show ⊥ ≤ (ck p).fieldRange from bot_le) this
  · rintro ⟨y,rfl⟩
    exact φk_ck ..

lemma fixed_φL (x : Lg p) : φL p x = x ↔ ∃ y, cL p y = x := by
  constructor
  · intro h
    have hc (i) : φk p (x.val.coeff i) = x.val.coeff i :=
      congrArg (fun y : Lg p => y.val.coeff i) h
    let f := Function.invFun (ck p)
    have hf : Function.LeftInverse f (ck p) := Function.leftInverse_invFun (ck p).injective
    let z : ZeroHom (k p) (ZMod p) := ⟨f, by simpa only [map_zero] using hf 0⟩
    refine ⟨x.val.map z, Subtype.ext ?_⟩
    ext i
    change ck p (f (x.val.coeff i)) = x.val.coeff i
    obtain ⟨y,hy⟩ := (fixed_φk p _).mp (hc i)
    rw [← hy, hf]
  · rintro ⟨y,rfl⟩
    exact φL_cL ..

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
