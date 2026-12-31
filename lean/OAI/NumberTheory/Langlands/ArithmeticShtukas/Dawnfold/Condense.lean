module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Late
import OAI.NumberTheory.Langlands.LatticeModifications.Synch

/-!
# Climate at the late angle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open LatticeModifications FieldSetup Filter Config.Artificial

private lemma condenses (p : Nat.Primes) (d : ℝ) :
    ∀ᶠ k : ℤ in atTop, (Tag.F k (Coil.beta p)).α - (Coil.hue p none).α ∈
      Tags.integralDepth p _ d := by
  obtain ⟨s,hs,bs⟩ := (Coil.beta p).deep
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  obtain ⟨n : ℕ, hn⟩ := pow_unbounded_of_one_lt (d/s) hp
  filter_upwards [eventually_ge_atTop (n : ℤ)] with k hk'
  have hk : d / s ≤ (p.val : ℝ) ^ k := hn.le.trans
    (by simpa using zpow_le_zpow_right₀ hp.le hk')
  apply Tags.integralDepth_antitone (div_le_iff₀ hs |>.mp hk)
  simpa [Tag.F, Coil.hue, Coil.pTag] using (Tags.frob_zpow_mem_integralDepth k).mpr bs

namespace Hover

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {p : Nat.Primes} {l : g.setup.Scope p} {I : Type} {v : Hover l I}

lemma Floats.smoke {i : I} (h : v.Floats i) (s x d) :
    ∀ᶠ k : ℤ in atTop,
      ((v.lift i k).venue.tag s x).α - (v.mist x).α ∈ Tags.integralDepth p _ d := by
  cases x with
  | inl x =>
    simp_rw [h.tag, h.replay, tones, g.tags_inl, turn]
    cases a : v.active x
    · simp [Coil.hue]
    · simp only [ite_true]
      exact (tendsto_atTop_add_const_left _ (v.k i x) tendsto_id).eventually
        (condenses p d)
  | inr x => exact Fin.elim0 x

lemma Glides.smoke {U : UFrame I} {f} (h : v.Glides U f) {t : v.Area}
    (cl : Terrain.Climate U f v.base t) :
    Terrain.Climate (later U) f v.lifted (v.changes t v.mist) where
  legal _ _ := h.legal
  standard _ _ := h.standard
  chamber := cl.chamber
  venue s _ x d := by
    refine U.eventually_bind.mpr ?_
    filter_upwards [h.floats] with i hi
    exact night_late (hi.smoke s x d)
  side c hc := (earlier U).tendsto.eventually (cl.side c hc)
  colors c hc := (cl.colors c hc).comp (earlier U).tendsto

end Hover
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
