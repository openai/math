module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Pin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Variable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Pivot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Submean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.NSeries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Finite

/-! Local answer contract; monicity without spectral assumptions.
In the spectral case use the direct residue argument. In the remaining
case we can still use Jensen. The auxiliary family 1 − z phi is regular somewhere (zero),
hence regular even somewhere nonzero, which gives regularity
somewhere for the actual family. So the latter acts monomorphically
on germs. This suffices at the stage of constructing the answer;
later one does the actual eigenspace and period calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

open Germ Jensen MeasureTheory Filter
variable {S : Probe} [S.Saturated] {J : Type*}

namespace Pin

theorem mono_d (m : Pin S J) (p : Nat.Primes) (i : Precision.Index) (D : Disk)
    :
    Mono (m.d p i D) := by
  by_cases algebraic : ∃ N : Mask, N.Kills m.F
  · obtain ⟨_,h⟩ := algebraic
    exact m.mono_of_kills p i D h
  clear algebraic
  have nu (f : m.X ⟶ m.X) : NSeries f :=
    NSeries.of_id_left (Det.Nuclear.finite m.finite) f
  apply Germ.mono_O i D (nu _)
  let g : m.X ⟶ m.X := 𝟙 _ - Entire.variableMap m.X ≫ Entire.const m.phi_tame
  have e (w : ℂ) : (Entire.eval w).map g = 𝟙 _ - w • m.phi := by
    simp [g, Linear.smul_comp]
  have h : ∃ z, ld g z ≠ ⊥ := ⟨0, ld_ne_bot_iff.mpr (by rw [e,zero_smul,sub_zero]; infer_instance)⟩
  have a : ∀ᵐ w : ℂ ∂volume, w ≠ 0 := by simp [ae_iff]
  obtain ⟨w, hw, hw'⟩ := (a.and ((nu _).subharmonic.ae_ne_bot h)).exists
  refine ⟨-(Complex.log w / Complex.log p.val), ld_ne_bot_iff.mpr ?_⟩
  rw [Functor.map_sub, CategoryTheory.Functor.map_id, eval_M, neg_neg,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast p.prop.ne_zero),
    mul_div_cancel₀ _ ?_, Complex.exp_log hw]
  · change IsIso (𝟙 m.B - w • m.phi)
    rw [← e]
    exact ld_ne_bot_iff.mp hw'
  · intro eqn
    have z := Complex.exp_log (show (p.val : ℂ) ≠ 0 by exact_mod_cast p.prop.ne_zero)
    rw [eqn, Complex.exp_zero] at z
    exact p.prop.ne_one (by exact_mod_cast z.symm)


/-- Reading of the local germ cohomology, including action of the
analytic variable. -/
def Reply (m : Pin S J) (p : Nat.Primes) {A : Pairs S} (u : J → (A ⟶ A)) : Prop :=
  ∀ (i : Precision.Index) (D : Disk),
    ∃ r : Delta.Answer (m.d p i D) (diskObj i D A),
      (∀ (z : ℂ) (a), r.Compatible ((O i D).map (z • m.k a)) (diskMap i D (z • u a))) ∧
      r.Compatible ((O i D).map (Entire.variableMap m.X)) (diskMap i D (zMap A))

end Pin

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
