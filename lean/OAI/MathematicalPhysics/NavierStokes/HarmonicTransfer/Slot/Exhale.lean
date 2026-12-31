module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MatchStatement
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColReadDisc

/-!
# Reading the exterior port

The singular reading in slot coordinates. Wraps the harmonic reader on
the shell. The estimates lose a power of the radius for converting to
coefficients normalized at unit scale.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.Slot

open Analysis.AsymptoticField Set
open scoped FastCol FastVJet

section

variable [Scale] [p : Params]

@[expose] def readShell : Set AsymptoticVector3 := {x | ‖x‖ = ‖readRad‖}

theorem readRad_pos : 0 < readRad := cpowN_pos _

theorem one_lt_norm_readRad : 1 < ‖readRad‖ := by
  rw [norm_cpowN, Real.one_lt_exp_iff]
  exact mul_pos (by norm_num [Ex.N]) (p.S_pos _)

omit [Scale] in
theorem degree_le [Capacity] [Capacity.PortLaw] [FarApart] :
    Capacity.degree ≤ highPort := by
  rw [Capacity.PortLaw.degree_eq]
  apply (Nat.cast_le (α := ℝ)).mp
  unfold Ex.port highPort
  push_cast
  separate

theorem one_lt_of_readShell {x : AsymptoticVector3} (hx : x ∈ readShell) : 1 < ‖x‖ :=
  one_lt_norm_readRad.trans_eq (Eq.symm hx)

open VJet.Reader

theorem norm_read_le [FarApart] [HarmColShift] {d} (hd : d ≤ highPort) :
    ‖VJet.cscaleOut (d := d) (1 / readRad)‖ ≤ Real.exp 1 := by
  refine (VJet.norm_cscaleOut_le d (1 / readRad)).trans ?_
  rw [one_div, norm_inv, inv_inv, max_eq_right one_lt_norm_readRad.le,
    ← pow_add]
  refine (pow_le_pow_right₀ one_lt_norm_readRad.le (Nat.add_le_add_left hd 3)).trans ?_
  rw [norm_cpowN, ← Real.exp_nat_mul, Real.exp_le_exp]
  unfold highPort
  push_cast
  separate

private theorem lands {x} (hx : x ∈ shell.domain) :
    readRad • x ∈ readShell := by
  rw [readShell, mem_ofPred, norm_smul, VJet.norm_cshell hx, mul_one]

private theorem zoom_ni {b : AsymptoticVector3 → AsymptoticVector3}
    (hb : NearlyInternalOn b readShell) :
    NearlyInternalOn (fun x => b (readRad • x)) shell.domain :=
  hb.comp ((NearlyInternalOn.const readRad).smul NearlyInternalOn.id) (fun _ => lands)

variable [HarmFrame]

theorem exhale_congr (d : ℕ) {f g} (h : EqOn f g readShell) :
    exhale d f = exhale d g := by
  unfold exhale VJet.cout
  exact congrArg _ ((shell.functional d).congr (fun _ hx => h (lands hx)))

theorem exhale_zero (d : ℕ) : exhale d (fun _ => 0) = 0 := by
  unfold exhale VJet.cout
  rw [(shell.functional d).zero, map_zero]

theorem norm_exhale_le [FarApart] [HarmColShift] {d} (hd : d ≤ highPort)
    {f A} (hf : NearlyInternalOn f readShell) (h : ∀ x ∈ readShell, ‖f x‖ ≤ A) :
    ‖exhale d f‖ ≤ Real.exp 1 * A := by
  unfold exhale VJet.cout
  exact ((VJet.cscaleOut _).le_opNorm _).trans (mul_le_mul (norm_read_le hd)
    (shell.norm_apply_le d (zoom_ni hf) (fun _ hx => h _ (lands hx)))
    (norm_nonneg _) (Real.exp_pos _).le)

theorem exhale_disc (d : ℕ) {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hf : ∀ z, ‖z‖ < 1 → NearlyInternalOn (f z) readShell)
    (hd : ∀ x ∈ readShell, Disc (fun z => f z x)) :
    Disc (fun z => exhale d (f z)) := by
  unfold exhale VJet.cout
  exact (shell.apply_disc d (fun z hz => zoom_ni (hf z hz))
    (fun _ hx => hd _ (lands hx))).map _

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

omit [HarmFrame] in
private theorem zoom_family {S : Set X} {f} (hs : IsOpen S)
    (hf : RegularOn (Function.uncurry f) (S ×ˢ readShell)) :
    Family shell (fun z x => f z (readRad • x)) S :=
  .mk hs (hf.comp
    (RegularOn.id.fst.prod ((RegularOn.const readRad).smul RegularOn.id.snd))
    (fun _ hz => ⟨hz.1, lands hz.2⟩))

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

variable {S : Set X} {f : X → AsymptoticVector3 → AsymptoticVector3}

theorem exhale_reg (d : ℕ) (hs : IsOpen S)
    (hf : RegularOn (Function.uncurry f) (S ×ˢ readShell)) :
    RegularOn (fun z => exhale d (f z)) S := by
  unfold exhale VJet.cout
  exact ((zoom_family hs hf).reg_apply d).clm _

theorem exhale_dirDerivWithin (d : ℕ) (hs : IsOpen S)
    (hf : RegularOn (Function.uncurry f) (S ×ˢ readShell)) {z} (hz : z ∈ S) (v : X) :
    dirDerivWithin univ v (fun t => exhale d (f t)) z =
      exhale d (fun x => dirDerivWithin univ v (fun t => f t x) z) := by
  unfold exhale VJet.cout
  rw [(((zoom_family hs hf).reg_apply d).regAt (hs.mem_nhds hz)).cdr.dirDerivWithin_clm]
  exact congrArg _ ((zoom_family hs hf).cds_apply d hz [v])

theorem exhale_cjet [FarApart] [HarmColShift] {d} (hd : d ≤ highPort) (hs : IsOpen S)
    (hf : RegularOn (Function.uncurry f) (S ×ˢ readShell)) {z} (hz : z ∈ S) {P A}
    (hj : ∀ x ∈ readShell, JetBound P (fun t => f t x) z A) :
    JetBound P (fun t => exhale d (f t)) z (Real.exp 1 * A) := by
  unfold exhale VJet.cout
  have h := (zoom_family hs hf).apply_cjet d hz (fun _ hx => hj _ (lands hx))
  exact (h.clm _).mono (mul_le_mul_of_nonneg_right (norm_read_le hd) h.nonneg)

end

end HarmonicTransfer.Slot

end

end OAI.MathematicalPhysics.NavierStokes
