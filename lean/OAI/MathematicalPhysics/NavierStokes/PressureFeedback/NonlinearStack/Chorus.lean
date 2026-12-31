module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure
public import OAI.Analysis.AsymptoticField.Periodic
public import OAI.Analysis.AsymptoticField.MovingDomain
import OAI.Analysis.AsymptoticField.Chain
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Asymptotic.Prism.ProbeFourierCoefficientsOfSymbols

/-!
# Spectrum and horizontal price of launch pulses
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## One-coordinate Fourier cutoff -/

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set SymbolAlgebra DifferentialLayer

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

section
open scoped FastCol
variable {w : World I}

namespace World.OK

/-- Composing with a single angle gives an exact bandlimit, because
angle differentiation must multiply the Fourier coefficient at a rate
higher than the derivative norm. -/
theorem spectrum (hw : w.OK) (f : w.Sym) {p} (hp : p ∈ w.S)
    (i) {k} (hk : k ∈ cInt) (hi : ‖w.da i‖ < ‖k‖) :
    pcf 1 (fun t => f (w.here (p + t • ea i))) k = 0 := by
  let P := Asymptotic.Prism.lineCF hw i p k
  have leD (g : w.Sym) : ‖w.daAngle i g‖ ≤ ‖w.da i‖ * ‖g‖ := by
    change ‖w.da i • A.da i g‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (by simpa [hw.box_b] using A.norm_da i g) (norm_nonneg _)
  have hk0 := (norm_nonneg _).trans_lt hi
  -- Compare operator norms.
  by_contra h
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr (fun he => h (show P f = 0 by rw [he]; rfl))
  apply (mul_lt_mul_of_pos_left hi hpos).not_ge
  rw [← le_div_iff₀ hk0]
  refine P.opNorm_le_bound (by positivity) fun g => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hk0, mul_assoc]
  have hm : ‖cfreq 1 k‖ = ‖k‖ := by rw [norm_cfreq, norm_one, div_one]
  rw [← hm, ← norm_mul, ← Asymptotic.Prism.lineCF_probe hw i hp hk]
  exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (leD g) (norm_nonneg _))

end World.OK

theorem Banner.Nice.spectrum {J} {b : Banner I J} (hb : b.OK)
    {f} (hf : b.Nice f) {x} (hx : x ∈ b.W) (θ : I → 𝓡)
    (i) {k} (hk : k ∈ cInt) (hi : ‖b.da i‖ < ‖k‖) :
    pcf 1 (fun t => f (x, θ + Pi.single i t)) k = 0 := by
  let p := (b.player.start, x, θ)
  have hp : p ∈ b.player.S := hb.fits.start_mem ⟨hx, trivial⟩
  have he (t : 𝓡) : f (x, θ + Pi.single i t) =
      b.player.printZ f (b.player.here (p + t • ea i)) := by
    rw [hb.fits.printZ hf (by simpa [ea] using hp)]
    simp [p, ea, ← Pi.single_smul]
  simp only [he]
  exact hb.fits.world.spectrum _ hp _ hk hi

end

/-! ## Horizontal price -/

section
open A

namespace Banner

variable {J} {b : Banner I J} {i : Fin (J + 1)} {P : ℝ}

theorem Mast.wave_bound (h : b.Mast i P) (hb : b.OK) {j} (hj : j ≠ 2)
    {k} (hk : b.slot k ≤ i) :
    ‖b.ell i.castSucc • (b.score b.player 1).phase.grad k j‖ * ‖b.da k‖ ≤ P := by
  have pos := norm_pos_iff.mpr (hb.da k).ne'
  rw [← le_div_iff₀ pos, hb.fits.world.norm_le]
  intro p hp
  rw [le_div_iff₀ pos]
  rw [A.smul_apply, hb.fits.grad_apply _ _ _ hp]
  exact h.wave k j hk hj _ hp.2.1

open IsUltrametricDist

theorem Mast.deriv_bound (h : b.Mast i P) (hb : b.OK) {j} (hj : j ≠ 2)
    {f} (hf : (b.score b.player 1).Early i.succ f) :
    ‖b.ell i.castSucc • (b.score b.player 1).phase.d j f‖ ≤ P * ‖f‖ := by
  have hx := h.label j hj
  rw [← hf.through j, Score.through, Phase.mask_d, smul_add, Finset.smul_sum]
  have hp := (norm_nonneg _).trans hx
  have hz := hb.fits.world.box_b
  refine (norm_add_le_max ..).trans (max_le ?_ ?_)
  · change ‖_ • b.dx j • A.dx j f‖ ≤ _
    rw [← mul_smul, norm_smul]
    exact mul_le_mul hx (by simpa [hz] using A.norm_dx j f) (norm_nonneg _) hp
  · refine norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun k hk => ?_)
    rw [← smul_mul_assoc]
    change ‖_ * (b.da k • A.da k f)‖ ≤ _
    refine (norm_mul_le ..).trans ?_
    rw [norm_smul (b.da k), ← mul_assoc]
    exact mul_le_mul (h.wave_bound hb hj (Nat.le_of_lt_succ (Finset.mem_filter.mp hk).2))
      (by simpa [hz] using A.norm_da k f) (norm_nonneg _) hp

theorem Loud.deriv_bound {m n M} (h : b.Loud m n M) (hb : b.OK)
    (hp : 0 ≤ P) (hmast : ∀ i, i.castSucc < n → b.Mast i P)
    {j} (hj : j ≠ 2) :
    ‖(b.score b.player 1).phase.d j (b.song b.player m n)‖ ≤ P * M := by
  rw [song, map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hp h.nonneg) (fun i hi => ?_)
  have hi := (Finset.mem_filter.mp hi).2
  have v := h.voices i hi
  have hs := hb.fits.score zero_lt_one
  rw [(hs.phase.curved hs.world _).real]
  refine ((hmast i hi).deriv_bound hb hj (hb.fits.voice 1 v).1.1).trans ?_
  exact mul_le_mul_of_nonneg_left ((hb.fits.norm_printZ v.toNice).mpr (h.bound i hi)) hp

/-- Joint regularity after phase evaluation (on W). -/
theorem Nice.section_reg (hb : b.OK) {f} (hf : b.Nice f) :
    RegularOn (fun z => f (z.1, b.theta z.1 + z.2)) b.S := by
  have hs := hb.fits.score zero_lt_one
  have h := (hs.phase.joint hs.world (b.player.printZ f)).comp
    ((RegularOn.const b.player.start).prod RegularOn.id) (fun _ hz => hb.fits.start_mem hz)
  exact h.congr fun z hz =>
    (hb.fits.printZ hf (hb.fits.start_mem (z := (z.1, b.theta z.1 + z.2)) ⟨hz.1, trivial⟩)).symm

theorem Fits.section_dirDerivWithin {w : World I} (h : b.Fits w) {f} (hf : b.Nice f)
    (d j) {x} (hx : x ∈ b.W) (a) :
    dirDerivWithin univ (asymptoticUnitVec j) (fun y => f (y, b.theta y + a)) x =
      (b.score w d).phase.d j (w.printZ f) (w.here (w.start, x, b.theta x + a)) := by
  let g (p) := w.printZ f ((b.score w d).phase.seat a p)
  have hp : (w.start, x) ∈ w.U ×ˢ w.W := ⟨h.world.start, h.W.symm ▸ hx⟩
  have hd : RegularAt g (w.start, x) :=
    ((h.phase d).reg h.world a _).regAt
      ((h.world.open_U.prod h.world.open_W).mem_nhds hp)
  have he : (fun y => f (y, b.theta y + a)) =ᶠ[nhds x] g ∘ (fun y => (w.start, y)) :=
    Filter.eventually_of_mem (h.ok.open_W.mem_nhds hx) fun y hy =>
      (h.printZ hf (h.start_mem (z := (y, b.theta y + a)) ⟨hy, trivial⟩)).symm
  refine Eq.trans ?_ ((h.phase d).dSeat h.world (w.printZ f) j a hp).symm
  exact (dirDerivWithin_congr_near he _).trans (hd.dirDerivWithin_right _)

theorem Loud.dirDerivWithin_bound_on {m n M} (h : b.Loud m n M) (hb : b.OK)
    (hp : 0 ≤ P) (hmast : ∀ i, i.castSucc < n → b.Mast i P)
    {j} (hj : j ≠ 2) {x} (hx : x ∈ b.W) (a) :
    ‖dirDerivWithin univ (asymptoticUnitVec j)
      (fun y => b.chord m n (y, b.theta y + a)) x‖ ≤ P * M := by
  rw [hb.fits.section_dirDerivWithin (h.voices.nice hb) 1 j hx a, hb.fits.print_chord h.voices]
  exact (norm_apply_le ..).trans (h.deriv_bound hb hp hmast hj)

end Banner

end

/-! ## Pulses off patch -/

open MovingDomain Filter

namespace Banner

variable {J : ℕ} {b : Banner I J} {m : Choir I J} {n : Fin (J + 2)}

omit [DecidableEq I] in
private theorem fill {f : Z I → 𝓡} (hw : OpenRep b.W) (hc : Inset b.W b.core)
    (h : RegularOn f b.S) (hz : ∀ z, z.1 ∉ b.core → f z = 0) :
    Regular f := by
  obtain ⟨L, hL, hcore, hW⟩ := hc
  have hout : RegularOn f (Lᶜ ×ˢ univ) :=
    (RegularOn.const 0).congr fun _ hx => hz _ fun h => hx.1 (hcore h)
  apply (h.union hout (hw.prod .univ) (hL.cSet.openRep_compl.prod .univ)).mono
  intro z _
  by_cases hm : z.1 ∈ L
  · exact Or.inl ⟨hW hm, trivial⟩
  · exact Or.inr ⟨hm, trivial⟩

namespace Voices

variable (h : b.Voices m n)
include h

theorem section_zero (hc : Inset b.W b.core)
    {x} (hx : x ∉ b.W) (a) :
    (fun y => b.chord m n (y, b.theta y + a)) =ᶠ[nhds x] fun _ => 0 := by
  obtain ⟨L, hL, hcore, hW⟩ := hc
  exact eventually_of_mem (hL.cSet.openRep_compl.isOpen.mem_nhds (fun hm => hx (hW hm)))
    fun _ hy => h.zero_off (fun hm => hy (hcore hm))

variable (hb : b.OK)
include hb

theorem cjet (hc : Inset b.W b.core) {P} (hp : ∀ z ∈ b.S, ‖b.chord m n z‖ ≤ P) (z) :
    JetBound b.dirs (b.chord m n) z P := by
  by_cases hz : z.1 ∈ b.W
  · exact (h.nice hb).cjet hb hp ⟨hz, trivial⟩
  obtain ⟨x, hx⟩ := hb.ne
  have hn := (norm_nonneg _).trans (hp (x, 0) ⟨hx, trivial⟩)
  obtain ⟨L, hL, hcore, hW⟩ := hc
  have hmem := (hL.cSet.openRep_compl.isOpen.prod isOpen_univ).mem_nhds
    (show z ∈ _ from ⟨fun hm => hz (hW hm), trivial⟩)
  exact ((JetBound.const _).mono (by simpa)).congr
    (eventually_of_mem hmem fun _ hx => h.zero_off (fun hm => hx.1 (hcore hm)))

variable (hw : OpenRep b.W) (hc : Inset b.W b.core)
include hw hc

theorem reg : Regular (b.chord m n) :=
  fill hw hc (h.nice hb).reg (fun _ => h.zero_off)

theorem joint : Regular (fun z : Z I => b.chord m n (z.1, b.theta z.1 + z.2)) :=
  fill hw hc ((h.nice hb).section_reg hb)
    (fun z => h.zero_off (z := (z.1, b.theta z.1 + z.2)))

theorem slice_regular (a) : Regular (fun x => b.chord m n (x, b.theta x + a)) :=
  (h.joint hb hw hc).comp (RegularOn.id.prod (.const a)) (fun _ _ => trivial)

variable {seed : AsymptoticVector3 → 𝓡}

theorem total_regular (hr : Regular seed) : Regular (b.total seed m n) :=
  (hr.comp RegularOn.id.fst (fun _ _ => trivial)).add (h.reg hb hw hc)

end Voices

theorem Loud.dirDerivWithin_bound {M P} (h : b.Loud m n M) (hb : b.OK)
    (hc : Inset b.W b.core) (hp : 0 ≤ P)
    (hmast : ∀ i, i.castSucc < n → b.Mast i P)
    {j} (hj : j ≠ 2) (x a) :
    ‖dirDerivWithin univ (asymptoticUnitVec j)
      (fun y => b.chord m n (y, b.theta y + a)) x‖ ≤ P * M := by
  by_cases hx : x ∈ b.W
  · exact h.dirDerivWithin_bound_on hb hp hmast hj hx _
  · rw [dirDerivWithin_congr_near (h.voices.section_zero hc hx a), dirDerivWithin_const, norm_zero]
    exact mul_nonneg hp h.nonneg

end Banner

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
