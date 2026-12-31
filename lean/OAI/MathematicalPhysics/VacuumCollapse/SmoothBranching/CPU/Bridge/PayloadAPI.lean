module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PageCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.ExecAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform

/-!
# Tapes at sending and receiving

* `Film` contracts concern the waveform receiving in two channels
  (the actual page profile, not its L-primitive).
* `Payload` contracts concern the scalar waveform as seen by a
  single sending lane (Cl2). These are consequences of `Film`
  and of the bounds and executability for the servo program.

In both cases we include approximate computability of the vertical
Fourier transform.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Weyl Cal Low Feas

variable [Device]
section
variable [Playback]

class FilmOk : Prop where
  good [Scale] {s : Hy Plate} : AlivePlate s → GoodPage 0 (film s)
  agree [Scale] {s z : Hy Plate} :
    AlivePlate s → AlivePlate z → Ev (cal.Adj s z) →
    ∀ a : Hy ℝ, Std YY a → Fine a (film s - film z)

class FilmExec : Prop where
  hat [Session] {W : Work} {s : Var Plate} {x : Var (V 3)} :
    PlateHere W s → Comp (plan .low) W x →
      Comp (plan .low) W (vertHat (film s) x)

variable [Low.Program]

class PayloadOk : Prop where
  good [Scale] {i : Hy ℤ} {l : Hy Lane} {p : Hy ℤ} :
    Job i l → Ev (p ∈ pages (dest i)) → GoodPage (-12) (scalar i l p)

class PayloadExec : Prop where
  hat [Session] {W : Work} {i : Var ℤ} {β : Hy Bool} {s : Hy ℕ}
      {l : Hy Lane} {p : Var ℤ} {x : Var (V 3)} :
    WriteHere W i β s → Ev (l ∈ active) → Here W (p ∈ pages (dest i)) →
    Comp (plan .low) W (E := ℝ) ((p : ℝ) - cal.write i) →
    Comp (plan .low) W x → Comp (plan .low) W (vertHat (scalar i l p) x)

end

/-! ## Printing with calendar offsets -/

lemma pages_sum [DatesExec] [Session] {W : Work} {i : Var ℤ} (h : PrintHere W i)
    {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
    (f : Vars (ℤ → E))
    (hf : ∀ {U : Work}, U ⊒[model] W → ∀ p : Var ℤ, Here U (p ∈ pages (dest i)) →
      Comp (plan .low) U (E := ℝ) ((p : ℝ) - cal.write i) →
      Comp (plan .low) U (f p)) :
    Comp (plan .low) W (∑ p ∈ pages (dest i), f p) := by
  have d := DatesExec.ready h
  have step (a b : ℤ) : Finset.Ico a b = Finset.Icc a (b - 1) := by ext; simp
  simp only [pages, step] at hf ⊢
  refine Comp.sum_int_Icc_rel d.to_lo ?_ f fun U h p c hp => hf h p hp c
  exact (d.to_hi.sub Comp.one).congr (here_all by dsimp only; push_cast; ring)

variable [Playback]

structure RunPitch [Session] (W : Work) (s : Var Plate) (Δ : Var ℝ) : Prop where
  offset : Comp (plan .low) W Δ
  pitch : Comp (plan .low) W (lam s Δ)
  inverse : Comp (plan .low) W (lam s Δ)⁻¹
  dil : Comp (plan .low) W ((rates s).dil Δ)
  undil : Comp (plan .low) W ((rates s).dil (-Δ))

/-- Dilation factors at write times. -/
class PitchExec : Prop where
  stack [Session] {W : Work} {i : Var ℤ} {t : Var ℝ} :
    PrintHere W i →
    (∀ [Point], Active W → Lim (t - start i)) → Comp (plan .low) W (t - start i) →
    RunPitch W (cal.labelStack i) (origin i - t)
  page [Session] {W : Work} {i p : Var ℤ} {t : Var ℝ} :
    PrintHere W i → Here W (p ∈ pages (dest i)) →
    Comp (plan .low) W (E := ℝ) ((p : ℝ) - cal.write i) →
    (∀ [Point], Active W → Lim (t - start i)) → Comp (plan .low) W (t - start i) →
    RunPitch W (cal.labelStack i) (cal.time p - t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
