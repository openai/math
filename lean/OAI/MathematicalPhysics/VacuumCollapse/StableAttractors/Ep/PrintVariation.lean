module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotMixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolarCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras

-- internal

/-!
# Printing variations: linearity

See `Line` for the convention. Directions `PrintDir` allow bigger
perturbations than the argument disk we require for linearity:
we take the first-order coefficient along a **rescaled** line.
On arc maps on the disk, polarization gives linearity in powers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PrintVariation

set_option autoImplicit false

open scoped EvRW

open Fifth

variable [Epoch]

/-- The argument disk (LF component of a good low prescription). -/
public abbrev Disk := LFGood z 1.008

public theorem disk_ok : K.IsDisk Disk := /-impl-/ {
  zero := .zero
  add hx hy := hx.add hy
  smul ht hx := (hx.const_smul ht).grow (zero_add _).le }

/-- Plot along a line in the disk. -/
public theorem disk_plot {x v : ℋ LF} (hx : Disk x) (hv : Disk v) :
    lfView.Plot .arc (fun t => x + t • v) := /-impl-/
  fun y hy => (Scale.Plot.const_bd (hx.bd.of_val y hy)).add
    ((K.plot_id .arc).smul (.const_bd (hv.bd.of_val y hy)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℋ (LF → E)}

/-- If the operation preserves plots on the disk, we have in particular an
arc map (test on lines). -/
public theorem arc
    (h : ∀ x : ℋ (ℝ → LF), (∀ t : ℋ ℝ, K.Bd 0 t → Disk (x t)) →
      lfView.Plot .arc x → K.Plot .arc (fun t => f (x t))) :
    K.ArcMap Disk f := /-impl-/
  fun _ _ hx hv => h _ (fun _ ht => disk_ok.add hx (disk_ok.smul ht hv)) (disk_plot hx hv)

variable [PrintKit] {u u' : ℋ LF}

-- begin internal

omit [Epoch] [PrintKit] in
theorem var_polar [Cur] (f : LF → E) (u : LF) :
    printVar u f = printGain • K.polarD (printLine u 1) f 0 := by
  simp only [printVar, printLine, Scale.polarD, zero_add, one_mul, div_eq_mul_inv, smul_smul]

theorem line_one (hu : PrintDir u) : Disk (printLine u 1) :=
  PrintKit.line hu (K.const_bd 1)

theorem gain_negl {v : ℋ E} (hv : K.Negl v) :
    K.Negl (printGain • v) :=
  PrintKit.gain.bd.modt.smul_negl hv

-- end internal

public theorem var_add (hf : K.ArcMap Disk f) (hu : PrintDir u) (hu' : PrintDir u') :
    K.Negl (printVar (u + u') f - (printVar u f + printVar u' f)) := /-impl-/ by
  have he : Ev (printLine (u + u') 1 = printLine u 1 + printLine u' 1) :=
    .all (smul_add ..)
  simp only [var_polar, ← smul_add, ← smul_sub]
  evrw [he]
  exact gain_negl (hf.polarD_add disk_ok (line_one hu) (line_one hu') disk_ok.zero)

public theorem var_smul (hf : K.ArcMap Disk f) (hu : PrintDir u) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    K.Negl (printVar (t • u) f - t • printVar u f) := /-impl-/ by
  have he : Ev (printLine (t • u) 1 = t • printLine u 1) := .all (smul_comm ..)
  simp only [var_polar]
  evrw [he]
  refine (gain_negl (hf.polarD_smul ht (line_one hu) disk_ok.zero)).congr (.all ?_)
  intro
  rw [smul_sub, smul_comm printGain t]

public theorem var_congr
    (h : ∀ t : ℋ ℝ, K.Bd 0 t → K.Negl (f (printLine u t) - g (printLine u' t))) :
    K.Negl (printVar u f - printVar u' g) := /-impl-/ by
  simp only [printVar, ← smul_sub, ← Scale.pcoeff_sub]
  refine gain_negl fun a => ?_
  apply K.pcoeff_bd
  exact fun t ht => h t ht.bd a

public theorem agree_line {τ : RefTime} (he : τ.Agrees lfView u u')
    {t : ℋ ℝ} (ht : K.Bd 0 t) :
    τ.Agrees lfView (printLine u t) (printLine u' t) := /-impl-/ by
  intro x hx hx'
  simp only [printLine, Pi.smul_apply, ← smul_sub]
  exact (ht.div PrintKit.gain.lo).modt.smul_negl (he x hx hx')

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PrintVariation
