module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatOptics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.BillTools

/-!
# The bridge: cost transfer and cylinder calculus

Pulling between a physical region and its image (film), pushing
back, and making periodic time shears. This includes chart pushes
and the simpler operations with dyadic rescaling
(`Cyl.look`, `Cyl.patch`). We get
* bundle transfer, with frequency width and all cost bookkeeping
  at the subpower budget;
* tariff slice-cost transfer on level films;
* the consequent transfer of stamps, bills and slips.

The key transfer facts themselves are provided by an API class.
Including it, a convenient list of variables for using **all**
theorems in this file is

    variable [Freq] [Later] [PacketAPI] [SliceFeeAPI] [BridgeAPI]

The following naming conventions apply here and in the imports.
Think of switching between torus (`Stamp`, `t.Bill`, `Slip`)
and cylinder (prefix C).
* For a cylinder cost, `.spot`, `.look`, `.chart_pull`
  give torus costs.
* For a torus cost, `.patch`, `.chart_push` give cylinder costs.
* Under the cylinder-cost namespaces,
  `of_spot`, `patchSum`, `pushes` give costs from a
  family of torus costs, as in dyadic or chart patching.
* Products with a field having sup bounds (stamp):
  `.times`, `.ctimes` (real, complex scalar field), `.clm`
  (CLM field; complex-linear on bills), `.bilinear`
  (parameterizing the CLM linearly in another field).
  Also paths through real-linear CLMs on bills when the tariff is real.
  In all cases the amplitude of the stamped field enters as a factor;
  for unit amplitude and frequency see also variants ending in ₁.
* Derivatives `.pd`, `.rpd` on torus, cylinder respectively.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open Ultra Cyl Micro
open scoped FastInstances FastInstances.Normed

class BridgeAPI : Prop where
  pull_bundle [Freq] [Later] {d : Hy Film}
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {α : Prop} {p : Hy ℝ} {f : Hy (V 4 → E)}
      (h : Film.Good d) (hp : Scale p) (hf : CBundle α p f) :
    Bundle α p (d.pull f)
  push_bundle [Freq] [Later] {d : Hy Film}
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {α : Prop} {p : Hy ℝ} {f : Hy (V 4 → E)}
      (h : Film.Good d) (hp : Scale p) (hf : Bundle α p f) :
    CBundle α p (d.push f)
  pull_cost [Freq] [Later] {d : Hy Film} {I : Hy Type} [Testable I]
      {ι : Type} [Fintype ι] {b : Budget} {t : Tariff b I}
      {f : Family (I → V 4 → ι → ℂ)} {A : Hy ℝ}
      (h : Film.Good d) (hl : Ev d.Level) (hb : subpow ≤ b)
      (hf : t.CCost f A) (hc : ∀ i : Family I, Ev (IsCd 0 (f i))) :
    t.SliceCost (fun i => d.pull (f i)) A
  push_cost [Freq] [Later] {d : Hy Film} {I : Hy Type} [Testable I]
      {ι : Type} [Fintype ι] {b : Budget} {t : Tariff b I}
      {f : Family (I → V 4 → ι → ℂ)} {A : Hy ℝ}
      (h : Film.Good d) (hl : Ev d.Level) (hb : subpow ≤ b)
      (hf : t.SliceCost f A) (hc : ∀ i : Family I, Ev (Continuous (f i)))
      (hper : ∀ i : Family I, Ev (TPer (f i))) :
    t.CCost (fun i => d.push (f i)) A
  bundle_shear [Freq]
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {α : Prop} {p : Hy ℝ} {n : ℕ} {f : Hy (V (n+1) → E)} {ϕ : Hy (V n → ℝ)}
      (h : Bundle α p f) (hp : Scale p)
      (hϕ : Nice subpow 1 1 ϕ) (hper : Ev (TPer ϕ)) :
    Bundle α p (f ∘ shear ϕ)
  cost_shear [Freq]
      {I : Hy Type} [Testable I] {ι : Type} [Fintype ι] {b : Budget} {t : Tariff b I}
      {A : Hy ℝ} {n : ℕ} {f : Family (I → V (n+1) → ι → ℂ)} {ϕ : Hy (V n → ℝ)}
      (h : t.FieldCost f A)
      (hc : ∀ i : Family I, Ev (Continuous (f i)))
      (hp : ∀ i : Family I, Ev (TPer (f i))) (hϕ : Ev (Continuous ϕ)) :
    t.FieldCost (fun i => f i ∘ shear ϕ) A

namespace Film.Good
export BridgeAPI (pull_bundle push_bundle pull_cost push_cost)
end Film.Good

alias Bundle.comp_shear := BridgeAPI.bundle_shear
alias Tariff.FieldCost.comp_shear := BridgeAPI.cost_shear

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [Freq] {α β γ : Prop} {p q r A B : Hy ℝ} {b : Budget}

/-! ## Film actions -/

namespace Film.Good

variable {d : Hy Film} {f g : Hy (V 4 → E)}

theorem pull_cd {k : ℕ} (h : Good d) (hf : Ev (IsCd k f)) :
    Ev (ContDiff ℝ k (d.pull f)) := by
  filter_upwards [h.cd_phys k, hf, h.screen.cd k, h.screen.short, h.away] with _ hp hf hc hs ha
  rw [pull_def]
  have hs' : Short (fun y => d.cut y • f (d.phys y)) :=
    hs.of_vanish fun _ e => by rw [e, zero_smul]
  apply hs'.contDiff_wrap
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport d.cut
  · exact hc.contDiffAt.smul ((hf.contDiffAt (ha y hy)).comp y hp.contDiffAt)
  refine contDiffAt_const (c := (0:E)).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with y he
  exact show _ = 0 from by rw [show d.cut y = 0 from he, zero_smul]

theorem push_cd {k : ℕ} (h : Good d) (hf : Ev (ContDiff ℝ k f)) :
    Ev (IsCd k (d.push f)) := by
  filter_upwards [h.push_zero f, h.cd_coords k, hf, h.screen.cd k] with _ hz hp hf hc
  have hk : ContDiff ℝ k (d.push f) := by
    rw [funext (push_apply d f)]
    exact (hc.comp hp).smul (hf.comp hp)
  exact ⟨hz, fun _ => hk.contDiffAt⟩

theorem pull_sup (h : Good d) (hb : sharp ≤ b)
    (hf : ∀ x : Hy (V 4), ‖f x‖ ≲[b] A) (y : Hy (V 4)) :
    ‖d.pull f y‖ ≲[b] A := by
  simpa only [one_mul, pull_apply] using Pay.rsmul
    ((h.screen.sup (wrap y)).mono hb) (hf (d.phys (wrap y)))

theorem push_sup (h : Good d) (hb : sharp ≤ b)
    (hf : ∀ y : Hy (V 4), ‖f y‖ ≲[b] A) (x : Hy (V 4)) :
    ‖d.push f x‖ ≲[b] A := by
  simpa only [one_mul, push_apply] using Pay.rsmul
    ((h.screen.sup (d.coords x)).mono hb) (hf (d.coords x))

variable [Later]

theorem pull_fuzz (h : Good d) (e : f ≋ g) : d.pull f ≋ d.pull g := by
  intro y
  simp only [pull_apply, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have hu := (h.screen.sup (wrap y)).mono (sharp_le.trans subpow_le_poly)
  exact (e.norm_sub _).mul_left (by fgrow [hu])

theorem push_fuzz (h : Good d) (e : f ≋ g) : d.push f ≋ d.push g := by
  intro x
  simp only [push_apply, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have hu := (h.screen.sup (d.coords x)).mono (sharp_le.trans subpow_le_poly)
  exact (e.norm_sub _).mul_left (by fgrow [hu])

theorem pull_reg (h : Good d) (hf : CReg f) : TReg (d.pull f) :=
  ⟨.of_forall (tPer_pull d f),
    fun y => NiceAt.one_iff.mp (h.pull_nice subpow_le_poly .rfl hf y)⟩

theorem push_reg (h : Good d) (hf : TReg f) : CReg (d.push f) :=
  h.push_nice subpow_le_poly .rfl hf.mod.nice

variable [BridgeAPI]

theorem pull_stamp [FiniteDimensional ℝ E] (h : Good d) (hf : CStamp α p f A) :
    Stamp α p (d.pull f) A :=
  ⟨hf.scale, hf.tame, h.pull_bundle hf.scale hf.bundle, h.pull_sup sharp_le hf.sup⟩

theorem push_stamp [FiniteDimensional ℝ E] (h : Good d) (hf : Stamp α p f A) :
    CStamp α p (d.push f) A :=
  ⟨hf.scale, hf.tame, h.push_bundle hf.scale hf.bundle, h.push_sup sharp_le hf.sup⟩

section

variable {I : Hy Type} [Testable I] {ι : Type} [Fintype ι] {t : Tariff subpow I}
  {f : Family (I → V 4 → ι → ℂ)}

theorem pull_bill (h : Good d) (hl : Ev d.Level) (hf : t.CBill α p f A) :
    t.Bill α p (fun i => d.pull (f i)) A :=
  ⟨hf.scale, hf.tame, fun i => h.pull_bundle hf.scale (hf.bundle i),
    h.pull_cost hl le_rfl hf.cost fun i => (hf.low i).reg.cd (.of_forall one_ne_zero) 0⟩

theorem push_bill (h : Good d) (hl : Ev d.Level) (hf : t.Bill α p f A) :
    t.CBill α p (fun i => d.push (f i)) A :=
  ⟨hf.scale, hf.tame, fun i => h.push_bundle hf.scale (hf.bundle i),
    h.push_cost hl le_rfl hf.cost (fun i => (hf.low i).reg.cont) fun i => (hf.low i).reg.per⟩

end

variable [PacketAPI]

theorem pull_slice (h : Good d) (hl : Ev d.Level) (hb : subpow ≤ b) (hA : Ev (A ≠ 0))
    (hf : CSlice b f A) (hc : Ev (IsCd 0 f)) : Slice b (d.pull f) A := by
  apply Slice.of_pay
  intro L
  refine (h.pull_cost hl hb ((hf.map L).pay hA) (fun _ => hc.mono (·.clm_comp L))).congr ?_
  exact .of_forall (funext fun _ => d.pull_map L.toLinearMap f)

theorem push_slice (h : Good d) (hl : Ev d.Level) (hb : subpow ≤ b) (hA : Ev (A ≠ 0))
    (hf : Slice b f A) (hc : Ev (Continuous f))
    (hper : Ev (TPer f)) : CSlice b (d.push f) A := by
  intro j
  apply Slice.of_pay
  intro L
  have hu := h.push_cost hl hb ((hf.map L).pay hA) (fun _ => hc.mono (L.continuous.comp ·))
    (fun _ => hper.mono fun p x k => congrArg L (p x k))
  refine ((hu.congr (g := fun _ x => L (d.push f x))
    (.of_forall (funext fun _ => d.push_map L.toLinearMap f))).spot j).congr ?_
  exact .of_forall (funext fun _ => spot_clm L j _)

theorem pull_slip [FiniteDimensional ℝ E] (h : Good d) (hl : Ev d.Level)
    (hf : CSlip α p f A) : Slip α p (d.pull f) A :=
  ⟨hf.scale, hf.tame, h.pull_bundle hf.scale hf.bundle,
    h.pull_slice hl le_rfl hf.tame.nz hf.slice (hf.low.reg.cd (.of_forall one_ne_zero) 0)⟩

theorem push_slip [FiniteDimensional ℝ E] (h : Good d) (hl : Ev d.Level)
    (hf : Slip α p f A) : CSlip α p (d.push f) A :=
  ⟨hf.scale, hf.tame, h.push_bundle hf.scale hf.bundle,
    h.push_slice hl le_rfl hf.tame.nz hf.slice hf.low.reg.cont hf.low.reg.per⟩

end Film.Good

/-! ## Dilation and chart actions -/

section

variable [Later] [BridgeAPI]
variable {η : V 4 → ℝ} {c : Hy Chart} {l u : ℝ}
variable {I : Hy Type} [Testable I] {ι : Type} [Fintype ι]

namespace CBundle

variable [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}

protected theorem look (h : CBundle α p f) (hp : Scale p)
    (hη : Mask η) (j : Hy ℤ) :
    Bundle α p (Cyl.look j η f) := by
  simpa only [Film.shell_pull] using
    (Film.shell_good j hη).pull_bundle hp h

theorem chart_pull (h : CBundle α p f) (hp : Scale p)
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    Bundle α p (c.pull j l u f) := by
  simpa only [Chart.film_pull] using
    (hv.film_good j hw).pull_bundle hp h

end CBundle

namespace CStamp

variable [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}

protected theorem look (h : CStamp α p f A)
    (hη : Mask η) (j : Hy ℤ) :
    Stamp α p (Cyl.look j η f) A := by
  simpa only [Film.shell_pull] using
    (Film.shell_good j hη).pull_stamp h

theorem chart_pull (h : CStamp α p f A)
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    Stamp α p (c.pull j l u f) A := by
  simpa only [Chart.film_pull] using
    (hv.film_good j hw).pull_stamp h

end CStamp

namespace CSlip

variable [PacketAPI] [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}

protected theorem look (h : CSlip α p f A)
    (hη : Mask η) (j : Hy ℤ) :
    Slip α p (Cyl.look j η f) A := by
  simpa only [Film.shell_pull] using
    (Film.shell_good j hη).pull_slip (.of_forall (Film.shell_level η j)) h

theorem chart_pull (h : CSlip α p f A)
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    Slip α p (c.pull j l u f) A := by
  simpa only [Chart.film_pull] using
    (hv.film_good j hw).pull_slip (.of_forall (c.film_level j l u)) h

end CSlip

namespace Tariff.CBill

variable {t : Tariff subpow I} {f : Family (I → V 4 → ι → ℂ)}

protected theorem look (h : t.CBill α p f A)
    (hη : Mask η) (j : Hy ℤ) :
    t.Bill α p (fun i => Cyl.look j η (f i)) A := by
  simpa only [Film.shell_pull] using
    (Film.shell_good j hη).pull_bill (.of_forall (Film.shell_level η j)) h

theorem chart_pull (h : t.CBill α p f A)
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    t.Bill α p (fun i => c.pull j l u (f i)) A := by
  simpa only [Chart.film_pull] using
    (hv.film_good j hw).pull_bill (.of_forall (c.film_level j l u)) h

end Tariff.CBill

namespace CSlice

variable [PacketAPI] {f : Hy (V 4 → E)}

protected theorem look (h : CSlice b f A)
    (hb : subpow ≤ b) (hA : Ev (A ≠ 0)) (hc : Ev (IsCd 0 f))
    (hη : Mask η) (j : Hy ℤ) :
    Slice b (Cyl.look j η f) A := by
  simpa only [Film.shell_pull] using
    (Film.shell_good j hη).pull_slice (.of_forall (Film.shell_level η j)) hb hA h hc

theorem chart_pull (h : CSlice b f A)
    (hb : subpow ≤ b) (hA : Ev (A ≠ 0)) (hc : Ev (IsCd 0 f))
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    Slice b (c.pull j l u f) A := by
  simpa only [Chart.film_pull] using
    (hv.film_good j hw).pull_slice (.of_forall (c.film_level j l u)) hb hA h hc

end CSlice

namespace Tariff.CCost

variable {t : Tariff b I} {f : Family (I → V 4 → ι → ℂ)}

protected theorem look (h : t.CCost f A)
    (hb : subpow ≤ b) (hc : ∀ i : Family I, Ev (IsCd 0 (f i)))
    (hη : Mask η) (j : Hy ℤ) :
    t.SliceCost (fun i => Cyl.look j η (f i)) A := by
  simpa only [Film.shell_pull] using
    (Film.shell_good j hη).pull_cost (.of_forall (Film.shell_level η j)) hb h hc

theorem chart_pull (h : t.CCost f A)
    (hb : subpow ≤ b) (hc : ∀ i : Family I, Ev (IsCd 0 (f i)))
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    t.SliceCost (fun i => c.pull j l u (f i)) A := by
  simpa only [Chart.film_pull] using
    (hv.film_good j hw).pull_cost (.of_forall (c.film_level j l u)) hb h hc

end Tariff.CCost

namespace Bundle

variable [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}

protected theorem patch (h : Bundle α p f) (hp : Scale p)
    (hη : Mask η) (j : Hy ℤ) :
    CBundle α p (Cyl.patch j η f) := by
  simpa only [Film.shell_push] using
    (Film.shell_good j hη).push_bundle hp h

theorem chart_push (h : Bundle α p f) (hp : Scale p)
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    CBundle α p (c.push j l u f) := by
  simpa only [Chart.film_push] using
    (hv.film_good j hw).push_bundle hp h

end Bundle

namespace Stamp

variable [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}

protected theorem patch (h : Stamp α p f A)
    (hη : Mask η) (j : Hy ℤ) :
    CStamp α p (Cyl.patch j η f) A := by
  simpa only [Film.shell_push] using
    (Film.shell_good j hη).push_stamp h

theorem chart_push (h : Stamp α p f A)
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    CStamp α p (c.push j l u f) A := by
  simpa only [Chart.film_push] using
    (hv.film_good j hw).push_stamp h

end Stamp

namespace Slip

variable [PacketAPI] [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}

protected theorem patch (h : Slip α p f A)
    (hη : Mask η) (j : Hy ℤ) :
    CSlip α p (Cyl.patch j η f) A := by
  simpa only [Film.shell_push] using
    (Film.shell_good j hη).push_slip (.of_forall (Film.shell_level η j)) h

theorem chart_push (h : Slip α p f A)
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    CSlip α p (c.push j l u f) A := by
  simpa only [Chart.film_push] using
    (hv.film_good j hw).push_slip (.of_forall (c.film_level j l u)) h

end Slip

namespace Tariff.Bill

variable {t : Tariff subpow I} {f : Family (I → V 4 → ι → ℂ)}

protected theorem patch (h : t.Bill α p f A)
    (hη : Mask η) (j : Hy ℤ) :
    t.CBill α p (fun i => Cyl.patch j η (f i)) A := by
  simpa only [Film.shell_push] using
    (Film.shell_good j hη).push_bill (.of_forall (Film.shell_level η j)) h

theorem chart_push (h : t.Bill α p f A)
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    t.CBill α p (fun i => c.push j l u (f i)) A := by
  simpa only [Chart.film_push] using
    (hv.film_good j hw).push_bill (.of_forall (c.film_level j l u)) h

end Tariff.Bill

namespace Slice

variable [PacketAPI] {f : Hy (V 4 → E)}

protected theorem patch (h : Slice b f A)
    (hb : subpow ≤ b) (hA : Ev (A ≠ 0)) (hc : Ev (Continuous f))
    (hper : Ev (TPer f))
    (hη : Mask η) (j : Hy ℤ) :
    CSlice b (Cyl.patch j η f) A := by
  simpa only [Film.shell_push] using
    (Film.shell_good j hη).push_slice (.of_forall (Film.shell_level η j)) hb hA h hc hper

theorem chart_push (h : Slice b f A)
    (hb : subpow ≤ b) (hA : Ev (A ≠ 0)) (hc : Ev (Continuous f))
    (hper : Ev (TPer f))
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    CSlice b (c.push j l u f) A := by
  simpa only [Chart.film_push] using
    (hv.film_good j hw).push_slice (.of_forall (c.film_level j l u)) hb hA h hc hper

end Slice

namespace Tariff.SliceCost

variable {t : Tariff b I} {f : Family (I → V 4 → ι → ℂ)}

protected theorem patch (h : t.SliceCost f A)
    (hb : subpow ≤ b) (hc : ∀ i : Family I, Ev (Continuous (f i)))
    (hper : ∀ i : Family I, Ev (TPer (f i)))
    (hη : Mask η) (j : Hy ℤ) :
    t.CCost (fun i => Cyl.patch j η (f i)) A := by
  simpa only [Film.shell_push] using
    (Film.shell_good j hη).push_cost (.of_forall (Film.shell_level η j)) hb h hc hper

theorem chart_push (h : t.SliceCost f A)
    (hb : subpow ≤ b) (hc : ∀ i : Family I, Ev (Continuous (f i)))
    (hper : ∀ i : Family I, Ev (TPer (f i)))
    (hv : Chart.Valid c) (hw : Chart.Width l u) (j : Hy ℤ) :
    t.CCost (fun i => c.push j l u (f i)) A := by
  simpa only [Chart.film_push] using
    (hv.film_good j hw).push_cost (.of_forall (c.film_level j l u)) hb h hc hper

end Tariff.SliceCost

end

/-! ## Shears

The slice norm needn't transfer, but the *spacetime* cost does.
-/

theorem Stamp.comp_shear [BridgeAPI] [FiniteDimensional ℝ E] {n : ℕ}
    {f : Hy (V (n+1) → E)} {ϕ : Hy (V n → ℝ)}
    (h : Stamp α p f A) (hϕ : Nice subpow 1 1 ϕ) (hper : Ev (TPer ϕ)) :
    Stamp α p (f ∘ shear ϕ) A :=
  ⟨h.scale, h.tame, h.bundle.comp_shear h.scale hϕ hper, fun _ => h.sup _⟩

theorem fieldCost_shear_iff [BridgeAPI] {n : ℕ}
    {I : Hy Type} [Testable I] {ι : Type} [Fintype ι] {t : Tariff b I}
    {f : Family (I → V (n+1) → ι → ℂ)} {ϕ : Hy (V n → ℝ)}
    (hc : ∀ i : Family I, Ev (Continuous (f i))) (hp : ∀ i : Family I, Ev (TPer (f i)))
    (hϕ : Ev (Continuous ϕ)) (hper : Ev (TPer ϕ)) :
    t.FieldCost (fun i => f i ∘ shear ϕ) A ↔ t.FieldCost f A := by
  refine ⟨fun h => ?_, fun h => h.comp_shear hc hp hϕ⟩
  have hc' (i : Family I) : Ev (Continuous (f i ∘ shear ϕ)) :=
    ((hc i).and hϕ).mono fun h => h.1.comp (continuous_shear h.2)
  have hp' (i : Family I) : Ev (TPer (f i ∘ shear ϕ)) :=
    ((hp i).and hper).mono fun h => tPer_shear h.1 h.2
  exact (h.comp_shear hc' hp' (ϕ := -ϕ) (hϕ.mono Continuous.neg)).congr
    (.of_forall (funext fun i => funext fun y => by
      simp only [Function.comp_apply, shear_shear_neg]))

/-! ## Locally finite sums

For patching dyadic spots, the local window has bounded size. For
pushing from our charts the local window has size subpower.
-/

section

variable {η : V 4 → ℝ} {c : Hy Chart} {l u : ℝ}

omit [Freq] in
theorem spot_patchSum (hη : Annular η) (k : Hy ℤ) (b : Budget) :
    ∃ s : Hy (Finset ℤ), ↑s.card ≲[b] 1 ∧
      Ev (∀ f : ℤ → V 4 → E,
        spot k (patchSum η f) = spot k (∑ j ∈ s, patch j η (f j))) := by
  obtain ⟨t, ht⟩ := hη.overlaps (isCompact_spotBand (n := 4))
    (fun h => (spotBand_region h).1 rfl)
  refine ⟨t.map (Equiv.addRight k).toEmbedding, ?_, .of_forall ?_⟩
  · simp only [Finset.card_map]
    exact .const _
  intro _ f
  apply look_congr
  intro y hy
  rw [Finset.sum_apply]
  exact patchSum_eq hη f fun j hj => Finset.mem_map.mpr
    ⟨j-k, ht _ y (support_spotIn hy)
      (by rw [show -(j-k) = -j+k by omega, dy_add]; exact hj), sub_add_cancel ..⟩

theorem Chart.Valid.spot_pushes [Later] (hv : Chart.Valid c)
    (hw : Chart.Width l u) (k : Hy ℤ) :
    Ev (∀ f : ℤ → V 4 → E,
      spot k (c.pushes l u f) = spot k (∑ j ∈ c.window k, c.push j l u (f j))) := by
  filter_upwards [hv.works, hv.window_spot] with _ h hwin
  intro f
  apply look_congr
  intro y hy
  rw [Finset.sum_apply]
  exact h.pushes_eq hw f (hwin _ k (by rw [dy_neg_dy]; exact support_spotIn hy))

variable {I : Hy Type} {ι : Type} [Fintype ι]

namespace CBundle

variable {f : Hy (ℤ → V 4 → E)}

theorem patchSum_of_patch (hη : Mask η)
    (h : ∀ j : Hy ℤ, CBundle α p (Cyl.patch j η (f j))) :
    CBundle α p (Cyl.patchSum η f) := by
  refine of_spot (.of_forall (patchSum_at_zero hη.annular _)) fun k => ?_
  obtain ⟨s, hs, he⟩ := spot_patchSum (E := E) hη.annular k subpow
  have hu := hsum (hs.mono subpow_le_poly)
    (f := fun j => (Cyl.patch j η (f j))) (fun j _ => h j)
  exact (hu.spot k).congr (he.mono fun he => (he f).symm)

theorem pushes_of_push [Later] (hv : Chart.Valid c) (hw : Chart.Width l u)
    (h : ∀ j : Hy ℤ, CBundle α p (c.push j l u (f j))) :
    CBundle α p (c.pushes l u f) := by
  refine of_spot (hv.works.mono fun h => h.pushes_zero ..) fun k => ?_
  have hs := hv.window_sub k
  have he := hv.spot_pushes (E := E) hw k
  have hu := hsum (hs.mono subpow_le_poly)
    (f := fun j => (c.push j l u (f j))) (fun j _ => h j)
  exact (hu.spot k).congr (he.mono fun he => (he f).symm)

variable [Later] [BridgeAPI] [FiniteDimensional ℝ E]

protected theorem patchSum (hη : Mask η) (hp : Scale p)
    (h : ∀ j : Hy ℤ, Bundle α p (f j)) :
    CBundle α p (Cyl.patchSum η f) :=
  patchSum_of_patch hη fun j => (h j).patch hp hη j

protected theorem pushes (hv : Chart.Valid c) (hw : Chart.Width l u) (hp : Scale p)
    (h : ∀ j : Hy ℤ, Bundle α p (f j)) :
    CBundle α p (c.pushes l u f) :=
  pushes_of_push hv hw fun j => (h j).chart_push hp hv hw j

end CBundle

namespace CStamp

variable {f : Hy (ℤ → V 4 → E)}

theorem patchSum_of_patch (hη : Mask η)
    (h : ∀ j : Hy ℤ, CStamp α p (Cyl.patch j η (f j)) A) :
    CStamp α p (Cyl.patchSum η f) A := by
  refine of_spot (.of_forall (patchSum_at_zero hη.annular _)) fun k => ?_
  obtain ⟨s, hs, he⟩ := spot_patchSum (E := E) hη.annular k subpow
  have hu := hsum (h 0).scale (h 0).tame hs
    (f := fun j => (Cyl.patch j η (f j))) (fun j _ => h j)
  exact (hu.spot k).congr (he.mono fun he => (he f).symm)

theorem pushes_of_push [Later] (hv : Chart.Valid c) (hw : Chart.Width l u)
    (h : ∀ j : Hy ℤ, CStamp α p (c.push j l u (f j)) A) :
    CStamp α p (c.pushes l u f) A := by
  refine of_spot (hv.works.mono fun h => h.pushes_zero ..) fun k => ?_
  have hs := hv.window_sub k
  have he := hv.spot_pushes (E := E) hw k
  have hu := hsum (h 0).scale (h 0).tame hs
    (f := fun j => (c.push j l u (f j))) (fun j _ => h j)
  exact (hu.spot k).congr (he.mono fun he => (he f).symm)

variable [Later] [BridgeAPI] [FiniteDimensional ℝ E]

protected theorem patchSum (hη : Mask η)
    (h : ∀ j : Hy ℤ, Stamp α p (f j) A) :
    CStamp α p (Cyl.patchSum η f) A :=
  patchSum_of_patch hη fun j => (h j).patch hη j

protected theorem pushes (hv : Chart.Valid c) (hw : Chart.Width l u)
    (h : ∀ j : Hy ℤ, Stamp α p (f j) A) :
    CStamp α p (c.pushes l u f) A :=
  pushes_of_push hv hw fun j => (h j).chart_push hv hw j

end CStamp

namespace CSlip

variable {f : Hy (ℤ → V 4 → E)}

theorem patchSum_of_patch (hη : Mask η)
    (h : ∀ j : Hy ℤ, CSlip α p (Cyl.patch j η (f j)) A) :
    CSlip α p (Cyl.patchSum η f) A := by
  refine of_spot (.of_forall (patchSum_at_zero hη.annular _)) fun k => ?_
  obtain ⟨s, hs, he⟩ := spot_patchSum (E := E) hη.annular k subpow
  have hu := hsum (h 0).scale (h 0).tame hs
    (f := fun j => (Cyl.patch j η (f j))) (fun j _ => h j)
  exact (hu.spot k).congr (he.mono fun he => (he f).symm)

theorem pushes_of_push [Later] (hv : Chart.Valid c) (hw : Chart.Width l u)
    (h : ∀ j : Hy ℤ, CSlip α p (c.push j l u (f j)) A) :
    CSlip α p (c.pushes l u f) A := by
  refine of_spot (hv.works.mono fun h => h.pushes_zero ..) fun k => ?_
  have hs := hv.window_sub k
  have he := hv.spot_pushes (E := E) hw k
  have hu := hsum (h 0).scale (h 0).tame hs
    (f := fun j => (c.push j l u (f j))) (fun j _ => h j)
  exact (hu.spot k).congr (he.mono fun he => (he f).symm)

variable [Later] [BridgeAPI] [PacketAPI] [FiniteDimensional ℝ E]

protected theorem patchSum (hη : Mask η)
    (h : ∀ j : Hy ℤ, Slip α p (f j) A) :
    CSlip α p (Cyl.patchSum η f) A :=
  patchSum_of_patch hη fun j => (h j).patch hη j

protected theorem pushes (hv : Chart.Valid c) (hw : Chart.Width l u)
    (h : ∀ j : Hy ℤ, Slip α p (f j) A) :
    CSlip α p (c.pushes l u f) A :=
  pushes_of_push hv hw fun j => (h j).chart_push hv hw j

end CSlip

namespace Tariff.CBill

variable {t : Tariff subpow I} {f : Family (ℤ → I → V 4 → ι → ℂ)}

theorem patchSum_of_patch (hη : Mask η)
    (h : ∀ j : Hy ℤ, t.CBill α p (fun i => Cyl.patch j η (f j i)) A) :
    t.CBill α p (fun i => Cyl.patchSum η (fun j => f j i)) A := by
  refine of_spot (fun i => (.of_forall (patchSum_at_zero hη.annular _))) fun k => ?_
  obtain ⟨s, hs, he⟩ := spot_patchSum (E := ι → ℂ) hη.annular k subpow
  have hu := hsum (h 0).scale (h 0).tame hs
    (f := fun j => (fun i => Cyl.patch j η (f j i))) (fun j _ => h j)
  exact (hu.spot k).congr (by
    refine he.mono fun he => funext fun i => ?_
    simpa only [Finset.sum_apply] using (he (fun j => f j i)).symm)

theorem pushes_of_push [Later] (hv : Chart.Valid c) (hw : Chart.Width l u)
    (h : ∀ j : Hy ℤ, t.CBill α p (fun i => c.push j l u (f j i)) A) :
    t.CBill α p (fun i => c.pushes l u (fun j => f j i)) A := by
  refine of_spot (fun i => (hv.works.mono fun h => h.pushes_zero ..)) fun k => ?_
  have hs := hv.window_sub k
  have he := hv.spot_pushes (E := ι → ℂ) hw k
  have hu := hsum (h 0).scale (h 0).tame hs
    (f := fun j => (fun i => c.push j l u (f j i))) (fun j _ => h j)
  exact (hu.spot k).congr (by
    refine he.mono fun he => funext fun i => ?_
    simpa only [Finset.sum_apply] using (he (fun j => f j i)).symm)

variable [Later] [BridgeAPI] [Testable I]

protected theorem patchSum (hη : Mask η)
    (h : ∀ j : Hy ℤ, t.Bill α p (f j) A) :
    t.CBill α p (fun i => Cyl.patchSum η (fun j => f j i)) A :=
  patchSum_of_patch hη fun j => (h j).patch hη j

protected theorem pushes (hv : Chart.Valid c) (hw : Chart.Width l u)
    (h : ∀ j : Hy ℤ, t.Bill α p (f j) A) :
    t.CBill α p (fun i => c.pushes l u (fun j => f j i)) A :=
  pushes_of_push hv hw fun j => (h j).chart_push hv hw j

end Tariff.CBill

namespace CSlice

variable {f : Hy (ℤ → V 4 → E)}

omit [Freq] in
theorem patchSum_of_patch (hη : Mask η)
    (h : ∀ j : Hy ℤ, CSlice b (Cyl.patch j η (f j)) A) :
    CSlice b (Cyl.patchSum η f) A := by
  intro k
  obtain ⟨s, hs, he⟩ := spot_patchSum (E := E) hη.annular k b
  have hu := hsum hs
    (f := fun j => (Cyl.patch j η (f j))) (fun j _ => h j)
  exact (hu.spot k).congr (he.mono fun he => (he f).symm)

theorem pushes_of_push [Later] (hv : Chart.Valid c) (hw : Chart.Width l u) (hb : subpow ≤ b)
    (h : ∀ j : Hy ℤ, CSlice b (c.push j l u (f j)) A) :
    CSlice b (c.pushes l u f) A := by
  intro k
  have hs := hv.window_sub k
  have he := hv.spot_pushes (E := E) hw k
  have hu := hsum (hs.mono hb)
    (f := fun j => (c.push j l u (f j))) (fun j _ => h j)
  exact (hu.spot k).congr (he.mono fun he => (he f).symm)

variable [Later] [BridgeAPI] [PacketAPI]

protected theorem patchSum (hη : Mask η)
    (hb : subpow ≤ b) (hA : Ev (A ≠ 0))
    (h : ∀ j : Hy ℤ, Slice b (f j) A)
    (hc : ∀ j : Hy ℤ, Ev (Continuous (f j)))
    (hper : ∀ j : Hy ℤ, Ev (TPer (f j))) :
    CSlice b (Cyl.patchSum η f) A :=
  patchSum_of_patch hη fun j => (h j).patch hb hA (hc j) (hper j) hη j

protected theorem pushes (hv : Chart.Valid c) (hw : Chart.Width l u)
    (hb : subpow ≤ b) (hA : Ev (A ≠ 0))
    (h : ∀ j : Hy ℤ, Slice b (f j) A)
    (hc : ∀ j : Hy ℤ, Ev (Continuous (f j)))
    (hper : ∀ j : Hy ℤ, Ev (TPer (f j))) :
    CSlice b (c.pushes l u f) A :=
  pushes_of_push hv hw hb fun j => (h j).chart_push hb hA (hc j) (hper j) hv hw j

end CSlice

namespace Tariff.CCost

variable {t : Tariff b I} {f : Family (ℤ → I → V 4 → ι → ℂ)}

theorem patchSum_of_patch (hη : Mask η)
    (h : ∀ j : Hy ℤ, t.CCost (fun i => Cyl.patch j η (f j i)) A) :
    t.CCost (fun i => Cyl.patchSum η (fun j => f j i)) A := by
  intro k
  obtain ⟨s, hs, he⟩ := spot_patchSum (E := ι → ℂ) hη.annular k b
  have hu := hsum₁ (h 0).nz hs
    (f := fun j => (fun i => Cyl.patch j η (f j i))) (fun j _ => h j)
  exact (hu.spot k).congr (by
    refine he.mono fun he => funext fun i => ?_
    simpa only [Finset.sum_apply] using (he (fun j => f j i)).symm)

theorem pushes_of_push [Later] (hv : Chart.Valid c) (hw : Chart.Width l u) (hb : subpow ≤ b)
    (h : ∀ j : Hy ℤ, t.CCost (fun i => c.push j l u (f j i)) A) :
    t.CCost (fun i => c.pushes l u (fun j => f j i)) A := by
  intro k
  have hs := hv.window_sub k
  have he := hv.spot_pushes (E := ι → ℂ) hw k
  have hu := hsum₁ (h 0).nz (hs.mono hb)
    (f := fun j => (fun i => c.push j l u (f j i))) (fun j _ => h j)
  exact (hu.spot k).congr (by
    refine he.mono fun he => funext fun i => ?_
    simpa only [Finset.sum_apply] using (he (fun j => f j i)).symm)

variable [Later] [BridgeAPI] [Testable I]

protected theorem patchSum (hη : Mask η)
    (hb : subpow ≤ b)
    (h : ∀ j : Hy ℤ, t.SliceCost (f j) A)
    (hc : ∀ (j : Hy ℤ) (i : Family I), Ev (Continuous (f j i)))
    (hper : ∀ (j : Hy ℤ) (i : Family I), Ev (TPer (f j i))) :
    t.CCost (fun i => Cyl.patchSum η (fun j => f j i)) A :=
  patchSum_of_patch hη fun j => (h j).patch hb (hc j) (hper j) hη j

protected theorem pushes (hv : Chart.Valid c) (hw : Chart.Width l u)
    (hb : subpow ≤ b)
    (h : ∀ j : Hy ℤ, t.SliceCost (f j) A)
    (hc : ∀ (j : Hy ℤ) (i : Family I), Ev (Continuous (f j i)))
    (hper : ∀ (j : Hy ℤ) (i : Family I), Ev (TPer (f j i))) :
    t.CCost (fun i => c.pushes l u (fun j => f j i)) A :=
  pushes_of_push hv hw hb fun j => (h j).chart_push hb (hc j) (hper j) hv hw j

end Tariff.CCost

end

/-! ## Cylinder derivatives -/

variable [Later] [BridgeAPI] [PacketAPI]

omit [Later] [BridgeAPI] [PacketAPI] in
theorem CLow.spot_rpd {f : Hy (V 4 → E)}
    (h : CLow p f) (i : Fin 4) (j : Hy ℤ) :
    Ev (Cyl.spot j (rpd i f) =
      pd i (look j (spotIn * rad) f) - look j (pd i (spotIn * rad)) f) :=
  (h.reg.cd (.of_forall one_ne_zero) 1).mono fun hf => look_rpd i mask_spotIn hf j

protected theorem CBundle.rpd [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}
    (h : CBundle α p f) (hp : Scale p) (i : Fin 4) :
    CBundle α p (rpd i f) := by
  refine of_spot (.of_forall (rpd_at_zero ..)) fun j => ?_
  exact (((h.look hp mask_spotIn.mul_rad j).pd i).sub
    (h.look hp (mask_spotIn.mul_rad.pd i) j)).congr ((h.low.spot_rpd i j).mono Eq.symm)

protected theorem CStamp.rpd [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}
    (h : CStamp α p f A) (i : Fin 4) : CStamp α p (rpd i f) (p * A) :=
  ⟨h.scale, h.scale.tame.mul h.tame, h.bundle.rpd h.scale i, fun x =>
    ((h.nice.rpd h.scale.lower i).val x).trans (by fgrow [])⟩

protected theorem CSlip.rpd [SliceFeeAPI] [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}
    (h : CSlip α p f A) (i : Fin 4) : CSlip α p (rpd i f) (p * A) := by
  refine of_spot (.of_forall (rpd_at_zero ..)) fun j => ?_
  have h₁ := (h.look mask_spotIn.mul_rad j).pd i
  have h₂ := h.look (mask_spotIn.mul_rad.pd i) j
  exact (h₁.sub (h₂.trans (by fgrow [h.scale.lower]) h₁.tame)).congr
    ((h.low.spot_rpd i j).mono Eq.symm)

variable {I : Hy Type} {ι κ : Type} [Fintype ι] [Fintype κ] [Testable I]

omit [Freq] [Later] [BridgeAPI] [PacketAPI] in
theorem Pay.family_ext {X Y : Hy (Type*)} [Testable X] {f g : Family (X → Y)}
    (h : ∀ x : Family X, Ev (f x = g x)) : Ev (f = g) :=
  (Testable.ev_all h).mono fun e => funext e

protected theorem Tariff.CBill.rpd [SliceFeeAPI] {t : Tariff subpow I}
    {f : Family (I → V 4 → ι → ℂ)}
    (h : t.CBill α p f A) (i : Fin 4) :
    t.CBill α p (fun k => rpd i (f k)) (p * A) := by
  refine of_spot (fun _ => .of_forall (rpd_at_zero ..)) fun j => ?_
  have h₁ := (h.look mask_spotIn.mul_rad j).pd i
  have h₂ := h.look (mask_spotIn.mul_rad.pd i) j
  refine (h₁.sub (h₂.trans (by fgrow [h.scale.lower]) h₁.tame)).congr ?_
  exact Pay.family_ext fun k => ((h.low k).spot_rpd i j).mono Eq.symm

/-! ## Cylinder products -/

omit [Freq] [Later] [BridgeAPI] [PacketAPI] in
theorem look_bilinear (L : F →L[ℝ] E →L[ℝ] G) {η θ : V 4 → ℝ} (he : Nest η θ)
    (j : ℤ) (g : V 4 → F) (f : V 4 → E) :
    look j η (fun x => L (g x) (f x)) =
      fun y => L (look j θ g y) (look j η f y) := by
  funext y
  rw [look_apply, look_apply, look_apply, map_smul, map_smul, smul_apply,
    smul_smul, he.mul]

theorem CBundle.bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F →L[ℝ] G) {f : Hy (V 4 → E)} {g : Hy (V 4 → F)}
    (h : CBundle α p f) (k : CBundle β q g)
    (hp : Scale p) (w : BandMix α p β q γ r) :
    CBundle γ r (fun x => L (f x) (g x)) := by
  obtain ⟨θ, hθ, he⟩ := nest_mask (mask_spotIn (n := 4))
  refine of_spot (k.at_zero.mono fun hz => by simp only [hz, map_zero]) fun j => ?_
  exact ((h.look hp hθ j).bilinear L (k.spot j) w).congr
    (.of_forall (look_bilinear L he _ _ _).symm)

theorem CStamp.bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F →L[ℝ] G) {f : Hy (V 4 → E)} {g : Hy (V 4 → F)}
    (h : CStamp α p f A) (k : CStamp β q g B) (w : BandMix α p β q γ r) :
    CStamp γ r (fun x => L (f x) (g x)) (A * B) :=
  ⟨w.scale, h.tame.mul k.tame, h.bundle.bilinear L k.bundle h.scale w,
    fun x => Pay.app (Pay.map L (h.sup x)) (k.sup x)⟩

omit [Freq] [Later] [BridgeAPI] [PacketAPI] in
private theorem look_cont {η : V 4 → ℝ} (hη : Mask η) (j : Hy ℤ)
    {f : Hy (V 4 → E)} (hc : Ev (IsCd 0 f)) :
    Ev (Continuous (look j η f)) :=
  hc.mono fun h => (contDiff_look hη (by simp) j h).continuous

omit [Later] [BridgeAPI] in
theorem CSlice.clm [FiniteDimensional ℝ E]
    {f : Hy (V 4 → E)} {m : Hy (V 4 → E →L[ℝ] F)}
    (h : CSlice b f A) (hA : Ev (A ≠ 0)) (hB : Ev (B ≠ 0))
    (hc : Ev (IsCd 0 f)) (hmc : Ev (IsCd 0 m))
    (hm : ∀ x : Hy (V 4), ‖m x‖ ≲[b] B) :
    CSlice b (fun x => m x (f x)) (B * A) := by
  intro j
  obtain ⟨θ, hθ, he⟩ := nest_mask (mask_spotIn (n := 4))
  refine ((h j).clm hA hB (look_cont mask_spotIn j hc) (look_cont hθ j hmc)
    (look_bound hθ hm j)).congr ?_
  exact .of_forall (look_bilinear (.id ℝ _) he j m f).symm

namespace CSlip

variable [FiniteDimensional ℝ E] {f : Hy (V 4 → E)}

theorem clm [FiniteDimensional ℝ F] {m : Hy (V 4 → E →L[ℝ] F)}
    (h : CSlip α p f A) (k : CStamp β q m B) (w : BandMix β q α p γ r) :
    CSlip γ r (fun x => m x (f x)) (B * A) :=
  ⟨w.scale, k.tame.mul h.tame,
    k.bundle.bilinear (.id ℝ _) h.bundle k.scale w,
    h.slice.clm h.tame.nz k.tame.nz (h.low.reg.cd (.of_forall one_ne_zero) 0)
      (k.low.reg.cd (.of_forall one_ne_zero) 0) k.sup⟩

theorem bilinear [FiniteDimensional ℝ G] (L : F →L[ℝ] E →L[ℝ] G)
    {g : Hy (V 4 → F)}
    (h : CSlip α p f A) (k : CStamp β q g B) (w : BandMix β q α p γ r) :
    CSlip γ r (fun x => L (g x) (f x)) (B * A) :=
  h.clm (k.map L) w

end CSlip

namespace Tariff

variable {f : Family (I → V 4 → ι → ℂ)}

namespace CCost

variable {t : Tariff b I}

omit [Later] [BridgeAPI]

theorem clm {m : Hy (V 4 → (ι → ℂ) →L[ℂ] κ → ℂ)}
    (h : t.CCost f A) (hB : Ev (B ≠ 0))
    (hc : ∀ i : Family I, Ev (IsCd 0 (f i))) (hmc : Ev (IsCd 0 m))
    (hm : ∀ x : Hy (V 4), ‖m x‖ ≲[b] B) :
    t.CCost (fun i x => m x (f i x)) (B * A) := by
  intro j
  obtain ⟨θ, hθ, he⟩ := nest_mask (mask_spotIn (n := 4))
  refine ((h j).clm hB (fun i => look_cont mask_spotIn j (hc i))
    (look_cont hθ j hmc) (look_bound hθ hm j)).congr ?_
  exact .of_forall (funext fun i =>
    (look_bilinear (.restrictScalarsL ℂ _ _ ℝ ℝ) he j m (f i)).symm)

theorem rclm {m : Hy (V 4 → (ι → ℂ) →L[ℝ] κ → ℂ)}
    (h : t.CCost f A) (ht : t.IsReal) (hB : Ev (B ≠ 0))
    (hc : ∀ i : Family I, Ev (IsCd 0 (f i))) (hmc : Ev (IsCd 0 m))
    (hm : ∀ x : Hy (V 4), ‖m x‖ ≲[b] B) :
    t.CCost (fun i x => m x (f i x)) (B * A) := by
  intro j
  obtain ⟨θ, hθ, he⟩ := nest_mask (mask_spotIn (n := 4))
  refine ((h j).rclm ht hB (fun i => look_cont mask_spotIn j (hc i))
    (look_cont hθ j hmc) (look_bound hθ hm j)).congr ?_
  exact .of_forall (funext fun i =>
    (look_bilinear (.id ℝ _) he j m (f i)).symm)

end CCost

namespace CBill

variable {t : Tariff subpow I}

theorem clm {m : Hy (V 4 → (ι → ℂ) →L[ℂ] κ → ℂ)}
    (h : t.CBill α p f A) (k : CStamp β q m B)
    (w : BandMix β q α p γ r) :
    t.CBill γ r (fun i x => m x (f i x)) (B * A) :=
  ⟨w.scale, k.tame.mul h.tame,
    fun i => (k.bundle.map (.restrictScalarsL ℂ _ _ ℝ ℝ)).bilinear
      (.id ℝ _) (h.bundle i) k.scale w,
    h.cost.clm k.tame.nz (fun i => (h.low i).reg.cd (.of_forall one_ne_zero) 0)
      (k.low.reg.cd (.of_forall one_ne_zero) 0) k.sup⟩

theorem bilinear (L : E →L[ℝ] (ι → ℂ) →L[ℂ] κ → ℂ)
    {g : Hy (V 4 → E)}
    (h : t.CBill α p f A) (k : CStamp β q g B)
    (w : BandMix β q α p γ r) :
    t.CBill γ r (fun i x => L (g x) (f i x)) (B * A) :=
  h.clm (k.map L) w

theorem rclm {m : Hy (V 4 → (ι → ℂ) →L[ℝ] κ → ℂ)}
    (h : t.CBill α p f A) (ht : t.IsReal) (k : CStamp β q m B)
    (w : BandMix β q α p γ r) :
    t.CBill γ r (fun i x => m x (f i x)) (B * A) :=
  ⟨w.scale, k.tame.mul h.tame,
    fun i => k.bundle.bilinear
      (.id ℝ _) (h.bundle i) k.scale w,
    h.cost.rclm ht k.tame.nz (fun i => (h.low i).reg.cd (.of_forall one_ne_zero) 0)
      (k.low.reg.cd (.of_forall one_ne_zero) 0) k.sup⟩

theorem rbilinear (L : E →L[ℝ] (ι → ℂ) →L[ℝ] κ → ℂ)
    {g : Hy (V 4 → E)}
    (h : t.CBill α p f A) (ht : t.IsReal) (k : CStamp β q g B)
    (w : BandMix β q α p γ r) :
    t.CBill γ r (fun i x => L (g x) (f i x)) (B * A) :=
  h.rclm ht (k.map L) w

end CBill
end Tariff

namespace CStamp

variable {f g : Hy (V 4 → E)}

variable [FiniteDimensional ℝ E]

section

variable [FiniteDimensional ℝ F]

theorem clm {u : Hy (V 4 → E →L[ℝ] F)}
    (h : CStamp α p f A) (k : CStamp β q u B) (w : BandMix β q α p γ r) :
    CStamp γ r (fun x => u x (f x)) (B * A) :=
  k.bilinear (.id ℝ _) h w

theorem clm₁ {u : Hy (V 4 → E →L[ℝ] F)}
    (h : CStamp α p f A) (k : CStamp β 1 u 1) :
    CStamp α p (fun x => u x (f x)) A := by
  simpa only [one_mul] using h.clm k (.mul_left h.scale .rfl)

end

theorem times {u : Hy (V 4 → ℝ)}
    (h : CStamp α p f A) (k : CStamp β q u B) (w : BandMix β q α p γ r) :
    CStamp γ r (fun x => u x • f x) (B * A) :=
  h.clm (k.map (.lsmul ℝ ℝ)) w

theorem times₁ {u : Hy (V 4 → ℝ)}
    (h : CStamp α p f A) (k : CStamp β 1 u 1) :
    CStamp α p (fun x => u x • f x) A := by
  simpa only [one_mul] using h.times k (.mul_left h.scale .rfl)

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem ctimes {u : Hy (V 4 → ℂ)}
    (h : CStamp α p f A) (k : CStamp β q u B) (w : BandMix β q α p γ r) :
    CStamp γ r (fun x => u x • f x) (B * A) :=
  h.clm (k.map (.lsmul ℝ ℂ)) w

theorem ctimes₁ {u : Hy (V 4 → ℂ)}
    (h : CStamp α p f A) (k : CStamp β 1 u 1) :
    CStamp α p (fun x => u x • f x) A := by
  simpa only [one_mul] using h.ctimes k (.mul_left h.scale .rfl)

end CStamp

namespace CSlip

variable {f g : Hy (V 4 → E)}

variable [FiniteDimensional ℝ E]

section

variable [FiniteDimensional ℝ F]

theorem clm₁ {u : Hy (V 4 → E →L[ℝ] F)}
    (h : CSlip α p f A) (k : CStamp β 1 u 1) :
    CSlip α p (fun x => u x (f x)) A := by
  simpa only [one_mul] using h.clm k (.mul_left h.scale .rfl)

end

theorem times {u : Hy (V 4 → ℝ)}
    (h : CSlip α p f A) (k : CStamp β q u B) (w : BandMix β q α p γ r) :
    CSlip γ r (fun x => u x • f x) (B * A) :=
  h.clm (k.map (.lsmul ℝ ℝ)) w

theorem times₁ {u : Hy (V 4 → ℝ)}
    (h : CSlip α p f A) (k : CStamp β 1 u 1) :
    CSlip α p (fun x => u x • f x) A := by
  simpa only [one_mul] using h.times k (.mul_left h.scale .rfl)

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem ctimes {u : Hy (V 4 → ℂ)}
    (h : CSlip α p f A) (k : CStamp β q u B) (w : BandMix β q α p γ r) :
    CSlip γ r (fun x => u x • f x) (B * A) :=
  h.clm (k.map (.lsmul ℝ ℂ)) w

theorem ctimes₁ {u : Hy (V 4 → ℂ)}
    (h : CSlip α p f A) (k : CStamp β 1 u 1) :
    CSlip α p (fun x => u x • f x) A := by
  simpa only [one_mul] using h.ctimes k (.mul_left h.scale .rfl)

end CSlip

namespace Tariff.CBill

variable {t : Tariff subpow I}

variable {f g : Family (I → V 4 → ι → ℂ)}

theorem clm₁ {u : Hy (V 4 → (ι → ℂ) →L[ℂ] κ → ℂ)}
    (h : t.CBill α p f A) (k : CStamp β 1 u 1) :
    t.CBill α p (fun i x => u x (f i x)) A := by
  simpa only [one_mul] using h.clm k (.mul_left h.scale .rfl)

theorem rclm₁ {u : Hy (V 4 → (ι → ℂ) →L[ℝ] κ → ℂ)}
    (h : t.CBill α p f A) (ht : t.IsReal) (k : CStamp β 1 u 1) :
    t.CBill α p (fun i x => u x (f i x)) A := by
  simpa only [one_mul] using h.rclm ht k (.mul_left h.scale .rfl)

theorem times {u : Hy (V 4 → ℝ)}
    (h : t.CBill α p f A) (k : CStamp β q u B) (w : BandMix β q α p γ r) :
    t.CBill γ r (fun i x => u x • f i x) (B * A) := by
  refine (h.bilinear ((ContinuousLinearMap.lsmul ℂ ℂ).restrictScalars ℝ)
    (k.map Complex.ofRealCLM) w).congr ?_
  exact .of_forall (funext fun _ => funext fun _ => Complex.coe_smul ..)

theorem times₁ {u : Hy (V 4 → ℝ)}
    (h : t.CBill α p f A) (k : CStamp β 1 u 1) :
    t.CBill α p (fun i x => u x • f i x) A := by
  simpa only [one_mul] using h.times k (.mul_left h.scale .rfl)

theorem ctimes {u : Hy (V 4 → ℂ)}
    (h : t.CBill α p f A) (k : CStamp β q u B) (w : BandMix β q α p γ r) :
    t.CBill γ r (fun i x => u x • f i x) (B * A) :=
  h.bilinear ((ContinuousLinearMap.lsmul ℂ ℂ).restrictScalars ℝ) k w

theorem ctimes₁ {u : Hy (V 4 → ℂ)}
    (h : t.CBill α p f A) (k : CStamp β 1 u 1) :
    t.CBill α p (fun i x => u x • f i x) A := by
  simpa only [one_mul] using h.ctimes k (.mul_left h.scale .rfl)

end Tariff.CBill

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
