module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleCanvas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameFreeze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StripMix

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

/-!
# Stitching stationary frames

Splice `ℤ → Canvas` into a single frame via a smooth partition on log radius.
`sew_patch`: scaling by an octave shifts the sequence; `sew_cv`: continuity
(in the `Gear.Freeze` sense). This is the local part of slow cycling; the
`Slow` file treats the global issues.
-/

open scoped Accelerate FastAdditive FastGear
open Red Filter Topology
open Gear (Freeze scale)
open StripMix

section stitch
variable {F : Type} [AddCommGroup F] [Module ℝ F]
variable {d : ℕ}

private def mixF (u : ℤ → X d → F) (x : X d) :=
  mix (octave x) (fun i => u i x)

/-- Normalize against any fixed field. -/
private theorem mixF_sub (u : ℤ → X d → F) (v : X d → F) (c : ℝ) :
    mixF (fun i => c • (u i - v)) = c • (mixF u - v) := by
  funext x
  simp only [mixF, mix, Pi.sub_apply, Pi.smul_apply]
  module

private theorem mixF_scale (u : ℤ → X d → F)
    (hz : ∀ i, u i 0 = 0) (j : ℤ) :
    (fun x => mixF u ((2:ℝ)^j • x)) = mixF (fun i x => u (j+i) ((2:ℝ)^j • x)) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, mixF, hz]
  simp only [mixF, octave_shift hx, mix_shift]

end stitch

private def stitch (u : ℤ → Frame) : Frame :=
  ((mixF (fun i => (u i).g), mixF (fun i => (u i).β), mixF (fun i => (u i).a),
    mixF (fun i => (u i).S)), mixF (fun i => (u i).b))

section freeze

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {d : ℕ}

private theorem mixFrost {u : ℋ (ℤ → X d → F)} {u₀ : ℤ → X d → F}
    (hu : ∀ i, Frost n (u i) (u₀ i)) : Frost n (mixF u) (mixF u₀) :=
  fun _ hx _ hy => mix_cv (fun i => hu i _ hx _ hy) hy (octave_reg hx)

private theorem mixGas {u : ℋ (ℤ → X d → X 3 → ℝ)} {u₀ : ℤ → X d → X 3 → ℝ}
    (hu : ∀ i, Thaws n (u i) (u₀ i)) : Thaws n (mixF u) (mixF u₀) := by
  intro x p hx hp y q hy hq
  have ho : CAt n (fun z : X d × X 3 => octave z.1) (x, p) :=
    ContDiffAt.comp (f := Prod.fst) (x, p) (octave_reg hx) contDiffAt_fst
  have := mix_cv (fun i => hu i _ _ hx hp _ _ hy hq) (hy.prodMk_nhds hq) ho
  exact this

private theorem mixZero {u : ℤ → X d → F} {x : X d} (h : ∀ i, u i x = 0) :
    mixF u x = 0 := by simp [mixF, h, mix_const]

private theorem mixRep {w : ℕ} {u : ℤ → X d → X 3 → ℝ}
    (h : ∀ i, RepGas w (u i)) : RepGas w (mixF u) where
  zeroX p := by
    simp [mixF, mix, fun i => (h i).zeroX]
  zeroP x := by
    simp [mixF, mix, fun i => (h i).zeroP]
  hom x p t ht := by
    simp only [mixF, mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fun i => (h i).hom x p t ht]
    ring

private theorem mixFreeze [FiniteDimensional ℝ F] {u : ℋ (ℤ → X d → F)} {u₀ : ℤ → X d → F}
    (hu : ∀ i, Freeze n (u i) (u₀ i)) (hr : Ev (∀ i, Gear.C n (u i))) :
    Freeze n (mixF u) (mixF u₀) := by
  refine Gear.Freeze.of_frost (mixFrost fun i => (hu i).frost) ?_ ?_
    (mixZero fun i => (hu i).reg₀.1)
  · evt [hr]; exact mixFrost (fun i => (hr i).freeze.frost)
  · evt [hr]; exact mixZero fun i => (hr i).1

/-- Stitching preserves freeze convergence if eventually
the entire ℤ-family has the right regularity. Summarizing: use `mix_cv` on each
component (also for constant families, for global regularity), check the
representation conditions, package. -/
private theorem stitchFreeze {u : ℋ (ℤ → Frame)} {u₀ : ℤ → Frame}
    (hu : ∀ i, Freeze n (u i) (u₀ i)) (hr : Ev (∀ i, Gear.C n (u i))) :
    Freeze n (stitch u) (stitch u₀) := by
  apply Gear.Freeze.prod
  · apply Gear.Freeze.prod (mixFreeze (fun i => (hu i).metric)
      (hr.mono fun c i => (c i).fst.fst))
    apply Gear.Freeze.prod
    · refine Gear.Freeze.of_dir (mixGas fun i => (hu i).beta.dir) ?_ ?_
        (mixRep fun i => (hu i).beta.reg₀.1)
      · evt [hr]; exact mixGas (fun i => (hr i).freeze.beta.dir)
      · evt [hr]; exact mixRep fun i => (hr i).fst.snd.fst.1
    · exact (mixFreeze (fun i => (hu i).gauge) (hr.mono fun c i => (c i).fst.snd.snd.fst)).prod
        (mixFreeze (fun i => (hu i).stress) (hr.mono fun c i => (c i).fst.snd.snd.snd))
  · refine Gear.Freeze.of_br (mixGas fun i => (hu i).bright.br) ?_ ?_
      (mixRep fun i => (hu i).bright.reg₀.1)
    · evt [hr]; exact mixGas (fun i => (hr i).freeze.bright.br)
    · evt [hr]; exact mixRep fun i => (hr i).snd.1

private theorem mixF_const {Y : Type} [AddCommGroup Y] [Module ℝ Y] (v : X d → Y) :
    mixF (fun _ => v) = v := funext fun _ => mix_const _ _

private theorem stitchConst (v : Frame) : stitch (fun _ => v) = v := by
  simp only [stitch, mixF_const]

private theorem stitchSub (u : ℤ → Frame) (v : Frame) (c : ℝ) :
    c • (stitch u - v) = stitch (fun i => c • (u i - v)) :=
  (Prod.ext (Prod.ext (mixF_sub (fun i => (u i).g) v.g c)
    (Prod.ext (mixF_sub (fun i => (u i).β) v.β c)
      (Prod.ext (mixF_sub (fun i => (u i).a) v.a c) (mixF_sub (fun i => (u i).S) v.S c))))
    (mixF_sub (fun i => (u i).b) v.b c)).symm

variable {u : ℤ → Frame}

private theorem stitchAllowed (h : ∀ i, (u i).Allowed false lip) :
    (stitch u).Allowed false lip := by
  have sym (f : ℤ → Met) (s : ∀ i, (f i).Symm) : Met.Symm (mixF f) := by
    have a (t) : (mix t f).Symm := .add ((s _).smul _) ((s _).smul _)
    exact fun x => a (octave x) x
  refine ⟨⟨sym (fun i => (u i).g) (fun i => (h i).1.1),
    sym (fun i => (u i).S) (fun i => (h i).1.2.sym), ?_, nofun⟩, nofun⟩
  intro x hx
  by_contra hn
  exact hx (mixZero fun i => by_contra fun a => hn ((h i).1.2.supp a))

private theorem stitchScale (h : ∀ i, Gear.Rep (u i)) (j : ℤ) :
    scale (2^j) (stitch u) = stitch (fun i => scale (2^j) (u (j+i))) :=
  Prod.ext (Prod.ext
    (mixF_scale (fun i => (u i).g) (fun i => (h i).1.1.1) j)
    (Prod.ext
      (mixF_scale (fun i => (u i).β) (fun i => funext ((h i).1.2.1.1.zeroX)) j)
      (Prod.ext
        (mixF_scale (fun i => (u i).a) (fun i => (h i).1.2.2.1.1) j)
        (mixF_scale (fun i => (u i).S) (fun i => (h i).1.2.2.2.1) j))))
    (mixF_scale (fun i => (u i).b) (fun i => funext ((h i).2.1.zeroX)) j)

end freeze

/-! ## Specialization to sequences of stationary frames -/
public section

variable {p q : ℕ}

/-- Sew the frames into successive octaves. -/
def sew (u : ℤ → Canvas p) : Frame := stitch (fun i => (u i).frame)

theorem sew_const (v : Canvas p) : sew (fun _ => v) = v.frame := stitchConst v.frame

variable (u : ℤ → Canvas p)

theorem sew_sub (v : Canvas p) (c : ℝ) :
    c • (sew u - v.frame) = sew (fun i => c • (u i - v)) :=
  stitchSub _ _ _

theorem sew_allowed : (sew u).Allowed false lip :=
  stitchAllowed fun i => (u i).adm.2.2

theorem sew_patch (j : ℤ) : scale (2^j) (sew u) = sew (fun i => u (j+i)) := by
  have c (i) := (u i).css _ (by positivity : (0:ℝ) < 2^j)
  rw [sew, stitchScale (fun i => (u i).has.rep)]
  simp only [sew, c]

theorem sew_cv {a : ℋ (ℤ → Canvas p)} {u : ℤ → Canvas p}
    (cp : 4 + (q:ℝ) < p) (c : ∀ i, Cv (a i) (u i)) :
    Freeze q (sew a) (sew u) :=
  stitchFreeze (fun i => Canvas.freeze (c i) cp) (Ev.all (fun i => (a i).has.c cp))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
