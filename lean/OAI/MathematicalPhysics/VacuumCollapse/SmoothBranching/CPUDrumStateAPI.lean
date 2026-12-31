module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI

/-!
# State estimates

Basic jet and regularity bounds as used in composing the equation
from fields and environments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open WJ Ultra
open scoped Matrix.Norms.Elementwise
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Differentiation -/

namespace Ultra

protected lemma JetAt.j1 {b : Budget} {k : Hy ℕ} {m : Hy ℝ}
    {f : Hy (V 4 → E)} {x : Hy (V 4)}
    (hf : JetAt b (k + 1) m f x) :
    JetAt b k m (j1 f) x :=
  (hf.of_le (.of_forall (Nat.le_succ _))).prodMk (.pi fun i => hf.pd i)

protected lemma JetAt.j2 {b : Budget} {k : Hy ℕ} {m : Hy ℝ}
    {f : Hy (V 4 → E)} {x : Hy (V 4)}
    (hf : JetAt b (k + 2) m f x) :
    JetAt b k m (j2 f) x :=
  (hf.of_le (.of_forall (Nat.le_succ _))).j1.prodMk
    (.pi fun i => .pi fun j => (hf.pd j).pd i)

end Ultra

namespace CPU

open Param

variable [Scale] [Fact Scale.Ok] {k : Hy ℕ} {p a : Hy ℝ}
  {f : Hy (V 4 → E)} {x : Hy (V 4)}

private lemma Jet.pd_aux (i : Fin 4) (hf : Jet (k + 1) p a f x) :
    Jet k p (a - p) (pd i f) x :=
  hf.fderiv.map (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

protected lemma Jet.j1 (hf : Jet (k + 1) p a f x) (hp : Ev (0 ≤ p)) :
    Jet k p (a - p) (j1 f) x :=
  ((hf.of_le (.of_forall (Nat.le_succ _))).mono_cost
    (hp.mono (sub_le_self _))).prodMk (.pi fun i => hf.pd_aux i)

protected lemma Jet.j2 (hf : Jet (k + 2) p a f x) (hp : Ev (0 ≤ p)) :
    Jet k p (a - 2 * p) (j2 f) x := by
  simp only [two_mul, ← sub_sub]
  exact (((hf.of_le (.of_forall (Nat.le_succ _))).j1 hp).mono_cost
    (hp.mono (sub_le_self _))).prodMk (.pi fun i => .pi fun j => (hf.pd_aux j).pd_aux i)

lemma Jet.j1_zero (hf : Jet (k + 1) 0 a f x) :
    Jet k 0 a (j1 f) x := by
  simpa only [sub_zero] using hf.j1 (.of_forall le_rfl)

lemma Jet.j2_zero (hf : Jet (k + 2) 0 a f x) :
    Jet k 0 a (j2 f) x := by
  simpa only [mul_zero, sub_zero] using hf.j2 (.of_forall le_rfl)

protected lemma Typed.j1 (hf : Typed p a f x) (hp : Ev (0 ≤ p)) :
    Typed p (a - p) (j1 f) x :=
  fun _ sk => (hf.jet (sk.map (· + 1))).j1 hp

protected lemma PathLease.j1 {z : Hy (ℝ → V 4 → E)} (h : PathLease p a z x) :
    Regular (fun t => j1 (z t) x) :=
  (h.reg x (.refl _)).prodMk (.pi fun i => h.pds_reg (l := [i]) (.const _))

protected lemma Typed.j2 (hf : Typed p a f x) (hp : Ev (0 ≤ p)) :
    Typed p (a - 2 * p) (j2 f) x :=
  fun _ sk => (hf.jet (sk.map (· + 2))).j2 hp

protected lemma PathLease.j2 {z : Hy (ℝ → V 4 → E)} (h : PathLease p a z x) :
    Regular (fun t => j2 (z t) x) :=
  h.j1.prodMk (.pi fun i => .pi fun j => h.pds_reg (l := [i,j]) (.const _))

end CPU

namespace CPU

open Param

variable [Clock] {p a : Hy ℝ}

protected lemma Ch.j1 {f : Hy (V 4 → E)} (hf : Ch p a f) (hp : Ev (0 ≤ p)) :
    Ch p (a - p) (j1 f) :=
  Ch.mk (hf.1.mono fun h => contDiff_iff_contDiffAt.mpr fun _ => j1_cd h.contDiffAt (by simp))
    (fun _ hx => letI := hx.ok.fact; (hf.typed hx).j1 hp)

protected lemma Ch.j2 {f : Hy (V 4 → E)} (hf : Ch p a f) (hp : Ev (0 ≤ p)) :
    Ch p (a - 2 * p) (j2 f) :=
  Ch.mk (hf.1.mono fun h => contDiff_iff_contDiffAt.mpr fun _ => j2_cd h.contDiffAt (by decide))
    (fun _ hx => letI := hx.ok.fact; (hf.typed hx).j2 hp)

variable [ClockOK] [Scale] {c : Hy ℝ} {z : Hy (ℝ → V 4 → E)}
    (hz : ChPath c z)
    (field : ∀ t : Hy ℝ, Lim t → Ch p a (z t)) (sp : Std YY p) (sa : Std YY a)
    (hp : Ev (0 ≤ p))
include hz field sp sa hp

protected lemma ChPath.j1 : ChPath c (fun t => j1 (z t)) :=
  fun _ hx g => letI := hx.ok.fact; (hz.lease field sp sa hp hx g).j1

protected lemma ChPath.j2 : ChPath c (fun t => j2 (z t)) :=
  fun _ hx g => letI := hx.ok.fact; (hz.lease field sp sa hp hx g).j2

end CPU

/-! ## Local linearity -/

namespace CPU

variable {f g : V 4 → E} {x : V 4}

lemma j1_add_germ (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    j1 (f + g) =ᶠ[𝓝 x] j1 f + j1 g := by
  filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y hy hz
  exact EAlg.j1_add (hy.differentiableAt (by decide)) (hz.differentiableAt (by decide))

lemma j1_sub_germ (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) :
    j1 (f - g) =ᶠ[𝓝 x] j1 f - j1 g := by
  filter_upwards [j1_add_germ (f := f - g) (hf.sub hg) hg] with y hy
  rw [Pi.sub_apply, eq_sub_iff_add_eq, ← Pi.add_apply, ← hy, sub_add_cancel]

lemma j1_smul_field (c : ℝ) (f : V 4 → E) :
    j1 (c • f) = c • j1 f :=
  funext (EAlg.j1_smul c f)

lemma j2_add_germ (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    j2 (f + g) =ᶠ[𝓝 x] j2 f + j2 g := by
  filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y hy hz
  exact EAlg.j2_add hy hz

lemma j2_sub_germ (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    j2 (f - g) =ᶠ[𝓝 x] j2 f - j2 g := by
  filter_upwards [j2_add_germ (f := f - g) (hf.sub hg) hg] with y hy
  rw [Pi.sub_apply, eq_sub_iff_add_eq, ← Pi.add_apply, ← hy, sub_add_cancel]

lemma j2_smul_field (c : ℝ) (f : V 4 → E) :
    j2 (c • f) = c • j2 f :=
  funext (EAlg.j2_smul c f)

end CPU
end

namespace CPU

open Param EAlg

/-! ## The open set -/

def State.Good (s : State) : Prop := Reduced.Good s.2.1.1

lemma isOpen_stateGood : IsOpen {s | State.Good s} :=
  Reduced.isOpen_good.preimage continuous_snd.fst.fst

lemma Warm.ev_state {s : Hy State} (h : Warm State.Good s) : Ev (State.Good s) :=
  h.of_isOpen (.const _) (.of_forall isOpen_stateGood)

lemma Warm.ev_good {u : Hy (Ten ℝ)} (h : Warm Reduced.Good u) : Ev (Reduced.Good u) :=
  h.of_isOpen (.const _) (.of_forall Reduced.isOpen_good)

lemma state_resid_cd : Ev (∀ s : State, State.Good s → ContDiffAt ℝ ∞ Reduced.form.resid s) :=
  .of_forall (by intro; exact fun _ h => Reduced.form_resid_cd contDiffAt_id h)

lemma state_lin_cd : Ev (∀ s : State, State.Good s → ContDiffAt ℝ ∞ Reduced.form.lin s) :=
  .of_forall (by intro; exact fun _ h => Reduced.lin_cd h)

lemma warm_preimage {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [ProperSpace E] {f : Hy (E → F)} {P : Hy (F → Prop)} {x : Hy E}
    (s : Std YY f) (c : Ev (Continuous f)) (h : Lim ‖x‖) (g : Warm P (f x)) :
    Warm (fun x ↦ P (f x)) x := by
  obtain ⟨y, sy, _, hy⟩ := Warm.of_lim h
  obtain ⟨z, sz, hz, e⟩ := g
  have hy' := (nearAt_nhds_iff sy).mpr hy
  have q : Ev (f y = z) := nearAt_unique (s.map₂ sy (fun f x => f x)) sz
    (hy'.map s (c.mono fun c => c.continuousAt)) ((nearAt_nhds_iff sz).mpr e)
  refine ⟨y, sy, ?_, hy⟩
  filter_upwards [q, hz] with i hq hg
  exact hq.symm ▸ hg

lemma warm_state {p : Hy Ambient} {w : Hy (Jet2 (Ten ℝ))}
    (hp : Lim ‖p‖) (hw : Lim ‖w‖) (hg : Warm Reduced.Good w.1.1) :
    Warm State.Good (p, w) := by
  apply warm_preimage (f := fun s : State => s.2.1.1) (.const _)
    (.of_forall continuous_snd.fst.fst) ((Warm.of_lim hp).prodMk (.of_lim hw)).lim hg

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
