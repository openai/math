module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.OnCell

/-!
# Calculus on cells
-/

set_option autoImplicit false
@[expose] public section

noncomputable section

open SmoothBranching

open SmoothBranching.Cyl SmoothBranching.Code Filter Set
open SmoothBranching.Hb hiding Phase Cell Aperture
open SmoothBranching.Bichar hiding inputs shift
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching.Extensions

variable {p n : ℕ}

/-- The metric in the chamber, as a function of the cell metric. -/
abbrev chamber (c : Ch) (g : Cyc p n (EAlg.Ten ℝ)) : Met := back c g.val

lemma periodic (c : Ch) (g : Cyc p n (EAlg.Ten ℝ)) :
    Function.Periodic (chamber c g) (tx (shift p) 0) := g.echo.back c

lemma joint (c : Ch) :
    ContDiff ℝ n (fun z : Cyc p n (EAlg.Ten ℝ) × V 4 => chamber c z.1 z.2) := by
  have hn : (n : ℕ∞ω) ≤ ∞ := by
    rw [← WithTop.coe_natCast]
    exact WithTop.coe_le_coe.mpr le_top
  have h : ContDiff ℝ n (fun z : Cyc p n (EAlg.Ten ℝ) × V 4 => z.1.val (place c z.2)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (Cyc.joint z.1 (place_ne c z.2)).comp z
      (contDiffAt_fst.prodMk ((((contDiff_place c).of_le hn).comp contDiff_snd).contDiffAt))
  have e : ContDiff ℝ n (fun z : Cyc p n (EAlg.Ten ℝ) × V 4 => Cyl.frame c z.2) :=
    ((contDiff_frame c).of_le hn).comp contDiff_snd
  exact (e.matrix_transpose.matrix_mul (EAlg.mat.contDiff.comp h)).matrix_mul e

variable {c : Ch} {g : Cyc p n (EAlg.Ten ℝ)} {ι : Type} {l : Filter ι} {U : Set (V 4)}

attribute [local irreducible] Cyl.back

lemma smooth (c : Ch) (g : Cyc p n (EAlg.Ten ℝ)) : ContDiff ℝ n (chamber c g) :=
  (joint c).fun_comp ((contDiff_const (c := g)).prodMk contDiff_id)

lemma sliced {y} (h : Sliced (chamber c g y)) :
    ∀ᶠ z in 𝓝 (g,y), Sliced (chamber c z.1 z.2) :=
  (joint c).continuous.continuousAt.tendsto.eventually_sliced h
    (.of_forall fun _ => back_symm ..)

lemma tendsC {f : ι → Cyc p n (EAlg.Ten ℝ)} (hf : Tendsto f l (𝓝 g)) (c : Ch) (y : V 4) :
    TendsCAt n l (chamber c ∘ f) (chamber c g) y :=
  ((tendsCAt_const hf).prodMk contDiffAt_id.tendsCAt).andThen
    (joint c).contDiffAt.tendsCAt

lemma regular (hn : 2 ≤ n) {y} (h : Sliced (chamber c g y)) :
    Regular (chamber c g) y :=
  ⟨((smooth _ _).of_le (by exact_mod_cast hn)).contDiffAt,
   (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (sliced h)⟩

lemma plus (hn : 2 ≤ n) (ho : IsOpen U) (hs : ∀ y ∈ U, Sliced (chamber c g y))
    {f : ι → Cyc p n (EAlg.Ten ℝ)} (hf : Tendsto f l (𝓝 g)) :
    Plus l (chamber c ∘ f) (fun _ => Corr.unit) (chamber c g) U := by
  have ht : TendsCOn 2 l (chamber c ∘ f) (chamber c g) U :=
    fun y _ => (tendsC hf c y).of_le (by exact_mod_cast hn)
  exact plus_of_tends (baseLimit_of_symm ho ht hs
    (fun _ _ => Eventually.of_forall fun _ => back_symm ..)) ht

lemma tendsMetric (hn : 2 ≤ n) (hs : ∀ y ∈ U, Sliced (chamber c g y))
    {f : ι → Cyc p n (EAlg.Ten ℝ)} (hf : Tendsto f l (𝓝 g))
    {j : Job} (hp : j.P = shift p) :
    TendsMetric j n U l (chamber c ∘ f) (chamber c g) where
  tends y _ := tendsC hf c y
  base y hy := regular hn (hs y hy)
  sliced y hy := ((hf.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually (sliced (hs y hy))
  periodic := hp.symm ▸ periodic c g
  eventuallyPeriodic := .of_forall fun i => hp.symm ▸ periodic c (f i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Cyc p n (EAlg.Ten ℝ)} {b : E} {k : ℕ}

lemma joint_path (hf : ContDiffAt ℝ k f b) (hk : k ≤ n) (c : Ch) (y : V 4) :
    ContDiffAt ℝ k (fun z => chamber c (f z.1) z.2) (b,y) :=
  (((joint c).contDiffAt).of_le (Nat.cast_le.mpr hk)).fun_comp _
    ((hf.fun_comp (b,y) contDiffAt_fst).prodMk contDiffAt_snd)

omit [NormedSpace ℝ E] in
lemma sliced_path (hf : ContinuousAt f b) {y} (h : Sliced (chamber c (f b) y)) :
    ∀ᶠ z in 𝓝 (b,y), Sliced (chamber c (f z.1) z.2) :=
  ((ContinuousAt.comp (x := (b,y)) hf continuousAt_fst).prodMk_nhds continuousAt_snd).eventually
    (sliced h)

lemma metric_path {j : Job} (hp : j.P = shift p) (hf : ContDiffAt ℝ k f b) (hk : k ≤ n)
    (hs : ∀ y ∈ U, Sliced (chamber c (f b) y)) :
    MetricPath j k U (chamber c ∘ f) b where
  cd y _ := joint_path hf hk c y
  sliced y hy := sliced_path hf.continuousAt (hs y hy)
  periodic := .of_forall fun i => hp.symm ▸ periodic c (f i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.OnCell
