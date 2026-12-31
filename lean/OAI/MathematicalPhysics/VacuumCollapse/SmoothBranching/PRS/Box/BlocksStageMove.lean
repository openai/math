module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stationary

/-!
# Continuity of the gas seed on a path of boxes
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Box

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Cyl Render Sphere Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

variable {S : Box}

lemma Scene.css_g (h : S.Scene) : IsCSS S.g :=
  fun _ ha => funext (h.css ha)

lemma Scene.css_root (h : S.Scene) : IsCSS S.root :=
  fun _ ha => funext (h.root_css ha)

lemma Scene.css_launch (h : S.Scene) : IsCSS S.launch := by
  intro a ha
  funext x
  change S.root (tx 0 (a • x)) = S.root (tx 0 x)
  simpa only [← tx_smul, mul_zero] using h.root_css ha (tx 0 x)

lemma Scene.css_seed (h : S.Scene) : IsCSS S.seed :=
  fun _ ha => Prod.ext (h.css_g _ ha) (h.css_launch _ ha)

variable {n : ℕ} {F : ℝ → Box} {s : ℝ}

section

variable (h : SmoothAt F s) (hv : ∀ᶠ t in 𝓝 s, (F t).Scene) (hs : (F s).High n)
include h hv hs

lemma SmoothAt.regAt : RegAt n (fun t => (F t).g) s :=
  ⟨fun hx => h.g (hs.reg hx), hv.mono fun _ ht => ⟨ht.g_zero, ht.css_g⟩⟩

lemma SmoothAt.phaseAt : PhaseAt 1 n (fun t => (F t).root) s :=
  ⟨fun hx => h.root (hs.reg hx) _, hv.mono fun _ ht =>
    ⟨ht.root_zero, ht.css_root, ht.root_profile⟩⟩

lemma SmoothAt.seedAt : SeedAt 1 n (fun t => (F t).seed) s where
  fst := h.regAt hv hs
  snd := by
    refine ⟨?_, hv.mono fun _ ht =>
      ⟨by simpa [seed, launch] using ht.root_zero, ht.css_launch, fun _ => ht.root_profile _⟩⟩
    intro x y hx
    have hn : tx 0 x ≠ 0 := fun h => hx (by simpa using congrArg sp h)
    exact (h.root (hs.reg hn) y).comp
      (f := fun u : ℝ × V 3 × V 3 => (u.1, txCLE _ (0, u.2.1), u.2.2)) (s,x,y) (by fun_prop)

end

lemma High.seedAt (hs : S.High n) :
    SeedAt 1 n (fun _ : ℝ => S.seed) 0 :=
  hs.smooth.seedAt (.of_forall fun _ => hs.toScene) hs

lemma High.phaseAt (hs : S.High n) :
    PhaseAt 1 n (fun _ : ℝ => S.root) 0 :=
  hs.smooth.phaseAt (.of_forall fun _ => hs.toScene) hs

lemma High.root_mem (hs : S.High n) : (Gas.phaseGauge 1 n).mem S.root :=
  hs.phaseAt.mem one_ne_zero

lemma High.mem (hs : S.High n) : (seedC (gasMode 2) n).mem S.seed :=
  hs.seedAt.mem_gas _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Box
