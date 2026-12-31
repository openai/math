module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroParaUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser

/-!
# Nonlinear paralinearization

Here is the contract for the regularity gain on paralinearization error,
in a slightly non-endpoint range. We use boxes and asymptotic estimates.
We also develop the consequences for autonomous nonlinearities and first
variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll

open Micro Ultra Filter Set Topology
open scoped ContDiff
open scoped FastInstances FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

attribute [local irreducible] GBound Gauge.box

variable {n d : ℕ} {E F : Type} {b : Budget}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace Micro

/-- Range for nonlinear error. Low-norm threshold `r`, input norm order `s`,
output order `t`. -/
structure NonlinearGain (n : ℕ) (r s t : ℝ) : Prop where
  low : n + 3 ≤ r
  input : r ≤ s
  output : s ≤ t
  gain : t - s ≤ 0.8 * (r - n - 2) - 0.5

/-- Paralinearization remainder. -/
def ParaCfg.premainder (c : ParaCfg n) (G : V n × E → F) (v : V n → E) : V n → F :=
  (fun x => G (x, v x)) - c.phys (fun x => fderiv ℝ (fun w => G (x,w)) (v x)) v

open Micro.ParaCfg

/-- Tame nonlinear paralinearization error. -/
class ParaNonlinearAPI : Prop where
  box_premainder {n d : ℕ} {E F : Type} {b : Budget}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {r s t : ℝ} {A : Hy ℝ} {D : Hy Box} {c : Hy (ParaCfg n)}
    {G : Hy (V n × E → F)} {v : HC (V n → E)}
    (hv : v ≲g[b, (torGauge (sob r)).box D] 1)
    (hv' : v ≲g[b, (torGauge (sob s)).box D] A)
    (hr : NonlinearGain n r s t) (hA : 1 ≲[b] A)
    (hc : SmallCfg b c) (hD : Ev (D.dim ≤ d))
    (hG : TorGrowth b (⌈t⌉₊+d+2) G) :
    c.premainder G v ≲g[b, (torGauge (sob t)).box D] A

theorem ParaCfg.premainder_congr (c : ParaCfg n) {G H : V n × E → F} {v : V n → E}
    (h : ∀ x, (fun w => G (x,w)) =ᶠ[𝓝 (v x)] fun w => H (x,w)) :
    c.premainder G v = c.premainder H v :=
  congrArg₂ (fun f a => f - c.phys a v) (funext fun x => (h x).self_of_nhds)
    (funext fun x => (h x).fderiv_eq)

end Micro

open Micro.ParaCfg

variable {r s t : ℝ} {A : Hy ℝ} {D : Hy Box} {c : Hy (ParaCfg n)}

namespace Ultra.GBound

export Micro.ParaNonlinearAPI (box_premainder)

variable [ParaNonlinearAPI]

theorem premainder {v : Hy (V n → E)} {G : Hy (V n × E → F)}
    (hv : v ≲g[b, torGauge (sob r)] 1)
    (hv' : v ≲g[b, torGauge (sob s)] A)
    (hr : NonlinearGain n r s t) (hA : 1 ≲[b] A)
    (hc : SmallCfg b c) (hG : TorGrowth b (⌈t⌉₊+2) G) :
    c.premainder G v ≲g[b, torGauge (sob t)] A :=
  ((hv.const_box (torGauge_evValid _) (Box.unit ∅)).box_premainder
    (hv'.const_box (torGauge_evValid _) _) hr hA hc (d := 0) (.of_forall le_rfl) hG).of_const_box

theorem box_premainder_compact {v : HC (V n → E)} {G : V n × E → F} {K : Set E}
    (hv : v ≲g[b, (torGauge (sob r)).box D] 1)
    (hv' : v ≲g[b, (torGauge (sob s)).box D] A)
    (hr : NonlinearGain n r s t) (hA : 1 ≲[b] A)
    (hc : SmallCfg b c) (hD : Ev (D.dim ≤ d))
    (hp : ∀ v, TPer (fun x => G (x,v))) (hK : IsCompact K)
    (hG : ∀ x, ∀ v ∈ K, ContDiffAt ℝ (⌈t⌉₊+d+2 : ℕ) G (x,v))
    (hvK : Ev (D.At (∀ x, v x ∈ K))) :
    c.premainder G v ≲g[b, (torGauge (sob t)).box D] A := by
  obtain ⟨H,hp',hh,hb,he⟩ := exists_tor_extend hp hK hG
  refine (hv.box_premainder hv' hr hA hc hD (.of_bounded b hp' hh hb)).box_congr ?_
  filter_upwards [hvK] with i hvK _ h
  exact c.premainder_congr (fun x =>
    (he _ _ (hvK h x)).comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id))

theorem premainder_compact {v : Hy (V n → E)} {G : V n × E → F} {K : Set E}
    (hv : v ≲g[b, torGauge (sob r)] 1)
    (hv' : v ≲g[b, torGauge (sob s)] A)
    (hr : NonlinearGain n r s t) (hA : 1 ≲[b] A)
    (hc : SmallCfg b c)
    (hp : ∀ v, TPer (fun x => G (x,v))) (hK : IsCompact K)
    (hG : ∀ x, ∀ v ∈ K, ContDiffAt ℝ (⌈t⌉₊+2 : ℕ) G (x,v))
    (hvK : Ev (∀ x, v x ∈ K)) :
    c.premainder G v ≲g[b, torGauge (sob t)] A :=
  ((hv.const_box (torGauge_evValid _) (Box.unit ∅)).box_premainder_compact
    (hv'.const_box (torGauge_evValid _) _) hr hA hc (d := 0) (.of_forall le_rfl)
    hp hK hG (filter_all _ => fun _ _ => ¡hvK)).of_const_box

end Ultra.GBound

/-! ## Autonomous nonlinearities -/

namespace Ultra

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A fixed smooth function with controlled derivatives at all controlled inputs. -/
structure SmoothGrowth (b : Budget) (G : E → F) : Prop where
  cd : ContDiff ℝ ∞ G
  jet (x : Hy E) (hx : ‖x‖ ≲[b] 1) : AllJetAt b 1 G x

/-- A germ extendible with controlled derivatives. -/
def GermGrowth (b : Budget) (G : E → F) (S : Set E) : Prop :=
  ∃ H, SmoothGrowth b H ∧ ∀ x ∈ S, H =ᶠ[𝓝 x] G

variable {G : E → F} {S S' : Set E}

theorem SmoothGrowth.germ (h : SmoothGrowth b G) (S : Set E) : GermGrowth b G S :=
  ⟨_,h,fun _ _ => .rfl⟩

theorem SmoothGrowth.fderiv (h : SmoothGrowth b G) : SmoothGrowth b (fderiv ℝ G) :=
  ⟨h.cd.fderiv_right (by decide),fun x hx => (h.jet x hx).fderiv⟩

theorem SmoothGrowth.tor (h : SmoothGrowth b G) (n m : ℕ) :
    TorGrowth b m (fun z : V n × E => G z.2) :=
  TorGrowth.autonomous _ (fun x hx => h.jet x hx m)

theorem SmoothGrowth.tangent (h : SmoothGrowth b G) :
    SmoothGrowth b (fun z : E × E => _root_.fderiv ℝ G z.1 z.2) := by
  refine ⟨(h.fderiv.cd.comp contDiff_fst).clm_apply contDiff_snd, fun x hx => ?_⟩
  have hi := AllJetAt.id hx
  simpa only [one_mul] using
    (hi.fst.comp_left (h.fderiv.jet _ hi.fst.val)).clm_apply hi.snd

namespace GermGrowth

theorem mono (h : GermGrowth b G S) (hs : S' ⊆ S) : GermGrowth b G S' :=
  let ⟨_,hh,he⟩ := h; ⟨_,hh,fun _ hx => he _ (hs hx)⟩

theorem cd (h : GermGrowth b G S) {x} (hx : x ∈ S) : ContDiffAt ℝ ∞ G x :=
  let ⟨_,hh,he⟩ := h; hh.cd.contDiffAt.congr_of_eventuallyEq (he x hx).symm

theorem jet (h : GermGrowth b G S) (x : Hy E) (hx : ‖x‖ ≲[b] 1) (hs : Ev (x ∈ S)) :
    AllJetAt b 1 G x :=
  let ⟨_,hh,he⟩ := h; (hh.jet x hx).congr (filter_all _ => (he _ ¡hs).symm)

theorem fderiv (h : GermGrowth b G S) : GermGrowth b (fderiv ℝ G) S :=
  let ⟨_,hh,he⟩ := h; ⟨_,hh.fderiv,fun _ hx => (he _ hx).fderiv⟩

theorem tangent (h : GermGrowth b G S) :
    GermGrowth b (fun z : E × E => _root_.fderiv ℝ G z.1 z.2) (Prod.fst ⁻¹' S) := by
  obtain ⟨_,hh,he⟩ := h
  refine ⟨_,hh.tangent,fun z hz => ?_⟩
  filter_upwards [continuousAt_fst.eventually ((he z.1 hz).fderiv (𝕜 := ℝ))] with _ he
  rw [he]

end GermGrowth

theorem SmoothGrowth.base (hc : ContDiff ℝ ∞ G) [FiniteDimensional ℝ E] :
    SmoothGrowth Budget.base G := by
  refine ⟨hc, fun x hx => ?_⟩
  obtain ⟨C,hC⟩ := bound_one_iff.mp (Budget.bound_base.mp hx)
  refine AllJetAt.of_compact (isCompact_closedBall 0 C) (fun _ _ => hc.contDiffAt) ?_
  filter_upwards [hC] with i h using (by simpa using h)

end Ultra

namespace Micro.ParaCfg

/-- Paralinearization remainder in the autonomous case. -/
def remainder (c : ParaCfg n) (G : E → F) (v : V n → E) : V n → F :=
  (fun x => G (v x)) - c.phys (fun x => fderiv ℝ G (v x)) v

/-- Formal variation of paralinearization remainder. -/
def dremainder (c : ParaCfg n) (G : E → F) (v w : V n → E) : V n → F :=
  (fun x => fderiv ℝ G (v x) (w x)) -
    c.phys (fun x => fderiv ℝ (fderiv ℝ G) (v x) (w x)) v -
    c.phys (fun x => fderiv ℝ G (v x)) w

theorem remainder_eq (c : ParaCfg n) (G : E → F) (v : V n → E) :
    c.remainder G v = c.premainder (fun z => G z.2) v := rfl

theorem dremainder_smul (c : ParaCfg n) (G : E → F) (v w : V n → E) (a : ℝ) :
    c.dremainder G v (a • w) = a • c.dremainder G v w := by
  simp only [dremainder, smul_sub, Pi.smul_apply, map_smul]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) rfl
  exact DFunLike.congr_fun (map_smul c.phys a (fun x => fderiv ℝ (fderiv ℝ G) (v x) (w x))) v

open ContinuousLinearMap

theorem phys_prod [ParaPhysAPI] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (c : ParaCfg n)
    (a : V n → (P × E) →L[ℝ] F) (p : V n → P →L[ℝ] F) (q : V n → E →L[ℝ] F)
    (h : ∀ x y, a x y = p x y.1 + q x y.2)
    (v : V n → P) (w : V n → E) :
    c.phys a (fun x => (v x, w x)) = c.phys p v + c.phys q w := by
  have e : a = (fun x => (p x).comp (fst ℝ P E)) + fun x => (q x).comp (snd ℝ P E) :=
    funext fun x => DFunLike.ext _ _ (h x)
  rw [e, map_add, LinearMap.add_apply, phys_comp_right, phys_comp_right]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem fderiv_tangent {G : E → F} (x y : E) (h : ContDiffAt ℝ ∞ G x) (z : E × E) :
    fderiv ℝ (fun z : E × E => fderiv ℝ G z.1 z.2) (x,y) z =
      fderiv ℝ (fderiv ℝ G) x y z.1 + fderiv ℝ G x z.2 := by
  have d := (h.fderiv_right (m := ∞) (by decide)).differentiableAt (by decide)
  rw [add_comm, (h.isSymmSndFDerivAt (by simp)).eq]
  exact DFunLike.congr_fun ((d.hasFDerivAt.comp (x,y) (fst ℝ E E).hasFDerivAt).clm_apply
    (snd ℝ E E).hasFDerivAt).fderiv z

/-- First variation by autonomous paralinearization on tangent pairs. -/
theorem dremainder_eq [ParaPhysAPI] (c : ParaCfg n) {G : E → F}
    (v w : V n → E) (h : ∀ x, ContDiffAt ℝ ∞ G (v x)) :
    c.dremainder G v w =
      c.remainder (fun z : E × E => fderiv ℝ G z.1 z.2) (fun x => (v x, w x)) := by
  rw [dremainder, remainder, sub_sub]
  congr 1
  exact (c.phys_prod _ _ _ (fun x => fderiv_tangent _ _ (h x)) v w).symm

end Micro.ParaCfg

namespace Ultra.GBound

variable {G : E → F} {S : Set E} {v w : HC (V n → E)}

theorem box_tor_comp_germ [MoserAPI]
    (hv : v ≲g[b, (torGauge (sob r)).box D] 1)
    (hv' : v ≲g[b, (torGauge (sob s)).box D] A)
    (hr : 1 + (n : ℝ) / 2 < r) (hs : r ≤ s) (hA : 1 ≲[b] A)
    (hD : Ev (D.dim ≤ d)) (hG : GermGrowth b G S) (hS : Ev (D.At (∀ x, v x ∈ S))) :
    (fun x => G (v x)) ≲g[b, (torGauge (sob s)).box D] A := by
  obtain ⟨_,hh,he⟩ := hG
  exact (hv.box_tor_comp hv' hr hs hA hD (hh.tor ..)).box_congr
    (filter_all _ => fun _ k => funext fun x => (he _ ((¡hS) k x)).self_of_nhds)

variable [ParaNonlinearAPI]

theorem box_remainder
    (hv : v ≲g[b, (torGauge (sob r)).box D] 1)
    (hv' : v ≲g[b, (torGauge (sob s)).box D] A)
    (hr : NonlinearGain n r s t) (hA : 1 ≲[b] A)
    (hc : SmallCfg b c) (hD : Ev (D.dim ≤ d))
    (hG : GermGrowth b G S) (hS : Ev (D.At (∀ x, v x ∈ S))) :
    c.remainder G v ≲g[b, (torGauge (sob t)).box D] A := by
  obtain ⟨_,hh,he⟩ := hG
  refine (hv.box_premainder hv' hr hA hc hD (hh.tor ..)).box_congr ?_
  filter_upwards [hS] with i hS _ k
  dsimp only
  rw [remainder_eq]
  exact c.premainder_congr (fun x => he _ (hS k x))

theorem remainder {v : Hy (V n → E)}
    (hv : v ≲g[b, torGauge (sob r)] 1)
    (hv' : v ≲g[b, torGauge (sob s)] A)
    (hr : NonlinearGain n r s t) (hA : 1 ≲[b] A)
    (hc : SmallCfg b c) (hG : GermGrowth b G S) (hS : Ev (∀ x, v x ∈ S)) :
    c.remainder G v ≲g[b, torGauge (sob t)] A :=
  ((hv.const_box (torGauge_evValid _) (Box.unit ∅)).box_remainder
    (hv'.const_box (torGauge_evValid _) _) hr hA hc (.of_forall le_rfl)
    hG (filter_all _ => fun _ _ => ¡hS)).of_const_box

variable {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]

omit [ParaNonlinearAPI] in
theorem via_unit {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    {p : Hy (Gauge X)} {q : Hy (Gauge Y)} {x : Hy X}
    (hx : GBound R p x A) (hp : EvValid p) (hq : EvValid q)
    (f : Hy (X → Y)) (hf : Ev (∀ (a : ℝ) x, f (a • x) = a • f x))
    (h : ∀ x : Hy X, x ≲g[b,p] 1 → f x ≲g[b,q] 1) :
    GBound R q (f x) A := by
  have g := hp.op_of_unit hq (f := f) (filter_all _ => fun a x _ => (¡hf) a x)
    (fun x hx => h x (.of_ball hx))
  simpa only [one_mul] using g.apply_right hx

theorem box_dremainder [ParaPhysAPI]
    (hv : v ≲g[b, (torGauge (sob s)).box D] 1)
    (hw : GBound R ((torGauge (sob s)).box D) w A)
    (hr : NonlinearGain n s s t) (hc : SmallCfg b c) (hD : Ev (D.dim ≤ d))
    (hG : GermGrowth b G S) (hS : Ev (D.At (∀ x, v x ∈ S))) :
    GBound R ((torGauge (sob t)).box D) (c.dremainder G v w) A := by
  refine hw.via_unit ((torGauge_evValid _).box _) ((torGauge_evValid _).box _)
    (fun w => (c.dremainder G v w : Cu _))
    (.of_forall (fun _ _ => funext fun _ => c.dremainder_smul ..)) (fun w hw => ?_)
  have hg := hv.box_tor_prod hw
  exact (hg.box_remainder hg hr .rfl hc hD hG.tangent hS).box_congr
    (filter_all _ => fun _ k =>
      (c.dremainder_eq v w (fun x => hG.cd ((¡hS) k x))).symm)

theorem dremainder [ParaPhysAPI] {v w : Hy (V n → E)}
    (hv : v ≲g[b, torGauge (sob s)] 1)
    (hw : GBound R (torGauge (sob s)) w A)
    (hr : NonlinearGain n s s t) (hc : SmallCfg b c)
    (hG : GermGrowth b G S) (hS : Ev (∀ x, v x ∈ S)) :
    GBound R (torGauge (sob t)) (c.dremainder G v w) A :=
  ((hv.const_box (torGauge_evValid _) (Box.unit ∅)).box_dremainder
    (hw.const_box (torGauge_evValid _) _) hr hc (.of_forall le_rfl)
    hG (filter_all _ => fun _ _ => ¡hS)).of_const_box

end Ultra.GBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
