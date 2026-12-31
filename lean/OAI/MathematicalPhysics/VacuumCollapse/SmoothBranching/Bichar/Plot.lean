module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSymm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Convergent metric families
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open SmoothBranching.Extensions

open Set _root_.Filter
open scoped ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Metric families (parameter space `E`) converging locally,
with sliced regularity for the ray flow.

An input to stability properties such as smooth convergence of the
ray flow with parameters (metrics require one extra derivative).
We ask for `TendsCAt` jointly in parameter and point. -/
structure PlotAt (n : ℕ∞ω) (l : Filter ι) (gi : ι → E → Met)
    (g : E → Met) (x : E × V 4) : Prop where
  tends : TendsCAt n l (fun i y => gi i y.1 y.2) (fun y => g y.1 y.2) x
  regular : ∀ᶠ y in 𝓝 x, Regular (g y.1) y.2
  eventually_regular : ∀ᶠ y in l ×ˢ 𝓝 x, Regular (gi y.1 y.2.1) y.2.2

variable {n : ℕ∞ω} {l : Filter ι} {gi : ι → E → Met} {g : E → Met}
variable {x : E × V 4}

lemma PlotAt.of_le {m : ℕ∞ω} (h : PlotAt n l gi g x) (hm : m ≤ n) :
    PlotAt m l gi g x :=
  ⟨h.tends.of_le hm, h.regular, h.eventually_regular⟩

lemma PlotAt.reindex {κ : Type*} {k : Filter κ} {a : κ → ι}
    (h : PlotAt n l gi g x) (ht : Tendsto a k l) :
    PlotAt n k (fun j => gi (a j)) g x :=
  ⟨h.tends.reindex ht, h.regular,
    ((ht.comp tendsto_fst).prodMk tendsto_snd).eventually h.eventually_regular⟩

lemma PlotAt.precomp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {fi : ι → F → E} {f : F → E} {b : F} {z : V 4}
    (h : PlotAt n l gi g (f b, z)) (hf : TendsCAt n l fi f b) :
    PlotAt n l (fun i y => gi i (fi i y)) (fun y => g (f y)) (b, z) := by
  have hi := tendsCAt_id (n := n) (l := l) (x := (b, z))
  have hh := (hi.fst.andThen hf).prodMk hi.snd
  exact ⟨hh.andThen h.tends,
    hh.contDiffAt.continuousAt.eventually h.regular,
    (tendsto_fst.prodMk hh.tendsto).eventually h.eventually_regular⟩

private lemma regular_aux (hc : ContDiffAt ℝ 2 (fun y => g y.1 y.2) x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (g y.1 y.2)) :
    Regular (g x.1) x.2 :=
  ⟨hc.comp x.2 (f := fun z => (x.1, z)) (contDiffAt_const.prodMk contDiffAt_id),
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hs⟩

lemma plotAt_of_sliced
    (ht : TendsCAt n l (fun i y => gi i y.1 y.2) (fun y => g y.1 y.2) x)
    (hn : 2 ≤ n) (h : ∀ᶠ y in 𝓝 x, Sliced (g y.1 y.2))
    (hi : ∀ᶠ y in l ×ˢ 𝓝 x, Sliced (gi y.1 y.2.1 y.2.2)) :
    PlotAt n l gi g x := by
  refine ⟨ht, ?_, ?_⟩
  · filter_upwards [(ht.contDiffAt.of_le hn).eventually (by simp), h.eventually_nhds] with y hy hs
    exact regular_aux hy hs
  · filter_upwards [ht.eventually_contDiffAt hn (by simp), hi.eventually_snd] with y hy hs
    exact regular_aux hy hs

/-- With C² convergence, regularity is automatic from slicedness at the point
and symmetry. -/
lemma plotAt_of_symm
    (ht : TendsCAt n l (fun i y => gi i y.1 y.2) (fun y => g y.1 y.2) x)
    (hn : 2 ≤ n) (hx : Sliced (g x.1 x.2))
    (h : ∀ᶠ y in 𝓝 x, (g y.1 y.2).IsSymm)
    (hi : ∀ᶠ y in l ×ˢ 𝓝 x, (gi y.1 y.2.1 y.2.2).IsSymm) :
    PlotAt n l gi g x :=
  plotAt_of_sliced ht hn
    (ht.contDiffAt.continuousAt.tendsto.eventually_sliced hx h)
    (ht.tendsto.eventually_sliced hx hi)

lemma plotAt_const
    (hc : ContDiffAt ℝ n (fun y => g y.1 y.2) x)
    (hn : 2 ≤ n) (h : ∀ᶠ y in 𝓝 x, Sliced (g y.1 y.2)) :
    PlotAt n l (fun _ => g) g x :=
  plotAt_of_sliced hc.tendsCAt hn h (tendsto_snd.eventually h)

/-- Symmetric projection. -/
def sym (g : Met) (z : V 4) := symmMat (g z)

@[simp] lemma sym_sym (g : Met) : sym (sym g) = sym g :=
  funext fun _ => symmMat_symmMat _

lemma Regular.sym_eq {g : Met} {z : V 4} (h : Regular g z) :
    sym g =ᶠ[𝓝 z] g :=
  h.sliced_near.mono fun _ hy => symmMat_of_isSymm hy.isSymm

lemma plotAt_sym
    (ht : TendsCAt n l (fun i y => gi i y.1 y.2) (fun y => g y.1 y.2) x)
    (hn : 2 ≤ n) (hx : Sliced (sym (g x.1) x.2)) :
    PlotAt n l (fun i a => sym (gi i a)) (fun a => sym (g a)) x := by
  refine plotAt_of_symm ?_ hn hx (Eventually.of_forall fun _ => isSymm_symmMat _)
    (Eventually.of_forall fun _ => isSymm_symmMat _)
  exact ht.post symmMat.contDiff.contDiffAt

lemma plotAt_dummy {gi : ι → Met} {g : Met} {z : V 4}
    (ht : TendsCAt n l gi g z) (h : Regular g z)
    (hi : ∀ᶠ y in l ×ˢ 𝓝 z, Regular (gi y.1) y.2) (a : E) :
    PlotAt n l (fun i _ => gi i) (fun _ => g) (a, z) := by
  have hs : Tendsto Prod.snd (𝓝 (a, z)) (𝓝 z) := continuous_snd.tendsto _
  exact ⟨tendsCAt_id.snd.andThen ht, hs.eventually h.eventually,
    (tendsto_fst.prodMk (hs.comp tendsto_snd)).eventually hi⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
