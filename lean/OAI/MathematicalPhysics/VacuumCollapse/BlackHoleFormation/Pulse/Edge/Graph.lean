module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Front
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Initial graphs

For a graph `r` we take the identity label-to-angle map and prescribe
`p` using the derivative of the radially constant extension.
This gives isotropic data, and behaves naturally under affine radial
coordinate changes.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

lemma dual_dot {n : ℕ} (L : V n →L[ℝ] ℝ) (v : V n) :
    (fun i => L (Pi.single i 1)) ⬝ᵥ v = L v :=
  (dotProduct_comm ..).trans (clm_apply_eq_sum L v).symm

namespace Front
open SmoothBranching.Extensions

lemma graph_run (r : V 3 → ℝ) (y : V 3) :
    graph r y = (hat y, r (hat y), fun i => fderiv ℝ (r ∘ hat) (hat y) (Pi.single i 1)) := rfl

lemma graph_congr {r s : V 3 → ℝ} (h : ∀ y, rad y = 1 → r y = s y) :
    graph r = graph s := by
  have e : r ∘ hat = s ∘ hat := funext fun y => h _ (rad_hat y)
  exact Front.ext fun y _ => by rw [graph_run, graph_run, h _ (rad_hat y), e]

lemma graph_const (r : ℝ) : graph (fun _ => r) = round r :=
  Front.ext fun y _ => by ext <;> simp [graph_run, Function.comp_def]

lemma affine_graph (a b : ℝ) (r : V 3 → ℝ) :
    (graph r).affine a b = graph (fun y => a + b * r y) := by
  refine Front.ext fun y _ => ?_
  rw [affine, map_run, graph_run, graph_run]
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  change b * fderiv ℝ (r ∘ hat) _ _ =
    fderiv ℝ (fun n => a + (b • (r ∘ hat)) n) _ _
  rw [fderiv_const_add, fderiv_const_smul_field]
  rfl

lemma onSphere_graph (r : V 3 → ℝ) : (graph r).OnSphere := fun _ => rad_hat _

lemma isotropic_graph (r : V 3 → ℝ) : (graph r).Isotropic := by
  intro y hy v
  by_cases h : DifferentiableAt ℝ (graph r).run y
  · let L := fderiv ℝ (r ∘ hat) (hat y)
    have hd : HasFDerivAt (r ∘ hat) L (hat y) := by
      have : DifferentiableAt ℝ (r ∘ hat) y := h.snd.fst
      exact ((hat_eq hy).symm ▸ this).hasFDerivAt
    -- The height component factors through the angular component in the graph.
    have hcomp := hd.comp y h.hasFDerivAt.fst
    have he : (r ∘ hat) ∘ hat = (fun n => (graph r n).2.1) :=
      funext fun n => congrArg r (hat_hat n)
    rw [he] at hcomp
    change _ = (fun i => L (Pi.single i 1)) ⬝ᵥ _
    rw [dual_dot]
    exact DFunLike.congr_fun (h.hasFDerivAt.snd.fst.unique hcomp) v
  · rw [fderiv_zero_of_not_differentiableAt h]
    simp

variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {k : ℕ∞ω} {l : Filter ι} {p : P}

lemma tends_graph {r : ι → P → V 3 → ℝ} {r₀ : P → V 3 → ℝ}
    (hr : ∀ y, rad y = 1 → TendsCAt (k+1) l (fun i z => r i z.1 z.2) (fun z => r₀ z.1 z.2) (p,y)) :
    Tends k l (fun i q => graph (r i q)) (fun q => graph (r₀ q)) p := by
  have hh (y) (hy : rad y = 1) :
      TendsCAt (k+1) l (fun _ z => hat z.2) (fun z => hat z.2) (p,y) :=
    tendsCAt_snd.post (smooth_hat (nz hy))
  have h (y) (hy : rad y = 1) :=
    (tendsCAt_fst.prodMk (hh y hy)).andThen (hr _ (rad_hat _))
  have hk : k ≤ k+1 := le_self_add
  intro y hy
  refine ((hh y hy).of_le hk).prodMk (((h y hy).of_le hk).prodMk ?_)
  refine TendsCAt.pi fun j => ?_
  exact ((tendsCAt_fst.prodMk ((hh y hy).of_le hk)).andThen
    ((h _ (rad_hat _)).fderiv2 le_rfl)).clm_apply tendsCAt_fixed

lemma smooth_graph {r : P → V 3 → ℝ}
    (hr : ∀ y, rad y = 1 → ContDiffAt ℝ (k+1) (fun z => r z.1 z.2) (p,y)) :
    Smooth k (fun q => graph (r q)) p :=
  (tends_graph (l := pure ()) fun y hy => (hr y hy).tendsCAt).smooth

lemma regular_graph {r : V 3 → ℝ}
    (hr : ∀ y, rad y = 1 → ContDiffAt ℝ 3 r y) : (graph r).Regular := by
  have h : Smooth 2 (fun _ : ℝ => graph r) 0 :=
    smooth_graph (fun y hy => (hr _ hy).comp _ contDiffAt_snd)
  exact regular_of_identity (fun _ => rfl)
    (fun y hy => (h y hy).comp y (contDiffAt_const.prodMk contDiffAt_id))

lemma affine_run (f : Front) (a b : ℝ) (y : V 3) :
    f.affine a b y = ((f y).1, a + b * (f y).2.1, b • (f y).2.2) := rfl

lemma affine_round (r a b : ℝ) : (round r).affine a b = round (a + b * r) :=
  Front.ext fun y _ => by simp [affine_run]

lemma affine_id (f : Front) : f.affine 0 1 = f :=
  Front.ext fun y _ => by simp [affine_run]

lemma Regular.affine {f : Front} (hf : f.Regular) (a b : ℝ) : (f.affine a b).Regular := by
  refine ⟨hf.sphere, fun y hy => ?_, hf.bij, hf.invert⟩
  have h := hf.smooth y hy
  exact h.fst.prodMk <| (contDiffAt_const.add <| contDiffAt_const.mul h.snd.fst).prodMk
    (contDiffAt_const.fun_smul h.snd.snd)

lemma Tends.affine {F : ι → P → Front} {F₀ : P → Front} (hf : Tends k l F F₀ p)
    {a b : ι → P → ℝ} {a₀ b₀ : P → ℝ} (ha : TendsCAt k l a a₀ p) (hb : TendsCAt k l b b₀ p) :
    Tends k l (fun i q => (F i q).affine (a i q) (b i q))
      (fun q => (F₀ q).affine (a₀ q) (b₀ q)) p := by
  intro y hy
  have h := hf y hy
  exact h.fst.prodMk <| (ha.fst'.add <| hb.fst'.mul h.snd.fst).prodMk (hb.fst'.smul h.snd.snd)

end Front

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
