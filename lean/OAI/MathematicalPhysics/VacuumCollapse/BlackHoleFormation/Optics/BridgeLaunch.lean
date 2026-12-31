module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalCyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# Launching from a radial edge

Geometry of normal rays at the initial surface: the (spatial) momentum is set by the
differential of a defining function `slack`, normalized to evaluate to +1 in the
inward radial direction. We give smoothness/convergence lemmas for these launch data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter Topology Kerr
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Point and conormal data in spatial coordinates. -/
def launch (f : V 3 → ℝ) (n : V 3) : V 3 × V 3 :=
  (sp (edgePt f n), edgeMom f n)

def slack (f : V 3 → ℝ) (q : V 3) : ℝ :=
  x (tx 0 q) - f (ang (tx 0 q))

/-- Local assumptions on a radial graph. -/
structure ValidAt (k : ℕ∞ω) (f : V 3 → ℝ) (n : V 3) : Prop where
  unit : rad n = 1
  lt : f n < 2
  smooth : ContDiffAt ℝ k f n

lemma launch_pos (f : V 3 → ℝ) (n : V 3) : (launch f n).1 = (2 - f n) • n :=
  sp_polar 0 _ _

lemma tx_launch (f : V 3 → ℝ) (n : V 3) : tx 0 (launch f n).1 = edgePt f n := by
  rw [launch_pos]; rfl

namespace ValidAt
open SmoothBranching.Extensions
open scoped SmoothBranching.TangentTactic

variable {f : V 3 → ℝ} {n : V 3} {k l : ℕ∞ω}

lemma of_le (h : ValidAt k f n) (hl : l ≤ k) : ValidAt l f n :=
  ⟨h.unit, h.lt, h.smooth.of_le hl⟩

lemma x_eq (h : ValidAt k f n) : x (edgePt f n) = f n :=
  x_polar _ h.lt h.unit

lemma x_lt (h : ValidAt k f n) : x (edgePt f n) < 2 :=
  h.x_eq.trans_lt h.lt

lemma ang_eq (h : ValidAt k f n) : ang (edgePt f n) = n :=
  ang_polar _ h.lt h.unit

lemma level (h : ValidAt k f n) : slack f (launch f n).1 = 0 := by
  rw [slack, tx_launch, h.x_eq, h.ang_eq, sub_self]

private lemma spacetime_smooth (h : ValidAt k f n) :
    ContDiffAt ℝ k (fun z => x z - f (ang z)) (edgePt f n) :=
  (contDiffAt_x h.x_lt).sub <| ContDiffAt.comp _ (by rw [h.ang_eq]; exact h.smooth)
    (contDiffAt_ang h.x_lt)

lemma slack_smooth (h : ValidAt k f n) :
    ContDiffAt ℝ k (slack f) (launch f n).1 := by
  have hh := h.spacetime_smooth
  rw [← tx_launch] at hh
  exact hh.comp _ (contDiffAt_const.tx contDiffAt_id)

lemma pairing (h : ValidAt 1 f n) (v : V 3) :
    fderiv ℝ (slack f) (launch f n).1 v = edgeMom f n ⬝ᵥ v := by
  let g z := x z - f (ang z)
  have hg : DifferentiableAt ℝ g (tx 0 (launch f n).1) := by
    rw [tx_launch]; exact h.spacetime_smooth.differentiableAt one_ne_zero
  change fderiv ℝ (fun q => g (tx 0 q)) _ _ = _
  tangent_deriv
  · rw [tx_launch, fderiv_apply_eq_sum_pd, Fin.sum_univ_succ, dotProduct_comm]
    simp only [tx_zero, tx_succ, zero_smul, zero_add]
    rfl
  · exact hg

lemma radial (h : ValidAt 1 f n) : edgeMom f n ⬝ᵥ (-n) = 1 := by
  have he : (fun r : ℝ => slack f ((2 - r) • n)) =ᶠ[𝓝 (f n)] fun r => r - f n := by
    filter_upwards [gt_mem_nhds h.lt] with r hr
    change x (polar 0 r n) - f (ang (polar 0 r n)) = _
    rw [x_polar _ hr h.unit, ang_polar _ hr h.unit]
  have hd := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) 1
  tangent_deriv at hd
  · rw [← h.pairing]
    simpa only [zero_sub, neg_smul, one_smul, smul_zero, add_zero, sub_zero, ← launch_pos] using hd
  · rw [← launch_pos]; exact h.slack_smooth.differentiableAt one_ne_zero

lemma momentum_ne (h : ValidAt 1 f n) : edgeMom f n ≠ 0 := by
  intro h0
  have h1 := h.radial
  rw [h0, zero_dotProduct] at h1
  exact zero_ne_one h1

variable {ι : Type*} {L : Filter ι}
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {F : A → V 3 → ℝ} {Fi : ι → A → V 3 → ℝ} {a : A}

/-- Continuous dependence with joint external parameters. -/
lemma launch_tends_family (h : ValidAt k (F a) n) (hl : l + 1 ≤ k)
    (hf : TendsCAt k L (fun i (z : A × V 3) => Fi i z.1 z.2)
                       (fun z => F z.1 z.2) (a,n)) :
    TendsCAt l L (fun i (z : A × V 3) => launch (Fi i z.1) z.2)
                 (fun z => launch (F z.1) z.2) (a,n) := by
  have hl' : l ≤ k := le_trans le_self_add hl
  have hp : TendsCAt l L (fun i (z : A × V 3) => edgePt (Fi i z.1) z.2)
                          (fun z => edgePt (F z.1) z.2) (a,n) :=
    ((hf.of_le hl').prodMk contDiffAt_snd.tendsCAt).post
      (g := fun (p : ℝ × V 3) => polar 0 p.1 p.2)
      (contDiff_polar contDiff_const contDiff_fst contDiff_snd).contDiffAt
  have hg : TendsCAt k L
      (fun i (z : A × V 4) => x z.2 - Fi i z.1 (ang z.2))
      (fun z => x z.2 - F z.1 (ang z.2)) (a, edgePt (F a) n) := by
    apply TendsCAt.sub
    · exact (contDiffAt_x h.x_lt).tendsCAt.snd'
    · rw [← h.ang_eq] at hf
      exact (contDiffAt_fst.tendsCAt.prodMk ((contDiffAt_ang h.x_lt).tendsCAt.snd')).andThen hf
  have hd := (contDiffAt_fst.tendsCAt.prodMk hp).andThen (hg.fderiv2 hl)
  refine (hp.post contDiff_sp.contDiffAt).prodMk ?_
  apply TendsCAt.pi
  intro i
  exact hd.clm_apply (contDiffAt_const (c := Pi.single i.succ 1)).tendsCAt

lemma launch_smooth_family (h : ValidAt k (F a) n) (hl : l + 1 ≤ k)
    (hf : ContDiffAt ℝ k (fun z : A × V 3 => F z.1 z.2) (a,n)) :
    ContDiffAt ℝ l (fun z => launch (F z.1) z.2) (a,n) :=
  (h.launch_tends_family hl (L := pure ()) hf.tendsCAt).contDiffAt

lemma launch_tends (h : ValidAt k f n) (hl : l + 1 ≤ k)
    {fi : ι → V 3 → ℝ} (hf : TendsCAt k L fi f n) :
    TendsCAt l L (fun i => launch (fi i)) (launch f) n :=
  (contDiffAt_const.tendsCAt.prodMk contDiffAt_id.tendsCAt).andThen
    (launch_tends_family (F := fun _ => f) (Fi := fun i _ => fi i) (a := (0 : ℝ)) h hl hf.snd')

lemma launch_smooth (h : ValidAt k f n) (hl : l + 1 ≤ k) :
    ContDiffAt ℝ l (launch f) n :=
  (h.launch_tends hl (L := pure ()) h.smooth.tendsCAt).contDiffAt

end ValidAt

lemma Cyl.Edge.valid {c : Cyl} {f : V 3 → ℝ} {n : V 3} {k : ℕ}
    (h : c.Edge k f) (hw : c.w < 2) (hn : rad n = 1) : ValidAt k f n :=
  ⟨hn, (h.val n hn).2.trans hw, h.smooth n hn⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
