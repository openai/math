module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSystem
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StrongNear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-! # Calculus of a first-order residual -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Function (uncurry)

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m n : ℕ∞ω} {p : Pt}

public lemma contDiffAt_leg (i : Fin 4) :
    ContDiffAt ℝ m (fun p => leg p i) p := by
  have h : ContDiffAt ℝ m (fun p => horiz p.u) p :=
    contDiff_horiz.contDiffAt.comp p contDiffAt_snd
  fin_cases i
  · exact contDiffAt_const
  · exact contDiffAt_const.prodMk h
  · exact contDiffAt_const.prodMk (h.const_smul Complex.I)
  · exact contDiffAt_const

@[expose] public def legD (u : Pt → E) (p : Pt) (i : Fin 4) : E :=
  fderiv ℝ u p (leg p i)

public lemma cd_legD {u : Pt → E} (hu : ContDiffAt ℝ n u p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (legD u) p :=
  contDiffAt_pi.mpr fun i => (hu.fderiv_right hm).clm_apply (contDiffAt_leg i)

namespace Law
variable {S : Law P E}

@[expose] public def eval (S : Law P E) (z : (P × E) × (Fin 4 → E)) : E :=
  (∑ i, S.A i z.1 (z.2 i)) + S.F z.1

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
public lemma resid_eq (a u p) : S.resid a u p = S.eval ((a p, u p), legD u p) := rfl

namespace Sound

variable (h : S.Sound) {z : P × E}
include h

public section

lemma cdA (i) (hz : z ∈ S.dom) : ContDiffAt ℝ ∞ (S.A i) z :=
  (h.cd_A i).contDiffAt (h.op.mem_nhds hz)

lemma cdF (hz : z ∈ S.dom) : ContDiffAt ℝ ∞ S.F z :=
  h.cd_F.contDiffAt (h.op.mem_nhds hz)

lemma cd_eval (hz : z ∈ S.dom) (d) : ContDiffAt ℝ ∞ S.eval (z, d) := by
  unfold eval
  refine (ContDiffAt.sum fun i _ => ?_).add ((h.cdF hz).comp _ contDiffAt_fst)
  exact ((h.cdA i hz).comp _ contDiffAt_fst).clm_apply (contDiffAt_pi.mp contDiffAt_snd i)

lemma cd_resid {a u} (ha : ContDiffAt ℝ m a p) (hu : ContDiffAt ℝ n u p)
    (hm : m + 1 ≤ n) (hi : m ≤ ∞) (hd : (a p, u p) ∈ S.dom) :
    ContDiffAt ℝ m (S.resid a u) p := by
  have cm := hu.of_le ((le_self_add ..).trans hm)
  have cp := (ha.prodMk cm).prodMk (cd_legD hu hm)
  exact ((h.cd_eval hd (legD u p)).of_le hi).comp p cp

end
end Sound
end Law

variable {ι Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {l : Filter ι} {x : Y × Pt} {a₀ : Y → Pt → P} {u₀ : Y → Pt → E}
  {a : ι → Y → Pt → P} {u : ι → Y → Pt → E}

public lemma tends_joint_legD
    (tu : TendsCAt n l (fun i => uncurry (u i)) (uncurry u₀) x) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i y => legD (u i y.1) y.2) (fun y => legD (u₀ y.1) y.2) x :=
  TendsCAt.pi fun i => (tu.fderiv2 hm).clm_apply (tendsCAt_snd.post (contDiffAt_leg i))

public lemma Law.Sound.tends_joint_resid {S : Law P E} (h : S.Sound)
    (ta : TendsCAt m l (fun i => uncurry (a i)) (uncurry a₀) x)
    (tu : TendsCAt n l (fun i => uncurry (u i)) (uncurry u₀) x)
    (hm : m + 1 ≤ n) (hi : m ≤ ∞) (hd : (uncurry a₀ x, uncurry u₀ x) ∈ S.dom) :
    TendsCAt m l (fun i y => S.resid (a i y.1) (u i y.1) y.2)
      (fun y => S.resid (a₀ y.1) (u₀ y.1) y.2) x :=
  ((ta.prodMk (tu.of_le (le_self_add.trans hm))).prodMk (tends_joint_legD tu hm)).post
    ((h.cd_eval hd (legD (u₀ x.1) x.2)).of_le hi)

public lemma cd_joint_legD (hu : ContDiffAt ℝ n (uncurry u₀) x) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun y => legD (u₀ y.1) y.2) x :=
  (tends_joint_legD (l := pure ()) (u := fun _ => u₀) hu.tendsCAt hm).contDiffAt

public lemma Law.Sound.cd_joint_resid {S : Law P E} (h : S.Sound)
    (ha : ContDiffAt ℝ m (uncurry a₀) x)
    (hu : ContDiffAt ℝ n (uncurry u₀) x)
    (hm : m + 1 ≤ n) (hi : m ≤ ∞) (hd : (uncurry a₀ x, uncurry u₀ x) ∈ S.dom) :
    ContDiffAt ℝ m (fun y => S.resid (a₀ y.1) (u₀ y.1) y.2) x :=
  (h.tends_joint_resid (l := pure ()) (a := fun _ => a₀) (u := fun _ => u₀)
    ha.tendsCAt hu.tendsCAt hm hi hd).contDiffAt

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
