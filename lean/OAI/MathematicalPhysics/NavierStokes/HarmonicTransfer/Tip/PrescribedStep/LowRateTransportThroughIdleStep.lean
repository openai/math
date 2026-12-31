module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Picard
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.VelocityAux.LowFrequencyField
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.PrescribedStep.Count.FoldingHyperfiniteSequence

/-!
# Low-rate transport through an idle step

At beat boundaries there is axial symmetry. Absorb into the frame
the initial imposed pose of one beat (a twist); by hypothesis the remaining
pose on that beat is of low rate. So the lifted frame is transported by
a low-rate velocity (the near/far cutoff is constant). Plain composition
of those low-rate maps, omitting any jumps between the coordinates on
adjacent beats, won't give exact frame transport—but it gives **height**
transport since the height label at each node is rotationally symmetric.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Tip.PrescribedStep

open Analysis.AsymptoticField Set Function Step
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale] [Params]

private abbrev A := de (-1.77)
private abbrev ρ := ‖farScale‖

/-- Removed-frame dynamics on an idle step, in normalized time.
`y` describes the frame id+y; `ω` is vorticity data; `symm` is
supplied via the Tester comparisons. -/
public structure IdleData where
  s : Shape
  f : PrescribedStep
  (y ω : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
  g : Grid
  (r R : ℝ)
  d : 𝓡
  duration : ‖d‖ ≤ 1
  simple : s.m = 1
  scene (t : 𝓡) : t ∈ Icc 0 1 → Scene s r R (f.p t) (y t)
  split (t : 𝓡) : t ∈ Icc 0 1 → s.Splits (ω t)
  ni_p : NearlyInternal (uncurry f.p)
  ni_y : NearlyInternalOn (uncurry y) (Icc 0 1 ×ˢ univ)
  ni_dot : NearlyInternalOn (fun q : 𝓡 × AsymptoticVector3 =>
    d • frameDot s (f.p q.1) (y q.1) (ω q.1) q.2) (Icc 0 1 ×ˢ univ)
  deriv : ∀ (t : 𝓡), t ∈ Icc 0 1 → ∀ x, HasDerivWithinAt (fun z => y z x)
    (d • frameDot s (f.p t) (y t) (ω t) x) (Icc 0 1) t
  idle : IdleOn r f g
  symm : ∀ i ∈ g.n.times, ∀ θ x, y (g.t i) (O2.rotate θ x) = O2.rotate θ (y (g.t i) x)

namespace IdleData

variable (c : IdleData)

def Y (t : 𝓡) (x : AsymptoticVector3) := x + c.y t x

def T (i) := c.f.p (c.g.t i)

/-- Frame post-composed with the twist at node i. -/
def F (i t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 := c.T i ∘ c.Y t

def seg (i : 𝓡) := Icc (c.g.t i) (c.g.t (i + 1))

def hop (i : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
    c.F i (c.g.t (i + 1)) ∘ invFun (c.F i (c.g.t i))

def dot (t : 𝓡) (x : AsymptoticVector3) := c.d • frameDot c.s (c.f.p t) (c.y t) (c.ω t) x

def v (i t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  let a := invFun (c.F i t) x
  jacobianWithin univ (c.T i) (c.Y t a) *ᵥ c.dot t a

variable {i t : 𝓡}

/-! ## Frame at the nodes -/

theorem ni_Y : NearlyInternalOn (uncurry c.Y) (Icc 0 1 ×ˢ univ) :=
  NearlyInternalOn.id.snd.add c.ni_y

theorem pose (hi : i ∈ c.g.n.times) : Pose c.r (c.T i) :=
  (c.scene _ (c.g.range hi)).pose

theorem ni_F : NearlyInternalOn (fun q : (𝓡 × 𝓡) × AsymptoticVector3 => c.F q.1.1 q.1.2 q.2)
    ((c.g.n.times ×ˢ Icc 0 1) ×ˢ univ) :=
  c.ni_p.after (c.g.ni.liftLeft.liftLeft.prod
    (c.ni_Y.compLeft NearlyInternalOn.id.snd fun _ h => h.2))

theorem sub (hi : i ∈ c.g.n.idx) : c.seg i ⊆ Icc 0 1 :=
  Icc_subset_Icc (c.g.range (c.g.n.sub hi)).1 (c.g.range (c.g.n.succ hi)).2

variable [FarApart]

theorem Y_bij (ht : t ∈ Icc 0 1) : Bijective (c.Y t) :=
  (c.scene t ht).tame.plusBij (by trop [])

theorem ni_Yi : NearlyInternalOn
    (fun q : 𝓡 × AsymptoticVector3 => invFun (c.Y q.1) q.2) (Icc 0 1 ×ˢ univ) :=
  c.ni_Y.invFun_bounded (fun _ => c.Y_bij) fun t ht x => by
    rw [Y, add_sub_cancel_left]
    exact (c.scene t ht).tame.bound _

theorem F_chart (hi : i ∈ c.g.n.times) (ht : t ∈ Icc 0 1) : Chart c.s c.r c.R (c.F i t) :=
  Scene.chart_ok { c.scene t ht with pose := c.pose hi }

theorem ni_Fi : NearlyInternalOn (fun q : (𝓡 × 𝓡) × AsymptoticVector3 => invFun (c.F q.1.1 q.1.2) q.2)
    ((c.g.n.times ×ˢ Icc 0 1) ×ˢ univ) :=
  Chart.invNI (fun _ h => ⟨_, _, _, c.F_chart h.1 h.2⟩) c.ni_F

theorem ni_hop : NearlyInternalOn (uncurry c.hop) (c.g.n.idx ×ˢ univ) := by
  have left := c.g.ni.mono c.g.n.sub
  have right := c.g.ni.comp (NearlyInternalOn.id.add (.const 1)) fun _ => c.g.n.succ
  have pre := c.ni_Fi.compLeft (NearlyInternalOn.id.prod left) fun _ h =>
    ⟨c.g.n.sub h, c.g.range (c.g.n.sub h)⟩
  exact c.ni_F.comp ((NearlyInternalOn.id.prod right).liftLeft.prod pre) fun _ h =>
    ⟨⟨c.g.n.sub h.1, c.g.range (c.g.n.succ h.1)⟩, trivial⟩

/-! ## Height transport by each hop -/

variable (hi : i ∈ c.g.n.idx)
include hi

theorem left : Chart c.s c.r c.R (c.F i (c.g.t i)) :=
  c.F_chart (c.g.n.sub hi) (c.g.range (c.g.n.sub hi))

theorem hop_F (a) :
    c.hop i (c.F i (c.g.t i) a) = c.F i (c.g.t (i + 1)) a :=
  congrArg _ ((c.left hi).left a)

omit hi

/-- Height *label* at the point. -/
def height (t : 𝓡) (x : AsymptoticVector3) := invFun (c.Y t) x 2

theorem height_Y (ht : t ∈ Icc 0 1) (x) : c.height t (c.Y t x) = x 2 := by
  rw [height, leftInverse_invFun (c.Y_bij ht).1]

theorem height_F (hi : i ∈ c.g.n.times) {j} (hj : j ∈ c.g.n.times) (x) :
    c.height (c.g.t j) (c.F i (c.g.t j) x) = x 2 := by
  obtain ⟨θ, e⟩ := (c.idle.twist i hi).rotates (c.Y (c.g.t j) x)
  have e' : c.F i (c.g.t j) x = c.Y (c.g.t j) (O2.rotate θ x) := e.trans (by
    rw [Y, Y, map_add, c.symm j hj])
  rw [e', c.height_Y (c.g.range hj)]
  simp

theorem height_hop (hi : i ∈ c.g.n.idx) (x) :
    c.height (c.g.t (i + 1)) (c.hop i x) = c.height (c.g.t i) x := by
  obtain ⟨a, rfl⟩ := (c.left hi).bijective.2 x
  have hj := c.g.n.sub hi
  rw [c.hop_F hi, c.height_F hj (c.g.n.succ hi), c.height_F hj hj]

/-! ## Low rate -/

omit [Scale] [FarApart] in
theorem pos : 0 < A := Real.exp_pos _

theorem tiny : A < ρ := by unfold A ρ farScale; trop []

include hi

theorem ni_v : NearlyInternalOn (uncurry (c.v i)) (c.seg i ×ˢ univ) := by
  have hj := c.g.n.sub hi
  have jac := ((c.pose hj).reg.cjac uniqueDiffOn_univ).ni
  have w := (jac.after c.ni_Y).mulVec c.ni_dot
  have m := c.ni_Fi.compLeft ((NearlyInternalOn.const i).prod .id) fun _ h => ⟨hj, c.sub hi h⟩
  have p := w.comp (NearlyInternalOn.id.fst.prod m) fun _ h => ⟨c.sub hi h.1, trivial⟩
  exact p

theorem traj (a : AsymptoticVector3) : CTraj (c.v i) (fun t => c.F i t a) (c.seg i) := by
  have hj := c.g.n.sub hi
  refine ⟨(c.ni_F.holdRight (mem_univ a)).comp ((NearlyInternalOn.const i).prod .id)
    (fun _ h => ⟨hj, c.sub hi h⟩), fun t h => ?_⟩
  simp only [v, (c.F_chart hj (c.sub hi h)).left, jacobianWithin_mulVec, dirDerivWithin_univ]
  have d : DifferentiableAt 𝓡 (c.T i) (c.Y t a) :=
    (c.pose hj).reg.atPoint.diff
  exact d.hasFDerivAt.comp_hasDerivWithinAt (f := fun t => c.Y t a) t
    (((c.deriv t (c.sub hi h) a).const_add a).mono (c.sub hi))

-- The velocity v pushing F on cell i has low rate even though the
-- fixed node twist used throughout that cell may not.
theorem slow_v (ht : t ∈ c.seg i) :
    Regular (c.v i t) ∧ ∀ x, JetBound (Metric.closedBall 0 ρ) (c.v i t) x A := by
  have it := c.sub hi ht
  have hj := c.g.n.sub hi
  let p := c.f.p t ∘ invFun (c.T i)
  let v₀ := frameField c.s.radius p
    (vorticity (chart (c.f.p t) (c.y t)) (c.ω t)) farScale
  have po := c.pose hj
  have e : c.f.p t = p ∘ c.T i := funext fun x =>
    congrArg (c.f.p t) (leftInverse_invFun po.bijective.1 x).symm
  have sl := slowField (c.scene t it) (c.split t it) c.simple po.reg
    (c.idle.twist i hj).rotates (c.idle.slow i hi t ht) e
  have eq : c.v i t = fun x => c.d • v₀ x := by
    funext x
    have b := c.F_chart hj it
    obtain ⟨a, rfl⟩ := b.bijective.2 x
    simp only [IdleData.v, b.left, dot, Matrix.mulVec_smul]
    exact congrArg (fun z => c.d • z) (sl.eq_vel a)
  rw [eq]
  exact ⟨(RegularOn.const _).smul sl.reg, fun x =>
    ((JetBound.const _).mono c.duration).smul_one_left (sl.jet x).to_closedBall⟩

theorem good : Asymptotic.CW.Tiny.Good (c.seg i) univ ρ A (c.v i) :=
  ⟨pos.le, tiny, fun _ _ => trivial, ordConnected_Icc,
    fun h e => (e (c.sub hi h)).elim, c.ni_v hi,
    fun _ h => (c.slow_v hi h).1, fun _ h x _ => (c.slow_v hi h).2 x⟩

theorem bound (x) : ‖c.hop i x - x‖ ≤ A * ‖c.g.t (i + 1) - c.g.t i‖ := by
  obtain ⟨a, rfl⟩ := (c.left hi).bijective.2 x
  rw [c.hop_F hi, mul_comm]
  have e : c.seg i = uIcc _ _ := (uIcc_of_le (c.g.step i hi).le).symm
  have f := c.traj hi a
  rw [e] at f
  exact f.ni.norm_sub_le' f.deriv fun t h => ((c.slow_v hi (e.symm ▸ h)).2 _).norm

theorem span : Span ρ (c.hop i) := by
  have l := left_mem_Icc.mpr (c.g.step i hi).le
  have r := right_mem_Icc.mpr (c.g.step i hi).le
  have e : c.hop i = Asymptotic.CW.Tiny.step (c.v i) (c.g.t i) (c.g.t (i + 1)) := by
    funext x
    obtain ⟨a, rfl⟩ := (c.left hi).bijective.2 x
    rw [c.hop_F hi]
    exact (c.good hi).unique ordConnected_Icc Subset.rfl _ (mapsTo_univ ..) (c.traj hi a) l r
  rw [e]
  intro x p hp m
  have d := Asymptotic.CW.Tiny.varying_step (fun _ _ => c.good hi)
    (fun _ _ _ _ => Disc.const _) l r hp x (fun _ _ => trivial)
    (fun _ hz => (mem_ball_iff_norm.mp (m _ hz)).le)
  simpa using d.disc.add hp

/-! ## Iterate across the step -/

omit hi

theorem small : c.g.n.Small ρ⁻¹ A c.hop where
  nonneg := pos.le
  tiny := by rw [inv_inv]; exact tiny
  ni := c.ni_hop
  span _ h := by rw [inv_inv]; exact c.span h
  bound i h x := (c.bound h x).trans (mul_le_mul_of_nonneg_left (c.g.cost i h) pos.le)

open HarmonicTransfer.Tip.PrescribedStep.Count

theorem height_final (x) :
    c.height 1 (fold c.hop c.g.n x) = c.height 0 x := by
  have ni : NearlyInternalOn (fun i => c.height (c.g.t i) (fold c.hop i x)) c.g.n.times :=
    (c.ni_Yi.apply 2).comp (c.g.ni.prod (c.small.path x))
      fun _ h => ⟨c.g.range h, trivial⟩
  rw [← c.g.stop, c.g.n.telescope ni _ c.g.n.top, c.small.start, c.g.start]
  intro i h
  rw [c.small.step x h, c.height_hop h]

public theorem lowExit : LowExit (c.y 0) (c.y 1) := by
  let G := fold c.hop c.g.n - id
  refine ⟨G, (c.small.reg c.g.n.top).sub RegularOn.id,
    fun x => by simpa only [inv_inv] using c.small.jet c.g.n.top x, fun x => ?_⟩
  refine ⟨invFun (c.Y 1) (fold c.hop c.g.n (c.Y 0 x)),
    (c.height_final _).trans (c.height_Y (left_mem_Icc.mpr zero_le_one) _), ?_⟩
  exact (rightInverse_invFun (c.Y_bij (right_mem_Icc.mpr zero_le_one)).2 _).trans
    (add_sub_cancel ..).symm

end IdleData

end HarmonicTransfer.Tip.PrescribedStep

end

end OAI.MathematicalPhysics.NavierStokes
