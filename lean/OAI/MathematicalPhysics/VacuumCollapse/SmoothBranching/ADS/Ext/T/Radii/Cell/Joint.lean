module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell.Green
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Joint solution chart

Apply analytic IFT on the weighted spaces to get a locally unique
positive pair. After fixing masses, center of mass and one scalar
extension (the extra column in `T.Radii.Pair`), the linearization
is bijective. It is identity modulo compact at a solution, in the
particular coordinates of `Green`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology

theorem implicit {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : P × E → E} {p : P} {x : E} (a : ContDiffAt ℝ ⊤ F (p,x))
    (h : IsUnit (fderiv ℝ (fun y => F (p,y)) x)) :
    ∃ g : P → E, ContDiffAt ℝ ⊤ g p ∧ g p = x ∧
      ∀ᶠ q in 𝓝 p, F (q,g q) = F (p,x) := by
  have ne : (⊤ : WithTop ℕ∞) ≠ 0 := by decide
  change IsUnit (fderiv ℝ (F ∘ Prod.mk p) x) at h
  rw [((a.differentiableAt ne).hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv] at h
  have t : (fderiv ℝ F (p,x) |>.comp (ContinuousLinearMap.inr ℝ P E)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofUnit h.unit, rfl⟩
  exact ⟨_,a.contDiffAt_implicitFunction ne t, a.implicitFunction_apply_self ne t,
    a.eventually_apply_implicitFunction ne t⟩

theorem analytic_Q (p : Params) (i) : ContDiffAt ℝ ⊤ (fun t => Q t i) p := by
  unfold Q; fun_prop

theorem analytic_a (p : Params) (i) : ContDiffAt ℝ ⊤ (fun t => a t i) p := by
  unfold a; split <;> fun_prop

theorem valid_near {p} (h : Valid p) : ∀ᶠ q in 𝓝 p, Valid q := by
  have v : ∀ᶠ q in 𝓝 p, ∀ i, 0 < Q q i :=
    eventually_all.mpr fun i =>
      (analytic_Q p i).continuousAt.eventually (eventually_gt_nhds (h.qpos i))
  have u : ∀ᶠ q in 𝓝 p, ∀ i, 0 < a q i :=
    eventually_all.mpr fun i =>
      (analytic_a p i).continuousAt.eventually (eventually_gt_nhds (h.apos i))
  filter_upwards [v,u] with q v u
  exact ⟨v,u⟩

/-- Choice of coordinates for a joint problem. -/
structure Atlas where
  l : Hand2 → Lens

abbrev StateSpace := (Hand2 → Box) × (Hand2 → ℝ) × ℝ

namespace Atlas

variable (c : Atlas)

def state (x : StateSpace) : Data :=
  ⟨fun i => (c.l i).run (x.1 i),x.2.1⟩

def low (x : StateSpace) (i) := (c.l i).low (x.1 i)

def rho (x : StateSpace) (i) := c.low x i * c.low x i

def wall (p : Params) (x : StateSpace) (i : Hand2) :=
  pitMap (c.rho x i.rev) - a p i • X - x.2.1 i • ember

def slope (p : Params) (x : StateSpace) (i : Hand2) :=
  cumulMap (c.rho x i.rev) - a p i • (1 : Box)

def bare (p : Params) (i : Hand2) :=
  (c.l i).op (Q p i) ((-a p i) • X)

def F (p : Params) (x : StateSpace) : StateSpace :=
  (fun i => (c.l i).op (Q p i) (c.wall p x i) (x.1 i) + x.2.2 • c.bare p i (x.1 i),
   fun i => cash (c.rho x i) - 1, moment (c.rho x 0) - center p)

def dot (x z : StateSpace) (i) :=
  c.low z i * c.low x i + c.low x i * c.low z i

def jump (x z : StateSpace) (i : Hand2) :=
  pitMap (c.dot x z i.rev) - z.2.1 i • ember

/-- Linearization at x with extra coordinate zero. -/
def step (p : Params) (x z : StateSpace) : StateSpace :=
  (fun i => (c.l i).op (Q p i) (c.wall p x i) (z.1 i) +
      c.jump x z i * (c.l i).gain (x.1 i) + z.2.2 • c.bare p i (x.1 i),
   fun i => cash (c.dot x z i), moment (c.dot x z 0))

theorem dom (x i) : Dom ((c.state x).f i) := (c.l i).dom _

theorem see_low (x i) : see 2 (c.low x i) = (c.state x).f i :=
  (c.l i).see_low _

theorem see_rho (x i) : see 4 (c.rho x i) = fun t => (c.state x).f i t ^ 2 := by
  funext t
  rw [rho,show (4:ℤ)=2+2 by rfl,see_mul,c.see_low,sq]

theorem see_wall (p x i) : see (-1) (c.wall p x i) = W p (c.state x) i := by
  funext t
  rw [wall,see_sub,see_sub,see_pit,see_rho,see_smul,see_X,see_smul,see_ember,mul_one]
  rfl

theorem see_slope (p x i) :
    see 0 (c.slope p x i) = deriv (W p (c.state x) i) := by
  funext t
  rw [slope,see_sub,see_cumul,see_rho,see_smul,see_one,mul_one,
      (W_d i (c.dom _ _).small t).deriv]

theorem see_bare (p : Params) (x : StateSpace) (i) :
    see 2 (c.bare p i (x.1 i)) = free p i ((c.state x).f i) := by
  have j : see (-1) ((-a p i) • X) = fun t => -(a p i * t) := by
    funext t; rw [see_smul,see_X,neg_mul]
  rw [bare,Lens.see_op,j]
  rfl

theorem see_F (p x i) :
    see 2 ((c.F p x).1 i) = residual p (c.state x) x.2.2 i := by
  funext t
  simp only [F,see_add,Lens.see_op,c.see_wall,see_smul,c.see_bare]
  rfl

theorem F_mass (p x i) :
    (c.F p x).2.1 i = mass ((c.state x).f i) - 1 := by
  simp [F,cash_apply,c.see_rho,mass]

theorem F_center (p x) :
    (c.F p x).2.2 = firstMoment ((c.state x).f 0) - center p := by
  simp [F,moment_apply,c.see_rho,firstMoment]

theorem see_dot (x z i) :
    see 4 (c.dot x z i) = density (c.state x) (c.state z) i := by
  funext t
  rw [dot,see_add,show (4:ℤ)=2+2 by rfl,see_mul,see_mul,c.see_low,c.see_low,density]
  ring

theorem see_jump (x z i) :
    see (-1) (c.jump x z i) = bump (c.state x) (c.state z) i := by
  funext t
  rw [jump,see_sub,see_pit,c.see_dot,see_smul,see_ember,mul_one]
  rfl

theorem see_step (p x z i) :
    see 2 ((c.step p x z).1 i) = linear p (c.state x) (c.state z) z.2.2 i := by
  funext t
  have m := see_mul (-1) 3 (c.jump x z i) ((c.l i).gain (x.1 i)) t
  rw [c.see_jump,Lens.see_gain,show (-1:ℤ)+3=2 by rfl] at m
  simp only [step,see_add,Lens.see_op,c.see_wall,m,see_smul,c.see_bare]
  rfl

theorem step_mass (p x z) :
    (c.step p x z).2.1 = weight (c.state x) (c.state z) := by
  funext i
  simp [step,cash_apply,c.see_dot,weight]

theorem step_center (p x z) :
    (c.step p x z).2.2 = load (c.state x) (c.state z) := by
  simp [step,moment_apply,c.see_dot,load]

variable {p : Params} {x : StateSpace}

theorem F_zero (h : Ground p (c.state x)) (e : x.2.2 = 0) :
    c.F p x = 0 := by
  refine Prod.ext (funext fun i => see_ext 2 fun t => ?_)
    (Prod.ext (funext fun i => ?_) ?_)
  · simp [c.see_F,e,h.residual_zero,see_zero]
  · simp [c.F_mass,h.normed]
  · simp [c.F_center,h.sliced]

theorem F_decode (h : Valid p) (e : c.F p x = 0) :
    (∀ i, mass ((c.state x).f i) = 1) ∧ firstMoment ((c.state x).f 0) = center p ∧
      ∀ i, Hom (fun t => Q p i * W p (c.state x) i t) ((c.state x).f i) := by
  have m i := sub_eq_zero.mp ((c.F_mass p x i).symm.trans (by rw [e]; rfl))
  have r : residual p (c.state x) x.2.2 = 0 := by
    funext i t; simp [← c.see_F,e,see_zero]
  refine ⟨m,sub_eq_zero.mp ((c.F_center p x).symm.trans (by rw [e]; rfl)),fun i => ?_⟩
  rw [residual_exact (c.dom x) m r] at r
  apply (c.dom x i).hom (h.qpos i).ne'
  funext t
  simpa [residual] using congrFun (congrFun r i) t

theorem step_kernel (h : Ground p (c.state x)) {z} (e : c.step p x z = 0) :
    z = 0 := by
  have r : linear p (c.state x) (c.state z) z.2.2 = 0 := by
    funext i t; simp [← c.see_step,e,see_zero]
  obtain ⟨y,a,b⟩ := h.kernel (c.dom z) r
    ((c.step_mass p x z).symm.trans (by rw [e]; rfl))
    ((c.step_center p x z).symm.trans (by rw [e]; rfl))
  exact Prod.ext (funext fun i => (c.l i).inj
    ((congrFun y i).trans (map_zero (c.l i).line).symm)) (Prod.ext a b)

theorem an_u (p x i) : ContDiffAt ℝ ⊤
    (fun t : Params × StateSpace => t.2.1 i) (p,x) := by fun_prop

theorem an_low (p x i) : ContDiffAt ℝ ⊤
    (fun t : Params × StateSpace => c.low t.2 i) (p,x) := by
  unfold low; fun_prop

theorem an_rho (p x i) : ContDiffAt ℝ ⊤
    (fun t : Params × StateSpace => c.rho t.2 i) (p,x) :=
  (c.an_low p x i).mul (c.an_low p x i)

theorem an_wall (p x i) : ContDiffAt ℝ ⊤
    (fun t : Params × StateSpace => c.wall t.1 t.2 i) (p,x) := by
  unfold wall
  refine ((pitMap.contDiff.contDiffAt.comp (p,x) (c.an_rho p x i.rev)).sub
    (((analytic_a p i).comp (p,x) contDiffAt_fst).smul contDiffAt_const)).sub ?_
  fun_prop

theorem an_slope (p x i) : ContDiffAt ℝ ⊤
    (fun t : Params × StateSpace => c.slope t.1 t.2 i) (p,x) :=
  (cumulMap.contDiff.contDiffAt.comp (p,x) (c.an_rho p x i.rev)).sub
    (((analytic_a p i).comp (p,x) contDiffAt_fst).smul contDiffAt_const)

/-- Analyticity after point evaluation on a variable input. -/
theorem an_op {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {t : P} {q : P → ℝ} {A u : P → Box}
    (l : Lens) (hq : ContDiffAt ℝ ⊤ q t)
    (ha : ContDiffAt ℝ ⊤ A t) (hu : ContDiffAt ℝ ⊤ u t) (ne : q t ≠ 0) :
    ContDiffAt ℝ ⊤ (fun s => l.op (q s) (A s) (u s)) t :=
  ((hq.inv ne).neg.smul (l.accel.contDiff.contDiffAt.comp t hu)).add
    (ha.mul (l.gain.contDiff.contDiffAt.comp t hu))

theorem an_F (h : Valid p) (x) :
    ContDiffAt ℝ ⊤ (fun t : Params × StateSpace => c.F t.1 t.2) (p,x) := by
  unfold F
  refine (contDiffAt_pi.mpr fun i => ?_).prodMk ((contDiffAt_pi.mpr fun i => ?_).prodMk ?_)
  · have qb := (analytic_Q p i).comp (p,x) contDiffAt_fst
    have a1 := an_op (c.l i) qb (c.an_wall p x i) (an_u p x i) (h.qpos i).ne'
    have b : ContDiffAt ℝ ⊤ (fun t : Params × StateSpace => (-a t.1 i) • X) (p,x) :=
      ((analytic_a p i).comp (p,x) contDiffAt_fst).neg.smul contDiffAt_const
    have a2 := an_op (c.l i) qb b (an_u p x i) (h.qpos i).ne'
    exact a1.add (contDiffAt_snd.snd.snd.smul a2)
  · exact (cash.contDiff.contDiffAt.comp (p,x) (c.an_rho p x i)).sub contDiffAt_const
  · exact (moment.contDiff.contDiffAt.comp (p,x) (c.an_rho p x 0)).sub contDiffAt_fst.snd.snd

private theorem ray {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x z : E) : HasDerivAt (fun t : ℝ => x + t • z) z 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x

private theorem dr_op (l : Lens) (q : ℝ) {A u : ℝ → Box} {A' u'}
    (d : HasDerivAt A A' 0) (e : HasDerivAt u u' 0) :
    HasDerivAt (fun t => l.op q (A t) (u t))
      (l.op q (A 0) u' + A' * l.gain (u 0)) 0 := by
  let c := -(q⁻¹) • l.accel
  change HasDerivAt _ (c u' + A 0 * l.gain u' + _) _
  rw [add_assoc, add_comm (A 0 * _)]
  exact (c.hasFDerivAt.comp_hasDerivAt _ e).add (d.mul (l.gain.hasFDerivAt.comp_hasDerivAt _ e))

theorem dr_F (p) (e : x.2.2 = 0) (z) :
    HasDerivAt (fun t : ℝ => c.F p (x + t • z)) (c.step p x z) 0 := by
  let y (t : ℝ) := x + t • z
  have y0 : y 0 = x := by simp [y]
  have u (i) : HasDerivAt (fun t => (y t).1 i) (z.1 i) 0 := ray (x.1 i) _
  have b : HasDerivAt (fun t => (y t).2.2) z.2.2 0 := ray x.2.2 _
  have r (i) : HasDerivAt (fun t => c.rho (y t) i) (c.dot x z i) 0 := by
    have j : HasDerivAt (fun t => c.low (y t) i) (c.low z i) 0 :=
      (c.l i).low.hasFDerivAt.comp_hasDerivAt _ (u i)
    rw [← y0]; exact j.mul j
  unfold F step
  refine (hasDerivAt_pi.mpr fun i => ?_).prodMk ((hasDerivAt_pi.mpr fun i => ?_).prodMk ?_)
  · have a : HasDerivAt (fun t => (y t).2.1 i) (z.2.1 i) 0 := ray (x.2.1 i) _
    have w : HasDerivAt (fun t => c.wall p (y t) i) (c.jump x z i) 0 :=
      ((pitMap.hasFDerivAt.comp_hasDerivAt _ (r i.rev)).sub_const _).sub (a.smul_const ember)
    have s := dr_op (c.l i) (Q p i) w (u i)
    rw [y0] at s
    have f : HasDerivAt (fun t => c.bare p i ((y t).1 i)) (c.bare p i (z.1 i)) 0 :=
      (c.bare p i).hasFDerivAt.comp_hasDerivAt _ (u i)
    have j := b.smul f
    simp only [y0,e,zero_smul,zero_add] at j
    exact s.add j
  · exact (cash.hasFDerivAt.comp_hasDerivAt _ (r i)).sub_const _
  · exact (moment.hasFDerivAt.comp_hasDerivAt _ (r 0)).sub_const _

theorem deriv_step (h : Valid p) (e : x.2.2 = 0) (z) :
    fderiv ℝ (c.F p) x z = c.step p x z := by
  have a : ContDiffAt ℝ ⊤ (c.F p) x :=
    (c.an_F h x).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have d := (a.differentiableAt (by decide)).hasFDerivAt
  let y (t : ℝ) := x + t • z
  have d' : HasFDerivAt (c.F p) (fderiv ℝ (c.F p) x) (y 0) := by simpa [y]
  exact (d'.comp_hasDerivAt _ (ray x z)).unique (c.dr_F p e z)

theorem compact_low (i) : IsCompactOperator (fun z => c.low z i) := by
  obtain ⟨K,k,h⟩ := (c.l i).compact
  have u : Continuous (fun z : StateSpace => z.1 i) := by fun_prop
  have v := (u.continuousAt (x := 0)).preimage_mem_nhds h
  exact ⟨K,k,v⟩

theorem compact_jump (x i) : IsCompactOperator (fun z => c.jump x z i) := by
  have d : IsCompactOperator (fun z => c.dot x z i.rev) :=
    (c.compact_low i.rev).continuous_comp
      (show Continuous (fun b => b*c.low x i.rev + c.low x i.rev*b) by fun_prop)
  have a : IsCompactOperator (fun z : StateSpace => z.2.1 i) :=
    compact_of_finite (by fun_prop)
  exact (d.clm_comp pitMap).sub
    (a.continuous_comp (show Continuous (fun t : ℝ => t • ember) by fun_prop))

structure Exact (p : Params) (L : Data) (x : StateSpace) : Prop where
  state : c.state x = L
  q (i) : Q p i = (c.l i).q
  V (i) : W p L i = (c.l i).V
  extra : x.2.2 = 0

theorem chart {L} (h : Ground p L) : ∃ c x, Exact c p L x := by
  let c : Atlas := ⟨fun i => ⟨_,_,h.qpos i,h.wall i,h.grows i⟩⟩
  choose u e using fun i => (c.l i).rep (h.dom i)
  exact ⟨c,(u,L.E,0),Data.ext (funext e) rfl,fun _ => rfl,fun _ => rfl,rfl⟩

namespace Exact

variable {c} {L : Data} (g : Exact c p L x) (h : Ground p L)
include g h

theorem unit : IsUnit (fderiv ℝ (c.F p) x) := by
  have hx := g.state.symm ▸ h
  refine fredholm _ (compact_prod (compact_pi fun i => ?_)
      (compact_of_finite (continuous_id.sub (fderiv ℝ (c.F p) x).continuous |>.snd))) ?_
  · have w : see (-1) (c.wall p x i) = (c.l i).V := by
      rw [c.see_wall,g.state,g.V]
    have t := (c.compact_jump x i).continuous_comp
      (show Continuous (fun b => b * (c.l i).gain (x.1 i)) by fun_prop)
    have d := (compact_of_finite
      (show Continuous (fun z : StateSpace => z.2.2) by fun_prop)).continuous_comp
      (show Continuous (fun b : ℝ => b • c.bare p i (x.1 i)) by fun_prop)
    convert! (((c.compact_low i).smul (c.l i).m).sub t).sub d using 1
    funext z
    simp only [c.deriv_step hx.toValid g.extra z, Prod.fst_sub, Pi.sub_apply, Pi.smul_apply,
      Function.comp_apply, step, g.q, (c.l i).base w, low]
    abel
  · intro z e
    rw [c.deriv_step hx.toValid g.extra] at e
    exact c.step_kernel hx e

theorem family :
    ∃ X : Params → StateSpace, ContDiffAt ℝ ⊤ X p ∧ X p = x ∧
      ∀ᶠ b in 𝓝 p, Ground b (c.state (X b)) := by
  obtain ⟨Y,an,yp,r⟩ := implicit (c.an_F h.toValid x) (g.unit h)
  dsimp only at r
  rw [c.F_zero (g.state.symm ▸ h) g.extra] at r
  have u : Tendsto (fun b => (b, Y b)) (𝓝 p) (𝓝 (p,x)) :=
    tendsto_id.prodMk_nhds (by rw [← yp]; exact an.continuousAt)
  have good : ∀ᶠ b in 𝓝 p, ∀ i, ∀ q : ℝ, 0 < q →
      Hom (fun t => q * W b (c.state (Y b)) i t) ((c.state (Y b)).f i) →
      ∀ t, 0 < (c.state (Y b)).f i t := by
    rw [eventually_all]
    intro i
    have lim := ((c.an_wall p x i).continuousAt.prodMk (c.an_low p x i).continuousAt).tendsto.comp u
    have grow : Grows (see (-1) (c.wall p x i)) := by rw [c.see_wall,g.state]; exact h.grows i
    have pos : ∀ t, 0 < see 2 (c.low x i) t := by rw [c.see_low,g.state]; exact h.pos i
    simpa only [Function.comp_apply, c.see_wall,c.see_low] using!
      lim.eventually (positive_stable grow pos)
  refine ⟨Y,an,yp,?_⟩
  filter_upwards [good,r,valid_near h.toValid] with b good eq v
  obtain ⟨m,s,w⟩ := c.F_decode v eq
  exact ⟨v,fun i => good i _ (v.qpos i) (w i),m,s, fun i => (c.dom _ i).small,w⟩

end Exact

end Atlas

/-! ## Active parameters -/

def Active (p : Params) : Prop := ∃ L, Ground p L

open Classical in
def twin (p : Params) : Data :=
  if h : Active p then h.choose else ⟨0,0⟩

namespace Active

variable {p : Params} (h : Active p)
include h

theorem ground : Ground p (twin p) := by
  rw [twin,dite_eq_left h]; exact h.choose_spec

theorem near : ∀ᶠ q in 𝓝 p, Active q := by
  obtain ⟨c,x,g⟩ := Atlas.chart h.ground
  obtain ⟨_,-,-,e⟩ := g.family h.ground
  exact e.mono fun _ b => ⟨_,b⟩

end Active

theorem Ground.twin_eq {p L} (h : Ground p L) : twin p = L :=
  (Active.ground ⟨_,h⟩).unique h

def wallBox (p : Params) (i) := pack (-1) (W p (twin p) i)
def slopeBox (p : Params) (i) := pack 0 (deriv (W p (twin p) i))

namespace Active
variable {p : Params} (h : Active p)
include h

theorem wall (i) : see (-1) (wallBox p i) = W p (twin p) i :=
  (h.ground.wall i).see_pack

theorem slope (i) : see 0 (slopeBox p i) = deriv (W p (twin p) i) :=
  (h.ground.tame_d i).see_pack

theorem analytic (i) :
    ContDiffAt ℝ ⊤ (fun q => wallBox q i) p ∧
      ContDiffAt ℝ ⊤ (fun q => slopeBox q i) p := by
  obtain ⟨c,x,g⟩ := Atlas.chart h.ground
  obtain ⟨Y,an,-,e⟩ := g.family h.ground
  have j := (show ContDiffAt ℝ ⊤ (fun q => (q,Y q)) p from contDiffAt_id.prodMk an)
  constructor
  · refine ((c.an_wall p (Y p) i).comp p j).congr_of_eventuallyEq ?_
    filter_upwards [e] with q r
    simp only [wallBox,r.twin_eq,← c.see_wall, pack_see,Function.comp_apply]
  · refine ((c.an_slope p (Y p) i).comp p j).congr_of_eventuallyEq ?_
    filter_upwards [e] with q r
    simp only [slopeBox,r.twin_eq,← c.see_slope, pack_see,Function.comp_apply]

/-- Scalar resonance is locally a zero set. -/
theorem locus (i) (k : ℝ) (kp : 0 < k) :
    ∃ f : Params → ℝ, AnalyticAt ℝ f p ∧
      ∀ᶠ q in 𝓝 p, Resonates (k^2 * Q q i) (W q (twin q) i) ↔ f q = 0 := by
  let l : Lens := ⟨_,_,mul_pos (pow_pos kp 2) (h.ground.qpos i),h.ground.wall i,h.ground.grows i⟩
  have qb : ContDiffAt ℝ ⊤ (fun q => k^2 * Q q i) p :=
    contDiffAt_const.mul (analytic_Q p i)
  obtain ⟨f,a,r⟩ := l.germ qb.analyticAt (h.analytic i).1.analyticAt rfl (h.wall i)
  refine ⟨f,a,?_⟩
  filter_upwards [r,h.near] with q e g
  rwa [g.wall] at e

end Active

/-! ## Action integral

Since scale and translation are also parameters locally, the potential
evaluated at an affine input retains full analytic dependence. Freeze
the two turning points, use potential slope differences to build
an analytic divided-difference, and take a square root in a continuous
function algebra.
-/

namespace Action

def avg (d : Box) (a x : ℝ) := ∫ t in (0:ℝ)..1, d (a+(x-a)*t)

def delta (d : Box) (x : ℝ) := avg d 1 x - avg d 0 x

variable {v : Line} {d : Box}

theorem integrable (d : Box) (a x) :
    IntervalIntegrable (fun t => d (a+(x-a)*t)) MeasureTheory.volume 0 1 :=
  (d.continuous.comp (by fun_prop)).intervalIntegrable ..

theorem avg_ftc (h : ∀ t, HasDerivAt v (d t) t) (a x) :
    v x - v a = avg d a x * (x-a) := by
  have j (t) : HasDerivAt (fun t => v (a+(x-a)*t)) (d (a+(x-a)*t) * (x-a)) t :=
    (h _).comp t (by simpa using ((hasDerivAt_id' t).const_mul (x-a)).const_add a)
  rw [avg, ← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => j t)
      ((integrable d a x).mul_const _)]
  simp

theorem delta_factor (h : ∀ t, HasDerivAt v (d t) t) (u : v 0 = 0) (w : v 1 = 0) (x) :
    -v x = x*(1-x) * delta d x := by
  have j := avg_ftc h 0 x
  have k := avg_ftc h 1 x
  rw [u] at j
  rw [w] at k
  unfold delta
  linear_combination -(1-x)*j - x*k

theorem delta_pos (m : StrictMono d) (x) : 0 < delta d x := by
  rw [delta,avg,avg, ← intervalIntegral.integral_sub (integrable ..) (integrable ..)]
  have c (a : ℝ) := d.continuous.comp
    (show Continuous (fun t => a+(x-a)*t) by fun_prop)
  refine intervalIntegral.integral_pos zero_lt_one ((c 1).sub (c 0)).continuousOn
    (fun t ht => sub_nonneg.mpr (m.monotone ?_))
    ⟨0, left_mem_Icc.mpr zero_le_one, sub_pos.mpr (m (by linarith))⟩
  linarith [ht.2]

abbrev Pane := C(Icc (0:ℝ) 1, ℝ)

def mean (a : ℝ) : Box →L[ℝ] Pane :=
  let L : Box →ₗ[ℝ] Pane := {
    toFun d := ⟨fun x => avg d a x,
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (x : Icc (0:ℝ) 1) t => d (a+((x:ℝ)-a)*t))
        (by unfold Function.uncurry; fun_prop) _ _⟩
    map_add' d e := ContinuousMap.ext fun x =>
      intervalIntegral.integral_add (integrable d a x) (integrable e a x)
    map_smul' r d := ContinuousMap.ext fun x => intervalIntegral.integral_const_mul r _
  }
  L.mkContinuous 1 fun d => by
    rw [one_mul]
    refine ((L d).norm_le (norm_nonneg _)).mpr fun x => ?_
    change ‖avg d a x‖ ≤ _
    simpa [avg] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (fun t _ => d.norm_coe_le_norm (a+((x:ℝ)-a)*t))

def slide : Box →L[ℝ] Pane := mean 1 - mean 0

def radical (x : Pane) : Pane := ⟨fun t => √(x t), x.continuous.sqrt⟩

theorem rad_analytic {x : Pane} (p : ∀ t, 0 < x t) : ContDiffAt ℝ ⊤ radical x := by
  let F : Pane × Pane → Pane := fun z => z.2*z.2-z.1
  let y := radical x
  have a : ContDiffAt ℝ ⊤ F (x,y) :=
    (contDiffAt_snd.mul contDiffAt_snd).sub contDiffAt_fst
  have pos t : 0 < y t := Real.sqrt_pos.mpr (p t)
  have b : IsUnit (fderiv ℝ (fun u => F (x,u)) y) := by
    have d := hasFDerivAt_id (𝕜 := ℝ) y
    change IsUnit (fderiv ℝ (fun u => id u * id u - x) y)
    rw [((d.fun_mul d).sub_const x).fderiv, ContinuousLinearMap.isUnit_iff_bijective]
    change Function.Bijective (fun z : Pane => y*z+y*z)
    constructor
    · intro u v e
      ext t
      have j := DFunLike.congr_fun e t
      change y t*u t+y t*u t = y t*v t+y t*v t at j
      exact mul_left_cancel₀ (pos t).ne' (by linarith)
    · intro z
      refine ⟨⟨fun t => (z t / 2) / y t,
        (z.continuous.div_const _).div y.continuous (fun t => (pos t).ne')⟩,?_⟩
      ext t
      change y t * (z t / 2 / y t) + y t * (z t / 2 / y t) = z t
      rw [mul_div_cancel₀ _ (pos t).ne']
      ring
  obtain ⟨g,c,gx,e⟩ := implicit a b
  have open_pos : ∀ᶠ z in 𝓝 y, ∀ t ∈ univ, 0 < z t :=
    isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
      (continuous_fst.eval continuous_snd).continuousAt (x := (y,t))
        |>.eventually (eventually_gt_nhds (pos t))
  have j : F (x,y) = 0 := by
    ext t
    exact sub_eq_zero.mpr (Real.mul_self_sqrt (p t).le)
  rw [j] at e
  rw [← gx] at open_pos
  apply c.congr_of_eventuallyEq
  filter_upwards [e,c.continuousAt.eventually open_pos] with u h v
  ext t
  change √(u t) = g u t
  have w : g u t * g u t = u t := sub_eq_zero.mp (DFunLike.congr_fun h t)
  rw [← w,Real.sqrt_mul_self (v t (mem_univ _)).le]

open MeasureTheory

def clip := projIcc (0:ℝ) 1 zero_le_one

def window (t : ℝ) := √(t*(1-t))

theorem window_out {t} (h : t ∉ Icc (0:ℝ) 1) : window t = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  rcases le_total t 0 with n|p
  · exact mul_nonpos_of_nonpos_of_nonneg n (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos p (sub_nonpos.mpr (le_of_not_ge (fun e => h ⟨p,e⟩)))

theorem window_integrable : Integrable window :=
  (show Continuous window by unfold window; fun_prop).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc fun _ s =>
      by_contra fun h => s (window_out h))

theorem pane_integrable (f : Pane) :
    Integrable (fun t => window t * f (clip t)) := by
  have c : Continuous (fun t => window t * f (clip t)) :=
    (show Continuous window by unfold window; fun_prop).mul
      (f.continuous.comp continuous_projIcc)
  refine (window_integrable.abs.mul_const ‖f‖).mono' c.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)

def area : Pane →L[ℝ] ℝ :=
  let L : Pane →ₗ[ℝ] ℝ := {
    toFun f := ∫ t, window t * f (clip t)
    map_add' f g := by
      simp only [ContinuousMap.add_apply,mul_add]
      exact integral_add (pane_integrable _) (pane_integrable _)
    map_smul' r f := by
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm _ r]
      exact integral_const_mul _ _
  }
  L.mkContinuous (∫ t, |window t|) fun f => by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (window_integrable.abs.mul_const ‖f‖)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)

def unitArea (q : ℝ) (d : Box) := area (radical (q • slide d))

theorem unitArea_eq {q : ℝ} (p : 0 < q) (m : StrictMono d)
    (h : ∀ t, HasDerivAt v (d t) t) (u : v 0 = 0) (w : v 1 = 0) :
    (∫ t, √(-(q*v t))) = unitArea q d := by
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change √(-(q*v t)) = window t * √(q * delta d (clip t))
  rw [← mul_neg,delta_factor h u w,mul_left_comm,
    Real.sqrt_mul' _ (mul_pos p (delta_pos m t)).le]
  change window t * _ = _
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · simp [clip,projIcc_of_mem _ ht]
  · rw [window_out ht,zero_mul,zero_mul]

theorem unitArea_an {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {q : P → ℝ} {D : P → Box} {s}
    (a : ContDiffAt ℝ ⊤ q s) (b : ContDiffAt ℝ ⊤ D s)
    (p : 0 < q s) (m : StrictMono (D s)) :
    ContDiffAt ℝ ⊤ (fun t => unitArea (q t) (D t)) s := by
  have j : ContDiffAt ℝ ⊤ (fun t => q t • slide (D t)) s :=
    a.smul (slide.contDiff.contDiffAt.comp s b)
  have h : ∀ t, 0 < (q s • slide (D s)) t := fun t => mul_pos p (delta_pos m t)
  have g := ContDiffAt.comp s (f := fun t => q t • slide (D t)) (rad_analytic h) j
  exact area.contDiff.contDiffAt.comp s g

def field (p : Params) := W p (twin p)

def loss (p : Params) (i) := ∫ t, √(-(Q p i * field p i t))

variable {p : Params}
section
variable (h : Active p) (i : Hand2)
include h

theorem active_zoom {r : ℝ} (rp : 0 < r) (b) :
    Active (zoom p r b) :=
  ⟨_,h.ground.resized rp b⟩

theorem field_zoom {r : ℝ} (rp : 0 < r) (b t) :
    field (zoom p r b) i t = field p i (r*t+b) / r := by
  rw [field,(h.ground.resized rp b).twin_eq,h.ground.resized_W rp]
  rfl

theorem loss_zoom {r : ℝ} (rp : 0 < r) (b) :
    loss (zoom p r b) i = loss p i := by
  unfold loss
  have j (t) : -(Q (zoom p r b) i * field (zoom p r b) i t) =
      r^2 * (-(Q p i * field p i (r*t+b))) := by
    rw [field_zoom h i rp]
    simp only [Q,zoom]
    field_simp
  simp only [j, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq rp.le]
  rw [integral_const_mul,integral_pull (fun t => √(-(Q p i * field p i t))) rp,
    mul_inv_cancel_left₀ rp.ne']

theorem slope_eq : (slopeBox p i : ℝ → ℝ) = deriv (field p i) := by
  funext t
  simpa [see,field] using congrFun (h.slope i) t

theorem slope_strict : StrictMono (slopeBox p i) := by
  rw [slope_eq h]
  intro a b l
  obtain ⟨t,-,e⟩ := mvt (h.ground.bend i).sec l
  exact sub_pos.mp (e.symm ▸ mul_pos (pow_pos (h.ground.pos ..) _) (sub_pos.mpr l))

theorem fixed (u : field p i 0 = 0) (w : field p i 1 = 0) :
    loss p i = unitArea (Q p i) (slopeBox p i) :=
  unitArea_eq (h.ground.qpos i) (slope_strict h i)
    (fun t => by rw [slope_eq h]; exact (h.ground.bend i).d t) u w

theorem high (R : ℝ) : ∃ M > R, 0 < field p i (-M) ∧ 0 < field p i M := by
  obtain ⟨a,g,b,c⟩ := h.ground.grows i
  obtain ⟨M,t⟩ := exists_gt (max R (b/a))
  have pos : 0 < a*w M-b :=
    sub_pos.mpr ((div_lt_iff₀' g).mp (((max_lt_iff.mp t).2.trans_le (le_abs_self _)).trans_le
      (abs_le_w M)))
  exact ⟨M,(max_lt_iff.mp t).1,(show 0 < a*w (-M)-b by simpa [w] using pos).trans_le (c _),
    pos.trans_le (c _)⟩

theorem negative : ∃ x, field p i x < 0 := by
  by_contra! n
  obtain ⟨x,-,-,g⟩ := high h i 0
  have w := (h.ground.wall i).scale (Q p i)
  have j := (w.mul (h.ground.small i).sq).money_pos
    (fun t => mul_nonneg (mul_nonneg (h.ground.qpos i).le (n t)) (sq_nonneg _))
    (Function.ne_iff.mpr ⟨x,(mul_pos (mul_pos (h.ground.qpos i) g) (pow_pos (h.ground.pos ..) 2)).ne'⟩)
  have k := (h.ground.fleeting_d i 1).sq.money_nonneg fun _ => sq_nonneg _
  exact (add_pos_of_nonneg_of_pos k j).ne' (Hom.energy (h.ground.hom i) w (h.ground.fleeting i))

theorem roots :
    ∃ a b, a < b ∧ field p i a = 0 ∧ field p i b = 0 ∧
      deriv (field p i) a ≠ 0 ∧ deriv (field p i) b ≠ 0 := by
  obtain ⟨x,n⟩ := negative h i
  obtain ⟨M,b,l,r⟩ := high h i |x|
  have c : Continuous (field p i) := (h.ground.wall i).ct
  obtain ⟨a,⟨-,ax⟩,u⟩ := intermediate_value_Icc' (abs_lt.mp b).1.le c.continuousOn ⟨n.le,l.le⟩
  obtain ⟨d,⟨xd,-⟩,v⟩ := intermediate_value_Icc (abs_lt.mp b).2.le c.continuousOn ⟨n.le,r.le⟩
  have aa := ax.lt_of_ne (by rintro rfl; exact n.ne u)
  have dd := xd.lt_of_ne (by rintro rfl; exact n.ne v)
  have D (t) : HasDerivAt (field p i) (deriv (field p i) t) t := (h.ground.bend i).d t
  have m := slope_strict h i
  rw [slope_eq h] at m
  obtain ⟨s,⟨g,-⟩,j⟩ := mvt D aa
  obtain ⟨t,⟨-,k⟩,e⟩ := mvt D dd
  have bs : deriv (field p i) s < 0 :=
    neg_of_mul_neg_left (j ▸ sub_neg.mpr (n.trans_eq u.symm)) (sub_nonneg.mpr ax)
  have bt : 0 < deriv (field p i) t :=
    (mul_pos_iff_of_pos_right (sub_pos.mpr dd)).mp (e ▸ sub_pos.mpr (n.trans_eq v.symm))
  exact ⟨a,d,aa.trans dd,u,v,((m g).trans bs).ne,(bt.trans (m k)).ne'⟩

end

theorem zoom_an {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {q : P → Params} {r b : P → ℝ} {s}
    (a : ContDiffAt ℝ ⊤ q s) (u : ContDiffAt ℝ ⊤ r s)
    (v : ContDiffAt ℝ ⊤ b s) (ne : r s ≠ 0) :
    ContDiffAt ℝ ⊤ (fun t => zoom (q t) (r t) (b t)) s :=
  (contDiffAt_pi.mpr fun i => (u.pow _).mul ((analytic_Q (q s) i).comp s a)).prodMk
    (a.snd.fst.prodMk ((a.snd.snd.sub v).div u ne))

variable (h : Active p) (i : Hand2)
include h

theorem field_an (x) :
    ContDiffAt ℝ ⊤ (fun t : Params × ℝ => field t.1 i t.2) (p,x) := by
  have m : ContDiffAt ℝ ⊤ (fun t : Params × ℝ => zoom t.1 1 t.2) (p,x) :=
    zoom_an contDiffAt_fst contDiffAt_const contDiffAt_snd one_ne_zero
  have a := (active_zoom h zero_lt_one x).analytic i
  have b := ContDiffAt.comp (p,x) (f := fun t => zoom t.1 1 t.2) a.1 m
  refine ((eye (-1) 0).contDiff.contDiffAt.comp (p,x) b).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt (x := (p,x)) |>.eventually h.near] with t v
  change _ = eye (-1) 0 (wallBox (zoom t.1 1 t.2) i)
  rw [eye_apply, (active_zoom v zero_lt_one t.2).wall]
  simpa using! (field_zoom v i zero_lt_one t.2 0).symm

theorem track {x} (e : field p i x = 0) (ne : deriv (field p i) x ≠ 0) :
    ∃ f : Params → ℝ, ContDiffAt ℝ ⊤ f p ∧ f p = x ∧
      ∀ᶠ q in 𝓝 p, field q i (f q) = 0 := by
  rw [← e]
  refine implicit (field_an h i x) ?_
  have d : HasDerivAt (field p i) (deriv (field p i) x) x := (h.ground.bend i).d x
  change IsUnit (fderiv ℝ (field p i) x)
  rw [d.hasFDerivAt.fderiv, ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨fun _ _ w => mul_right_cancel₀ ne w,
    fun y => ⟨_,div_mul_cancel₀ y ne⟩⟩

theorem analytic : AnalyticAt ℝ (fun q => loss q i) p := by
  obtain ⟨a,b,l,u,v,d,e⟩ := roots h i
  obtain ⟨f,fa,fx,f0⟩ := track h i u d
  obtain ⟨g,ga,gx,g0⟩ := track h i v e
  let Z q := zoom q (g q - f q) (f q)
  have s := ga.sub fa
  have p0 : 0 < g p - f p := sub_pos.mpr (by rwa [fx,gx])
  have m : Active (Z p) := active_zoom h p0 _
  have n : ContDiffAt ℝ ⊤ Z p :=
    zoom_an contDiffAt_id s fa p0.ne'
  have j := unitArea_an (analytic_Q (Z p) i) (m.analytic i).2 (m.ground.qpos i)
    (slope_strict m i)
  refine ((j.comp p n).congr_of_eventuallyEq ?_).analyticAt
  filter_upwards [f0,g0,s.continuousAt.eventually (eventually_gt_nhds p0), h.near]
    with q f0 g0 r v
  change 0 < g q - f q at r
  rw [← loss_zoom v i r (f q)]
  exact fixed (active_zoom v r _) i
    (by rw [field_zoom v i r]; simp [f0]) (by rw [field_zoom v i r]; simp [g0])

end Action

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell
