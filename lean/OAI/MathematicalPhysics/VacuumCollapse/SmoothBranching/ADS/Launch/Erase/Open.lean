module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase.Symbols
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Conormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Opening a launch bed

For good inputs along our ultrafilter, run the program and
control the output. First, in the opened coordinates, this is
quite inexpensive (in our coins). Going back to physical space,
one pays for the coordinate width in ordinary estimates; conormal
estimates will be affordable with a budget that includes the
inverse duration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open scoped RealLinear Ultra.Auction

open Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

-- Avoid costly delta during instance unification

attribute [local irreducible] Matrix.det

attribute [local irreducible] warp slope openUp

open Ultra Matrix
open scoped Real

open scoped Price Tips

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma affordable {b : Budget} {f : Hy (E → F)} {g : E → F}
    {x : Hy E} {y : E} (h : TendsCAt ∞ uf @f g y)
    (hn : Near (𝓝 y) x) : AllJetAt b 1 f x := by
  intro k
  apply JetAt.of_bound (.const (jnorm k g y + 1))
  have hk : k ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  exact hn.index_pair.ev ((h.eventually_contDiffAt hk (by simp)).and
    ((h.tendsto_jnorm hk).eventually (ge_mem_nhds (lt_add_one _))))

variable [Request] [Design] [Scene]

lemma tends_zero [Sparse] {f : Hy (Field → F)} {y : Field}
    (h : ∀ v : Hy Field, Near (𝓝 y) v → ∃ b : Bank, Paid ⟨b, v⟩ ch f) :
    TendsCAt ∞ uf @f 0 y := by
  refine .infty fun k => .of_near_jet contDiffAt_const fun v hn => ?_
  obtain ⟨b, hv⟩ := h v hn
  refine ⟨(hv.jets k).cd, fun n _ => ?_⟩
  rw [near_nhds_iff]
  simp only [iteratedFDeriv_zero, Pi.zero_apply, dist_zero_right]
  have a : ‖iteratedFDeriv ℝ n f v‖ ≲[cheap] b.cost ch :=
    (hv.jets n).iter (.of_forall le_rfl)
  aprice [a, b.small]

structure Admissible (p : Hy Program) : Prop where
  seeds : Ev p.Seeds
  range : Ev (Range p)
  input : ∀ t : Test, @t.p = @p → ∃ b : Hy (Field → ℝ), Input t b

namespace Admissible
open SmoothBranching.Extensions
variable [Sparse] {p : Hy Program} (h : Admissible p)

def fromPhysical (h : Admissible p) {x : Hy X} (hx : Ev (x ∈ wide))
    {v : Hy State} (hv : Ev (‖v‖ ≤ 2)) : Test where
  p := p
  point := (forward p.k x, v)
  range := h.range
  state := hv
  here := by
    filter_upwards [hx, spaced_ev] with i hx hg
    exact (links_wide hg _ hx).come.symm ▸ hx
  linked := by
    filter_upwards [hx, spaced_ev] with i hx hg
    have a := links_wide hg p.k hx
    rw [a.come]
    exact a

def fromCore (h : Admissible p) {z : Field} (hz : z ∈ core) {a : Hy Field}
    (ha : Near (𝓝 z) a) : Test :=
  have e : Ev (a.1 ∈ ringBox) :=
    ha.fst.eventually (ringBox_open.eventually_mem (shell_box hz.1))
  { p := p
    point := a
    range := h.range
    state := ha.snd.tendsto.norm.eventually (ge_mem_nhds (lt_of_le_of_lt hz.2 (by rlinear)))
    here := (spaced_ev.and e).mono fun h => back_wide h.1 _ h.2
    linked := (spaced_ev.and e).mono fun h => links_box h.1 _ h.2 }

include h

lemma prepared : Ev p.Prepared := by
  have a : Ev (∀ x ∈ wide, ∀ v, ‖v‖ ≤ 2 → Sliced (p.rig.val x v)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun v =>
      ev_imp.mpr fun hv => ?_
    obtain ⟨_, d⟩ := h.input (h.fromPhysical hx hv) rfl
    filter_upwards [d.sliced, hx, spaced_ev] with i hs hx hg
    rw [← (links_wide hg p.k hx).come]
    exact hs
  exact (h.seeds.and a).mono fun s => ⟨s.1, s.2⟩

lemma converges : Converges uf (fun _ => p.raw) model where
  principal z hz := by
    have a : TendsCAt ∞ uf (fun _ v => p.raw.A v - model.A v) 0 z := by
      refine tends_zero fun v hv => ?_
      obtain ⟨_, d⟩ := h.input (h.fromCore hz hv) rfl
      exact ⟨_, d.A⟩
    simpa only [sub_add_cancel, Pi.zero_apply, zero_add] using
      a.add (model_positive.principal z hz).tendsCAt
  source z hz := by
    refine tends_zero fun v hv => ?_
    obtain ⟨_, d⟩ := h.input (h.fromCore hz hv) rfl
    exact ⟨_, d.f⟩

variable [PDE.Dust.API]

lemma runs : Ev p.Runs := by
  have a := h.prepared
  have d := (h.converges.to_model (a.mono fun hp => hp.clean)).1
  exact (a.and d).mono fun s => ⟨s.1, s.2⟩

lemma tends : TendsCOn ∞ uf (fun _ => p.state) (fun _ => 0) (PDE.slab T) :=
  (h.converges.to_model (h.prepared.mono fun hp => hp.clean)).2

end Admissible

namespace Test

/-- Test in the time range of interest. -/
def timely (t : Test) : Prop :=
  Ev (t.point.1 0 ∈ Set.Icc (-0.5) 2)

lemma state_cost [Sparse] [PDE.Dust.API] (t : Test)
    (h : Admissible t.p) (ht : t.timely) :
    Paid t.spot 1 (fun z => t.p.state z.1) := by
  obtain ⟨y, _, hy⟩ := t.shadow
  have a := hy.map_nhds (continuous_apply (0 : I)).continuousAt
  have l := (Near.const _).le a (ht.mono fun h => h.1)
  have u := a.le (Near.const _) (ht.mono fun h => h.2)
  have e : y 0 ∈ T := by unfold T; rlinear [l, u]
  exact Paid.one_iff.mpr (t.y.just.comp_left (affordable (h.tends y e) hy))

lemma result [Sparse] [PDE.Dust.API] (t : Test)
    (h : Admissible t.p) (ht : t.timely) :
    Paid t.spot ca (fun z => t.p.out (t.x z) - t.p.flat (t.x z)) := by
  obtain ⟨_, d⟩ := h.input t rfl
  have a := t.spot.ex_a.paid.smul ((t.state_cost h ht).via increment)
  refine t.same (d.blend.diff.add a).up (.of_forall fun z e _ => ?_)
  rw [Program.out_apply, e.go, add_sub_right_comm]

variable [Sparse] (t : Test)

lemma budget : cheap ≤ b1 := cheap_le.trans b0_le_b1

lemma radius_unit : χ (t.x t.point) ≐[b1] 1 := by
  price [t.radius.size, t.bank.cost_r, budget]

lemma w_cost : w (t.x t.point) ≲[b1] t.bank.cost cg := by
  unfold w
  price [t.u_cost.real_val, t.bank.low, t.bank.cost_g, budget]

lemma if_zero (h : Ev (t.p.k = 0)) : 1 ≲[b1] t.bank.cost cg := by
  have a : Ev (t.bank.cost cg = r1) := by
    filter_upwards [h, t.gap_price] with i e d
    simp [d, e, baseGap, squeeze]
  price [a]

def lift (q : Hy (E → X)) : Hy (E → Field) :=
  fun z => (forward t.p.k (q z), t.point.2)

def frontPath (q : Hy (E → X)) : Hy (E → ℝ) :=
  fun z => U t.p.k (q z)

structure Path (q : Hy (E → X)) (s : Hy E) : Prop where
  here : Ev (q s = t.x t.point)
  cost : AllJetAt b1 1 q s

namespace Path
variable {t} {q : Hy (E → X)} {s : Hy E} (d : t.Path q s)
include d

omit [Sparse] in
lemma point : Ev (t.point = t.lift q s) := by
  filter_upwards [d.here, t.linked] with i a e
  rw [lift, a, x, e.go]

lemma roundtrip : Ev (∀ᶠ z in 𝓝 s, t.x (t.lift q z) = q z) := by
  filter_upwards [d.here, t.here, (d.cost 0).cd, spaced_ev] with i e a c g
  have h : q s ∈ wide := by rw [e]; exact a
  exact (c.continuousAt.eventually (wide_open.eventually_mem h)).mono fun _ hx =>
    (links_wide g _ hx).come

lemma radius_unit : χ (q s) ≐[b1] 1 := by
  have a : Ev (χ (q s) = χ (t.x t.point)) := d.here.mono (congrArg χ)
  aprice [a, t.radius_unit]

lemma radius : AllJetAt b1 1 (fun z => χ (q z)) s :=
  radius_comp (d.cost.map (spCLM 3)) d.radius_unit

lemma dir : AllJetAt b1 1 (fun z => n (q z)) s := by
  have a : AllJetAt b1 (1 : ℝ)⁻¹ (fun z => (χ (q z))⁻¹) s :=
    fun k => JPrice.inv (d.radius k) (by aprice [d.radius_unit])
  exact (a.smul (d.cost.map (spCLM 3))).mono (by aprice [])

omit d in
lemma off {f : Hy (E → ℝ)} (hf : AllJetAt b1 1 f s) :
    AllJetAt b1 1 (fun z => offset (f z)) s := by
  have a : AllJetAt b1 1 (fun _ => r0) s := .const (by price [])
  have b : AllJetAt b1 1 (fun _ => r1⁻¹) s := .const (by price [])
  simp only [offset, div_eq_mul_inv]
  exact ((hf.sub a).mul b).mono (by aprice [])

lemma last : AllJetAt b1 1 (fun z => adv (q z)) s :=
  (off (d.cost.apply 0)).add (off d.radius)

lemma lift_step {k : ℕ} (h : JetAt b1 k 1 (t.frontPath q) s) :
    JetAt b1 k 1 (t.lift q) s := by
  have a := h.add (d.last k)
  have b : JetAt b1 k 1 (fun _ => (100 : ℝ)) s := .const (by aprice [])
  have c := (b.add h).smul (d.dir k) (.const k)
  simp only [mul_one] at c
  exact ((a.prodMk c).map (txCLE 3).toContinuousLinearMap).prodMk
    (.const (by aprice [t.state]))

lemma inverse_step {k : ℕ} (h : JetAt b1 k 1 (t.frontPath q) s) :
    JetAt b1 k (t.bank.cost (cg⁻¹)) (fun z => (Δ t.p.k (q z))⁻¹) s := by
  have a := ((t.gap.inv.paid.jets k).mono_budget budget).congr_point d.point
  refine ((d.lift_step h).comp_left a (.const k)).congr ?_
  exact d.roundtrip.mono fun u => u.mono fun _ e => by dsimp only; rw [e]

lemma u_cost
    (h : Ev (t.p.k = 0) ∨ AllJetAt b1 (w (t.x t.point)) (fun z => u (q z)) s) :
    AllJetAt b1 (t.bank.cost cg) (fun z => u (q z)) s := by
  rcases h with h|h
  · exact ((d.cost.apply 0).sub d.radius).mono (t.if_zero h)
  exact h.mono t.w_cost

omit d [Scene] [Sparse] in
lemma deriv [Moment] {q : E → X} {z}
    (hu : DifferentiableAt ℝ (fun y => u (q y)) z) (k : ℝ) :
    HasFDerivAt (fun y => U k (q y))
      ((Δ k (q z))⁻¹ • fderiv ℝ (fun y => u (q y)) z) z := by
  have hr : HasFDerivAt (fun y => ret (q y)) (r1⁻¹ • fderiv ℝ (fun y => u (q y)) z) z :=
    (hu.hasFDerivAt.const_smul r1⁻¹).congr_of_eventuallyEq (.of_forall fun y => by
      dsimp only
      rw [ret_eq, div_eq_inv_mul]; rfl)
  rw [Δ, mul_comm r1, mul_inv, mul_smul]
  exact (open_deriv k _).comp_hasFDerivAt z hr

omit [Sparse] in
lemma front_val : ‖t.frontPath q s‖ ≲[b1] 1 := by
  have e : Ev (t.frontPath q s = front t.point.1) := by
    filter_upwards [d.here, t.linked] with i h a
    rw [frontPath, h, x, a.first]
  aprice [e, t.box.right]

lemma front_cost (h : AllJetAt b1 (t.bank.cost cg) (fun z => u (q z)) s) :
    AllJetAt b1 1 (t.frontPath q) s := by
  have hd : Ev (∀ᶠ z in 𝓝 s, HasFDerivAt (t.frontPath q)
      ((Δ t.p.k (q z))⁻¹ • fderiv ℝ (fun y => u (q y)) z) z) := by
    filter_upwards [(h 1).cd] with i hu
    exact (hu.eventually (by decide)).mono fun _ a => deriv (a.differentiableAt (by decide)) _
  intro k
  induction k with
  | zero =>
    apply JetAt.of_order_zero _ d.front_val
    exact hd.mono fun a => contDiffAt_zero.mpr
      ⟨_, a, fun _ b => b.continuousAt.continuousWithinAt⟩
  | succ k ih =>
    have ha := (d.inverse_step ih).smul (h.fderiv k) (.const k)
    exact JetAt.of_hasFDerivAt (ha.mono (by aprice [t.bank.inv cg])) d.front_val hd

lemma out [PDE.Dust.API] (h : Admissible t.p) (ht : t.timely)
    (hu : Ev (t.p.k = 0) ∨ AllJetAt b1 (w (t.x t.point)) (fun z => u (q z)) s) :
    AllJetAt b1 m (fun z => t.p.out (q z) - t.p.flat (q z)) s := by
  have c := d.front_cost (d.u_cost hu)
  have l : AllJetAt b1 1 (t.lift q) s := fun k => d.lift_step (c k)
  have a := ((t.result h ht).jets.mono_budget budget).congr_point d.point
  refine ((l.comp_left a).mono (by price [t.bank.cost_a])).congr ?_
  exact d.roundtrip.mono fun e => e.mono fun _ eq => by dsimp only; rw [eq]

end Path
end Test

variable [Sparse] [PDE.Dust.API]

/-- Price of the output on an admissible path. -/
lemma Admissible.out {p : Hy Program} (h : Admissible p) {q : Hy (E → X)} {s : Hy E}
    (hs : Ev (q s ∈ neighborhood)) (hc : AllJetAt b1 1 q s)
    (hu : Ev (p.k = 0) ∨ AllJetAt b1 (w (q s)) (fun z => u (q z)) s) :
    AllJetAt b1 m (fun z => p.out (q z) - p.flat (q z)) s := by
  have hx := hs.mono fun h => neighborhood_wide h
  let t := h.fromPhysical hx (v := 0) (.of_forall (by simp))
  have ht : t.timely := (spaced_ev.and hs).mono fun h => (forward_zone h.1 _ h.2).1
  have e : Ev (q s = t.x t.point) :=
    (spaced_ev.and hx).mono fun h => (links_wide h.1 _ h.2).come.symm
  exact Test.Path.out (t := t) ⟨e, hc⟩ h ht
    (hu.imp_right (fun a => a.mono (.of_ev_eq (e.mono (congrArg w)))))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase
