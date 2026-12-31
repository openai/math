module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondRawPolishDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.ShortAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobRNegl -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.PolyWindow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustPolyBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Polishing away from the ray; high spacetime jets at negligible changes

Spacetime recovery across negligibly-close polynomial hosts. We put the
pointwise estimates directly on the CK extension: it's convenient to
include rim and edge points. Comparison uses just low proximity (delta);
to avoid testing extensions off the physical domain, we work at corresponding
points of the fixed aligned domain. Differentials of the alignment cost
only low derivatives.

The dark sectors can approach the axis in an arbitrarily small cusp-free
neighborhood; even there we get bounds on an extra jet. This suffices for
comparison on an upper graph by integration along that graph.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyHost

set_option autoImplicit false
noncomputable section

open scoped Dominance Source.Config

open Set Filter Topology Cyl
open scoped Accelerate FastAdditive

variable {c : Source.Config} [rdy : c.Ready] {s : Stage}
variable {K J : Scale} {p q : ℋ (Play c)} (hp : PolyHost K s p)
include hp

-- begin internal

lemma win : DataJet.PolyWindow K s p (high c) where
  toWindowData := { hp with }
  period := hp.host.mono (·.solves.periodic)
  settings := hp.settings
  sol := hp.host.mono (·.solves.sol)
  ray t w hw := hp.ray t w (by omega)
  high t := by
    refine ⟨_, ?_, hp.state t⟩
    evt [hp.host] with h
    have a := (h.data_high t).holds h.stage (by unfold high; omega)
    exact ⟨a.agree, a.has⟩

-- end internal

/-- Testing the basic estimates. -/
public theorem polish_jet {x : ℋ (X 4)} (b : J.Bd 0 K.val) (hx : Ev (x ∈ p.domain)) :
    J.g.Sym ↑(c.r - 50) p.polish x 1 1 := /-impl-/
  hp.win.basic b (by unfold high; omega) hx

/-- Extra orders: off the ray or on dark germs. -/
public theorem polish_extra {x : ℋ (X 4)} (b : J.Bd 0 K.val) (hx : Ev (x ∈ p.domain))
    (test : Ev (p.cusp =ᶠ[𝓝 (p.psi x)] 0) ∨
      J.g.Dom (1 : ℋ ℝ) ‖X.tail (p.psi x) - focus‖) :
    J.g.Sym ↑(c.r+6000) p.polish x 1 1 := /-impl-/
  hp.win.edge b (by unfold high; omega) hx (by unfold high; omega) (by omega)
    (test.imp_right .inr)

/-- Qualitative ambient regularity (off-ray no distance required). -/
public theorem polish :
    Ev (EqOn p.polish p.g p.domain ∧ Cyl.Periodic p.polish p.L ∧
      COn ↑(97*c.r/100) p.polish p.domain ∧
      COn ↑(c.r+6000) p.polish (p.domain \ range p.ray)) := /-impl-/ by
  have e := hp.win.extension_props
  refine Ev.and (e.mono (·.1)) (Ev.and (e.mono (·.2.1))
    (Ev.and (Ev.forall_imp.mpr fun x hx => ?_) (Ev.forall_imp.mpr fun x hx => ?_)))
  · obtain ⟨_, b, -⟩ := K.exists_bigger (fun _ => True) (.const _) (by simp)
    exact (hp.polish_jet b hx).uc _ (by budget c [])
  let r : ℋ ℝ := ‖X.tail (p.psi x) - focus‖
  let L := K.enlarge r⁻¹
  obtain ⟨J, b, -⟩ := L.exists_bigger (fun _ => True) (.const _) (by simp)
  have kv : Ev (K.val ≤ L.val) := .all (le_max_left ..)
  have rv : Ev (r⁻¹ ≤ L.val) := .all (le_max_right ..)
  have k : J.Bd 0 K.val := by dominance only [kv, b, Ev.all K.pos]
  refine (hp.polish_extra k (hx.mono (·.1)) (.inr ?_)).uc.ev_nat
  have pos : Ev (0 < r) := by
    evt [hx, hp.host] with hx h
    apply norm_pos_iff.mpr
    intro eq
    apply hx.2
    refine ⟨p.psi x 0, ?_⟩
    rw [Play.ray, ← sub_eq_zero.mp eq, X.cons_tail, h.solves.charts.phi_psi]
  change J.g.Dom _ r
  dominance only [rv, b, pos]

variable {x : ℋ (X 4)}

public theorem polish_eq {w : List (Fin 4)}
    (hx : Ev (x ∈ p.domain))
    (reg : Ev (CAt w.length p.g x ∧ CAt w.length p.polish x)) :
    Ev (pds w p.polish x = pds w p.g x) := /-impl-/ by
  evt [hx, reg, hp.win.extension_props] with hx r e
  exact e.2.2 x hx w r.1 r.2

-- begin internal

lemma aligned (b : J.Bd 0 K.val) (hx : Ev (x ∈ s.D))
    (test : Ev (p.cusp =ᶠ[𝓝 x] 0) ∨ ¬ K.Negl (X.tail x - focus)) :
    J.g.Sym ↑(c.r+6000) p.polish (p.phi x) 1 1 := by
  have inv := hp.host.mono fun h => h.solves.charts.psi_phi x
  refine hp.polish_extra b ?_ ?_
  · evt [hx, hp.stage] with hx e
    exact ⟨_, e.symm ▸ hx, rfl⟩
  rcases test with d | off
  · left; evt [d, inv]; rwa [inv]
  · right
    have m : K.Modt ‖X.tail x - focus‖⁻¹ := by dominance only [off]
    have t : J.g.Dom (1 : ℋ ℝ) ‖X.tail x - focus‖ := by dominance only [off, m.boost b]
    exact t.congr_right (inv.mono fun e => by rw [e])

-- end internal

/-- A specialization along dark points off-axis
(the bound doesn't use non-incidence). -/
public theorem polish_dark
    (hx : Ev (x ∈ s.D ∧ X.tail x ≠ Cyl.focus))
    (hd : Ev (p.cusp =ᶠ[𝓝 x] 0))
    {w : List (Fin 4)} (hw : w.length ≤ c.r+6000) :
    K.Modt (pds w p.polish (p.phi x)) := /-impl-/ by
  exact Scale.modt_iff.mpr fun _ b => Scale.Bd.zero_iff.mpr
    ((hp.aligned b (hx.mono (·.1)) (.inl hd)).bound_one w (Nat.cast_le.mpr hw))

variable (hq : PolyHost K s q)

-- begin internal

/-! ### Interpolating jets one derivative at a time -/

section

omit hp rdy

variable {S : Set (ℋ (X 4))}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma d_negl (fat : J.Fat S) {f : ℋ (X 4 → E)}
    (hf : ∀ y : ℋ (X 4), S.Mem y → J.g.Drift 2 f y 1 1)
    (small : ∀ y : ℋ (X 4), S.Mem y → J.Negl (f y))
    (hx : S.Mem x) {v : ℋ (X 4)} (hv : J.g.Dom v 1) :
    J.Negl (fderiv ℝ f x v) := by
  intro b
  have d : J.g.Dom (fderiv ℝ f x) (J.val ^ b) :=
    .fderiv_of_pd fun i => (fat.negl_pds (k := 2) (w := [i]) hf small hx (by simp) b).dom
  exact .of_dom (by simpa using d.clm_apply hv)

/-- Negligibly close lab data ⇒ negligibly close derivatives, at corresponding points.
Interpolate after composition, only one order at a time, hence the charts need
no high regularity. -/
lemma d_step (rich : J.Fat S) {a a' b : ℋ (X 4 → X 4)}
    (ha : ∀ y : ℋ (X 4), J.g.Drift 2 a y 1 1)
    (ha' : ∀ y : ℋ (X 4), J.g.Drift 2 a' y 1 1)
    (hb : ∀ y : ℋ (X 4), J.g.Drift 2 b y 1 1)
    (cancel : Ev (Function.LeftInverse a b ∧ Function.LeftInverse b a))
    (near : ∀ x : ℋ (X 4), S.Mem x → J.Negl (a x - a' x))
    {f g : ℋ (X 4 → E)}
    (hf : ∀ x : ℋ (X 4), S.Mem x → J.g.Drift 2 f (a x) 1 1)
    (hg : ∀ x : ℋ (X 4), S.Mem x → J.g.Drift 2 g (a' x) 1 1)
    (same : ∀ x : ℋ (X 4), S.Mem x → J.Negl (f (a x) - g (a' x)))
    (hx : S.Mem x) (i : Fin 4) :
    J.Negl (pd i f (a x) - pd i g (a' x)) := by
  -- Pull a coordinate direction back through the first chart.
  let v : ℋ (X 4) := pd i b (a x)
  have le : 1 ≤ (2 : ℕ∞) := by decide
  have hv : J.g.Dom v 1 := by simpa using (hb (a x)).p1 le i
  -- Difference of composed derivatives is negligible on v;
  -- so is the error from swapping the two chart differentials there.
  have diff := d_negl rich (fun y _ => (ha y).sub (ha' y)) near hx hv
  have err : J.Negl (fderiv ℝ g (a' x) (fderiv ℝ (fun y => a y - a' y) x v)) :=
    fun j => .of_dom (by simpa using ((hg x hx).d1_one le).clm_apply (diff j).dom)
  have d := d_negl rich (fun y hy => ((hf y hy).comp (ha y).fits_one).sub
    ((hg y hy).comp (ha' y).fits_one)) same hx hv
  refine (d.sub err).congr ?_
  evt [(hf x hx).uc.ev_nat, (hg x hx).uc.ev_nat, (ha x).uc.ev_nat, (ha' x).uc.ev_nat,
    (hb (a x)).uc.ev_nat, cancel] with f₂ g₂ a₂ a₂' b₂ e
  have inv : fderiv ℝ a x v = axis (X 4) i := by
    have u := fderiv_comp (a x) (g := a) (by rw [e.2]; exact a₂.diff le) (b₂.diff le)
    rw [show a ∘ b = id from funext e.1, e.2, fderiv_id] at u
    exact DFunLike.congr_fun u.symm _
  rw [fderiv_fun_sub ((f₂.diff le).comp x (a₂.diff le)) ((g₂.diff le).comp x (a₂'.diff le)),
    fderiv_comp x (f₂.diff le) (a₂.diff le), fderiv_comp x (g₂.diff le) (a₂'.diff le),
    fderiv_fun_sub (a₂.diff le) (a₂'.diff le)]
  simp [inv, pd]

end

include hq

lemma readout (close : J.Negl (p.delta q)) (hx : Ev (x ∈ s.D)) :
    J.Negl (q.polish (q.phi x) - p.polish (p.phi x)) ∧ J.Negl (q.phi x - p.phi x) := by
  have he : Ev (‖q.polish (q.phi x) - p.polish (p.phi x)‖ ≤ p.delta q ∧
      ‖q.slots (x 0) - p.slots (x 0)‖ ≤ p.delta q) := by
    evt [hx, hp.host, hq.host, hp.stage, hq.stage, hp.polish, hq.polish] with hx a b e f m n
    obtain ⟨l, r⟩ := (a.solves.delta_le_iff a.stage b.solves (f.trans e.symm)
      (show 0 ≤ p.delta q from dist_nonneg)).mp le_rfl
    rw [m.1 ⟨_, e.symm ▸ hx, rfl⟩, n.1 ⟨_, f.symm ▸ hx, rfl⟩]
    simp only [← dist_eq_norm_sub']
    exact ⟨l [] (by simp) x (e.symm ▸ hx), r [] (by simp) _⟩
  refine ⟨close.mono_norm (he.mono (·.1)), ?_⟩
  have lim : ordinary.Dom (X.tail x) 1 := .of_le (hx.mono fun h =>
    (norm_le_len _).trans ((hp.valid.small h).trans (le_abs_self _)))
  obtain ⟨y, cy⟩ := lim.exists_cv
  obtain ⟨z, cz, hz⟩ := hp.slots (x 0)
  have cv := (cz.post continuousAt_fst.fst).prodMk_nhds cy
  have d : J.Negl (q.slots (x 0) - p.slots (x 0)) := close.mono_norm (he.mono (·.2))
  have a := (Scale.PolyAt.of_cv (hz.smooth_fwd _) cv).negl
    (y := (q.pose (x 0), X.tail x)) le_top (d.fst.fst.prodMk .refl)
  refine a.mono_left (.all ?_)
  intro
  unfold Play.phi Source.chart
  rw [← X.cons_sub, X.norm_cons, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
  exact le_rfl

-- end internal

variable (close : K.Negl (p.delta q))
include hq close

/-- Away-by-inverse-polynomial, high jets agree up to negligibles.
No margin inside the domain needed. -/
public theorem polish_negl
    (hx : Ev (x ∈ s.D))
    (ho : ¬ K.Negl (X.tail x - Cyl.focus))
    {w : List (Fin 4)} (hw : w.length ≤ c.r+5000) :
    K.Negl (pds w q.polish (q.phi x) - pds w p.polish (p.phi x)) := /-impl-/ by
  -- Boost the gauge gently. Interpolate at this boost on the fixed
  -- aligned domain, restricted to a K-monad so the off-ray test persists.
  obtain ⟨J, b, d⟩ := K.exists_bigger_negl (fun _ : Unit => p.delta q) (fun _ => close)
  let S : Set (ℋ (X 4)) := {y | Ev (y ∈ s.D) ∧ K.Negl (y-x)}
  have fat : J.Fat S := by
    obtain ⟨δ, hd, c⟩ := hp.valid.cones
    exact (Scale.Fat.cones (.all hd) (J.const_bd _) (.all c.common)).localize b x
  have off (y : ℋ (X 4)) (hy : S.Mem y) : ¬ K.Negl (X.tail y - focus) := by
    intro e; apply ho; apply Scale.Negl.trans _ e; apply hy.2.symm.mono_left
    evt []
    rw [← X.tail_sub]; exact X.norm_tail_le _
  suffices near : ∀ y : ℋ (X 4), S.Mem y →
      J.Negl (pds w q.polish (q.phi y) - pds w p.polish (p.phi y)) from
    Scale.Negl.of_boost b (near x ⟨hx, .refl⟩ (-1)) (by norm_num)

  induction w with
  | nil => exact fun y hy => (hp.readout hq (d ()) hy.1).1
  | cons i w ih =>
    rw [List.length_cons] at hw
    have k {u : ℋ (Play c)} (h : PolyHost K s u) (y : ℋ (X 4)) (hy : S.Mem y) :
        J.g.Drift 2 (pds w u.polish) (u.phi y) 1 1 := by
      have n : (2 : ℕ∞) + w.length ≤ ↑(c.r+6000) := by norm_cast; omega
      simpa [Pi.one_def] using ((h.aligned b hy.1 (.inr (off y hy))).pds w n).drift
    have l : (2 : ℕ∞) ≤ watch c := by budget c []
    exact fun _ hy => d_step fat
      (fun y => (hq.phi_drift b y).lower l) (fun y => (hp.phi_drift b y).lower l)
      (fun y => (hq.psi_drift b y).lower l)
      (hq.host.mono fun a => ⟨a.solves.charts.phi_psi, a.solves.charts.psi_phi⟩)
      (fun _ hz => (hp.readout hq (d ()) hz.1).2)
      (k hq) (k hp) (ih (by omega)) hy i

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyHost
