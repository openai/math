module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawWindows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondRawPolishDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Charts.LabCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawFollow -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawSplice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawEquations -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRawCusp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Channels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LabUniv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymClosure -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeCKExt

-- internal

/-!
# Raw recovery on periodic windows

A `PolyWindow` is a low-regularity solution periodically carrying
Sobolev windows of order n ≥ r. Here we upgrade to ambient high
regularity (allowing re-extension), with polynomial bounds.

1. Ray jets assumed, so can run slot ODE recovery to low orders.
2. Cusp joint model + splicing: large spatial jets of the *field*
   in lab coordinates (Eulerian), without needing high regularity of
   slot/alignment.
3. Bound first derivatives, hence effective gauge data ("freeze"
   reads compactly inside). Then *raw* PDE recovery of spacetime
   jets, up to near r — and much higher still where off-ray (or on
   any cusp-free germ).
4. Recover that regularity uniformly up to the rim with CK extension.
5. Can now afford slot ODE recovery even to high order.
6. All this works with gauge-loss estimates at any boost scale. Hence
   moderate bounds, as required for the upgrade.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.PolyWindow

set_option autoImplicit false
noncomputable section

open scoped Dominance Source.Config

open Set Filter Topology Cyl Aug
open Source (Config)
open scoped Accelerate FastAdditive

variable {c : Config} [rdy : c.Ready] {s : Stage} {p : ℋ (Play c)} {n : ℕ}
    {K L : Scale} {x : ℋ (X 4)}
    (h : PolyWindow K s p n) (boost : L.Bd 0 K.val) (hn : c.r ≤ n)
include h

-- begin internal

omit rdy

/-! ### Basic controls -/

theorem charts : Ev (p.Charts c.W) := by
  evt [h.sol, h.period] with a b
  exact ⟨fun t => a.ok.pose t trivial, fun t => (a.reg.slots t trivial).fst.fst,
    fun t => congrArg Source.Slots.pose (b.slots t)⟩

theorem stage_ok : Ev p.Valid := by evt [h.stage] with e; rw [e]; exact h.valid

theorem small (hx : Ev (x ∈ p.domain)) : Ev (x ∈ tube 1) := by
  evt [hx, h.charts, h.stage_ok] with hx hc v
  exact hc.domain_subset v hx

theorem metric_safe (hx : Ev (x ∈ p.domain)) :
    ∃ g, Cv (p.g x) g ∧ Temporal (ER.unpack g) := by
  have b : Ev (p.psi x ∈ s.D) := by
    evt [hx, h.charts, h.stage] with hx hc e
    exact e ▸ hc.mem_domain.mp hx
  obtain ⟨g, cv, temp⟩ := h.metric _ b
  exact ⟨g, cv.congr_ev (h.charts.mono fun a => congrArg _ (a.phi_psi x)), temp⟩

theorem ray_mem (t : ℋ ℝ) : Ev (p.ray t ∈ p.domain) := by
  evt [h.stage_ok] with v
  exact ⟨_, v.ray t, rfl⟩

theorem panel : ER.Panel p.par 0 p.L 0 (interior p.domain) := by
  refine ⟨⟨s.par, h.stage.mono (fun he => congrArg Stage.par he)⟩, ?_⟩
  evt [h.charts, h.stage_ok, h.settings] with hc v hs
  exact hs.to_panel_interior v hc le_rfl hs.delay_zero

theorem base (hx : Ev (x ∈ p.domain)) : ordinary.Sym ⊤ p.par.base.data x 1 1 :=
  h.panel.base (h.small hx)

theorem axis (t : ℋ ℝ) : ordinary.Sym c.W p.g (p.ray t) 1 1 := by
  refine .of_one_cost (.of_ev ?_) fun l hl _ => h.ray t l (by exact_mod_cast hl)
  evt [h.sol, h.ray_mem t] with a r
  exact a.reg.g_domain _ r

/-! ### Along the ray -/

include rdy

theorem ray_tape (t : ℋ ℝ) :
    ordinary.Sym 0 (tape (c.arity+1) p.g) (p.ray t) 1 1 :=
  (h.axis t).tape_unit_cost (by budget c [])

theorem germ (t : ℋ ℝ) : Germ p t := by
  have ra := h.ray_mem t
  have b := h.base ra
  obtain ⟨_, cv, g, _⟩ := h.rates
  refine ⟨?_, ⟨_, cv, g⟩, h.slots t, h.metric_safe ra,
    (h.ray_tape t).val, (b.tape_unit_cost (n := c.arity+1) (l := 1) le_top).val, ?_⟩
  · evt [h.sol, h.feed, ra, b.uc (c.arity+1) le_top] with s f ra d
    exact ⟨f.rates, s.ok.pose _ trivial, s.ok.temporal_domain ra,
      (s.reg.g_domain _ ra).lower c.arity_one_W, by simpa using! d⟩
  · exact h.sol.mono fun s => .of_forall fun _ => s.slots _ trivial

theorem slot_low (t : ℋ ℝ) : ordinary.Sym 1 p.slots t 1 1 :=
  follow (h.germ t) (.all le_rfl) (h.ray_tape t) ((h.base (h.ray_mem t)).tape_unit_cost le_top)

def joint (p : Play c) (t : ℝ) := (p.g (p.ray t), p.slots t, p.rates)

theorem track (t : ℋ ℝ) : ordinary.Sym 1 (joint p) t 1 1 := by
  have z := h.slot_low t
  obtain ⟨_, cv, _⟩ := h.rates
  exact (((h.axis t).lower (by budget c [])).comp
    (ray_drift (h.slots t) (.all le_rfl) (by simpa using! z.drift)).fits_inv).prodMk
      (z.prodMk (.const cv.dom))

/-! ### High spatial jets -/

theorem warm (hx : Ev (x ∈ p.domain)) : Warm L.g p x := by
  refine ⟨(h.slot_low _).of_ordinary, ?_, h.slots _,
    h.charts.mono fun a => a.lower (le_trans (by decide) c.two_W), ?_⟩
  · exact Gauge.Dom.of_le ((h.small hx).mono fun b =>
      (norm_le_len _).trans (b.trans (le_abs_self _)))
  · evt [h.sol, hx] with s hx
    exact (s.reg.g_domain _ hx).lower c.two_W

def Test (L : Scale) (p : ℋ (Play c)) (k : ℕ) (x : ℋ (X 4)) : Prop :=
  Ev (p.cusp =ᶠ[𝓝 (p.psi x)] 0) ∨
  k+6 ≤ c.r ∨ L.g.Dom (1 : ℋ ℝ) ‖X.tail (p.psi x) - focus‖

include boost

theorem spatial {k : ℕ} (hx : Ev (x ∈ interior p.domain))
    (kn : k+10 ≤ n) (kd : k < c.r+9000) (test : Test L p k x) :
    First L.g k p.g x 1 1 := by
  have s := h.warm (L := L) (hx.mono fun a => interior_subset a)
  have a : First L.g k p.rupture x 1 1 := by
    apply s.rupture .refl
    rcases test with d | t
    · exact First.zero.congr d
    · have m := h.joint_cusp boost _ kd t
      rw [Nat.cast_succ] at m
      exact first_graph (x := p.psi x) (h.track _).of_ordinary m
  have hd : Dated L.g n p (x 0) (p.snap (x 0)) 1 := by
    obtain ⟨v, b, m⟩ := h.high (x 0)
    exact ⟨v, b, Scale.Bd.zero_iff.mp (m.boost boost)⟩
  have b : First L.g k (p.g - p.rupture) x 1 1 :=
    s.splice hd hx (by exact_mod_cast kn) s.reg a.reg
  simpa using b.add a

include hn

theorem grad (hx : Ev (x ∈ interior p.domain)) :
    L.g.Sym 1 p.g x 1 1 := by
  have first := h.spatial boost hx (k := 0) (by budget c [hn]) (by omega)
    (.inr (.inl (by budget c [])))
  refine (Gauge.Drift.build1 (.of_ev first.reg) ?_).sym ?_
  · intro i; simpa using! (first.pd i).val
  · simpa using! first.value.val

-- Effective wave data furnished by the panel.

theorem effective (hx : Ev (x ∈ p.domain)) :
    L.g.Sym ⊤ p.frozen.data x 1 1 := by
  refine h.panel.freeze ?_ (h.small hx)
  intro y hy
  have yi : Ev (y ∈ interior p.domain) := hy.mono fun b => b.1
  have yd : Ev (y ∈ p.domain) := yi.mono fun b => interior_subset b
  obtain ⟨g, cg, temp⟩ := h.metric_safe yd
  have cv := cg.post ER.continuous_unpack.continuousAt
  refine ⟨h.grad boost hn yi, ?_, (cv.post temp.temporalSize_cont).dom.of_ordinary⟩
  evt [h.sol, yd] with s yd
  exact s.ok.temporal_domain yd

-- The tests persist locally: no radius needed.

omit rdy boost hn in
theorem near_test {k : ℕ} (test : Test L p k x) :
    ∃ U : ℋ (Set (X 4)), Ev (U ∈ 𝓝 x) ∧
      ∀ y : ℋ (X 4), Ev (y ∈ U) → Test L p k y := by
  rcases test with d | low | off
  · refine ⟨{y | p.cusp =ᶠ[𝓝 (p.psi y)] 0}, ?_, fun _ hy => .inl hy⟩
    evt [d, h.charts] with d c
    exact (c.psi_reg x).continuousAt.eventually d.eventuallyEq_nhds
  · exact ⟨_, .all univ_mem, fun _ _ => .inr (.inl low)⟩
  let f : ℋ (X 4 → ℝ) := fun y => ‖X.tail (p.psi y) - focus‖
  change L.g.Dom _ (f x) at off
  have pos : Ev (0 < f x) := (off.ne_of_ne (.all one_ne_zero)).mono
    fun n => lt_of_le_of_ne (norm_nonneg _) n.symm
  refine ⟨{y | f x / 2 ≤ f y}, ?_, fun y hy => .inr (.inr ?_)⟩
  · evt [pos, h.charts] with pos c
    exact (((X.continuous_tail.continuousAt.comp (c.psi_reg x).continuousAt).sub
      continuousAt_const).norm) (le_mem_nhds (half_lt_self pos))
  · change Ev (f x / 2 ≤ f y) at hy
    change L.g.Dom _ (f y)
    dominance only [hy, pos, off]

/-- Interior PDE recovery. -/
theorem recovered (hx : Ev (x ∈ interior p.domain))
    {k : ℕ} (kn : k+20 ≤ n) (kd : k+10 < c.r+9000) (test : Test L p (k+10) x) :
    L.g.Sym k p.g x 1 1 := by
  have xd : Ev (x ∈ p.domain) := hx.mono fun b => interior_subset b
  refine raw (L := 1) (d := p.frozen) (f := p.force)
    (h.warm (L := L) xd).reg (h.metric_safe xd) ?_ (.all le_rfl) ?_ ?_
    ((h.effective boost hn xd).lower le_top) ?_
  · evt [h.sol, hx] with s hx
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact s.wave ((Play.lab_univ _).ge hy)
  · obtain ⟨U, v, b⟩ := h.near_test test
    refine ⟨U ∩ interior p.domain, ?_, 1, 1, fun y hy => ?_⟩
    · evt [v, hx]; exact inter_mem v (isOpen_interior.mem_nhds hx)
    · simpa using (h.spatial boost (hy.mono (·.2)) kn kd (b y (hy.mono (·.1)))).spatial
  · simpa using (h.spatial boost hx kn kd test).spatial
  · obtain ⟨_, _, _, cost, b⟩ := h.inputs
    have bd : L.g.Sym (forceReg c) p.force x 1 1 :=
      (Gauge.Sym.of_cb (b.mono fun a => a.force) x).mono (Scale.Bd.zero_iff.mp (cost.boost boost))
    exact bd.lower (by budget c [kd])

/-! ### Across the rim -/

omit boost hn

structure Extension (p : Play c) : Prop where
  lip : LipDomain p.domain
  ct : ContinuousOn p.g (closure p.domain)
  eq : EqOn p.polish p.g p.domain
  per : Cyl.Periodic p.polish p.L
  reg (x : X 4) (k : ℕ) : CKAt k p.g p.domain x → CAt k p.polish x

theorem extension : Ev (Extension p) := by
  evt [h.charts, h.stage_ok, h.sol, h.period] with hc v s per
  obtain ⟨d, hd, b⟩ := hc.domain_cones ((by decide : (1 : ℕ∞) ≤ 2).trans c.two_W) v
  have cone := (b.mono (min_le_left d 1)).ckCones (lt_min hd one_pos) (min_le_right ..)
  have ct : ContinuousOn p.g p.domain :=
    fun _ hy => (s.reg.g_domain _ hy).continuousAt.continuousWithinAt
  obtain ⟨e, a, r⟩ := p.polish_spec ⟨_, cone⟩
    (fun x => by simpa using hc.domain_shift (x := x) v 1) per.g ct
  exact ⟨cone.lipDomain, by rwa [(hc.domain_closed v).closure_eq], e, a, r⟩

omit h rdy in
theorem Extension.thick {p : Play c} (e : Extension p) :
    p.domain ⊆ closure (interior p.domain) :=
  by rw [e.lip.closure_interior]; exact subset_closure

-- end internal

/-- Extension preserving all available jets where defined. -/
public theorem extension_props :
    Ev (EqOn p.polish p.g p.domain ∧ Cyl.Periodic p.polish p.L ∧
      ∀ x ∈ p.domain, ∀ w : List (Fin 4), CAt w.length p.g x →
        CAt w.length p.polish x → pds w p.polish x = pds w p.g x) := /-impl-/ by
  evt [h.extension] with e
  refine ⟨e.eq, e.per, fun x xd w r l => pds_eq_boundary (e.thick xd) ?_ w l r⟩
  filter_upwards [self_mem_nhdsWithin] with y hy using e.eq hy

include boost hn

/-- High lab-side bounds all the way to the rim. Arbitrarily small
cusp-free neighborhoods qualify; no margin tested. -/
public theorem edge (xd : Ev (x ∈ p.domain)) {k : ℕ}
    (kn : k+21 ≤ n) (kd : k+11 < c.r+9000)
    (test : Ev (p.cusp =ᶠ[𝓝 (p.psi x)] 0) ∨
      k+17 ≤ c.r ∨ L.g.Dom (1 : ℋ ℝ) ‖X.tail (p.psi x) - focus‖) :
    L.g.Sym k p.polish x 1 1 := /-impl-/ by
  obtain ⟨U, env, near⟩ := h.near_test (k := k+11) test
  -- The bound on the (possibly very small) interior intersection
  -- supplies CK regularity, then transfers through the boundary.
  have reg (y : ℋ (X 4)) (hy : Ev (y ∈ interior p.domain ∩ interior U)) :
      L.g.Sym (k+1) p.g y 1 1 := by
    rw [← Nat.cast_add_one]
    exact h.recovered boost hn (hy.mono (·.1)) kn kd
      (near y (hy.mono fun a => interior_subset a.2))
  have e := h.extension
  have m := env.mono mem_interior_iff_mem_nhds.mpr
  have ck := Gauge.uckAt_of_sym (e.mono (·.lip)) (.all isOpen_interior) m
    (e.mono fun e => e.ct.mono inter_subset_left) reg k le_rfl
  refine .of_closure (u := interior p.domain ∩ interior U) ?_ (.of_ev ?_) fun y hy =>
    ((reg y hy).lower le_self_add).congr ?_
  · evt [e, m, xd]
    exact isOpen_interior.closure_inter ⟨e.thick xd, m⟩
  · evt [e, ck]
    exact e.reg x k ck
  · evt [e, hy]
    exact e.eq.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hy.1)

public theorem basic (xd : Ev (x ∈ p.domain)) :
    L.g.Sym ↑(c.r - 50) p.polish x 1 1 := /-impl-/
  h.edge boost hn xd (by budget c [hn]) (by budget c []) (.inr (.inl (by budget c [])))

/-- Slot recovery to high order too. We use the ODE again; its low
ray tapes survive extension and their derivatives now have the needed
bounds. -/
public theorem slot_edge (t : ℋ ℝ) :
    L.g.Sym ↑(97*c.r/100) p.slots t 1 1 := /-impl-/ by
  have g (a : ℋ ℝ) := h.basic boost hn (h.ray_mem a)
  refine (follow_extension (k := ↑(97*c.r/100)) (h.germ t) (.all le_rfl) ?_
    ((g t).tape_unit_cost (by budget c []))
    ((h.base (h.ray_mem t)).of_ordinary.tape_unit_cost le_top)).2.lower le_self_add
  refine Ev.forall_iff.mpr fun a => ?_
  evt [h.ray_mem a, h.extension_props, (h.axis a).uc.ev_nat, (g a).uc.ev_nat] with ra e r l
  funext w
  exact (e.2.2 _ ra w.1 (r.lower (by budget c [w.2])) (l.lower (by budget c [w.2]))).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.PolyWindow
