module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Finish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIStart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIWeigh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Comparison
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sharpness comparison

We work by contradiction to prove the power-law time lower bound in
`Optimality`.

1. Failure would give (along an ultrafilter) bad data tending to empty
   *with* short slabs smooth and uniformly close to empty.
   This uses the smooth topology on compatible data and short-time
   Cauchy stability.
2. `In.start` — normalize the short piece and get raw data for the
   evolution estimate.
3. `StartAPI` — get an evolution and a conditional time estimate.
4. `Out.panel` — convert to a smooth reflecting slab and conserve
   charges across it. This shuts the estimate via `WeighAPI`.
5. Thus we have sufficiently long smooth reflecting slabs,
   uniformly close to empty, which embed in the greatest development.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Porch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions Ultra.NearJet.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter Ultra
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise

/-!
## Part 1: Local comparison with the empty solution

Tools for the exponent optimality comparison. We work by contradiction
with families along an ultrafilter. These are the coordinate conditions,
near a pose in a chart or through a time interval.

* `Panel`: metric representative near the empty one to some derivative
  order, pointwise through an interval; smooth reflecting vacuum equations,
  with margin. Automatically a `Good` wall representative with threaded
  coordinates (time coordinate is temporal and time direction timelike).
* For such a panel on [0,500], `normalize` upgrades the wall condition:
  after a short transition the induced metric **equals** the cylinder
  metric. We change the radial coordinate in a controlled way,
  keeping the initial data. This will let us set up CEFE data with exact
  tangential connection at the wall.
* `weld_panel` joins two such panels (with a weaker, finite-order smallness
  condition) given equality on the vacuum side in the overlap.
-/

def physical (a : Rep) (p : V 4) : Mat 4 4 := (defZ p ^ 2)⁻¹ • a p

abbrev frame (q : cyl) := jac cyl (flat 4) cylMap q

/-- Pointwise field equations in chart gauge. Halo but no equation across the wall. -/
structure Laws (a : Rep) (p : V 4) : Prop where
  reg : ∀ᶠ r in 𝓝 p, ContDiffAt ℝ ∞ a r ∧ (a r).IsSymm
  wall : ∀ q, cylMap q = p →
    ∃ c : ℝ, 0 < c ∧ pull (a p) (frame q) = c • cylMetric q
  vac : 0 < defZ p → Coord.ricci (physical a) p = (-3 : ℝ) • physical a p

structure PatchAt (a : Rep) (p : V 4) : Prop where
  mem : p ∈ tube
  near : ∀ᶠ r in 𝓝[tube] p, Laws a r

section
variable {a b : Rep} {p : V 4}

lemma Laws.cd (h : Laws a p) : ContDiffAt ℝ ∞ a p := h.reg.self_of_nhds.1

lemma Laws.symm (h : Laws a p) : (a p).IsSymm := h.reg.self_of_nhds.2

lemma PatchAt.laws (h : PatchAt a p) : Laws a p := h.near.self_of_nhdsWithin h.mem

lemma cdZ (k : ℕ∞ω) : ContDiff ℝ k defZ :=
  (cd_iff_contDiff (flat 4) line).mp (cd_defZ _)

lemma tube_nhds (hp : 0 < defZ p) : tube ∈ 𝓝 p :=
  mem_interior_iff_mem_nhds.mp (mem_interior_tube.mpr (defZ_pos.mp hp))

lemma phys_out (a : Rep) (hp : 0 < defZ p) :
    physical a =ᶠ[𝓝 p] a.wall.g.mat := by
  filter_upwards [(cdZ 0).continuous.continuousAt.eventually (lt_mem_nhds hp)] with r hr
  change _ = (if 0 < defZ r then _ else (1 : ℝ)) • _
  rw [ite_eq_left hr]; rfl

lemma laws_shield (h : Laws a p) (pt : p ∈ tube)
    (reg : ∀ᶠ r in 𝓝 p, ContDiffAt ℝ ∞ b r ∧ (b r).IsSymm)
    (e : b =ᶠ[𝓝[tube] p] a) : Laws b p := by
  refine ⟨reg, ?_, fun hp => ?_⟩
  · rw [e.self_of_nhdsWithin pt]; exact h.wall
  · rw [nhdsWithin_eq_nhds.mpr (tube_nhds hp)] at e
    have eq : physical b =ᶠ[𝓝 p] physical a := e.mono fun _ ee => by
      unfold physical; rw [ee]
    rw [Coord.ricci_congr eq, eq.self_of_nhds, h.vac hp]

lemma Laws.congr (h : Laws a p) (pt : p ∈ tube) (e : b =ᶠ[𝓝 p] a) : Laws b p := by
  refine laws_shield h pt ?_ (e.filter_mono nhdsWithin_le_nhds)
  filter_upwards [e.eventuallyEq_nhds, h.reg] with r er hr
  exact ⟨hr.1.congr_of_eventuallyEq er, er.self_of_nhds.symm ▸ hr.2⟩

lemma PatchAt.congr (h : PatchAt a p) (e : b =ᶠ[𝓝 p] a) : PatchAt b p := by
  refine ⟨h.mem, ?_⟩
  filter_upwards [e.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds, h.near,
    self_mem_nhdsWithin] with r er hr pt using hr.congr pt er

lemma patch_wall {D : Set (V 4)} (h : a.wall.Good ∞ D) (hp : p ∈ D) : PatchAt a p := by
  have op := (a.open_iff).mp h.isOpen
  obtain ⟨O, sub, hr⟩ := h.regularNear
  refine ⟨op.subset hp, ?_⟩
  filter_upwards [op.mem _ hp] with r hd
  refine ⟨?_, ?_, fun z => ?_⟩
  · filter_upwards [hr.isOpen.eventually_mem (sub hd)] with v hv
    exact ⟨(Lor.regular_flat.mp hr).2.2.contDiffAt (hr.isOpen.mem_nhds hv),
      (hr.good _ hv).isSymm⟩
  · rintro q rfl; exact (a.isParam h.toDirichlet).conformal q hd
  · rw [Coord.ricci_congr (phys_out a z), (phys_out a z).self_of_nhds, ← Mfd.ricci_flat]
    exact h.einstein.ricci r (h.interior_iff.mpr ⟨hd, z⟩)

/-- Strict gauge conditions. -/
structure Tight (g : Mat 4 4) : Prop where
  sliced : Sliced g
  time : (Cone.ofSlice g).time (tx 1 0)

lemma Tight.bg (p : V 4) : Tight (bg p) := ⟨sliced_bg p, time_bg p⟩

lemma Tight.thread {D : Set (V 4)} (h : ∀ p ∈ D, Tight (a p)) : a.Thread D := by
  refine ⟨fun t x hx => ?_, fun p hp => (h p hp).time⟩
  rw [first_tx]; exact (h _ hx).sliced.sliceMetric_posDef

lemma Tight.eventually {X : Type*} {l : Filter X} {f : X → Mat 4 4} {g : Mat 4 4}
    (h : Tight g) (c : Tendsto f l (𝓝 g)) (s : ∀ᶠ x in l, (f x).IsSymm) :
    ∀ᶠ x in l, Tight (f x) := by
  filter_upwards [c.eventually_sliced h.sliced s,
    (c.bil tendsto_const_nhds tendsto_const_nhds).eventually (gt_mem_nhds h.time.1)]
    with x hs ht using ⟨hs, ht, h.time.2⟩

def zone (a : Rep) : Set (V 4) := {p | PatchAt a p ∧ Tight (a p)}

lemma zone_halo (h : p ∈ zone a) :
    ∀ᶠ r in 𝓝 p, ContDiffAt ℝ ∞ a r ∧ Tight (a r) := by
  have ht := h.2.eventually h.1.laws.cd.continuousAt (h.1.laws.reg.mono fun _ hr => hr.2)
  filter_upwards [h.1.laws.reg, ht] with r hr h using ⟨hr.1, h⟩

lemma zone_good (a : Rep) : a.wall.Good ∞ (zone a) := by
  have op : RelOpen (zone a) tube := by
    refine ⟨fun _ h => h.1.mem, fun p h => ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr h.1.near,
      (zone_halo h).filter_mono nhdsWithin_le_nhds] with r hr ha ht using ⟨⟨hr, ha⟩, ht.2⟩
  let O := interior {p | ContDiffAt ℝ ∞ a p ∧ Tight (a p)}
  have hb : a.wall.Basic ∞ (zone a) :=
    a.basic (by decide) le_rfl op
      ⟨O, (fun _ h => mem_interior_iff_mem_nhds.mpr (zone_halo h)),
        a.regular_of_sliced isOpen_interior
          (fun _ hr => (interior_subset hr).1.contDiffWithinAt)
          (fun _ hr => (interior_subset hr).2.sliced)⟩
  refine a.good ⟨a.dirichlet hb (fun q h => h.1.laws.wall q rfl), hb.phys, fun p hp => ?_⟩
  have z := hb.pos hp
  rw [Mfd.ricci_flat, ← Coord.ricci_congr (phys_out a z), ← (phys_out a z).self_of_nhds]
  exact (interior_subset hp).1.laws.vac z

lemma zone_thread (a : Rep) : a.Thread (zone a) := Tight.thread fun _ h => h.2

end

/-! ### Convergence on closed or open slabs -/

/-- Infinitesimal perturbation; laws hold in a halo. -/
structure Calm (n : ℕ) (a : Hy Rep) (p : Hy (V 4)) : Prop where
  patch : Ev (PatchAt a p)
  tiny : Near (𝓝 0) (jnorm n (a - bg) p)

def Panel (n : ℕ) (I : Hy (Set ℝ)) (a : Hy Rep) : Prop :=
  ∀ p : Hy (V 4), Ev (p ∈ tube) → Ev (p 0 ∈ I) → Calm n a p

section
open Ultra.Extensions
variable {a b : Hy Rep} {p : Hy (V 4)} {n m : ℕ} {I : Hy (Set ℝ)}

lemma Calm.laws (h : Calm n a p) : Ev (Laws a p) := h.patch.mono fun hr => hr.laws

lemma Calm.cd (h : Calm n a p) : Ev (ContDiffAt ℝ ∞ a p) := h.laws.mono fun hr => hr.cd

lemma finite_order {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma Calm.jet (h : Calm n a p) {p₀ : V 4} (hp : Near (𝓝 p₀) p) :
    NearJet n a bg p p₀ :=
  .of_jnorm_sub hp (h.cd.mono fun hr => hr.of_le finite_order) (contDiff_bg _).contDiffAt h.tiny

lemma small {x y : Hy ℝ} (h : Near (𝓝 0) y) (he : Ev (0 ≤ x ∧ x ≤ y)) : Near (𝓝 0) x :=
  squeeze_zero' (he.mono And.left) (he.mono And.right) h

lemma small_norm {X : Type*} [SeminormedAddGroup X] {x : Hy X} {y : Hy ℝ}
    (h : Near (𝓝 0) y) (he : Ev (‖x‖ ≤ y)) : Near (𝓝 0) x :=
  squeeze_zero_norm' he h

lemma Calm.lower (h : Calm n a p) (hm : m ≤ n) : Calm m a p :=
  ⟨h.patch, small h.tiny (.of_forall ⟨jnorm_nonneg .., jnorm_mono hm⟩)⟩

lemma Panel.lower (h : Panel n I a) (hm : m ≤ n) : Panel m I a :=
  fun p hp ht => (h p hp ht).lower hm

lemma Calm.congr (h : Calm n a p) (e : Ev (b =ᶠ[𝓝 p] a)) : Calm n b p := by
  refine ⟨?_, h.tiny.congr ?_⟩
  · filter_upwards [h.patch, e] with i hp he using hp.congr he
  · exact e.mono fun he => jnorm_congr (he.symm.sub (EventuallyEq.refl _ _))

lemma close_sp (hp : Ev (p ∈ tube)) : ∃ x ∈ disk, Near (𝓝 x) (sp p) :=
  isCompact_disk.exists_near hp

lemma close_pose {S : Set ℝ} (h : IsCompact S) (hp : Ev (p ∈ tube)) (ht : Ev (p 0 ∈ S)) :
    ∃ q ∈ tube, Near (𝓝 q) p := by
  obtain ⟨x, hx, xn⟩ := close_sp hp
  obtain ⟨t, -, tn⟩ := h.exists_near ht
  exact ⟨tx t x, tx_mem_tube.mpr hx, ((tn.prodMk xn).map ((continuous_fst.tx
    continuous_snd).tendsto _)).congr (.of_forall (tx_sp p))⟩

lemma Calm.tight (h : Calm n a p) : Ev (Tight (a p)) := by
  obtain ⟨x, -, xn⟩ := close_sp (h.patch.mono (·.mem))
  have c : Continuous (bg ∘ tx 0) :=
    (contDiff_bg 0).continuous.comp (continuous_const.tx continuous_id')
  have bg_n : Near (𝓝 (bg (tx 0 x))) (bg p) :=
    (xn.map (c.tendsto _)).congr (.of_forall rfl)
  have d : Near (𝓝 0) (a p - bg p) := small_norm h.tiny (.of_forall (norm_le_jnorm n (a - bg) p))
  have g : Near (𝓝 (0 + bg (tx 0 x))) (a p) :=
    (d.add bg_n).congr (.of_forall (sub_add_cancel ..))
  rw [zero_add] at g
  exact (Tight.bg _).eventually g (h.laws.mono (·.symm))

lemma patch_at_interior
    (laws : ∀ r : Hy (V 4), Ev (r ∈ tube) → Ev (r 0 ∈ I) → Ev (Laws a r))
    (hp : Ev (p ∈ tube)) (ht : Ev (I ∈ 𝓝 (p 0))) :
    Ev (PatchAt a p) := by
  have hall : Ev (∀ r : V 4, r ∈ tube → r 0 ∈ I → Laws a r) := by
    refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ev_imp.mpr (laws r hr)
  filter_upwards [hall, hp, ht] with i h hp ht
  refine ⟨hp, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((continuous_apply 0).tendsto p ht)] with r hr ht using h r hr ht

lemma Panel.zone_mem (h : Panel n I a) :
    Ev (∀ r ∈ tube, r 0 ∈ I → r ∈ zone a) :=
  ev_forall.mpr fun r => ev_imp.mpr fun hr => ev_imp.mpr fun ht =>
    ((h r hr ht).patch.and (h r hr ht).tight)

lemma agree_data [SurfaceAPI] {a b : Rep}
    (e : ∀ p : V 4, p 0 = 0 → a =ᶠ[𝓝 p] b) :
    a.data = b.data := by
  have w (x : V 3) : a.wall.g.cone =ᶠ[𝓝 (tx 0 x)] b.wall.g.cone := by
    filter_upwards [e _ (tx_zero ..)] with p hp
    change (Cone.ofSlice (a p)).scale _ = (Cone.ofSlice (b p)).scale _
    rw [hp]
    rfl
  exact IData.ext
    (congrArg (interior disk).indicator (funext fun x => Lor.first_congr (w x) .rfl))
    (congrArg (interior disk).indicator (funext fun x => Lor.dataK_congr (w x) .rfl))

def exactBoundary (a : Rep) (p : V 4) : Prop :=
  ∀ q, cylMap q = p → pull (a p) (frame q) = cylMetric q

end

/-! ### Normalization

Require exact cylinder metric at the wall, but leave everything unchanged
near the bottom. A radial adjustment suffices. We first describe it for
individual worlds.
-/

namespace Normalize

def lift (w : V 4 × Mat 4 4) : ℝ :=
  Real.smoothTransition (40 * w.1 0 - 1) * (1 - Real.sqrt (-w.2 0 0))

def path (w : V 4 × Mat 4 4) : V 4 :=
  tx (w.1 0) ((1 + defZ w.1 * lift w) • sp w.1)

def slope (w : V 4 × Mat 4 4) : ℝ :=
  1 - ((1 - defZ w.1) * (1 + defZ (path w))) *
    (lift w * (1 + defZ w.1 * lift w * 2⁻¹))

def φ (a : Rep) (p : V 4) := path (p, a p)
def rate (a : Rep) (p : V 4) := slope (p, a p)

def adjust (a : Rep) : Rep :=
  fun p => (rate a p ^ 2)⁻¹ • Coord.pullback (φ a) a p

section
variable {a : Rep} {p : V 4}

lemma if_idle (h : lift (p, a p) = 0) : φ a p = p ∧ rate a p = 1 := by
  simp only [φ, rate, slope, path, h, mul_zero, add_zero, one_smul, tx_sp, zero_mul, sub_zero,
    and_self]

lemma ratio {z z' r L : ℝ}
    (h : (1 + z) * (1 + r) = 2) (h' : (1 + z') * (1 + (1 + z * L) ^ 2 * r) = 2) :
    z' = z * (1 - ((1 - z) * (1 + z')) * (L * (1 + z * L * 2⁻¹))) := by
  linear_combination (1 + z) / 2 * h' - ((1 + z') * (1 / 2 + z * L * (1 + z * L / 2))) * h

lemma face (p : V 4) : (1 + defZ p) * (1 + sp p ⬝ᵥ sp p) = 2 := by
  rw [defZ, add_sub_cancel, sph.factor_mul]

lemma factor : defZ (φ a p) = defZ p * rate a p := by
  apply ratio (face p)
  have e := face (φ a p)
  simpa only [φ, path, sp_tx, dotProduct_smul, smul_dotProduct, smul_eq_mul, sq, mul_assoc]
    using e

lemma physical_adjust (a : Rep) :
    physical (adjust a) = Coord.pullback (φ a) (physical a) := by
  funext p
  simp only [Coord.pullback, physical, adjust, factor, mul_pow, mul_inv, mul_smul, smul_pull]

lemma bottom (ht : p 0 = 0) : adjust a =ᶠ[𝓝 p] a := by
  have ev : ∀ᶠ r in 𝓝 p, φ a r = r ∧ rate a r = 1 := by
    have g : p 0 < 1 / 40 := ht ▸ (by norm_num)
    filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds g)] with r hr
    apply if_idle
    simp only [lift]
    rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    change r 0 < _ at hr
    linarith only [hr]
  have e := Coord.pullback_congr (show φ a =ᶠ[𝓝 p] id from ev.mono fun _ h => h.1) a
  rw [Coord.pullback_id] at e
  filter_upwards [e, ev] with r er hr
  rw [adjust, hr.2, one_pow, inv_one, one_smul, er]

lemma edge (hp : defZ p = 0) : φ a p = p := by
  simp only [φ, path, hp, zero_mul, add_zero, one_smul, tx_sp]

lemma edge_rate (hp : defZ p = 0) (ht : 1 / 10 < p 0) :
    rate a p = Real.sqrt (-a p 0 0) := by
  have ep : path (p, a p) = p := edge hp
  simp only [rate, slope, ep, hp, lift]
  rw [Real.smoothTransition.one_of_one_le (by linarith only [ht])]
  ring

lemma smooth {w : V 4 × Mat 4 4} (hw : Tight w.2) :
    ContDiffAt ℝ ∞ path w ∧ ContDiffAt ℝ ∞ slope w := by
  have t : ContDiffAt ℝ ∞ (fun v => v.1 0) w :=
    (contDiff_apply ℝ ℝ 0).contDiffAt.comp w contDiffAt_fst
  have z := (cdZ ∞).contDiffAt.comp w contDiffAt_fst
  have l : ContDiffAt ℝ ∞ lift w := by
    refine (Real.smoothTransition.contDiff.contDiffAt.comp w
      ((contDiffAt_const.mul t).sub contDiffAt_const)).mul (contDiffAt_const.sub
        ((contDiffAt_snd.matrix_elem 0 0).neg.sqrt ?_))
    have h := hw.time.1
    rw [tx_single_zero, bil_single] at h
    exact neg_ne_zero.mpr h.ne
  have c : ContDiffAt ℝ ∞ path w :=
    t.tx ((contDiffAt_const.add (z.mul l)).smul (contDiff_sp.contDiffAt.comp w contDiffAt_fst))
  exact ⟨c, contDiffAt_const.sub (((contDiffAt_const.sub z).mul
    (contDiffAt_const.add ((cdZ ∞).contDiffAt.comp w c))).mul
      (l.mul (contDiffAt_const.add ((z.mul l).mul contDiffAt_const))))⟩

lemma cd (c : ContDiffAt ℝ ∞ a p) (t : Tight (a p)) :
    ContDiffAt ℝ ∞ (φ a) p ∧ ContDiffAt ℝ ∞ (rate a) p :=
  let s := smooth (w := (p, a p)) t
  ⟨s.1.comp p (contDiffAt_id.prodMk c), s.2.comp p (contDiffAt_id.prodMk c)⟩

structure Fit (a : Rep) (p : V 4) : Prop where
  here : p ∈ zone a
  there : φ a p ∈ zone a
  pos : 0 < rate a p
  det : (jacmat (φ a) p).det ≠ 0

lemma Fit.cdφ (h : Fit a p) : ContDiffAt ℝ ∞ (φ a) p :=
  (cd h.here.1.laws.cd h.here.2).1

lemma Fit.reg (h : Fit a p) :
    ∀ᶠ r in 𝓝 p, ContDiffAt ℝ ∞ (adjust a) r ∧ (adjust a r).IsSymm := by
  have c := (cd h.here.1.laws.cd h.here.2).2
  filter_upwards [zone_halo h.here, h.cdφ.continuousAt.eventually h.there.1.laws.reg,
    c.continuousAt.eventually_ne h.pos.ne'] with r here there pos
  obtain ⟨f, s⟩ := cd here.1 here.2
  exact ⟨((s.pow 2).inv (pow_ne_zero _ pos)).smul
    (Coord.contDiffAt_pullback there.1 (f.of_le (by simp))),
      (there.2.pull _).smul _⟩

lemma Fit.frame_eq (h : Fit a p) {q : cyl} (e : cylMap q = p) :
    jacmat (φ a) p * frame q = frame q := by
  subst p
  rw [jacmat_eq_jac, frame, ← jac_comp q (cdAt_flat_iff.mpr (h.cdφ.of_le (by decide)))
    (cd_cylMap q), show φ a ∘ cylMap = cylMap from funext fun y => edge (defZ_cylMap y)]

lemma Fit.pull (h : Fit a p) {q : cyl} (e : cylMap q = p) :
    SmoothBranching.pull (adjust a p) (frame q) = (rate a p ^ 2)⁻¹ • SmoothBranching.pull (a p) (frame q) := by
  rw [adjust, smul_pull, Coord.pullback, ← pull_mul, h.frame_eq e,
    edge (e ▸ defZ_cylMap q)]

lemma Fit.exact (h : Fit a p) (ht : 1 / 10 < p 0) : exactBoundary (adjust a) p := by
  intro q e
  obtain ⟨c, hc, m⟩ := h.here.1.laws.wall q e
  have k : a p 0 0 = -c := by
    rw [← bil_single (a p), ← tx_single_zero, ← jac_cylMap_time q, ← bil_pull]
    rw [show jac _ _ _ _ = frame q from rfl, m, smul_bil, bil_single,
      cylMetric_zero_zero, mul_neg_one]
  rw [h.pull e, edge_rate (e ▸ defZ_cylMap q) ht, k, neg_neg, Real.sq_sqrt hc.le, m,
    inv_smul_smul₀ hc.ne']

lemma phys_metric (h : p ∈ zone a) (hp : 0 < defZ p) :
    Coord.IsMetricAt 2 (physical a) p := by
  have hz := inv_ne_zero (pow_ne_zero 2 hp.ne')
  refine ⟨((((cdZ _).contDiffAt.pow 2).inv (pow_ne_zero 2 hp.ne')).smul
    (h.1.laws.cd.of_le (by decide))), h.1.laws.reg.mono (fun _ hr => hr.2.smul _), ?_⟩
  rw [physical, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hz) h.2.sliced.det_ne

lemma Fit.laws [CurvatureAPI] (h : Fit a p) : Laws (adjust a) p := by
  refine ⟨h.reg, fun q e => ?_, fun hp => ?_⟩
  · obtain ⟨c, hc, m⟩ := h.here.1.laws.wall q e
    refine ⟨_, mul_pos (inv_pos.mpr (sq_pos_of_pos h.pos)) hc, ?_⟩
    rw [h.pull e, m, mul_smul]
  · have hp' : 0 < defZ (φ a p) := factor.symm ▸ mul_pos hp h.pos
    rw [physical_adjust, (phys_metric h.there hp').ricci_pullback
        (h.cdφ.of_le (by decide)) h.det]
    simp only [Coord.pullback, h.there.1.laws.vac hp', smul_pull]

lemma idle_bg (p : V 4) : φ bg p = p ∧ rate bg p = 1 := by
  apply if_idle
  simp [lift, bg]

end

/-! Perturbation through a compact slab. -/

abbrev batch := Icc (0 : ℝ) 500

variable {a : Hy Rep} {p : Hy (V 4)} {p₀ : V 4} {n : ℕ}

lemma jets (h : Calm n a p) (near : Near (𝓝 p₀) p) :
    NearJet n (φ a) id p p₀ ∧ NearJet n (rate a) (fun _ => 1) p p₀ := by
  obtain ⟨f, s⟩ := smooth (w := (p₀, bg p₀)) (Tight.bg _)
  have c := (NearJet.id near).prodMk (h.jet near)
  exact ⟨(c.post (f.of_le finite_order)).congr (.of_forall .rfl)
    (.of_forall fun r => (idle_bg r).1), (c.post (s.of_le finite_order)).congr
      (.of_forall .rfl) (.of_forall fun r => (idle_bg r).2)⟩

lemma jac_jet (f : NearJet (n + 1) (φ a) id p p₀) :
    NearJet n (jacmat (φ a)) (jacmat id) p p₀ := by
  have e (g : V 4 → V 4) (r : V 4) :
      (matCL 4 4).symm (fderiv ℝ g r) = jacmat g r := by rw [jacmat_eq_jac, jac_flat]
  exact ((f.fderiv_right le_rfl).post (matCL 4 4).symm.contDiff.contDiffAt).congr
    (.of_forall (.of_forall (e _))) (.of_forall (e _))

lemma pull_cd {k : ℕ∞ω} (p : Mat 4 4 × Mat 4 4) :
    ContDiffAt ℝ k (fun w => pull w.1 w.2) p :=
  (contDiffAt_snd.matrix_transpose.matrix_mul contDiffAt_fst).matrix_mul contDiffAt_snd

lemma adjust_pose (h : Panel (n + 1) batch a)
    (hp : Ev (p ∈ tube)) (ht : Ev (p 0 ∈ batch)) :
    Ev (Fit a p) ∧ Near (𝓝 0) (jnorm n (adjust a - bg) p) := by
  obtain ⟨r, -, near⟩ := close_pose isCompact_Icc hp ht
  have c := h p hp ht
  obtain ⟨f, s⟩ := jets c near
  have j := jac_jet f
  have pos : Ev (0 < rate a p) := s.near.tendsto.eventually (lt_mem_nhds zero_lt_one)
  have there : Calm (n + 1) a (φ a p) := by
    refine h (φ a p) ?_ ht
    filter_upwards [pos, hp] with i hs hp
    rw [← defZ_nonneg, factor]
    exact mul_nonneg (defZ_nonneg.mpr hp) hs.le
  constructor
  · have det := j.near.tendsto.matrix_det.eventually_ne
      (by rw [jacmat_id, Matrix.det_one]; exact one_ne_zero)
    filter_upwards [c.patch, c.tight, there.patch, there.tight, pos, det] with i x y z w u v
      using ⟨⟨x, y⟩, ⟨z, w⟩, u, v⟩
  · have g : NearJet n (Coord.pullback (φ a) a) (Coord.pullback id bg) p r :=
      (((f.andThen (there.jet f.near)).of_le (Nat.le_succ n)).prodMk j).post (pull_cd _)
    rw [Coord.pullback_id] at g
    refine ((((s.of_le (Nat.le_succ n)).pow 2).inv ?_).smul g |>.congr
      (.of_forall .rfl) ?_).jnorm_sub
    · simp
    · simp

end Normalize
open Normalize (batch)

abbrev stage := Ico (0 : ℝ) 500
abbrev bright := Ioo (1 / 10 : ℝ) 500

lemma bright_stage : bright ⊆ stage :=
  fun _ h => ⟨(by norm_num : (0 : ℝ) ≤ 1 / 10).trans h.1.le, h.2⟩

lemma stage_batch : stage ⊆ batch := Ico_subset_Icc_self

structure Bright (a : Hy Rep) : Prop where
  panel (n : ℕ) : Panel n stage a
  wall : Ev (∀ p ∈ tube, p 0 ∈ bright → exactBoundary a p)

open Normalize in
lemma normalize [CurvatureAPI] [SurfaceAPI] {a : Hy Rep}
    (h : ∀ n, Panel n batch a) :
    ∃ b : Hy Rep, Bright b ∧ Ev (b.data = a.data) := by
  refine ⟨adjust a, ⟨?_, ?_⟩, .of_forall (agree_data (fun _ => bottom))⟩
  · intro n p hp ht
    have hb := ht.mono fun ht => stage_batch ht
    refine ⟨?_, (adjust_pose (h (n + 1)) hp hb).2⟩
    by_cases e : Ev (p 0 = 0)
    · filter_upwards [e, (h 0 p hp hb).patch] with i e c using c.congr (bottom e)
    · refine patch_at_interior (I := batch)
        (fun _ hp ht => (adjust_pose (h (0 + 1)) hp ht).1.mono Fit.laws) hp ?_
      filter_upwards [ht, ev_not.mpr e] with i ht ne
      exact Icc_mem_nhds (ht.1.lt_of_ne (Ne.symm ne)) ht.2
  · refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun ht => ?_
    filter_upwards [(adjust_pose (h (0 + 1)) hp
      (ht.mono fun h => stage_batch (bright_stage h))).1, ht]
      with i g ht using g.exact ht.1

/-! ### Joining through an overlap -/

def rise (p : V 4) := Real.smoothTransition (2 * p 0 - 3)

def weld (a b : Rep) : Rep := fun p => a p + rise p • (b p - a p)

lemma rise_cd : ContDiff ℝ ∞ rise :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 0)).sub contDiff_const)

lemma weld_before {a b : Rep} {p : V 4} (ht : p 0 ≤ 1) : weld a b =ᶠ[𝓝 p] a := by
  have hp := gt_mem_nhds (ht.trans_lt (by norm_num : (1 : ℝ) < 3 / 2))
  filter_upwards [(continuous_apply 0).tendsto p hp] with r hr
  change r 0 < _ at hr
  rw [weld, rise, Real.smoothTransition.zero_of_nonpos (by linarith only [hr]), zero_smul,
    add_zero]

lemma weld_after {a b : Rep} {p : V 4} (ht : 3 ≤ p 0) : weld a b =ᶠ[𝓝 p] b := by
  have hp := lt_mem_nhds ((by norm_num : (2 : ℝ) < 3).trans_le ht)
  filter_upwards [(continuous_apply 0).tendsto p hp] with r hr
  change 2 < r 0 at hr
  rw [weld, rise, Real.smoothTransition.one_of_one_le (by linarith only [hr]), one_smul,
    add_sub_cancel]

lemma weld_data [SurfaceAPI] (a b : Rep) : (weld a b).data = a.data :=
  agree_data fun _ ht => weld_before (ht ▸ zero_le_one)

lemma PatchAt.weld {a b : Rep} {p : V 4} (ha : PatchAt a p) (hb : PatchAt b p)
    (e : b =ᶠ[𝓝[tube] p] a) : PatchAt (Porch.weld a b) p := by
  have e' : Porch.weld a b =ᶠ[𝓝[tube] p] a :=
    e.mono fun r he => by rw [Porch.weld, he, sub_self, smul_zero, add_zero]
  refine ⟨ha.mem, ?_⟩
  filter_upwards [ha.near, hb.near, eventually_eventually_nhdsWithin.mpr e',
    self_mem_nhdsWithin] with r a b e h
  apply laws_shield a h _ e
  filter_upwards [a.reg, b.reg] with x a b
  exact ⟨a.1.add (rise_cd.contDiffAt.smul (b.1.sub a.1)), a.2.add ((b.2.sub a.2).smul _)⟩

lemma weld_calm {n : ℕ} {a b : Hy Rep} {p : Hy (V 4)} {p₀ : V 4} (hp : Near (𝓝 p₀) p)
    (ha : Calm n a p) (hb : Calm n b p) (e : Ev (b =ᶠ[𝓝[tube] p] a)) :
    Calm n (weld a b) p := by
  constructor
  · filter_upwards [ha.patch, hb.patch, e] with _ a b e using a.weld b e
  · have c := ha.jet hp
    have h : NearJet n rise rise p p₀ :=
      (rise_cd.contDiffAt.of_le finite_order).nearJet hp
    refine ((c.add (h.smul ((hb.jet hp).sub c))).congr (.of_forall .rfl) ?_).jnorm_sub
    exact .of_forall fun _ => by simp only [sub_self, smul_zero, add_zero]

lemma weld_panel {n : ℕ} {a b : Hy Rep} {T : Hy ℝ} (ha : Panel n stage a)
    (hb : Panel n (Ioo 1 T) b) (e : Ev (∀ p ∈ tube, p 0 ∈ Ioo 1 3 → b p = a p)) :
    Panel n (Ico 0 T) (weld a b) := by
  intro p hp ht
  by_cases early : Ev (p 0 ≤ 1)
  · refine (ha p hp ?_).congr (early.mono weld_before)
    filter_upwards [ht, early] with _ h k using ⟨h.1, k.trans_lt (by norm_num)⟩
  have one : Ev (1 < p 0) := (ev_not.mpr early).mono lt_of_not_ge
  have c := hb p hp ((one.and ht).mono fun h => ⟨h.1, h.2.2⟩)
  by_cases late : Ev (3 ≤ p 0)
  · exact c.congr (late.mono weld_after)
  have in_three : Ev (p 0 ∈ Ioo 1 3) := one.and ((ev_not.mpr late).mono lt_of_not_ge)
  obtain ⟨_, -, near⟩ := close_pose isCompact_Icc hp (in_three.mono fun h => Ioo_subset_Icc_self h)
  refine weld_calm near (ha p hp ?_) c ?_
  · filter_upwards [ht, in_three] with _ h k using ⟨h.1, k.2.trans (by norm_num)⟩
  · filter_upwards [in_three, e] with _ k e
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_apply 0).tendsto p (isOpen_Ioo.mem_nhds k))] with r hr ht using e r hr ht

/-!
## Part 2: Passing to raw variables

Interior, wall and quantitative calculus for changing between chart
metrics on the closed tube and Cartan fields in frames on the hemisphere.

* `window`: metric in disk coordinates, from a raw field.
* `In.start`: from a smooth near-empty chart metric on a fixed slab,
  normalized at the wall by exact tangential equality,
  construct a smooth near-empty raw field on a slightly smaller slab.
  Its metric is the original one.
* `Out.panel`: from a smooth near-empty raw solution (on possibly long
  time slabs), the metric has all required properties. This direction
  uses only finite-order smallness. `Out.Fine.interior` also recovers
  the Weyl formula needed for calibration of the energy.

The lift here need work only above the bottom, not through the
initial surface. We will use the incoming/outgoing maps to extend
a given short-time solution, then glue.
-/

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open Action CEFE Soft.Geo

abbrev ball := Skin.disk

def pullG (g : Reel) : V 4 → Raw := Adapter.rawPull ball.showP g

def window (g : Reel) : Rep := fun x => (pullG g x).metric

lemma extend {K : Set ESU} (hk : IsCompact K) {g : Reel}
    (h : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, CmAt ESU ∞ g q) :
    ∃ u : Reel, Cm ESU ∞ u ∧ ∀ p ∈ K, u =ᶠ[𝓝 p] g := by
  have i : Topology.IsInducing ESU.incl := .prodMap .id .subtypeVal
  obtain ⟨S, ho, e⟩ := i.isOpen_iff.mp (isOpen_interior (s := {q | CmAt ESU ∞ g q}))
  obtain ⟨f, hf, cf, rf⟩ := ho.exists_contDiff_support_eq (n := ⊤)
  let s := f ∘ ESU.incl
  have iff (p : ESU) : s p ≠ 0 ↔ p ∈ interior {q | CmAt ESU ∞ g q} := by
    rw [← e, ← hf]; rfl
  have cs : Cm ESU ∞ s := fun p => (ESU.cm_incl p).postcomp cf.contDiffAt
  obtain ⟨d, pos, bound⟩ := hk.exists_forall_le' cs.continuous.continuousOn (a := 0)
    (fun p hp => ((rf (mem_range_self _)).1).lt_of_ne
      (Ne.symm ((iff p).mpr (mem_interior_iff_mem_nhds.mpr (h p hp)))))
  let r (t : ℝ) := 3 / d * t - 1
  have c : ContDiff ℝ ∞ r := (contDiff_const.mul contDiff_id).sub contDiff_const
  have k (p : ESU) := (c.continuous.comp cs.continuous).tendsto p
  refine ⟨fun p => Real.smoothTransition (r (s p)) • g p, fun p => ?_, fun p hp => ?_⟩
  · by_cases z : s p = 0
    · refine (cmAt_const (y := (0 : Raw))).congr_of_eventuallyEq ?_
      have n : r (s p) < 0 := by simp [z, r]
      filter_upwards [(k p).eventually (gt_mem_nhds n)] with q hq
      rw [Real.smoothTransition.zero_of_nonpos (show r (s q) ≤ 0 from le_of_lt hq), zero_smul]
    · exact ((cs p).postcomp (Real.smoothTransition.contDiff.comp c).contDiffAt).smul
        (interior_subset ((iff p).mp z))
  · have n : 1 < r (s p) := by
      have h := mul_le_mul_of_nonneg_left (bound p hp) (by positivity : 0 ≤ 3 / d)
      rw [div_mul_cancel₀ _ pos.ne'] at h
      dsimp [r]
      linarith only [h]
    filter_upwards [(k p).eventually (lt_mem_nhds n)] with q hq
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ r (s q) from le_of_lt hq), one_smul]

lemma compact {I : Set ℝ} (h : IsCompact I) : IsCompact (iSlab I) := by
  have hs : IsCompact (Slab I) := by
    rw [show Slab I = I ×ˢ univ from Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩]
    exact h.prod isCompact_univ
  exact hs.inter_right (isClosed_le continuous_const (ESU.cm_z (k := 0)).continuous)

lemma chart [Soft.Geo.Atlas] (x : V 4) : ball.ChartAt x (ball.showP x) :=
  ball.at_showP (mem_univ x)

lemma ball_stripe {x : V 4} (hx : x ∈ tube) : x ∈ ball.stripe :=
  ⟨mem_univ _, (by norm_num : -(3 / 5 : ℝ) ≤ 0).trans (defZ_nonneg.mpr hx)⟩

lemma ball_mem [Soft.Geo.Atlas] {x : V 4} {I : Set ℝ} (hx : x ∈ tube) (ht : x 0 ∈ I) :
    ball.showP x ∈ iSlab I :=
  ⟨show _ ∈ I from (chart x).time ▸ ht, (defZ_nonneg.mpr hx).trans (chart x).z.le⟩

lemma ball_back [Soft.Geo.Atlas] {p : ESU} {I : Set ℝ} (hp : p ∈ iSlab I) :
    ball.showP (ball.back p) = p ∧ ball.back p ∈ tube ∧ ball.back p 0 ∈ I := by
  have z : 0 ≤ ESU.z p := hp.2
  have c := ball.at_back ((by norm_num : (-1 : ℝ) < 0).trans_le z).ne'
  exact ⟨c.showP, defZ_nonneg.mp (z.trans c.z.ge), by rw [c.time]; exact hp.1⟩

lemma pullG_eq [Soft.Geo.Atlas] (g : Reel) (x : V 4) :
    pullG g x = pullRawAt (ball.jac x) (g (ball.showP x)) := by
  rw [(chart x).jac_eq]; rfl

lemma window_eq [Soft.Geo.Atlas] (g : Reel) (x : V 4) :
    window g x = pull (g (ball.showP x)).metric (ball.jac x) := by
  rw [window, pullG_eq, pullRawAt_metric]

lemma window_congr {g h : Reel} {x : V 4} (e : g (ball.showP x) = h (ball.showP x)) :
    window g x = window h x := by
  unfold window pullG Adapter.rawPull; rw [e]

lemma error_congr [GeoExterior] {g h : Reel} {p : ESU} (e : g =ᶠ[𝓝 p] h) :
    Adapter.rawError g p = Adapter.rawError h p := by
  unfold Adapter.rawError
  rw [e.eq_of_nhds]
  congr 1
  · exact Ed_congr (e.fun_comp Raw.I)
  · exact Ed₁_congr (e.fun_comp Raw.A)
  · exact Ed₂_congr (e.fun_comp Raw.r)

/-! ### Cylinder tangent space -/

lemma tangent_annihilates (q : cyl) :
    jac (flat 4) line defZ (cylMap q) * frame q = 0 :=
  ((Rep.isParam _ dirichlet_bg).tangent dirichlet_bg.toBasic
    (show q ∈ _ from defZ_nonneg.mp (defZ_cylMap q).ge))

lemma tangent_spans (q : cyl) (v : V 4) (hv : fderiv ℝ defZ (cylMap q) v = 0) :
    ∃ w, frame q *ᵥ w = v := by
  let J := jac (flat 4) line defZ (cylMap q)
  have hv' : J *ᵥ v = 0 := by
    rw [jac_mulVec]
    exact (congrArg (linChart line) hv).trans (map_zero _)
  have k (w : V 3) : J *ᵥ frame q *ᵥ w = 0 := by
    rw [Matrix.mulVec_mulVec, tangent_annihilates, Matrix.zero_mulVec]
  obtain ⟨u, hu⟩ : ∃ u, J *ᵥ u ≠ 0 := by
    by_contra! h
    exact jac_defZ_ne (defZ_cylMap q) (mat_ext_mulVec fun u =>
      (h u).trans (Matrix.zero_mulVec u).symm)
  have d : (prependCol u (frame q)).det ≠ 0 := by
    refine prependCol_det_ne_iff.mpr ⟨(Rep.isParam _ dirichlet_bg).rank
      (defZ_nonneg.mp (defZ_cylMap q).ge), ?_⟩
    rintro ⟨w, rfl⟩; exact hu (k w)
  obtain ⟨r, w, rfl⟩ := prependCol_surjective d v
  rw [Matrix.mulVec_add, k, add_zero, Matrix.mulVec_smul, smul_eq_zero] at hv'
  rw [hv'.resolve_right hu, zero_smul, zero_add]
  exact ⟨w, rfl⟩

lemma matchWall {a : Rep} {x : V 4} (h : exactBoundary a x) (hx : defZ x = 0) :
    ball.matchWall x (a x) (ball.bg x) := by
  obtain ⟨q, rfl⟩ := mem_range_cylMap.mpr hx
  intro v w hv hw
  obtain ⟨_, rfl⟩ := tangent_spans q v hv
  obtain ⟨_, rfl⟩ := tangent_spans q w hw
  rw [← bil_pull, ← bil_pull, h q rfl]
  rfl

lemma cm_still [GeoExterior] : Cm ESU ∞ still :=
  fun p => (GeoExterior.cm_I₀ p).prodMk cmAt_const

lemma small_of_scale {y : Hy ℝ} {C δ : ℝ}
    (d : 0 < δ) (c : 0 < C)
    (h : ∀ b : ℝ, 0 < b → b ≤ δ → Ev (0 ≤ y ∧ y ≤ C * b)) : Near (𝓝 0) y := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    filter_upwards [h δ d le_rfl] with _ h using ht.trans_le h.1
  · intro t ht
    obtain ⟨b, p, r⟩ := exists_between (lt_min d (div_pos ht c))
    filter_upwards [h b p (lt_min_iff.mp r).1.le] with _ h
      using h.2.trans_lt ((lt_div_iff₀' c).mp (lt_min_iff.mp r).2)

lemma small_mul {y : Hy ℝ} (h : Near (𝓝 0) y) (C : ℝ) : Near (𝓝 0) (C * y) := by
  have e : Near (𝓝 (C * 0)) (C * y) := h.tendsto.const_mul _
  rwa [mul_zero] at e

/-! ### Incoming: from a normalized metric to the canonical Cartan lift -/

namespace In

abbrev lo : ℝ := 1 / 5
abbrev hi : ℝ := 450
abbrev band := Icc lo hi

lemma band_bright : band ⊆ bright := fun _ h =>
  ⟨lt_of_lt_of_le (by norm_num [lo]) h.1, lt_of_le_of_lt h.2 (by norm_num [hi])⟩

abbrev script (a : Rep) := ball.rep a

def reel (a : Rep) : Reel := toRaw (script a)

def delta : Phase →L[ℝ] Raw :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (0, u.a, u.F)
      map_add' := fun _ _ => Prod.ext (zero_add _).symm rfl
      map_smul' := fun r _ => Prod.ext (smul_zero r).symm rfl }

lemma da_zero [GeoExterior] (a : Rep) (p : ESU) :
    (splitDeriv (toSplit (script a)) p).da = 0 := by
  let z : ESU → Frm LorAlg := 0
  have c : CmAt ESU 1 z p := cmAt_const
  change Ed₁ z p = 0
  have e := Ed₁_add c c
  rw [show z + z = z from zero_add _, eq_comm, add_eq_left] at e
  exact e

section
variable [GeoExterior] {a : Rep} {p : ESU}

lemma reel_eq :
    reel a p = (ESU.I₀ p, ESU.A₀ + (script a p).a, (script a p).F) := by
  rw [reel, toRaw]
  rw [da_zero]
  exact Raw.toSplit_raw (ESU.I₀ p, ESU.A₀ + (script a p).a, (script a p).F)

lemma reel_sub : reel a p - still p = delta (script a p) := by
  rw [reel_eq, still]
  exact Prod.ext (sub_self _) (Prod.ext (add_sub_cancel_left ..) (sub_zero _))

lemma reel_good (h : (script a p).Good p) : Adapter.RawGood p (reel a p) := by
  rw [reel_eq]
  refine ⟨rfl, ?_⟩
  change ∀ i, Adapter.Fixes p ((ESU.A₀ + (script a p).a - ESU.A₀) i)
  rw [add_sub_cancel_left]
  exact h.fixes

lemma reel_wall (h : Action.Edge p (script a p)) :
    Adapter.RawEdge p (reel a p - still p) := by
  rw [reel_sub]; exact ⟨h.vanishes, h.f⟩

end

/-- Single-world conditions for the lift. -/
structure Fit (a : Rep) : Prop where
  wall : ∀ x ∈ tube, x 0 ∈ bright → exactBoundary a x
  halo : ∀ x ∈ tube, x 0 ∈ band → ∀ᶠ y in 𝓝 x, ball.Fits a 0 y

section
variable {a : Rep} {x : V 4} [Soft.Geo.Theory]

omit [Soft.Geo.Theory] in
lemma Fit.atX (h : Fit a) (hx : x ∈ tube) (ht : x 0 ∈ band) : ball.Fits a 0 x :=
  (h.halo x hx ht).self_of_nhds

lemma Fit.edge (h : Fit a) (hx : defZ x = 0) (ht : x 0 ∈ band) :
    Action.Edge (ball.showP x) (script a (ball.showP x)) := by
  have w := (h.atX (defZ_nonneg.mp hx.ge) ht).seat
  have he := w.wall (ball.fits_bg (mem_univ x)).seat hx
  simp only [ball.rep_bg (mem_univ x), sub_zero] at he
  suffices m : ∀ᶠ y in 𝓝 x, ball.z y = 0 → ball.matchWall y (a y) (ball.bg y) from (he m).1
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (isOpen_Ioo.eventually_mem (band_bright ht))] with y ht z
  exact matchWall (h.wall y (defZ_nonneg.mp z.ge) ht) z

variable [Soft.Geo.Atlas] [Adapter.RawAPI]

lemma Fit.window (h : Fit a) (hx : x ∈ tube) (ht : x 0 ∈ band) :
    window (reel a) x = a x := by
  have c := chart x
  have m := (h.atX hx ht).output.metric (defZ_nonneg.mpr hx)
  rw [window_eq, Raw.metric, reel, Adapter.toRaw_cof]
  change pull (ball.rep a _).metric _ = _
  rw [m, Skin.framed, ← pull_mul, c.jac_eq_inv, mat_mul_inv c.coord_det, pull_one, c.back]

lemma Fit.smooth (h : Fit a) (p : ESU) (hp : p ∈ iSlab band) :
    ∀ᶠ q in 𝓝 p, CmAt ESU ∞ (reel a) q := by
  obtain ⟨-, hx, ht⟩ := ball_back hp
  have off : ESU.z p ≠ -1 := ((by norm_num : (-1 : ℝ) < 0).trans_le hp.2).ne'
  have t := (ball.at_back off).back_cd.continuousAt
  filter_upwards [t.eventually (h.halo _ hx ht),
    (ESU.cm_z (k := 0)).continuous.continuousAt.eventually_ne off] with q f ne
  have c := f.cmAt_rep
  rw [(ball.at_back ne).showP] at c
  exact Adapter.cmAt_toRaw le_rfl (c.of_le (by simp))

lemma Fit.exists_live [GeoExterior] (h : Fit a) :
    ∃ u : Reel, Live lo hi u ∧ ∀ p ∈ iSlab band, u =ᶠ[𝓝 p] reel a := by
  obtain ⟨u, c, e⟩ := extend (compact isCompact_Icc) h.smooth
  refine ⟨u, ⟨c, ?_, ?_, ?_⟩, e⟩
  · intro p hp
    obtain ⟨b, hx, ht⟩ := ball_back hp
    rw [(e p hp).eq_of_nhds, ← b]
    exact reel_good (h.atX hx ht).output.good
  · intro p hp
    obtain ⟨b, hx, ht⟩ := ball_back hp
    rw [error_congr (e p hp), ← b]
    have f := h.atX hx ht
    exact (Adapter.rawError_toRaw_eq_zero_iff (f.cmAt_rep.of_le (by decide))).mpr
      (f.seat.residual_zero (defZ_nonneg.mpr hx) rfl)
  · intro p ht hp
    obtain ⟨b, -, ht'⟩ := ball_back (show p ∈ iSlab band from ⟨ht, hp.ge⟩)
    have z := (chart (ball.back p)).z
    rw [b, hp] at z
    rw [(e p ⟨ht, hp.ge⟩).eq_of_nhds, ← b]
    exact reel_wall (h.edge z ht')

end

lemma halo [Soft.Geo.Theory] {a : Rep} {x : V 4} (p : PatchAt a x)
    (near : ball.Near x (a x)) :
    ∀ᶠ y in 𝓝 x, ball.Fits a 0 y := by
  have f : ball.Fits a 0 x := by
    refine ⟨mem_univ _, p.laws.cd, contDiffAt_const, near,
      p.laws.reg.mono (fun _ h _ => h.2), ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp p.near] with y h hy
    change Coord.ricci (physical a) y + (3 : ℝ) • physical a y = _ • 0
    rw [(h (defZ_nonneg.mp hy.le)).vac hy, neg_smul, neg_add_cancel, smul_zero]
  filter_upwards [f.seat.seat_open, p.laws.reg] with y s r
    using ⟨s.mem, r.1, contDiffAt_const, s.near, s.symm, s.euler⟩

variable [Soft.Geo.Quantitative] {a : Hy Rep} {x : Hy (V 4)}

omit [Soft.Geo.Quantitative] in
lemma check {x y : V 4} (hx : x ∈ tube) (hy : y ∈ ball.checks x) :
    y ∈ tube ∧ y 0 = x 0 := by
  rcases hy with rfl | ⟨_, _, t, z⟩
  · exact ⟨hx, rfl⟩
  rw [uIcc_of_ge (show 0 ≤ ball.z x from defZ_nonneg.mpr hx)] at z
  exact ⟨defZ_nonneg.mp z.1, t⟩

lemma bright_fit [Soft.Geo.Theory] (h : Bright a) : Ev (Fit a) := by
  have halo' : Ev (∀ x ∈ tube, x 0 ∈ band → ∀ᶠ y in 𝓝 x, ball.Fits a 0 y) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun ht => ?_
    obtain ⟨δ, pos, m⟩ := ball.near_uniform
    have c := h.panel 0 x hx (ht.mono fun ht => bright_stage (band_bright ht))
    filter_upwards [hx, c.patch, c.tiny.tendsto.eventually (gt_mem_nhds pos)] with i hx p b
      using halo p (m (ball_stripe hx) ((norm_le_jnorm 0 (a - bg) x).trans (le_of_lt b)))
  filter_upwards [h.wall, halo'] with _ w p using ⟨w, p⟩

lemma small_rep (h : Bright a) (fit : Ev (Fit a))
    (hx : Ev (x ∈ tube)) (ht : Ev (x 0 ∈ band)) (k : ℕ) :
    Near (𝓝 0) (jnorm k (ball.repIn a) x) := by
  obtain ⟨d, c, hd, hc, e⟩ := ball.costs k
  refine small_of_scale hd hc fun b p m => ?_
  have z : Ev (∀ y ∈ tube, y 0 ∈ band → jnorm (k + 5) (a - bg) y ≤ b) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun s => ?_
    have t := h.panel (k + 5) y hy (s.mono fun h => bright_stage (band_bright h))
    filter_upwards [t.tiny.tendsto.eventually (gt_mem_nhds p)] with _ e using le_of_lt e
  filter_upwards [z, hx, ht, fit] with i z hx ht fit
  refine ⟨jnorm_nonneg .., e.rep (ball_stripe hx) (fun y hy => ?_) (fun y hy => ?_)⟩
  · obtain ⟨m', t⟩ := check hx hy
    exact ⟨⟨_, fit.atX m' (by rwa [t])⟩, (z y m' (by rwa [t])).trans m⟩
  · obtain ⟨m', t⟩ := check hx hy
    exact z y m' (by rwa [t])

variable [Soft.Geo.Theory] [Soft.Geo.Atlas] [GeoExterior]

omit [Soft.Geo.Quantitative] in
lemma jnorm_le {a : Rep} (fit : Fit a) {x : V 4} (hx : x ∈ tube) (ht : x 0 ∈ band)
    {u : Reel} (e : u =ᶠ[𝓝 (ball.showP x)] reel a) (k : ℕ) :
    jnorm k ((u - still) ∘ ball.showP) x ≤ ‖delta‖ * jnorm k (ball.repIn a) x := by
  have eq : ((u - still) ∘ ball.showP) =ᶠ[𝓝 x] fun y => delta (ball.repIn a y) := by
    filter_upwards [(chart x).show_cd.continuousAt.eventually e] with y h
    rw [Function.comp_apply, Pi.sub_apply, h, reel_sub]
    rfl
  rw [jnorm_congr eq]
  exact jnorm_clm_comp delta
    ((cmAt_flat_iff.mp ((fit.atX hx ht).cmAt_rep.comp (M := flat 4) x
      (chart x).show_cd)).of_le finite_order)

lemma start [Adapter.RawAPI] (h : Bright a) :
    ∃ u : Hy Reel, Ev (Live lo hi u) ∧
      (∀ k, TinyJets k lo hi (u - still)) ∧
      Ev (∀ x ∈ tube, x 0 ∈ band → window u x = a x) := by
  have fit := bright_fit h
  obtain ⟨u, hu⟩ := ev_exists.mp (fit.mono Fit.exists_live)
  refine ⟨u, hu.left, ?_, ?_⟩
  · intro _ w _ p hp
    obtain ⟨C, pos, c⟩ := ball.ed_le_jnorm Raw w
    have b := hp.mono ball_back
    refine near_zero_iff.mp (small (small_mul (small_mul
      (small_rep h fit b.right.left b.right.right w.length) ‖delta‖) C) ?_)
    filter_upwards [hp, hu, fit, b] with i hp hu fit b
    have m := hu.2 _ (ball_mem b.2.1 b.2.2)
    have r := c (ball_stripe b.2.1) (f := u - still) ((hu.1.smooth _).sub (cm_still _))
    rw [b.1] at r
    exact ⟨norm_nonneg _, r.trans (mul_le_mul_of_nonneg_left
      (jnorm_le fit b.2.1 b.2.2 m _) pos.le)⟩
  · filter_upwards [hu, fit] with i hu fit x hx ht
    exact (window_congr (hu.2 _ (ball_mem hx ht)).eq_of_nhds).trans (fit.window hx ht)

end In

/-! ### Outgoing: metric of a raw solution -/

namespace Out

def change (g : Reel) := (g - still) ∘ ball.showP

lemma still_cof (p : ESU) : (still p).cof = 1 :=
  Matrix.ext_col fun j => by
    funext i
    change (Pi.single j 1 : V 4) i = (1 : Mat 4 4) i j
    simp only [Pi.single_apply, Matrix.one_apply]

lemma cof_add (u v : Raw) : (u + v).cof = u.cof + v.cof := rfl

section

variable [Soft.Geo.Atlas]

def blade (w : V 4 × Raw) : Mat 4 4 := (w.2.cof + 1) * ball.jac w.1

lemma blade_eq (g : Reel) (x : V 4) : blade (x, change g x) = (pullG g x).cof := by
  rw [blade, pullG_eq, pullRawAt_cof]
  change (_ + _) * _ = _
  rw [← still_cof (ball.showP x), ← cof_add]
  simp only [change, Function.comp_apply, Pi.sub_apply, sub_add_cancel]

omit [Soft.Geo.Atlas] in
lemma blade_zero (x : V 4) : blade (x, 0) = ball.jac x := by
  change (0 + (1 : Mat 4 4)) * _ = _
  rw [zero_add, one_mul]

lemma blade_cd (w : V 4 × Raw) : ContDiffAt ℝ ∞ blade w :=
  ((cd_rawcof contDiffAt_snd).add contDiffAt_const).matrix_mul
    ((chart w.1).jac_cd.comp w contDiffAt_fst)

lemma jac_det (x : V 4) : (ball.jac x).det ≠ 0 := by
  rw [(chart x).jac_eq_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero (chart x).coord_det

lemma slide_jac (x : V 4) (t : ℝ) : ball.jac (x + tx t 0) = ball.jac x := by
  rw [← ball.foot_jac (mem_univ (x + tx t 0)), Skin.foot, sp_add, sp_tx, add_zero]
  exact ball.foot_jac (mem_univ x)

lemma slide_blade (g : Reel) (x : V 4) (t : ℝ) :
    blade (x, change g (x + tx t 0)) = (pullG g (x + tx t 0)).cof := by
  rw [← blade_eq]
  simp only [blade, slide_jac]

end

lemma slide_bg (x : V 4) (t : ℝ) : bg (x + tx t 0) = bg x := by
  simp only [bg, sp_add, sp_tx, add_zero]

lemma slide_pose (x : V 4) : tx 0 (sp x) + tx (x 0) 0 = x := by
  rw [← tx_add, zero_add, add_zero, tx_sp]

section

variable [Soft.Geo.Atlas] [GeoExterior] {n : ℕ} {a b : Hy ℝ} {g : Hy Reel} {x : Hy (V 4)}
    (live : Ev (Live a b g)) (tiny : TinyJets n a b (g - still))
    (hx : Ev (x ∈ tube)) (ht : Ev (x 0 ∈ Icc a b))
include live tiny hx ht

lemma change_tiny : Near (𝓝 0) (jnorm n (change g) x) := by
  obtain ⟨C, c, e⟩ := ball.jnorm_le_ed Raw n
  refine small_of_scale zero_lt_one c fun d pos _ => ?_
  have bound : Ev (∀ w : List (Fin 4), w.length ≤ n →
      ‖Ederivs w (g - still) (ball.showP x)‖ ≤ d) := by
    have finite : Set.Finite {w : List (Fin 4) | w.length ≤ n} := by
      apply (Set.finite_iUnion (fun i : Fin (n + 1) =>
        Set.finite_range (fun f : Fin i → Fin 4 => List.ofFn f))).subset
      exact fun w h => mem_iUnion.mpr ⟨⟨_, Nat.lt_succ_of_le h⟩, w.get, List.ofFn_get w⟩
    refine finite.eventually_all.mpr fun w hw => ?_
    have hp := (hx.and ht).mono fun h => ball_mem h.1 h.2
    filter_upwards [(near_zero_iff.mpr (tiny w hw _ hp)).tendsto.eventually (gt_mem_nhds pos)]
      with _ h using le_of_lt h
  filter_upwards [live, hx, bound] with _ l t b
    using ⟨jnorm_nonneg .., e (ball_stripe t) ((l.smooth _).sub (cm_still _)) b⟩

lemma window_tiny :
    Near (𝓝 0) (jnorm n (window g - bg) x) ∧ Ev ((pullG g x).cof.det ≠ 0) := by
  -- Reduce the chart pose modulo time translation so all jet limits
  -- can be read through a compact region.
  obtain ⟨u, -, un⟩ := close_sp hx
  have near : Near (𝓝 (tx 0 u)) (tx 0 (sp x)) :=
    un.map ((continuous_const.tx continuous_id').tendsto u)
  have j : NearJet n (fun y => change g (y + tx (x 0) 0)) (fun _ => 0)
      (tx 0 (sp x)) (tx 0 u) := by
    refine .of_jnorm near ?_ ((change_tiny live tiny hx ht).congr ?_)
    · filter_upwards [live] with i l
      have c (r : V 4) : ContDiffAt ℝ n (change g) r :=
        (cmAt_flat_iff.mp (((l.smooth _).sub (cm_still _)).comp (M := flat 4) r
          (chart r).show_cd)).of_le finite_order
      exact (c _).comp _ (contDiffAt_id.add contDiffAt_const)
    · exact .of_forall (by intro i; rw [jnorm_comp_add_right, slide_pose])
  have f : NearJet n (fun y => (pullG g (y + tx (x 0) 0)).cof) ball.jac
      (tx 0 (sp x)) (tx 0 u) :=
    (((NearJet.id near).prodMk j).post ((blade_cd _).of_le finite_order)).congr
      (.of_forall (.of_forall fun _ => slide_blade ..)) (.of_forall blade_zero)
  constructor
  · have h : NearJet n (fun y => window g (y + tx (x 0) 0)) bg
        (tx 0 (sp x)) (tx 0 u) :=
      (((NearJet.fixed (c := ESU.eta) near).prodMk f).post (Normalize.pull_cd _)).congr
        (.of_forall .rfl) (.of_forall fun y => (chart y).bg.symm)
    refine h.jnorm_sub.congr (.of_forall ?_)
    exact (jnorm_congr (.of_forall fun y =>
      show _ = (window g - bg) (y + tx (x 0) 0) by simp only [Pi.sub_apply]; rw [slide_bg y])).trans
        ((jnorm_comp_add_right ..).trans (congrArg _ (slide_pose x)))
  · filter_upwards [f.near.tendsto.matrix_det.eventually_ne (jac_det _)] with i d
    simpa only [slide_pose] using d

end

/-! Tangential coframe. -/

section
variable [Soft.Geo.Atlas] [GeoExterior]

lemma dz (x : V 4) :
    Ed ESU.z (ball.showP x) ᵥ* ball.jac x = jac (flat 4) line defZ x 0 := by
  have e := GeoExterior.parts_comp_frameJac (ESU.cm_z _)
    ((chart x).show_cd.of_le (by decide))
  rw [show (fun y => ESU.z (ball.showP y)) = defZ from funext fun y => (chart y).z.symm] at e
  rw [(chart x).jac_eq]
  trans parts defZ x
  · rw [e]; funext i
    simp [Matrix.vecMul, pull₁, push, sum4_eq, dotProduct, ESU.frameJac, mul_comm]
  · funext i
    have h := jac_mulVec (flat 4) line (f := defZ) (x := x) (Pi.single i 1)
    rw [Matrix.mulVec_single_one] at h
    exact congrFun h.symm 0

lemma edge_proj (q : cyl) :
    tangent (ball.showP (cylMap q)) * (ball.jac (cylMap q) * frame q) =
      ball.jac (cylMap q) * frame q := by
  have z := (chart (cylMap q)).z.symm.trans (defZ_cylMap q)
  have e : jac (flat 4) line defZ (cylMap q) 0 ᵥ* frame q = 0 :=
    congrArg (fun (M : Mat 1 3) => M 0) (tangent_annihilates q)
  rw [show tangent = ESU.tanProj from rfl, GeoExterior.tanProj_eq z, Matrix.sub_mul,
    Matrix.one_mul, Matrix.vecMulVec_mul, ← Matrix.vecMul_vecMul, dz, e, sub_eq_self]
  ext
  exact mul_zero _

omit [Soft.Geo.Atlas] [GeoExterior] in
lemma tangent_cof {p : ESU} {u : Raw} (h : Adapter.RawEdge p (u - still p)) :
    u.cof * tangent p = tangent p := by
  have e : (u - still p).cof * tangent p = 0 := by
    rw [Raw.cof, ← legsMat_pull, ← legs_pull, h.vanishes]
    rfl
  change (u.cof - (still p).cof) * _ = _ at e
  rwa [still_cof, sub_mul, one_mul, sub_eq_zero] at e

lemma edge {a b : ℝ} {g : Reel} (l : Live a b g) {x : V 4} (ht : x 0 ∈ Icc a b) :
    exactBoundary (window g) x := by
  rintro q rfl
  have c := chart (cylMap q)
  have h := tangent_cof (l.wall _ (c.time ▸ ht) (c.z.symm.trans (defZ_cylMap q)))
  have e : (g (ball.showP (cylMap q))).cof * (ball.jac (cylMap q) * frame q) =
      ball.jac (cylMap q) * frame q := by
    rw [← edge_proj, ← Matrix.mul_assoc, h]
  change _ = pull (ball.bg _) (frame q)
  rw [window_eq, Raw.metric, ← pull_mul, ← pull_mul, e, c.bg, ← pull_mul]
  rfl

end

/-! Vacuum and Weyl readout in the interior. -/

def Curved (g : Reel) (x : V 4) : Prop :=
  0 < defZ x →
    Coord.weyl (window g) x =
      defZ x • lowerR ((g (ball.showP x)).cof * ball.jac x)
        (pull₂ (ball.jac x) (g (ball.showP x)).r)

-- Same algebra as in Seed/Lading.

lemma vacuum_defect {g : Rep} {x : V 4} (h : Coord.IsMetricAt 2 g x)
    (he : Coord.ricci g x = (-3 * 1 : ℝ) • g x) :
    Cartan.defect 1 g x = Coord.weyl g x := by
  rw [Coord.weyl, (h.schouten_eq_iff _).mpr he]
  ext
  simp only [Cartan.defect, Pi.sub_apply, kulkarni, Matrix.smul_apply, smul_eq_mul]
  ring

structure Fine (a b : ℝ) (g : Reel) : Prop where
  live : Live a b g
  det : ∀ x ∈ tube, x 0 ∈ Ioo a b → (pullG g x).cof.det ≠ 0

section

variable {a b : ℝ} {g : Reel} {x : V 4}

lemma window_symm (g : Reel) (x : V 4) : (window g x).IsSymm :=
  (isSymm_eta 4).pull _

variable [Soft.Geo.Atlas]

lemma Fine.ideal (f : Fine a b g) (hx : x ∈ tube) (ht : x 0 ∈ Ioo a b) :
    (pullG g x).I = ESU.I₀ (ball.showP x) :=
  (f.live.good _ (ball_mem hx (Ioo_subset_Icc_self ht))).infEq

lemma Fine.z (f : Fine a b g) (hx : x ∈ tube) (ht : x 0 ∈ Ioo a b) :
    (cap (pullG g)).Ω x = defZ x := by
  change (pullG g x).I.Ω = _
  rw [f.ideal hx ht]
  exact (chart x).z.symm

variable [Adapter.RawAPI]

lemma Fine.cd (f : Fine a b g) (x : V 4) : ContDiffAt ℝ ∞ (pullG g) x :=
  Adapter.contDiffAt_rawPull le_rfl ((chart x).show_cd.of_le (by simp)) (f.live.smooth _)

lemma Fine.window_cd (f : Fine a b g) (x : V 4) : ContDiffAt ℝ ∞ (window g) x :=
  cd_rawmetric (f.cd x)

variable [TransformAPI] [GeoExterior]

lemma Fine.exact (f : Fine a b g) (hx : x ∈ tube) (ht : x 0 ∈ Ioo a b) :
    Exact (pullG g) 1 x 0 := by
  refine ⟨f.det x hx ht, ?_, ?_⟩
  · rw [f.ideal hx ht, GeoExterior.dot_I₀]
  · have e := Adapter.unsplit_rawPull ((chart x).show_cd.of_le (by decide))
      ((f.live.smooth _).of_le (by decide)) 0
    rw [pull₃_zero_current, f.live.actual _ (ball_mem hx (Ioo_subset_Icc_self ht))] at e
    exact e.trans (linear_pullRes _).map_zero

variable [BridgeAPI] [ConformalAPI]

lemma Fine.interior (f : Fine a b g) (hx : 0 < defZ x) (ht : x 0 ∈ Ioo a b) :
    Coord.ricci (physical (window g)) x = (-3 : ℝ) • physical (window g) x ∧
    Curved g x := by
  let c := cap (pullG g)
  have xt := defZ_nonneg.mp hx.le
  have o := (continuous_apply 0).tendsto x (isOpen_Ioo.mem_nhds ht)
  have ex : ∀ᶠ y in 𝓝 x, Exact (pullG g) 1 y 0 := by
    filter_upwards [tube_nhds hx, o] with y hy ht using f.exact hy ht
  have z : c.Ω x = defZ x := f.z xt ht
  obtain ⟨d, r⟩ := recover_vac ((f.cd x).of_le (by decide)) ex ((z.trans_ne hx.ne'))
  have e : c.physical =ᶠ[𝓝 x] physical (window g) := by
    filter_upwards [tube_nhds hx, o] with y hy ht
    rw [Cartan.Cap.physical, f.z hy ht, inv_pow]
    rfl
  refine ⟨?_, fun _ => ?_⟩
  · rw [← Coord.ricci_congr e, ← e.eq_of_nhds, r, mul_one]
  · have m : Coord.IsMetricAt 2 (window g) x :=
      ⟨(f.window_cd x).of_le (by decide), .of_forall (window_symm g),
        Raw.det_metric (f.det x xt ht)⟩
    have n : Coord.IsMetricAt 2 (physical (window g)) x := by
      refine ⟨(((cdZ _).contDiffAt.pow 2).inv (pow_ne_zero _ hx.ne')).smul m.contDiffAt,
        .of_forall (fun y => (window_symm g y).smul _), ?_⟩
      rw [physical, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hx.ne'))) m.det_ne
    have d' : c.d x = defZ x • Coord.weyl c.physical x :=
      d.trans (by rw [z, vacuum_defect (n.congr e) r])
    have s : c.d x = lowerR _ _ := rfl
    rw [pullG_eq, pullRawAt_cof] at s
    rw [m.conformal_weyl n ((cdZ _).contDiffAt) hx.ne', ← Coord.weyl_congr e, sq, mul_smul,
      ← d', s]
    · rfl
    filter_upwards [(cdZ 0).continuous.continuousAt.eventually_ne hx.ne'] with y ne
    rw [physical, smul_inv_smul₀ (pow_ne_zero _ ne)]

lemma Fine.patch (f : Fine a b g) (hx : x ∈ tube) (ht : x 0 ∈ Ioo a b) :
    PatchAt (window g) x := by
  refine ⟨hx, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((continuous_apply 0).tendsto x
    (isOpen_Ioo.mem_nhds ht))] with y hy
  exact ⟨.of_forall (fun y => ⟨f.window_cd y, window_symm g y⟩),
    (fun q e => ⟨1, zero_lt_one, (edge f.live (Ioo_subset_Icc_self hy) q e).trans
      (one_smul _ _).symm⟩), fun z => (f.interior z hy).1⟩

end

theorem panel [Soft.Geo.Atlas] [Adapter.RawAPI] [TransformAPI] [GeoExterior]
    [BridgeAPI] [ConformalAPI]
    {n : ℕ} {a b : Hy ℝ} {g : Hy Reel}
    (l : Ev (Live a b g)) (s : TinyJets n a b (g - still)) :
    Panel n (Ioo a b) (window g) ∧ Ev (Fine a b g) := by
  have det : Ev (∀ x ∈ tube, x 0 ∈ Ioo a b → (pullG g x).cof.det ≠ 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_imp.mpr fun ht =>
      (window_tiny l s hx (ht.mono fun h => Ioo_subset_Icc_self h)).2
  have f := (l.and det).mono fun h => Fine.mk h.1 h.2
  refine ⟨fun x hx ht => ⟨?_, (window_tiny l s hx (ht.mono fun h => Ioo_subset_Icc_self h)).1⟩, f⟩
  filter_upwards [f, hx, ht] with _ f hx ht using f.patch hx ht

end Out

/-!
## Part 3: Conclusion
-/

/-! ### Open slabs and charges -/

lemma sheet {T : ℝ} (ht : 0 ≤ T) : ADS.sheet ⊆ earlySlab T := by
  rintro _ ⟨_, hx, rfl⟩
  exact ⟨tx_mem_tube.mpr hx, le_rfl, ht⟩

lemma raw_bg [Sweep.PaneAPI] [GeoCurveTheory] (T : ℝ) : Comparison.Raw T bg :=
  ⟨tube, fun _ h => h.1, (Tight.thread fun _ _ => Tight.bg _).pane good_bg⟩

lemma germ {T : ℝ} {a : Rep} (h : Comparison.Raw T a) (t : 0 ≤ T) : a.Germ :=
  let ⟨_, sub, p⟩ := h
  p.germ ((sheet t).trans sub)

lemma conserve [InitialAPI] [Charge.API] [Wall.FGAPI] {x : ℝ} {a : Rep}
    (h : Comparison.Raw x a) (t : 0 ≤ x) :
    a.data.charges = charges a.stress x := by
  rw [(germ h t).charges]
  obtain ⟨D, sub, p⟩ := h
  have s := p.toLocal.isStressIn (r := 1) (by decide) (by decide) (a.isParam p.toDirichlet)
  apply Charge.API.conserve s le_rfl
  rw [uIcc_of_le t]
  exact fun q h => sub ⟨defZ_nonneg.mp (defZ_cylMap q).ge, h⟩

abbrev energy (d : IData) : ℝ := |d.charges.1|

def Bound (k : ℕ) (T e : ℝ) (a : Rep) : Prop :=
  ∀ p ∈ earlySlab T, jnorm k (a - bg) p ≤ e

open MeasureTheory in
lemma energy_bound [InitialAPI] [GeoCurveTheory] :
    ∃ δ C, 0 < δ ∧ 0 < C ∧ ∀ e, 0 < e → e ≤ δ → ∀ a,
      Comparison.Raw 0 a → Bound 10 0 e a → energy a.data ≤ C * e := by
  obtain ⟨δ, d, c, pos, h⟩ := Rep.stress_lip 0
  refine ⟨δ, max (c * area2.real univ) 1, d, zero_lt_one.trans_le (le_max_right ..),
    fun e ep ed a raw b => ?_⟩
  unfold energy
  rw [(germ raw le_rfl).charges]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) ep.le)
  rw [mul_right_comm]
  obtain ⟨D, sub, p⟩ := raw
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const ?_
  refine .of_forall fun n => ?_
  let q : cyl := (0, n)
  have ht : cylMap q ∈ earlySlab 0 :=
    ⟨defZ_nonneg.mp (defZ_cylMap q).ge, le_rfl, le_rfl⟩
  have m := b _ ht
  have s := h p.toGood good_bg q (sub ht) ht.1 (m.trans ed)
    (by rw [sub_self, jnorm_zero_fun]; exact d.le)
  rw [stress_bg, sub_zero] at s
  have y : ckv (.time 1) q = Pi.single 0 1 := by
    simp [ckv, ChargeVec.time, ChargeVec.coeff, ChargeVec.coeff', tx_single_zero]
  rw [y, bil_single]
  refine (a.stress q).norm_entry_le_entrywise_sup_norm.trans ?_
  refine le_trans ?_ (s.trans (mul_le_mul_of_nonneg_left m pos.le))
  rw [← cyl.inChart_center a.stress q]
  exact norm_le_jnorm ..

section
variable {k : ℕ} {T : Hy ℝ} {I : Hy (Set ℝ)} {a : Hy Rep}

lemma Panel.raw [Sweep.PaneAPI] (h : Panel k I a) (sub : Ev (Icc 0 T ⊆ I)) :
    Ev (Comparison.Raw T a) := by
  filter_upwards [h.zone_mem, sub] with i h sub
    using ⟨_, fun _ hp => h _ hp.1 (sub hp.2), (zone_thread a).pane (zone_good a)⟩

lemma Panel.bound (h : Panel k I a) (sub : Ev (Icc 0 T ⊆ I)) {e : ℝ} (ep : 0 < e) :
    Ev (Bound k T e a) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  have c := h p hp.left ((sub.and hp).mono fun h => h.1 h.2.2)
  exact c.tiny.tendsto.eventually (ge_mem_nhds ep)

open Normalize in
lemma tiny_energy [Sweep.PaneAPI] [InitialAPI] [GeoCurveTheory] (h : Panel 10 batch a) :
    energy a.data ≺ 1 := by
  obtain ⟨δ, C, d, c, b⟩ := energy_bound
  have sub : Ev (Icc 0 0 ⊆ batch) := .of_forall fun h => Icc_subset_Icc_right (by norm_num) h
  refine near_zero_iff.mp (small_of_scale d c fun e ep ed => ?_)
  filter_upwards [h.raw sub, h.bound sub ep] with _ r z using ⟨abs_nonneg _, b e ep ed _ r z⟩

end

/-! ### Failure at a target time -/

structure Bad (θ : ℝ) (k : ℕ) (δ T : ℝ) (d : IData) : Prop where
  pos : 0 < T
  target : 0 < energy d → T ≤ energy d ^ (-1 + θ)
  fail : 0 ≤ d.charges.1 → energy d ≤ δ →
    ¬ ∃ a : Rep, a.data = d ∧ Comparison.Raw T a ∧ Bound k T δ a

lemma future_wall [Lor.PathCalc] {X : Universe} (g : X.MG)
    {T : ℝ} {a : Rep} (m : X.Match T a) (p : cyl) (hp : p.1 ∈ Icc 0 T) :
    p ∈ X.W.dom X.future := by
  obtain ⟨D, sub, t, h, f, e, id⟩ := m.slab
  let r (u : ℝ) := tx u p.2.val
  have x := sphere_mem_disk p.2
  have maps : MapsTo r (Icc 0 p.1) D :=
    fun _ hu => sub ⟨tx_mem_tube.mpr x, hu.1, hu.2.trans hp.2⟩
  have w : cylMap p ∈ a.wall.face D :=
    ⟨maps (right_mem_Icc.mpr hp.1), defZ_cylMap p⟩
  refine ⟨_, ⟨?_, (e.face w).2⟩, (e.mark w).trans (a.mark_cylMap p)⟩
  refine ⟨f (r 0), ⟨_, x, (id x).symm⟩, e.map_causal h.toBasic g.toBasic ?_⟩
  have d (u) : HasDerivAt r (tx 1 0) u := (hasDerivAt_id _).tx (hasDerivAt_const ..)
  refine Lor.CausalOn.causal (.of_deriv (fun u _ => (d u).differentiableAt) ?_) hp.1 maps
  intro u hu
  rw [(d u).deriv]
  exact (h.goodOn.good _ (maps hu)).causal_of_time (t.time _ (maps hu))

lemma reduction [Sweep.PaneAPI] [InitialAPI] [Lor.PathTheory] [Lor.LimitAPI]
    (s : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ (k : ℕ) (δ : ℝ), 0 < δ →
      ∃ O, IData.Open O ∧ Rep.data bg ∈ O ∧ ∀ d ∈ O, ∀ T, ¬Bad θ k δ T d) :
    Optimality := by
  intro θ hθ k δ d
  obtain ⟨O, o, b, n⟩ := s θ hθ k δ d
  refine ⟨O, o, b, fun x hx => ?_, ?_⟩
  · obtain ⟨M, W, U, σ, -, g, e⟩ := InitialAPI.mg (o.admissible x hx)
    exact ⟨⟨M, W, U, σ⟩, g, e⟩
  · intro X g hx E
    constructor
    · by_contra! h
      exact n _ hx (E ^ (-1 + θ)) ⟨Real.rpow_pos_of_pos (abs_pos.mpr h.ne) _, fun _ => le_rfl,
        fun sign => False.elim (h.not_ge sign)⟩
    constructor
    · by_contra! h
      exact n _ hx (E ^ (-1 + θ)) ⟨Real.rpow_pos_of_pos (d.trans h) _, fun _ => le_rfl,
        fun _ lo => False.elim (h.not_ge lo)⟩
    intro T t q
    by_contra no
    refine n _ hx T ⟨t, q, ?_⟩
    rintro _ _ ⟨a, e, r, c⟩
    have m := r.chart t.le g e.symm
    exact no ⟨future_wall g m, a, m, c⟩

open Normalize (batch)

def seed : Hy ℝ := 1 / (UIdx.index + 1 : ℝ)

lemma seed_pos : Ev (0 < (seed : ℝ)) := .of_forall (by intro i; unfold seed; positivity)

lemma seed_tiny : Near (𝓝 0) seed :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp (near_atTop.mpr ev_index)

lemma boot [Sweep.PaneAPI] [InitialAPI] [Sweep.Gloss] [GeoCurveTheory]
    {θ : ℝ} {k : ℕ} {δ : ℝ}
    (no : ∀ O, IData.Open O → Rep.data bg ∈ O → ∃ d ∈ O, ∃ T, Bad θ k δ T d) :
    ∃ (a : Hy Rep) (T : Hy ℝ), Ev (Bad θ k δ T a.data) ∧ ∀ n, Panel n batch a := by
  have h : Ev (∃ (a : Rep) (T : ℝ), Bad θ k δ T a.data ∧ Comparison.Raw 500 a ∧
      Bound UIdx.index 500 seed a) := by
    filter_upwards [seed_pos] with i hp
    obtain ⟨O, o, b, g⟩ := (raw_bg 500).neighbors (by norm_num) UIdx.index hp
    obtain ⟨d, hd, T, r⟩ := no O o b
    obtain ⟨a, rfl, h⟩ := g d hd
    exact ⟨a, T, r, h⟩
  obtain ⟨a, h⟩ := ev_exists.mp h
  obtain ⟨T, h⟩ := ev_exists.mp h
  refine ⟨a, T, h.left, fun n p hp ht => ⟨?_, small seed_tiny ?_⟩⟩
  · filter_upwards [h, hp, ht] with _ h hp ht
    obtain ⟨_, s, g⟩ := h.2.1
    exact patch_wall g.toGood (s ⟨hp, ht⟩)
  · filter_upwards [h, hp, ht, ev_index n] with _ h hp ht nh
      using ⟨jnorm_nonneg .., (jnorm_mono nh).trans (h.2.2 p ⟨hp, ht⟩)⟩

def Price (E : ℝ) (d : IData) : Prop :=
  energy d ≤ E ∧ (0 < energy d → E = energy d)

lemma priced {θ : ℝ} {k : ℕ} {δ : ℝ} {T : Hy ℝ} {d : Hy IData}
    (hθ : θ < 1) (b : Ev (Bad θ k δ T d)) (tiny : energy d ≺ 1) :
    ∃ E : Hy ℝ, Ev (0 < (E : ℝ)) ∧ E ≺ 1 ∧
      Ev (Price E d) ∧ Ev (T ≤ (E : ℝ) ^ (-1 + θ)) := by
  by_cases p : Ev (0 < energy d)
  · exact ⟨energy d, p, tiny, .of_forall ⟨le_rfl, fun _ => rfl⟩,
      (b.and p).mono fun h => h.1.target h.2⟩
  have f : -1 + θ < 0 := by linarith only [hθ]
  let E : Hy ℝ := min seed ((T : ℝ) ^ (-1 + θ)⁻¹)
  have ep : Ev (0 < (E : ℝ)) := by
    filter_upwards [seed_pos, b] with _ p b using lt_min p (Real.rpow_pos_of_pos b.pos _)
  refine ⟨E, ep, near_zero_iff.mp (small seed_tiny
    (ep.mono fun h => ⟨h.le, min_le_left ..⟩)), ?_, ?_⟩
  · filter_upwards [ep, ev_not.mpr p] with _ e h
      using ⟨(le_of_not_gt h).trans e.le, fun k => (h k).elim⟩
  · filter_upwards [ep, b] with _ e b
    exact (Real.rpow_inv_rpow b.pos.le f.ne).ge.trans
      (Real.rpow_le_rpow_of_nonpos e (min_le_right ..) f.le)

/-! ### Reading the evolution -/

lemma sub_Ico {x y : ℝ} (h : x < y) : Icc 0 x ⊆ Ico 0 y :=
  fun _ k => ⟨k.1, k.2.trans_lt h⟩

/-- Slab companion. Has metric/Weyl identification for late times. -/
structure Image (k : ℕ) (L : Hy ℝ) (g : Hy Reel) (a : Hy Rep) : Prop where
  panel : Panel k (Ico 0 L) a
  reflects : Ev (∀ x ∈ tube, x 0 ∈ Ioo 3 L → ReflectsAt g a x)

section

variable [Soft.Geo.Atlas] [Adapter.RawAPI] [TransformAPI] [GeoExterior]
  [BridgeAPI] [ConformalAPI]

lemma late_reflect {g : Reel} {L : ℝ} (f : Out.Fine 1 L g)
    (b : Rep) {x : V 4} (ht : x 0 ∈ Ioo 3 L) :
    ReflectsAt g (weld b (window g)) x := by
  have e := weld_after (a := b) (b := window g) ht.1.le
  refine ⟨(f.window_cd x).congr_of_eventuallyEq e, ?_, fun z => ?_⟩
  · rw [e.eq_of_nhds, window_eq, Raw.metric, ← pull_mul]
    rfl
  · rw [Coord.weyl_congr e]
    exact (f.interior z ⟨lt_trans (by norm_num) ht.1, ht.2⟩).2 z

lemma grow [StartAPI] [Soft.Geo.Quantitative] [Soft.Geo.Theory]
    [CurvatureAPI] [SurfaceAPI]
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) (k : ℕ)
    {a : Hy Rep} (h : ∀ n, Panel n batch a)
    {E : Hy ℝ} (pos : Ev (0 < (E : ℝ))) (tiny : E ≺ 1) :
    ∃ (u g : Hy Reel) (L ε x : Hy ℝ) (c : Hy Rep),
      Passage θ k u E g L ε x ∧ Image k L g c ∧ Ev (c.data = a.data) := by
  obtain ⟨b, o, e⟩ := normalize h
  obtain ⟨u, l, n, m⟩ := In.start o
  obtain ⟨g, L, ε, x, p⟩ := StartAPI.grow hθ k l n pos tiny
  obtain ⟨out, f⟩ := Out.panel p.live p.tiny
  refine ⟨u, g, L, ε, x, weld b (window g), p, ⟨weld_panel (o.panel k) out ?_,
    f.mono fun f _ _ => late_reflect f _⟩, e.mono fun e => (weld_data ..).trans e⟩
  filter_upwards [p.agrees, m] with i h m r hr ht
  exact (window_congr (h (ball_mem hr (Ioo_subset_Icc_self ht)))).trans (m _ hr
    ⟨le_trans (by norm_num [In.lo]) ht.1.le, ht.2.le.trans (by norm_num [In.hi])⟩)

end

lemma duration [InitialAPI] [Sweep.PaneAPI] [Charge.API] [Wall.FGAPI] [WeighAPI]
    {θ : ℝ} {k : ℕ} {u g : Hy Reel} {E L ε x : Hy ℝ} {c : Hy Rep}
    (p : Passage θ (k + 1) u E g L ε x) (im : Image (k + 1) L g c)
    (price : Ev (Price E c.data)) :
    Ev ((E : ℝ) ^ (-1 + θ) < L) ∧ Ev (0 ≤ c.data.charges.1) := by
  have ht : Ev (x ∈ Ioo 3 L) := by
    filter_upwards [p.fits] with _ h
    exact ⟨lt_of_lt_of_le (by norm_num) h.1, (lt_add_one _).trans_le h.2⟩
  have pos : Ev (0 ≤ (x : ℝ)) := ht.mono fun h => le_trans (by norm_num) h.1.le
  have cons : Ev (c.data.charges = charges c.stress x) := by
    have r := im.panel.raw (ht.mono fun h => sub_Ico h.2)
    filter_upwards [r, pos] with _ h pos using conserve h pos
  have e : Ev (energy c.data = |(charges c.stress x).1|) :=
    cons.mono fun h => congrArg (fun q : ChargeVec => |q.1|) h
  have q := WeighAPI.coercive (p.live.mono fun l => l.mono (by norm_num) le_rfl)
    ht im.reflects e p.eps_pos p.eps_tiny (fun w h => p.price w (by omega))
  have d : (E : ℝ) ^ (-1 + θ) ≺ L ∧ ε ^ 3 ≺ E := by
    refine p.duration (q.1.trans (.of_le ?_ ?_))
    · exact p.eps_pos.mono fun h => mul_nonneg (sq_nonneg _)
        (add_nonneg (abs_nonneg _) (pow_nonneg h.le _))
    · exact price.mono fun h => mul_le_mul_of_nonneg_left
        (add_le_add_left h.1 _) (sq_nonneg _)
  constructor
  · filter_upwards [d.1.lt, pos, ht] with _ h pos ht
    exact (le_abs_self _).trans_lt (h.trans_eq (abs_of_pos (pos.trans_lt ht.2)))
  · by_contra no
    have neg := (ev_not.mpr no).mono lt_of_not_ge
    have exactPrice : Ev (E = energy c.data) := (price.and neg).mono fun h =>
      h.1.2 (abs_pos.mpr h.2.ne)
    exact d.2 ((Ultra.Bound.of_ev_eq exactPrice).trans
      (q.2 ((cons.and neg).mono fun h => h.1 ▸ h.2)))

/-- The comparison for power-law optimality (ADa2). -/
public theorem sharp
    [Lor.PathTheory] [Lor.LimitAPI]
    [InitialAPI] [Sweep.PaneAPI] [Sweep.Gloss] [Charge.API] [Wall.FGAPI]
    [GeoCurveTheory] [Soft.Geo.Atlas] [Soft.Geo.Quantitative] [Soft.Geo.Theory]
    [Adapter.RawAPI] [TransformAPI] [GeoExterior] [BridgeAPI]
    [CurvatureAPI] [SurfaceAPI] [ConformalAPI]
    [StartAPI] [WeighAPI] : Sharp := by
  refine ⟨reduction fun θ hθ k δ d => ?_⟩
  by_contra! no
  obtain ⟨a, T, b, h⟩ := boot no
  obtain ⟨E, pos, tiny, price, target⟩ := priced hθ.2 b (tiny_energy (h 10))
  obtain ⟨u, g, L, ε, x, c, p, im, e⟩ := grow hθ (k + 1) h pos tiny
  obtain ⟨dur, sign⟩ := duration p im ((price.and e).mono fun h => h.2.symm ▸ h.1)
  have sub : Ev (Icc 0 T ⊆ Ico 0 L) := (target.and dur).mono fun h =>
    sub_Ico (h.1.trans_lt h.2)
  have pan := im.panel.lower (Nat.le_succ k)
  have abs : Ev False := by
    have lo := (near_zero_iff.mpr (tiny_energy (h 10))).tendsto.eventually (ge_mem_nhds d)
    filter_upwards [b, e, pan.raw sub, pan.bound sub d, lo, sign] with i b e r v lo sign
      using b.fail (e ▸ sign) lo ⟨c, e, r, v⟩
  obtain ⟨_, f⟩ := abs.exists
  exact f

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Porch.sharp

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Porch
