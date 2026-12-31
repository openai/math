module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Branch

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMotionBound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Step -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearTrace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Crop -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustPolyBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IsStable -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Bounds for periodic linearized solutions

* `Host.blockCost`, `PolyHost.blockCost`: putting the Propagator trace bound (`Cost`)
  into a directly usable form for real solutions, lab frame. Includes undoing the
  alignment on all the relevant jets.
* `Grid.Works.orbit_bound` and `Play.Stable.orbit_bound`: periodic estimates, via
  block estimates and the bordered estimate (use bounded inverse on the seam).
* Also `Play.Stable.restrict`, stability when shrinking the outflow domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
open scoped Accelerate FastAdditive
open scoped SpectralMemo -- internal

@[expose] public section

open Set
open Aug renaming workHi_working → wkHi -- internal

namespace Play

variable {c : Source.Config} {p : Play c} {B : Set (X 3)}

structure OrbitBound (p : Play c) (u : Feed ℝ) (x : Run c ℝ) (r : ℝ) : Prop where
  state (t) : (p.linState u x t).Bd (workHi c) r
  slots (w : List Unit) (hw : w.length ≤ c.W) (t) : ‖pds w x.slots t‖ ≤ r
  g (w : List (Fin 4)) (hw : w.length ≤ c.W) (y) (hy : y ∈ p.domain) : ‖pds w x.g y‖ ≤ r

structure BlockBound (p : Play c) (I : Set ℝ) (k : ℕ) (u : Feed ℝ) (x : Run c ℝ) (r : ℝ) : Prop where
  state (t : ℝ) (ht : t ∈ I) : (p.linState u x t).Bd k r
  slots (w : List Unit) (hw : w.length ≤ c.W) (t) (ht : t ∈ I) : ‖pds w x.slots t‖ ≤ r
  g (w : List (Fin 4)) (hw : w.length ≤ c.W) (y) (hy : y ∈ p.lab I) : ‖pds w x.g y‖ ≤ r

/-- State and lab-frame cost bound against feed and Cauchy data. Uniform over
blocks (up to a period); for the free propagator, even uniformly in starting time. -/
def BlockCostFor (p : Play c) (move : Bool) (B : Set (X 3)) (k : ℕ) (M : ℝ) : Prop :=
  ∀ (free : Bool) (a b : ℝ), p.Window free a b → a < b →
    ∀ (u : Feed ℝ) (x) (v : State c) (r : ℝ),
      p.LinWith free (Icc a b) u x → Source.Valid u.profile → (bif move then True else u.speed = 0) →
      u.Bound c B (k + 500) r → Snap.Agree (p.slice a) (p.linSnap u x a).ofReal v.decode →
      v.Bd k r → v.Real → p.BlockBound (Icc a b) k u x (M*r)

/-- Fixed-speed block cost. -/
def BlockCost (p : Play c) (B : Set (X 3)) (k : ℕ) (M : ℝ) : Prop :=
  p.BlockCostFor false B k M

-- begin internal

noncomputable section
open scoped Sat.Tactic Source.Config
open Filter Topology

/-! ## Undoing the alignment at the level of jets -/

private theorem lab_eq (hp : p.Host) (x : Run c ℝ) (y : X 4)
    (hg : DifferentiableAt ℝ p.g y) (hx : DifferentiableAt ℝ x.g y) :
    x.g y = p.linG x (p.psi y) - fderiv ℝ p.g y (displace p x (p.psi y)) := by
  rw [linG_eq (hp.solves.charts.pose_valid _), hp.solves.charts.phi_psi, add_sub_cancel_right]
  · rwa [hp.solves.charts.phi_psi]
  · rwa [hp.solves.charts.phi_psi]

private theorem mid1 [c.Ready] : c.W + 1 ≤ mid c := by budget c []
private theorem mid4 [c.Ready] : 4*c.W + 1 ≤ mid c := by budget c []
private theorem watch_W [c.Ready] : (c.W : ℕ∞) + 1 ≤ watch c := by budget c []

private theorem lab_sym [c.Ready] {K L : Scale} {s : Stage} {q : ℋ (Play c)}
    (hq : PolyBase K s q) (hL : L.Bd 0 K.val) (hp : Ev q.Host)
    {x : ℋ (Run c ℝ)} {y : ℋ (X 4)} (hy : Ev (y ∈ q.domain)) {r : ℋ ℝ}
    (hr : Ev (CAt c.W x.g y))
    (hxs : L.g.Sym c.W x.slots ((q.psi y) 0) 1 r)
    (hxg : L.g.Sym c.W (q.linG x) (q.psi y) 1 r) :
    L.g.Sym c.W x.g y 1 r := by
  have k := le_self_add.trans (watch_W (c := c))
  have hf := ((hq.psi_drift hL y).lower k).fits_one
  have hj : L.g.Sym c.W (displace q x) (q.psi y) 1 r := by
    refine displace_cost .refl ((hq.slots_sym hL _).lower k).fst.fst ?_ hxs
    obtain ⟨a, ha, hv⟩ := hq.slots ((q.psi y) 0)
    exact (ha.post continuousAt_fst.fst).safe (Source.Pose.isOpen_valid.mem_nhds hv)
  have hg := hq.g_sym hL hy
  have herr := (hg.drift.fderiv_one watch_W).eval (hj.comp hf)
  simp only [one_mul] at herr
  refine ((hxg.comp hf).sub herr).congr ?_
  evt [hp, hr, hy]
  have hreg := hp.solves.reg.g y ((Charts.lab _).mpr ⟨hy, trivial⟩)
  filter_upwards [hr.ev_nat, hreg.ev_nat] with a ha hg
  exact lab_eq hp x a (hg.diff (by budget c [])) (ha.diff (by budget c []))

/-! Compare the lab-frame fields to the aligned record on any positive-length
block. The factor here is uniform and at worst polynomial. -/

private def Compare (p : Play c) (M : ℝ) : Prop :=
  ∀ w : List (Fin 4), w.length ≤ c.W → ∀ (a b : ℝ) (x : Run c ℝ) (y : X 4),
    a < b → p.Reg (Icc a b) c.W x → y ∈ p.lab (Icc a b) →
      ‖pds w x.g y‖ ≤ M * ‖p.linTrace p.toStage (Icc a b) c.W x‖

private theorem mkSym {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι] {f : ℋ (E → F)} {x : ℋ E}
    {k : ℕ} {r : ℋ ℝ} {L : Scale}
    (h : Ev (CAt k f x ∧ ∀ w : List ι, w.length ≤ k → ‖pds w f x‖ ≤ r)) :
    L.g.Sym k f x 1 r := by
  refine .of_one_cost (UCAt.of_ev (h.mono fun h => h.1)) fun w hw _ => Gauge.Dom.of_le ?_
  evt [h]
  exact (h.2 w (by exact_mod_cast hw)).trans (le_abs_self _)

/-- Allowing *any* bigger scale as the comparison constant: any derivative anywhere
on any block has to obey it, by the symbol bound. Saturation (next lemma) then
gives a comparison even at a polynomial scale. -/
private theorem compare_bigger [c.Ready] {K L : Scale} {s : Stage} {q : ℋ (Play c)}
    (hq : PolyBase K s q) (hp : Ev q.Host) (hL : L.Bd 0 K.val) :
    Ev (Compare q L.val) := by
  unfold Compare
  refine Ev.forall_words fun w hw => ?_
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro a b x y hab hx hy
  have hd : Ev (q.psi y ∈ q.slab (Icc a b)) := by
    evt [hp, hy]
    obtain ⟨z, hz, he⟩ := hy
    rw [← he, hp.solves.charts.psi_phi]
    exact hz
  have ht : L.g.Sym c.W x.g y 1 ‖q.linTrace q.toStage (Icc a b) c.W x‖ := by
    refine lab_sym hq hL hp (hy.mono fun h => ((Charts.lab _).mp h).1)
      (by evt [hx, hy]; exact hx.g _ hy) (mkSym ?_) (mkSym ?_)
    · evt [hp, hab, hx, hd]
      exact ⟨hx.slots _ hd.2, fun v hv =>
        (((hp.linTrace hab mid1 hx).norm_le (norm_nonneg _)).mp le_rfl).2 v hv _ hd.2⟩
    · evt [hp, hab, hx, hd]
      exact ⟨hp.linG_reg mid1 hx _ hd, fun v hv =>
        (((hp.linTrace hab mid1 hx).norm_le (norm_nonneg _)).mp le_rfl).1 v hv _ hd⟩
  have hdom := ht.bound_one w (by exact_mod_cast hw)
  simpa only [abs_norm, Real.rpow_one] using hdom 1 zero_lt_one

private theorem compare [c.Ready] {K : Scale} {s : Stage} {q : ℋ (Play c)}
    (hq : PolyBase K s q) (hp : Ev q.Host) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (1 < M ∧ Compare q M) := by
  by_contra h
  obtain ⟨L, hL, hfail⟩ := K.exists_bigger (fun L => Ev (¬ Compare q L.val)) (by sati) (by
    intro z hz
    refine Ev.not_iff.mpr fun h' => h ⟨_, hz, ?_⟩
    evt [h']
    exact ⟨(K.enlarge z).one_lt, h'⟩)
  exact Ev.not_iff.mp hfail (compare_bigger hq hp hL)

/-! ## Partial and full blocks -/

variable [c.Ready]

private theorem trace_bound (hp : p.Host)
    {a b : ℝ} (hab : a < b) {x : Run c ℝ} (hx : p.Reg (Icc a b) c.W x) {y : Run c ℂ}
    (hy : p.Reg (Icc a b) (4*c.W) y) (he : p.Same (Icc a b) x y.re) :
    ‖p.linTrace p.toStage (Icc a b) c.W x‖ ≤ ‖p.linTraceC p.toStage (Icc a b) (4*c.W) y‖ := by
  have hW : c.W ≤ 4*c.W := by omega
  rw [hp.linTrace_congr hab mid1 le_rfl hx (hy.re.lower hW) he]
  rw [(hp.linTrace hab mid1 (hy.re.lower hW)).norm_le (norm_nonneg _)]
  obtain ⟨hg, hs⟩ := ((hp.linTrace hab mid4 hy.re).norm_le (norm_nonneg _)).mp
    (norm_fst_le (p.linTraceC p.toStage (Icc a b) (4*c.W) y))
  exact ⟨fun w hw => hg w (hw.trans hW), fun w hw => hs w (hw.trans hW)⟩

omit [c.Ready] in
private theorem allowed {u : Feed ℝ} (h : u.speed = 0) : u.ofReal.Allowed false := by
  intro _
  change Complex.ofReal ∘ u.speed = _
  rw [h]
  rfl

private theorem mk_block (hp : p.Host) {k : ℕ} (hk : Working c k)
    {L M : ℝ} (hL : 1 < L) (hl : Compare p L) {move : Bool} (hc : p.Cost move B k M)
    (ht : move = true → p.CanTune) :
    p.BlockCostFor move B k (L * (|M|+1)) := by
  intro free a b hw hab u x v r hx hφ hs hb h₀ hv hr
  rw [mul_assoc]
  have habs := (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)
  have hle₁ : M*r ≤ (|M|+1)*r := mul_le_mul_of_nonneg_right habs hb.nonneg
  have hle := hle₁.trans
    (le_mul_of_one_le_left (mul_nonneg (by positivity) hb.nonneg) hL.le)
  have hu : p.Admits k u := by
    refine ⟨⟨hφ, _, hb.force⟩, ?_⟩
    cases move
    · exact .inl hs
    · exact .inr (ht rfl)
  have huc : u.ofReal.RegC (k+500) := ⟨hu.toReg, .zero⟩
  have ha : u.ofReal.Allowed move := by
    rintro rfl
    exact allowed hs rfl
  obtain ⟨hy, he, -⟩ := hp.responseR hk hw hab hu hv.has hr
  have hxy := hp.unique hab hw hφ hx hy (Snap.agree_real.mp (h₀.trans he.symm))
  have hc₀ := (hc _ _ _ hw hab.le _ _ _ huc ha hb.ofReal hv).2 hab
  have hj := (trace_bound hp hab hx.reg
    ((hp.response hk hw hab hu.ofReal hv.has).2.2.lower (by omega)) hxy).trans hc₀
  constructor
  · intro t ht
    have hh := hp.holds hk hw hab hu hv.has hx h₀ ht
    have hwt : p.Window free a t := ⟨ht.2.trans hw.short, hw.start⟩
    rw [linState, hh.encode_eq hp.stage hk.five]
    exact (hc _ _ _ hwt ht.1 _ _ _ huc ha hb.ofReal hv).1.mono hle
  · exact (((hp.linTrace hab mid1 hx.reg).norm_le
      ((norm_nonneg _).trans (hj.trans hle))).mp (hj.trans hle)).2
  · intro w hw y hy
    exact (hl w hw _ _ x y hab hx.reg hy).trans
      (mul_le_mul_of_nonneg_left (hj.trans hle₁) (zero_lt_one.trans hL).le)

end

-- end internal

variable [c.Ready]

theorem Host.blockCostFor (hp : p.Host) (hB : Box B) {k : ℕ} (hk : Working c k)
    {move : Bool} (ht : move = true → p.CanTune) :
    ∃ M, 0 < M ∧ p.BlockCostFor move B k M := /-impl-/ by
  obtain ⟨M, -, hc⟩ := hp.cost hB hk ht
  obtain ⟨L, -, hL⟩ := compare (PolyBase.of_const hp Ep.K) (Ev.all hp)
  obtain ⟨i, hL, hl⟩ := Filter.Eventually.exists hL
  exact ⟨_, mul_pos (zero_lt_one.trans hL) (by positivity), mk_block hp hk hL hl hc ht⟩

theorem Host.blockCost (hp : p.Host) (hB : Box B) {k : ℕ} (hk : Working c k) :
    ∃ M, 0 < M ∧ p.BlockCost B k M := /-impl-/
  hp.blockCostFor hB hk (move := false) (by simp)

end Play

variable {c : Source.Config} [c.Ready] {B : Set (X 3)}

theorem PolyHost.blockCost {K : Scale} {s : Stage} {p : ℋ (Play c)}
    (hp : PolyHost K s p) (hB : Box B) {k : ℕ} (hk : Working c k) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (0 < M ∧ p.BlockCost B k M) := /-impl-/ by
  obtain ⟨M, hM, hc⟩ := hp.cost hB hk
  obtain ⟨L, hL, hl⟩ := Play.compare hp.toPolyBase hp.host
  refine ⟨L * (|M| + 1), hL.mul (hM.norm.add (K.const_bd _).modt), ?_⟩
  evt [hp.host, hc, hl] with hp hc hl
  exact ⟨mul_pos (zero_lt_one.trans hl.1) (by positivity),
    Play.mk_block hp hk hl.1 hl.2 hc (by simp)⟩

/-! ## Orbit estimates -/

namespace Play

variable {p : Play c} (hp : p.Host)
include hp
variable {u : Feed ℝ} {x : Run c ℝ} (hx : p.LinOrbit u x)
  (hu : p.Admits (workHi c) u)
include hx hu

theorem LinOrbit.holds_high (t) :
    p.Holds (workHi c) t (p.linSnap u x t).ofReal (p.linState u x t) := /-impl-/
  hp.stage.holds_encode five_workHi
    (hx.data_high hp wkHi (by rwa [max_eq_right work_working.2]) t)

-- begin internal

private theorem extend_bound {r R M : ℝ} {move : Bool}
    (hc : p.BlockCostFor move B (workHi c) M)
    (hs : bif move then True else u.speed = 0)
    (hu' : u.Bound c B (workHi c + 500) r) (hz : (p.linState u x 0).Bd (workHi c) r)
    (hle : M*r ≤ R) : p.OrbitBound u x R := by
  have hh := hx.holds_high hp hu 0
  have hb := hc _ _ _ .step hp.stage.pos _ _ _ _ (hx.lin.mono (subset_univ _))
    hu.profile hs hu' hh.agree hz (hh.real hp.stage five_workHi)
  have shift (t) : ∃ m : ℤ, t + m • p.L ∈ p.block := by
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hp.stage.pos t 0
    rw [zero_add] at hm
    exact ⟨_, Ico_subset_Icc_self hm⟩
  constructor
  · intro t
    obtain ⟨m, hm⟩ := shift t
    have he := (hx.holds_high hp hu t).shift hp.stage m
    rw [← zsmul_eq_mul, ← (hx.snap_periodic' hp).zsmul m t] at he
    rw [he.unique hp.stage five_workHi (hx.holds_high hp hu _)]
    exact (hb.state _ hm).mono hle
  · intro w hw t
    obtain ⟨m, hm⟩ := shift t
    have h := hb.slots w hw _ hm
    rw [← CBd.pds_translate, funext (hx.slots.zsmul m)] at h
    exact h.trans hle
  · intro w hw y hy
    obtain ⟨m, hm⟩ := hp.to_lab hy
    have h := hb.g w hw _ hm
    rw [← CBd.pds_translate, funext (Function.Periodic.zsmul hx.g m)] at h
    exact h.trans hle

-- end internal

/-- Even allowing speed variations, orbit bounds with no uniformity need only
admissibility. Both state regularity and the flow bounds lift to workHi. -/
theorem LinOrbit.some_orbit_bound : ∃ C, p.OrbitBound u x C := /-impl-/ by
  obtain ⟨B, r, hB, hb⟩ := hu.toReg.bounded c
  obtain ⟨move, ht, hs⟩ : ∃ move : Bool, (move = true → p.CanTune) ∧
      (bif move then True else u.speed = 0) := hu.turn.elim
    (fun h => ⟨false, by simp, h⟩)
    (fun h => ⟨true, fun _ => h, trivial⟩)
  obtain ⟨M, -, hc⟩ := hp.blockCostFor hB wkHi ht
  exact ⟨_, extend_bound hp hx hu hc hs (hb.mono (le_max_left ..))
    ((hx.holds_high hp hu 0).has.bd.mono (le_max_right ..)) le_rfl⟩

end Play

namespace Play

-- begin internal

private theorem seam {p : Play c} (hp : p.Host) {n : ℕ} {g : Grid c n}
    (hg : g.Works p) (hB : Box B) :
    ∃ M : ℝ, 0 < M ∧ ∀ (u : Feed ℝ) (z : X n) (x) (r),
      p.LinOrbit (u + g.control z) x →
      g.read (p.linState (u + g.control z) x 0) z = 0 →
      p.Admits (workHi c) u → u.speed = 0 → u.Bound c B (workHi c + 500) r →
      ‖z‖ ≤ M*r ∧ (p.linState (u + g.control z) x 0).Bd (workHi c) (M*r) := by
  obtain ⟨Bord, hb⟩ := hg.border hp wkHi work_working.2
  let T := Bord.symm.toContinuousLinearMap
  obtain ⟨C, hC, hc⟩ := hp.cost hB wkHi (move := false) (by simp)
  refine ⟨(‖T‖+1)*C, by positivity, ?_⟩
  intro u z x r hx hr hu hs hbound
  have hz : p.Admits (workHi c) (g.control z) := .ofProfile (hg.valid _)
  have hh := hx.holds_high hp (hu.add hz) 0
  let v := (p.linState (u + g.control z) x 0).realBundle (workHi c)
  have hv : v.raw = _ := State.raw_realBundle hh.has (hh.real hp.stage five_workHi)
  obtain ⟨ha₁, ha₂⟩ := hb (v, z)
  dsimp only at ha₁ ha₂
  rw [hv] at ha₁ ha₂
  have ha : (Bord (v, z)).1.raw = p.stepR u 0 := by
    rw [ha₁, sub_eq_iff_eq_add, ← hp.stepR_add wkHi hu ((level c).has_zero _) hz hh.has, zero_add]
    exact (hx.step hp ((hu.add hz).lower work_working.2)).symm
  have hallow := allowed hs
  have ht : ‖Bord (v, z)‖ ≤ C*r := by
    rw [Prod.norm_def, ha₂, hr, norm_zero, max_eq_left (norm_nonneg _)]
    change (level c).norm _ (Bord (v, z)).1.raw ≤ _
    rw [ha]
    exact (hc _ _ _ .step hp.stage.pos.le u.ofReal _ _ ⟨hu.toReg, .zero⟩ hallow hbound.ofReal
      (((level c).bd_zero _).mono hbound.nonneg)).1.norm_le
  have ht' : ‖(v, z)‖ ≤ (‖T‖+1)*C*r := by
    rw [mul_assoc, ← Bord.symm_apply_apply (v, z)]
    exact (T.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) ht
      (norm_nonneg _) (by positivity))
  rw [Prod.norm_def, max_le_iff] at ht'
  refine ⟨ht'.2, ?_⟩
  rw [← hv]
  exact v.val.bd.mono ht'.1

-- end internal

end Play

/-- Estimate on a grid-parametrized orbit using zero readout. -/
theorem Grid.Works.orbit_bound {n : ℕ} {g : Grid c n} {p : Play c}
    (hg : g.Works p) (hp : p.Host) (hB : Box B) :
    ∃ M : ℝ, 0 < M ∧ ∀ (u : Feed ℝ) (z : X n) (x) (r),
      p.LinOrbit (u + g.control z) x →
      g.read (p.linState (u + g.control z) x 0) z = 0 →
      Source.Valid u.profile → u.speed = 0 → u.Bound c B (workHi c + 500) r →
      ‖z‖ ≤ M*r ∧ p.OrbitBound (u + g.control z) x (M*r) := /-impl-/ by
  obtain ⟨D, hD, hbox⟩ := hg.box
  obtain ⟨K, hK⟩ := hg.knob_bd hbox (workHi c + 500)
  obtain ⟨C, hC, hc⟩ := hp.blockCost (hB.union hD) wkHi
  obtain ⟨M, hM, hm⟩ := Play.seam hp hg hB
  let R := max M (1 + |K| * M)
  refine ⟨max M (C*R), lt_of_lt_of_le hM (le_max_left ..), ?_⟩
  intro u z x r hx hr hφ hs hb
  have hu : p.Admits (workHi c) u := ⟨⟨hφ, _, hb.force⟩, .inl hs⟩
  have hz : p.Admits (workHi c) (g.control z) := .ofProfile (hg.valid _)
  obtain ⟨hz₁, hz₂⟩ := hm u z x r hx hr hu hs hb
  have hle : r + K*‖z‖ ≤ R*r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hb.nonneg)
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul (le_abs_self _) hz₁ (norm_nonneg _) (abs_nonneg _))
  have hzero : (u + g.control z).speed = 0 := by
    change u.speed + 0 = 0; rw [hs, zero_add]
  refine ⟨hz₁.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hb.nonneg),
    Play.extend_bound hp hx (hu.add hz) hc hzero
      (((hb.widen subset_union_left).add ((hK z).widen subset_union_right)).mono hle)
      (hz₂.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hb.nonneg)) ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hb.nonneg

namespace Play
variable {p : Play c}

theorem Stable.orbit_bound (hs : p.Stable) (hp : p.Host) (hB : Box B) :
    ∃ M : ℝ, 0 < M ∧ ∀ (u : Feed ℝ) (x) (r),
      p.LinOrbit u x → Source.Valid u.profile → u.speed = 0 →
      u.Bound c B (workHi c + 500) r → p.OrbitBound u x (M*r) := /-impl-/ by
  obtain ⟨M, hM, hm⟩ := (hs.grid hp).orbit_bound hp hB
  refine ⟨M, hM, fun u x r hx hφ hspeed hb => ?_⟩
  specialize hm u 0 x r
  rw [show (Grid.empty c).control 0 = 0 from rfl, add_zero] at hm
  exact (hm hx (Subsingleton.elim ..) hφ hspeed hb).2

/-! ## Restriction -/

-- begin internal

private theorem restrict_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E →L[ℂ] E} (ha : IsStable A) (h : ∀ x, B (A x) = B (B x)) : IsStable B := by
  have hh : SemiconjBy B A B := ContinuousLinearMap.ext h
  have ht := (ha.tendsto.const_mul B).norm
  rw [mul_zero, norm_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨n+1, by rw [pow_succ, ← (hh.pow_right n).eq]; exact hn⟩

-- end internal

/-- Restriction to a smaller outflow domain preserves stability. -/
theorem Stable.restrict (hs : p.Stable) (hp : p.Host) {d : Set (X 4)} (h : d ⊆ p.D)
    (hq : ({ p with D := d } : Play c).Host) :
    ({ p with D := d } : Play c).Stable := /-impl-/ by
  change (p.crop d).Host at hq
  refine (hq.stable_iff wkHi).mpr (restrict_aux ((hp.stable_iff wkHi).mp hs) ?_)
  -- Evolving on the original then on the cropped domain is the same
  -- as evolving twice on the cropped domain.
  intro x
  apply HScale.Space.ext
  rw [hq.mono_val wkHi, hq.mono_val wkHi ((p.crop d).mono _ x),
    ← hq.mon_project wkHi (p.mono _ x).property, hp.mono_val wkHi, hq.mono_val wkHi,
    Crop.mon h hp hq wkHi x.property]

end Play

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
