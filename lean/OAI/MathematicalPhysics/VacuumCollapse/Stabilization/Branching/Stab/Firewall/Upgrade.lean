module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonParameter

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonShift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall

/-!
# The firewall upgrade

Apply the firewall at chamber fields. This includes:
* quantifying horizon motion and upgrading the geometry for the
  firewall;
* comparing **differentiated** measurements by an additional tiny
  variation;
* transplantation (fields → physical shells);
* preserving the device.
-/

set_option autoImplicit false

noncomputable section

/-!
## Basic firewall bounds
-/

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open _root_.Filter _root_.Set SmoothBranching.Ultra Cal
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

section

variable [SiteCore] {e : Env} {b : Shell} {a g : Hy Shell} {δ : Hy ℝ}

lemma Cover.j_le (h : Cover e b a g δ) : (e.farm.j : ℕ∞ω) ≤ depth e := by
  exact_mod_cast (show e.farm.j ≤ depth e by upar at h.header.farm.turf.tower)

lemma Cover.depth_le (h : Cover e b a g δ) : e.eastDepth ≤ depth e := by
  rw [Env.eastDepth, h.depth_eq]
  upar at h.header.farm.turf.tower

omit [SiteCore] in
/-- The collar really is open (despite the angular coordinates at the
center). -/
lemma isOpen_collar {r : ℝ} (hr : 0 ≤ r)
    (hv : b.rev.sheet.Valid b.rev.i) : IsOpen (collar b r) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  by_cases h : sp z = 0
  · have hn : b.rev.sheet.gap z < 0 := by
      rw [Geometry.Sheet.gap, RadGraph.gap, h, rad_zero, sub_neg]
      exact hv.pos _ _
    exact (hv.radGraph_reg.eventually_neg (mem_univ _) hn).mono fun _ hy => hy.trans_le hr
  · exact (hv.radGraph_reg.cd_gap (mem_univ _) h).continuousAt (gt_mem_nhds hz)

end

/-!
## Pace of horizon motion through a slow move

To have a moving collar in the Ho4 firewall we quantify how far the
slow proxy horizon can move, compared with the size of the collar. We
use smooth continuation with one finite-dimensional parameter, and
the strict bunching hypothesis. If a metric increment divided by the
desired tolerance tends smoothly to zero, then state displacement
is less than the tolerance; we need just radius displacement here.
-/

namespace Pace

open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet

variable {b : Shell} {g : Hy Shell} {δ : Hy ℝ}

/-- Interpolate; to be evaluated at the tolerance δ. -/
def metric (b g : Shell) (δ t : ℝ) : Bichar.Met :=
  b.i + t • (δ⁻¹ • (g.i - b.i))

lemma metric_symm (b g : Shell) (δ t : ℝ) (z : V 4) : (metric b g δ t z).IsSymm :=
  (Cyl.back_symm ..).add ((((Cyl.back_symm .i g.g z).sub
    (Cyl.back_symm .i b.g z)).smul δ⁻¹).smul t)

lemma metric_start (b g : Shell) (δ : ℝ) : metric b g δ 0 = b.i := by
  rw [metric, zero_smul, add_zero]

lemma metric_end (b g : Shell) {δ : ℝ} (h : 0 < δ) : metric b g δ δ = g.i := by
  rw [metric, smul_inv_smul₀ h.ne', add_sub_cancel]

structure Trial (b : Shell) (g : Hy Shell) (δ : Hy ℝ) : Prop where
  valid : b.sheet.Valid b.i
  periodic : b.sheet.Periodic b.i b.P
  strict : b.sheet.Strict b.i (-1) 5
  band : IBand b.sheet
  cd : ContDiff ℝ 5 b.i
  pace (z) : TendsCAt 5 uf (fun _ => δ⁻¹ • (g.i - b.i)) 0 z
  period : Ev (Bichar.shift b.P g.i = g.i)
  unique : Ev (∀ h : Sheet, h.Valid g.i → IBand h → h = g.sheet)
  pos : Ev (0 < δ)
  tiny : Near (𝓝 0) δ

namespace Trial

variable (h : Trial b g δ)
include h

lemma interpolate (p : ℝ × V 4) :
    TendsCAt 5 uf (fun _ z => metric b g δ z.1 z.2) (fun z => b.i z.2) p := by
  have hb : TendsCAt 5 uf (fun _ => b.i) b.i p.2 := h.cd.contDiffAt.tendsCAt
  have hg := (tendsCAt_fst (p := p)).smul (h.pace p.2).snd'
  refine (hb.snd'.add hg).congr (.of_forall fun _ => rfl) ?_
  exact .of_forall fun z => by simp only [Pi.zero_apply, smul_zero, add_zero]

lemma matchAt (s) (x) (_ : rad x = 1) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), b.sheet.pt s x),
      FamilyMatchAt 2 (fun _ => b.i) (metric b g δ) p := by
  have hc := (h.interpolate (0, b.sheet.pt s x)).contDiffAt.continuousAt
  have hs := (h.valid.lives s x s).start.1.sliced
  filter_upwards [hc.tendsto.eventually_sliced hs
    (.of_forall fun _ => Cyl.back_symm ..)] with p hp
  exact ⟨h.interpolate p, hp, (h.interpolate p).tendsto.eventually_sliced hp
    (.of_forall fun _ => metric_symm ..)⟩

lemma persist [ParameterAPI] :
    Ev ((b.sheet.persist g.i).Valid g.i ∧ (b.sheet.persist g.i).Periodic g.i b.P) ∧
    ∀ s x, rad x = 1 → TendsCAt 1 uf
      (fun _ z => (b.sheet.persist (metric b g δ z.1)).state z.2)
      (fun z => b.sheet.state z.2) (0, s, x) := by
  have hp : ∀ᶠ y in uf ×ˢ 𝓝 (0 : ℝ), Bichar.shift b.P (metric b (@g y.1) (@δ y.1) y.2) =
      metric b (@g y.1) (@δ y.1) y.2 := by
    filter_upwards [tendsto_fst.eventually h.period] with ⟨i, t⟩ hi
    change Bichar.shift b.P b.i +
      t • δ⁻¹ • (Bichar.shift b.P g.i - Bichar.shift b.P b.i) = _
    rw [hi, h.periodic.metric]; rfl
  obtain ⟨_, _, _, u, v⟩ := ParameterAPI.family
    (G₀ := fun _ : ℝ => b.i) le_rfl (by norm_num : |(-1 : ℝ)| = 1)
    h.valid h.periodic h.strict (.of_forall fun _ => h.periodic.metric) hp h.matchAt
  constructor
  · have ht : Tendsto (fun i => i) uf uf := tendsto_id
    filter_upwards [(ht.prodMk h.tiny.tendsto).eventually u, h.pos] with i hi hpos
    rw [metric_end _ _ hpos] at hi
    exact ⟨hi.valid, hi.periodic⟩
  · intro s x hx
    have hv := v.self_of_nhds s x hx
    rw [h.valid.persist] at hv
    exact hv.of_le (by decide)

variable [ParameterAPI]

/-- The caller supplies an open radius constraint; we use it for the
band in the sheet uniqueness test. Estimate at converging seam points. -/
lemma motion {U : Set ℝ} (hu : IsOpen U)
    {y : Hy (ℝ × V 3)} {s : ℝ} {x : V 3} (hy : Near (𝓝 (s, x)) y)
    (hx : rad x = 1) (hm : b.sheet.r s x ∈ U) :
    Ev ((b.sheet.persist g.i).r y.1 y.2 ∈ U ∧
      dist ((b.sheet.persist g.i).r y.1 y.2) (b.sheet.r y.1 y.2) < δ) := by
  have hf := (tendsCAt_id.prodMk (tendsCAt_const hy.tendsto)).andThen
    (h.persist.2 s x hx).fst
  have ha := (hf.tendsto_apply h.tiny.tendsto).eventually (hu.eventually_mem hm)
  have hb := hf.uf_secant h.tiny (show Near (𝓝 (0 : ℝ)) 0 from tendsto_const_nhds)
    (M := 1/2) (by simp)
  filter_upwards [ha, hb, h.pos] with i ha hb hpos
  rw [metric_end _ _ hpos] at ha hb
  rw [metric_start, h.valid.persist, dist_zero_right, Real.norm_of_nonneg hpos.le] at hb
  exact ⟨ha, hb.trans_lt (mul_lt_of_lt_one_left hpos (by norm_num))⟩

omit h [ParameterAPI] in
lemma move {m : Bichar.Met} {h : Sheet} {P : ℝ} (hp : h.Periodic m P) (hc : h.Canonical)
    (s : ℝ) (n : ℤ) (x : V 3) :
    h.r (s + n • P) x = h.r s (angle x) := by
  unfold Sheet.r
  rw [hc]
  have hp' : Function.Periodic (fun s => h.state (s, x)) P :=
    fun t => congrArg (fun k : Sheet => k.state (t, x)) hp.sheet
  exact congrArg Prod.fst (hp'.zsmul n s)

lemma motion_all {U : Set ℝ} (hu : IsOpen U) (hm : ∀ s x, b.sheet.r s x ∈ U) :
    Ev (∀ t x, (b.sheet.persist g.i).r t x ∈ U ∧
      dist ((b.sheet.persist g.i).r t x) (b.sheet.r t x) < δ) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun x => ?_
  obtain ⟨s, _, a, n, ha, he⟩ := exists_move_fixed h.periodic.pos 0 t
  obtain ⟨y, hy, hx⟩ := near_of_isCompact (x := angle x) (isCompact_rad_eq 1)
    (Ev.of_forall fun {_} => rad_angle _)
  have hp := h.motion hu (ha.tendsto.prodMk_nhds hx.tendsto) hy (hm s y)
  filter_upwards [hp, he, h.persist.1] with i hp he hq
  rw [he, add_zero, move h.periodic h.valid.canonical, move hq.2 hq.1.canonical]
  exact hp

lemma result : Ev (∀ t x, dist (g.sheet.r t x) (b.sheet.r t x) < δ) := by
  have hp := h.motion_all isOpen_Ioo h.band
  filter_upwards [hp, h.unique, h.persist.1] with i hp hu hq
  rw [← hu _ hq.1 (fun t x => (hp t x).1)]
  exact fun t x => (hp t x).2

end Trial

/-- Under shell headers, motion bound for the horizon. -/
theorem motion [SiteCore] [HeaderFace] [ParameterAPI]
    {φ : Farm} {r : ℝ} (hb : Header φ r b) (hle : 5 ≤ φ.θ.M)
    (hc : ContDiff ℝ 5 b.i)
    (hg : Ev (Header φ r g)) (hp : Ev (g.P = b.P))
    (hpos : Ev (0 < δ)) (ht : Near (𝓝 0) δ)
    (hf : TendsCOn 5 uf (fun _ => δ⁻¹ • (g.i - b.i)) 0 univ) :
    Ev (∀ t x, dist (g.sheet.r t x) (b.sheet.r t x) < δ) := by
  refine Trial.result ⟨hb.setting.valid, hb.setting.periodic, ?_, hb.front.band, hc,
    fun z => hf z (mem_univ _), ?_, hg.mono fun h => h.sheet_unique, hpos, ht⟩
  · exact fun i hi => hb.strict i (hi.trans hle)
  · filter_upwards [hg, hp] with i hg hp
    rw [← hp]
    exact hg.setting.periodic.metric

end Pace

/-!
## Upgrading a cover to the firewall

First confirm the slow proxy is a strong move, so has a header. Read off
its horizon, use pace estimate to enter the moving collar, and transfer by
coincidence and uniqueness.
-/

section

open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet

namespace Cover

variable [SiteCore] {e : Env} {b : Shell} {a g : Hy Shell} {δ : Hy ℝ}
  (h : Cover e b a g δ)
include h

lemma slow : TendsCOn (depth e) uf (fun _ => g.g) b.g Cyl.X := by
  intro x hx
  have hb : TendsCAt (depth e) uf (fun _ => b.g) b.g x :=
    (h.cd.contDiffAt hx).tendsCAt
  refine (hb.add ((tendsCAt_const h.tiny.tendsto).smul (h.pace x hx))).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually h.pos] with ⟨i, z⟩ hi
    change b.g z + δ • δ⁻¹ • (g.g z - b.g z) = _
    rw [smul_inv_smul₀ hi.ne', add_sub_cancel]
  · exact .of_forall fun z => by simp only [zero_smul, add_zero]

lemma strong : StrongShell e.farm uf @g b := by
  have hs := h.slow.of_le h.j_le
  have hu := h.header.coated.strong_move h.slow_echo
    (h.slow_cd.mono fun hc => hc.of_le h.j_le) hs
  refine ⟨h.slow_move.mono fun he => by rw [he]; rfl, ?_, hs, ?_⟩
  · filter_upwards [hu.coated, h.slow_move] with i hc he
    rw [he]; exact hc
  · intro z hz
    refine (hu.tends_f z hz).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually h.slow_move] with ⟨i, y⟩ he
    rw [← he]

lemma five : (5 : ℕ∞ω) ≤ e.farm.j := by
  exact_mod_cast (show 5 ≤ e.farm.j by upar at h.header.farm.turf.tower)

lemma pace_rev :
    TendsCOn 5 uf (fun _ => δ⁻¹ • (g.rev.i - b.rev.i)) 0 univ := by
  have hp := PRS.tendsCOn_face (by decide) (h.pace.of_le (h.five.trans h.j_le)) true
  have hp0 : PRS.face true 0 = 0 := by simpa using PRS.face_sub true 0 0
  have hc0 : Cyl.back .i 0 = 0 := by simpa using Cyl.back_sub .i 0 0
  simpa only [PRS.face_smul, PRS.face_sub, Cyl.back_smul, Cyl.back_sub, hp0, hc0] using!
    Cyl.tendsCOn_back (by decide) hp .i

variable [HeaderWeak]

lemma slow_header : Ev (Header e.farm (cap false) g) :=
  (h.header.strongLimit h.strong).header

variable [HeaderFace] [HeaderWorld] [ParameterAPI]

lemma shelters : Ev ({z | g.rev.sheet.gap z ≤ 0} ⊆ interior (collar b δ)) := by
  have he := Pace.motion h.header.rev (by upar at h.header.farm.turf.tower)
    (h.header.rev.cd_i.of_le h.five) (h.slow_header.mono Header.rev)
    h.strong.rev.same_P h.pos h.tiny h.pace_rev
  filter_upwards [he, h.pos] with i hi hpos
  rw [(isOpen_collar hpos.le h.header.rev.setting.valid).interior_eq]
  intro z hz
  have hr : rad (sp z) ≤ g.rev.sheet.r (z 0) (angle (sp z)) := sub_nonpos.mp hz
  exact (sub_le_sub_right hr (b.rev.sheet.r (z 0) (angle (sp z)))).trans_lt
    ((le_abs_self _).trans_lt (hi _ _))

lemma sheet_eq [PoleAPI] : Ev (a.rev.sheet = g.rev.sheet) := by
  filter_upwards [h.actual_header, h.slow_header, h.actual_p, h.strong.same,
    h.agree, h.shelters] with i ha hg hp hq he hs
  have hv := hg.rev.setting.valid
  have hm : Bichar.shift g.rev.P a.rev.i = a.rev.i := by
    have he : g.rev.P = a.rev.P := by rw [Shell.rev_P, Shell.rev_P, Shell.P, Shell.P, hp, hq]
    rw [he]
    exact ha.rev.setting.periodic.metric
  have hh := PoleAPI.laws hg.rev.pole
  have hn := hh.congr hm (fun s x _ => he.symm.eventuallyEq_of_mem
    (mem_interior_iff_mem_nhds.mp (hs (hv.gap_pt s x).le)))
  exact (ha.rev.sheet_unique _ hn.valid hg.rev.front.band).symm

lemma upgrade [PoleAPI] : Firewall e b a g δ :=
  ⟨h, h.slow, h.strong, h.slow_header, h.shelters, h.sheet_eq⟩

end Cover
end

/-!
## Firewall protection for east readings, differentiated

The comparison does not need to hold coherently in parameters. In
particular, to compare directional derivatives we just need compatible
variations: agreeing on the same collar. There is **no** asymptotic
smallness or control assumption on these variations. We can compare the
germs, by applying the firewall **again** to sufficiently tiny straight-line
perturbations of both shells.
-/

section

open Branching.Cyl SmoothBranching.Cyl

/-- Paired variations through the firewall. -/
structure Paired (e : Env) (b : Shell) (δ : ℝ) (u v : Fabric) : Prop where
  echo_u : Echo b.p u
  echo_v : Echo b.p v
  cd_u : IsCd (depth e) u
  cd_v : IsCd (depth e) v
  agree : EqOn (gi (PRS.face true u)) (gi (PRS.face true v)) (collar b δ)

def move (a : Shell) (u : Fabric) : Shell := a.move (a.g + u)

lemma move_e (a : Shell) (u : Fabric) :
    (move a u).e = a.e + geP u := back_add .f _ _

lemma move_i (a : Shell) (u : Fabric) :
    (move a u).rev.i = a.rev.i + gi (PRS.face true u) := by
  rw [move, Shell.move_rev, PRS.face_add]
  exact back_add _ _ _

lemma move_fi (a : Shell) (u : Fabric) :
    (move a u).rev.fi = a.rev.fi + gi (PRS.face true u) := by
  rw [move, Shell.move_rev, PRS.face_add]
  unfold Shell.fi
  rw [Shell.move_f, Shell.rev_g, add_sub_cancel_left]
  exact back_add _ _ _

variable [SiteCore]

structure Step (e : Env) (b a : Shell) (δ : ℝ) (u v : Fabric) : Prop
    extends Paired e b δ u v where
  small_u : CdBall (depth e) u δ
  small_v : CdBall (depth e) (δ⁻¹ • v) δ
  header : Header e.farm (cap false) (move a u)

section

variable {e : Env} {b : Shell} {a g : Hy Shell} {δ : Hy ℝ}
  (h : Cover e b a g δ)
include h

lemma small_tends {u : Hy Fabric} (hs : Ev (CdBall (depth e) u δ)) :
    TendsCOn (depth e) uf @u 0 X := by
  refine of_cd_small (fun ε hε => ?_)
  filter_upwards [hs, h.tiny.tendsto.eventually (ge_mem_nhds hε)] with i hs hi
  exact hs.mono hi

lemma step_low {u : Hy Fabric} (hs : Ev (CdBall (depth e) u δ)) :
    TendsCOn 1 uf (fun _ => (move a u).e) b.e eastWindow := by
  have hm : (1 : ℕ∞ω) ≤ depth e := by
    exact_mod_cast (le_trans (by rw [Env.eastDepth]; omega : 1 ≤ e.eastDepth) h.depth_le)
  have ht := tendsCOn_back (by decide) ((small_tends h hs).of_le hm) .f
  have he : back .f 0 = 0 := by simpa using back_sub .f 0 0
  rw [he] at ht
  intro z hz
  refine ((h.low z hz).add (ht z (mem_univ _))).congr ?_ ?_
  · exact .of_forall fun p => (congrFun (move_e (@a p.1) (@u p.1)) _).symm
  · exact .of_forall fun y => add_zero _

lemma step_cover {u v : Hy Fabric} (hs : Ev (Step e b a δ u v)) :
    Cover e b (move a u) (move g v) δ where
  depth_eq := h.depth_eq
  header := h.header
  cd := h.cd
  actual_header := hs.mono fun p => p.header
  actual_p := h.actual_p
  actual_cd := by
    filter_upwards [h.actual_cd, hs] with i hc hs
    exact hc.add hs.cd_u
  low := step_low h (hs.mono fun p => p.small_u)
  slow_move := h.slow_move.mono fun i => by rw [i, move, Shell.move_move]; rfl
  slow_echo := by
    filter_upwards [h.slow_echo, hs] with i he hs x
    exact congrArg₂ (· + ·) (he x) (hs.echo_v x)
  slow_cd := by
    filter_upwards [h.slow_cd, hs] with i hc hs
    exact hc.add hs.cd_v
  pos := h.pos
  tiny := h.tiny
  pace z hz := by
    refine ((h.pace z hz).add (small_tends h (hs.mono fun p => p.small_v) z hz)).congr ?_ ?_
    · refine Eventually.of_forall ?_
      rintro ⟨i, y⟩
      change δ⁻¹ • (g.g y - b.g y) + δ⁻¹ • v y = δ⁻¹ • (g.g y + v y - b.g y)
      rw [← smul_add, sub_add_eq_add_sub]
    · exact .of_forall fun y => add_zero _
  agree := by
    filter_upwards [h.agree, hs] with i he hs
    rw [move_i, move_i]
    exact fun z hz => congrArg₂ (· + ·) (he hz) (hs.agree hz)
  agree_f := by
    filter_upwards [h.agree_f, hs] with i he hs
    rw [move_fi, move_fi]
    exact fun z hz => congrArg₂ (· + ·) (he hz) (hs.agree hz)
  dirty := by simpa [move, Shell.move_rev] using h.dirty

end

variable {e : Env}

omit [SiteCore] in
lemma Paired.smul {b : Shell} {δ : ℝ} {u v : Fabric}
    (h : Paired e b δ u v) (t : ℝ) : Paired e b δ (t • u) (t • v) where
  echo_u x := congrArg (t • ·) (h.echo_u x)
  echo_v x := congrArg (t • ·) (h.echo_v x)
  cd_u := h.cd_u.const_smul t
  cd_v := h.cd_v.const_smul t
  agree := by
    simp only [PRS.face_smul, gi, back_smul]
    exact fun z hz => congrArg (t • ·) (h.agree hz)

omit [SiteCore] in
lemma eventually_small {n p : ℕ} {δ : ℝ} (hp : 0 < p) (hd : 0 < δ)
    {v : Fabric} (he : Echo p v) (hc : IsCd n v) :
    ∀ᶠ t : ℝ in 𝓝 0, CdBall n (t • v) δ := by
  obtain ⟨r, hr⟩ := he.cd_mem hp hc
  have ht : Tendsto (fun t : ℝ => |t| * r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.abs.mul_const r :
      Tendsto _ (𝓝 (0 : ℝ)) (𝓝 (|0| * r)))
  filter_upwards [ht.eventually (ge_mem_nhds hd)] with t ht
  exact CdBall.mono ((cdGauge_valid n).smul t hr) ht

lemma eventually_header [HeaderStrong] {φ : Farm} {r : ℝ} {a : Shell}
    (ha : Header φ r a) {u : Fabric} (he : Echo a.p u) (hc : IsCd φ.j u) :
    ∀ᶠ t : ℝ in 𝓝 0, Header φ r (move a (t • u)) := by
  refine ha.strong (ha.coated.strong_move ?_ ?_ ?_)
  · exact .of_forall fun t x => congrArg₂ (· + t • ·) (ha.echo x) (he x)
  · exact .of_forall fun t => ha.isCd.add (hc.const_smul t)
  · intro z hz
    have ht := (ha.isCd.contDiffAt hz).tendsCAt.add
      ((tendsCAt_const (tendsto_id (x := 𝓝 (0 : ℝ)))).smul (hc.contDiffAt hz).tendsCAt)
    simpa only [zero_smul, add_zero] using! ht

lemma Paired.eventually_step [HeaderStrong] {b a : Shell} {δ : ℝ} {u v : Fabric}
    (h : Paired e b δ u v)
    (ha : Header e.farm (cap false) a) (hp : a.p = b.p)
    (hle : (e.farm.j : ℕ∞ω) ≤ depth e) (hd : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝 0, Step e b a δ (t • u) (t • v) := by
  have hb : 0 < b.p := hp ▸ ha.p_pos
  have hh := eventually_header ha (hp.symm ▸ h.echo_u) (h.cd_u.of_le hle)
  have ht : Tendsto (fun t : ℝ => δ⁻¹ * t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul δ⁻¹
  filter_upwards [eventually_small hb hd h.echo_u h.cd_u,
      ht.eventually (eventually_small hb hd h.echo_v h.cd_v), hh] with t hu hv hh
  exact ⟨h.smul t, hu, by rw [smul_smul]; exact hv, hh⟩

open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet
variable [HeaderWeak] [HeaderFace] [HeaderWorld] [ParameterAPI] [PoleAPI]
variable {s : Site} {d : EastDevice} {k₀ : Hb.Knob → ℝ}
  {a g : Hy Shell} {δ : Hy ℝ} {k : Hy (Hb.Knob → ℝ)}
  (hc : Cover e s.shell a g δ)
  (hp : Fireproof e) (hm : EastMount e s d k₀) (hs : e.policy.Special s d k₀)
  (hk : MR.AtKeys ↑d.keys uf @k k₀)
include hc hp hm hs hk

/-- The diagonal argument. -/
lemma step_eq :
    Ev (∀ (u v : Fabric), Step e s.shell a δ u v →
      ∀ dk : Hb.Knob → ℝ, (∀ i ∈ d.keys, ‖dk i‖ ≤ δ) →
        EqOn (d.val (a.e + geP u) (k + dk))
          (d.val (g.e + geP v) (k + dk)) ↑d.rows) := by
  refine ev_forall.mpr fun u => ev_forall.mpr fun v => ev_imp.mpr fun ht =>
    ev_forall.mpr fun dk => ev_imp.mpr fun hd => ?_
  have hz : MR.AtKeys ↑d.keys uf (fun _ => k + dk) k₀ := by
    intro i hi
    have h0 : Tendsto (fun j => @dk j i) uf (𝓝 0) :=
      squeeze_zero_norm' (hd.mono fun hb => hb i hi) hc.tiny.tendsto
    simpa only [add_zero] using! (hk i hi).add h0
  have hh := hp hm hs (step_cover hc ht).upgrade hz
  filter_upwards [hh.val] with j hj
  rwa [move_e, move_e] at hj

/-- Protection of readings holds differentiated in every paired direction.
No derivative-through-proxy or parameter-coherence of proxies needed. -/
theorem Cover.dval_eq [HeaderStrong] :
    Ev (∀ (u v : Fabric), Paired e s.shell δ u v → ∀ dk : Hb.Knob → ℝ,
      EqOn (d.dval a.e k (geP u) dk) (d.dval g.e k (geP v) dk) ↑d.rows) := by
  filter_upwards [step_eq hc hp hm hs hk, hc.actual_header, hc.actual_p, hc.pos]
    with j he ha hj hd u v hv dk row hr
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ d.keys, ‖(t • dk) i‖ ≤ δ := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    have h0 := ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const (dk i)).norm
    rw [zero_smul, norm_zero] at h0
    exact h0.eventually (ge_mem_nhds hd)
  apply EventuallyEq.deriv_eq
  filter_upwards [ht, hv.eventually_step ha hj hc.j_le hd] with t hsmall hstep
  rw [← back_smul, ← back_smul]
  exact he _ _ hstep _ hsmall hr

end

/-!
## Transplant from the east window

Promote a metric tensor field in expanding chamber coordinates to a
physical cylinder variation, recovering it on the whole measurement window.
Unlike `Ha.plant`, which builds a metric from both chambers when matched,
this one-sided cutoff operator needs no matching.

We use this both in constructing the slow firewall proxy shell and in
comparing differentiated meters using *independent* variations.
-/

section
open Branching.Cyl SmoothBranching.Cyl Branching.EAlg SmoothBranching.EAlg SmoothBranching.Bichar

namespace Transplant

def mask (y : V 4) : ℝ := Real.smoothTransition (1000 * (radF (sp y) - 0.122))

def through (h : Met) (y : V 4) :=
  mask y • ten (pull (h y) (frame .f y)⁻¹)

end Transplant

open Transplant

def transplant (h : Met) : Fabric :=
  domD.indicator (fun x => through h (toF x))

variable {h : Met} {x : V 4}

lemma transplant_mem (hx : x ∈ domD) :
    transplant h x = through h (toF x) := Set.indicator_of_mem hx _

lemma transplant_notMem (hx : x ∉ domD) :
    transplant h x = 0 := Set.indicator_of_notMem hx _

lemma transplant_smul (t : ℝ) (h : Met) : transplant (t • h) = t • transplant h := by
  funext x
  rw [Pi.smul_apply]
  by_cases hx : x ∈ domD
  · rw [transplant_mem hx, transplant_mem hx, through, through, Pi.smul_apply, smul_pull,
      map_smul, smul_comm]
  · rw [transplant_notMem hx, transplant_notMem hx, smul_zero]

lemma ge_transplant (hs : ∀ y ∈ eastWindow, (h y).IsSymm) :
    EqOn (geP (transplant h)) h eastWindow := by
  intro y hy
  have hm : mask y = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [show 0.123 ≤ radF (sp y) from hy])
  have hp : (pull (h y) (frame .f y)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, ← pull_transpose_metric, hs y hy]
  rw [geP, back, met, place_f, transplant_mem (ofF_mem y), toF_ofF, through, hm,
    one_smul, mat_ten_of_isSymm hp, ← pull_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (frame_det _ _)), pull_one]

lemma F_dy (k : ℤ) (y : V 4) :
    dy k (ofF y) = ofF (y + tx (Cyl.shift k) 0) := by
  rw [ofF_shift, exp_shift]; rfl

lemma dy_mem_domD (k : ℤ) (hx : x ∈ domD) : dy k x ∈ domD := by
  rw [← ofF_toF hx, F_dy]
  exact ofF_mem _

lemma echo_transplant {p : ℕ} (hp : Function.Periodic h (tx (Cyl.shift p) 0)) :
    Echo p (transplant h) := by
  intro x
  by_cases hx : x ∈ domD
  · rw [← ofF_toF hx, F_dy, transplant_mem (ofF_mem _), transplant_mem (ofF_mem _),
      toF_ofF, toF_ofF, through, through, hp, frame_shift]
    simp [mask, sp_add]
  · have h' : dy p x ∉ domD := fun he => hx (by simpa using dy_mem_domD (-(p : ℤ)) he)
    rw [transplant_notMem hx, transplant_notMem h']

lemma transplant_away (hx : x ∈ X) (hd : x ∉ domD) :
    ∀ᶠ x' in 𝓝 x, ∀ g, transplant g x' = 0 := by
  have hi := (dom_cover hx).resolve_right hd
  have hz : sp x = 0 := not_not.mp fun h => hd (.inl h)
  rw [← ofI_toI hi, sp_ofI, smul_eq_zero] at hz
  have hx' : rad (sp (toI x)) < 0.122 := by
    rw [hz.resolve_left (Real.exp_pos _).ne', rad_zero]
    norm_num
  have hc : ContinuousAt (fun x => rad (sp (toI x))) x :=
    (continuous_rad.comp continuous_sp).continuousAt.comp (contDiffAt_toI hi).continuousAt
  filter_upwards [isOpen_domI.mem_nhds hi, hc.eventually (gt_mem_nhds hx')] with z hz hzr g
  by_cases h : z ∈ domD
  · have he : radF (sp (toF z)) < 0.122 := by
      rw [← F_other_lt ⟨by norm_num, by norm_num⟩, ofF_toF h]; exact ⟨hz, hzr⟩
    rw [transplant_mem h, through, mask, Real.smoothTransition.zero_of_nonpos (by linarith),
      zero_smul]
  · exact transplant_notMem h

variable {ι : Type} {l : Filter ι} {n : ℕ} {hh : ι → Met}

lemma n_le : (n : ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top

lemma through_tends {y : V 4} (ht : TendsCAt n l hh h y) :
    TendsCAt n l (fun i => through (hh i)) (through h) y := by
  have hm : ContDiff ℝ ∞ mask :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul
      ((contDiff_radF.comp contDiff_sp).sub contDiff_const))
  have hf := ((contDiff_frame .f).of_le (m := n) n_le).contDiffAt.matrix_inv (frame_det _ y)
  have hp : ContDiff ℝ n (fun z : Mat 4 4 × Mat 4 4 => pull z.1 z.2) :=
    (contDiff_snd.matrix_transpose.matrix_mul contDiff_fst).matrix_mul contDiff_snd
  have hv := (ht.prodMk hf.tendsCAt).post hp.contDiffAt
  exact (hm.of_le n_le).contDiffAt.tendsCAt.smul
    (hv.post ten.contDiff.contDiffAt)

lemma tends_transplant (ht : TendsCOn n l hh h univ) :
    TendsCOn n l (fun i => transplant (hh i)) (transplant h) X := by
  intro x hx
  by_cases hd : x ∈ domD
  · have hv := ((contDiffAt_toF hd).of_le (m := n) n_le).tendsCAt.andThen
      (through_tends (ht _ (mem_univ _)))
    have he : ∀ᶠ z in 𝓝 x, z ∈ domD := isOpen_domD.mem_nhds hd
    exact hv.congr ((tendsto_snd.eventually he).mono fun _ hx => (transplant_mem hx).symm)
      (he.mono fun _ hx => (transplant_mem hx).symm)
  · have he := transplant_away hx hd
    refine (contDiffAt_const (c := 0)).tendsCAt.congr ?_ ?_
    · exact (tendsto_snd.eventually he).mono fun _ hx => (hx _).symm
    · exact he.mono fun _ hx => (hx _).symm

lemma cd_transplant (ht : ContDiff ℝ n h) : IsCd n (transplant h) := by
  refine ⟨transplant_notMem (fun hd => domD_subset_X hd rfl), fun hx => ?_⟩
  exact (tends_transplant (hh := fun _ => h) (l := pure ())
    (fun _ _ => ht.contDiffAt.tendsCAt) _ hx).contDiffAt

end

/-! ## Chamber comparison and retention -/

open Branching.Stab.MR SmoothBranching.Stab.MR Ha

local notation "Field" => Ground (EAlg.Ten ℝ)

variable {e : Env} {b : Shell}

lemma collar_i {δ : ℝ} {g g' : Cyl.Fabric} (he : EqOn (Cyl.geP g) (Cyl.geP g') (clean b δ)) :
    EqOn (Cyl.gi (PRS.face true g)) (Cyl.gi (PRS.face true g')) (collar b δ) := by
  rw [Cyl.gi_mirror, PRS.face_face, Cyl.gi_mirror, PRS.face_face]
  intro z hz
  rw [Cyl.revMet, Cyl.revMet, he (clean_rev hz)]

lemma Suitable.form {v : Field} (h : Suitable e b v) :
    Form (depth e) univ b.P (met v) := h.2.met_form h.1

def proxy (b : Shell) (v₀ v : Field) :=
  b.move (b.g + transplant (met v - met v₀))

lemma proxy_shares {v₀ : Field} (h : EqOn b.e (met v₀) eastWindow) (v : Field) :
    EqOn (proxy b v₀ v).e (met v) eastWindow := by
  have hg := ge_transplant (h := met v - met v₀)
    (fun _ _ => (symm_met _ _).sub (symm_met _ _))
  intro z hz
  rw [proxy, Shell.e, Shell.move_g, Cyl.geP, Cyl.back_add]
  change b.e z + Cyl.geP _ z = _
  rw [h hz, hg hz, Pi.sub_apply, add_sub_cancel]

lemma proxy_dirt (b : Shell) (v₀ v : Field) :
    (proxy b v₀ v).rev.i - (proxy b v₀ v).rev.fi = b.rev.i - b.rev.fi := by
  unfold proxy Shell.i Shell.fi Cyl.gi
  rw [Shell.move_rev, ← Cyl.back_sub, Shell.move_diff, Cyl.back_sub]

variable {v₀ : Field} {a : Hy Shell} {u v : Hy Field} {δ : Hy ℝ}

lemma Blend.transplant (h : Blend e b v₀ u v δ) (h₀ : Suitable e b v₀) :
    TendsCOn (depth e) uf
      (fun _ => δ⁻¹ • ((proxy b v₀ v).g - b.g)) 0 Cyl.X := by
  have ht := tends_transplant (h₀.2.approach.moving_secant (h.slow h₀) h.pace
    (zero_period _) (zero_period _) ev_zero_period ev_zero_period).tends
  have hz : Firewall.transplant 0 = 0 := by simpa using transplant_smul 0 0
  simpa only [map_zero, hz, proxy, Shell.move_g, add_sub_cancel_left, transplant_smul] using ht

lemma form_cd {g} {n} {P} (h : Form n univ P g) :
    ContDiff ℝ n g :=
  contDiff_iff_contDiffAt.mpr fun _ => h.cd _ (mem_univ _)

/-- For variations, use the same transplantation. -/
lemma Shadow.paired {u v x y : Field} {δ : ℝ}
    (h : Shadow e b δ u v) (hd : Shadow e b δ x y)
    (hs : clean b δ ⊆ eastWindow) :
    Paired e b δ (transplant (dmet u x)) (transplant (dmet v y)) := by
  have hl := h.left.2.dmet_form hd.left.2 h.left.1 hd.left.1
  have hr := h.right.2.dmet_form hd.right.2 h.right.1 hd.right.1
  refine ⟨echo_transplant hl.periodic, echo_transplant hr.periodic,
    cd_transplant (form_cd hl), cd_transplant (form_cd hr), collar_i ?_⟩
  intro z hz
  rw [ge_transplant (fun z _ => symm_dmet u x z) (hs hz),
    ge_transplant (fun z _ => symm_dmet v y z) (hs hz),
    dmet_apply, dmet_apply, h.agree hz, hd.agree hz]

variable [SiteCore] [HeaderWorld] [HeaderFace]

lemma Visit.cover (h : Visit e b v₀ a u) (hv : Blend e b v₀ u v δ) :
    Cover e b a (proxy b v₀ v) δ := by
  have hd : Ev (δ < 0.001) := hv.tiny.tendsto.eventually (gt_mem_nhds (by norm_num))
  have hi : Ev (EqOn a.rev.i (proxy b v₀ v).rev.i (collar b δ)) := by
    filter_upwards [h.shares_actual, hv.fields, hd] with i he hf hd
    apply collar_i
    intro y hy
    have hy' := clean_sub h.header hd hy
    exact (he hy').trans ((show met u y = met v y from
      congrArg EAlg.Reduced.decode (hf.agree hy)).trans (proxy_shares h.shares v hy').symm)
  refine { h with
    slow_move := .of_forall rfl
    slow_echo := ?_
    slow_cd := ?_
    pos := hv.pos
    tiny := hv.tiny
    pace := hv.transplant h.suitable
    agree := hi
    agree_f := ?_
    dirty := h.dirt.mono fun hc => hc.dirty }
  · filter_upwards [hv.fields] with i hf z
    exact congrArg₂ (· + ·) (h.header.echo z)
      (echo_transplant (hf.right.form.periodic.sub h.suitable.form.periodic) z)
  · filter_upwards [hv.fields] with i hf
    exact h.cd.add (cd_transplant ((form_cd hf.right.form).sub (form_cd h.suitable.form)))
  · filter_upwards [hi, h.dirt, hd] with i hi hc hd z hz
    have hdirt := (hc z ((collar_rad h.header hd hz).le.trans (by norm_num))).eq_of_nhds
    rw [← proxy_dirt b v₀ v, Pi.sub_apply, Pi.sub_apply, hi hz] at hdirt
    exact sub_right_injective hdirt

open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet
variable [HeaderStrong] [HeaderWeak] [ParameterAPI] [PoleAPI]

/-- Applying the firewall law at chamber fields. -/
theorem obtain_buffer {s : Site} {d : EastDevice} {k₀} {k : Hy (Hb.Knob → ℝ)}
    (h : Visit e s.shell v₀ a u) (hv : Blend e s.shell v₀ u v δ)
    (hl : PolicyLicense e) (hp : Fireproof e)
    (hm : EastMount e s d k₀) (hs : e.policy.Special s d k₀)
    (hk : AtKeys ↑d.keys uf @k k₀) :
    Buffer e s d a u v δ k := by
  have hc := h.cover hv
  have hf := hc.upgrade
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.shares_actual, (hp hm hs hf hk).live] with i he hl
    exact (hm.works.locality he (fun _ _ => rfl)).1.mp hl
  · have hd : Ev (δ < 0.001) := hv.tiny.tendsto.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hc.dval_eq hp hm hs hk, h.shares_actual, hv.fields, hd]
      with i hh he hf hd x y hxy dk
    have hp := hh _ _ (hf.paired hxy (clean_sub h.header hd)) dk
    refine EqOn.trans ?_ (hp.trans ?_)
    · exact (hm.works.dval_congr he (fun _ _ => rfl)
        (ge_transplant (fun z _ => symm_dmet u x z)) (fun _ _ => rfl)).symm
    · exact hm.works.dval_congr (proxy_shares h.shares v) (fun _ _ => rfl)
        (ge_transplant (fun z _ => symm_dmet v y z)) (fun _ _ => rfl)
  · intro c ci ht hz t ha hr
    refine ev_forall.mpr fun k' => ev_imp.mpr fun he => ?_
    have hk' : AtKeys ↑d.keys uf @k' k₀ :=
      fun i hi => (hk i hi).congr' (he.mono fun h => h hi)
    have hr' : Ev (t.record = d.update a.e k' s.record) := by
      filter_upwards [hr, he] with i hr he
      rw [hr, (hm.works.locality (show EqOn a.e a.e _ from fun _ _ => rfl) he).2.2]
    have hz' : Ev (d.Zero a.e k') := by
      filter_upwards [h.shares_actual, he, hz] with i hg he hz j hj
      exact ((hm.works.locality hg he.symm).2.1 hj).trans (hz j hj)
    have hh := (hp hm hs hf hk').preserves ht hz' ha hr'
    filter_upwards [ha, hh, h.actual_header, h.actual_cd] with i ha hh ht hd
    rw [← ha] at ht hd
    exact hl.valid ⟨⟨_, ht⟩, hd.of_le (by exact_mod_cast hc.depth_le)⟩ hh.1 hh.2

public theorem makeBufferAPI : BufferAPI where buffer := obtain_buffer

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Firewall.makeBufferAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall
