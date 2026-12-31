module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long.ClosedSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.EvolutionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.DivAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Evo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hem
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Guard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Spatial matching at a seam

Use local uniqueness to compare on a collar,
then form the fields and handle shape. The proof treats also possible
pinching and the closed case at the corner.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long.Seam

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open Quiet Cartan Static PDE CEFE _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {b : Region} {a c : Cap} {d : Data} {D : Set (V 4)} {p : V 4} {x : V 3}

/-! ## Uniqueness -/

lemma ctime : Continuous (fun p : V 4 => p 0) := continuous_apply _

lemma in_south (h : p ∈ b.K) (t : p 0 < 0) : p ∈ b.south := subset_closure ⟨h, t⟩

lemma south_time (h : p ∈ b.south) : p 0 ≤ 0 :=
  (closure_minimal (fun _ hp => hp.2.le) (isClosed_le ctime continuous_const)) h

lemma meet (s : p ∈ b.south) (n : p ∈ b.north) : p 0 = 0 := (south_time s).antisymm n.2

lemma Smooth.good (s : Smooth c p) : Hem.Good c p := ⟨s.sliced, s.metric, s.omega⟩

lemma ClosedInput.hem (i : ClosedInput b a d) : Hem.Shape b.c b.north b.v :=
  ⟨i.toPastShape, fun hp => (i.north_regular hp).mono fun _ => Smooth.good⟩

lemma Same.by_raw {u l : V 4 → Raw}
    (h : Same (cap u) c p) (h' : Same (cap l) a p)
    (e : u p = l p) : Same a c p where
  metric := by rw [← h'.metric, ← h.metric]; simp only [cap, e]
  omega := by rw [← h'.omega, ← h.omega]; simp only [cap, e]
  divided := by rw [← h'.divided, ← h.divided]; simp only [cap, e]

def Compare (b : Region) (a : Cap) (D : Set (V 4)) : Prop :=
  ∀ p ∈ b.south, p ∈ b.north → ∀ᶠ y in 𝓝 p, y ∈ D → Same a b.c y

lemma ClosedInput.dep (i : ClosedInput b a d)
    (n : p ∈ b.north) (t : p 0 = 0)
    {g} (eg : ∀ᶠ y in 𝓝 p, y ∈ b.north → g y = b.c.g y)
    (U) (hU : U ∈ 𝓝 p) :
    ∃ L ∈ 𝓝[b.north] p, L ⊆ b.north ∩ U ∧ Depends g L {y | y 0 = 0} := by
  have s := (i.north_regular n).self_of_nhds
  obtain ⟨L, cl, su, _, near, δ, pos, step⟩ := Quiet.guard (g := b.c.g)
    (K := {p}) isCompact_singleton
    (by rintro _ rfl; exact ⟨s.metric.of_le (by decide), s.sliced⟩)
    (by rintro _ rfl e; exact (e.ne t.symm).elim)
    (by rw [nhdsSet_singleton]; exact inter_mem hU eg)
  refine ⟨L ∩ b.north, ?_, fun _ h => ⟨h.2, (su h.1).1⟩, ?_⟩
  · refine eventually_nhdsWithin_iff.mpr ?_
    exact (near p rfl).mono fun _ e h => ⟨e h.2, h⟩
  refine (Depends.forward (cl.inter_right i.compact.isClosed) ?_).congr
    (fun _ h => ((su h.1).2 h.2).symm)
  intro q h
  rcases h.2.2.eq_or_lt with z | t
  · exact Or.inr z.symm
  have r := (i.north_regular h.2).self_of_nhds
  exact Or.inl ((step _ _ h.1 t (by rw [dist_self]; exact pos.le)).inter
    (i.step h.2 t r.sliced (r.metric.of_le (by decide)) (r.omega.of_le (by decide))))

lemma ClosedInput.compare [EvolutionAPI] [DivAPI] (i : ClosedInput b a d) :
    Compare b a b.north := by
  intro p s n
  have t := meet s n
  obtain ⟨u,l,v,h⟩ := i.collar s t
  have eq : u =ᶠ[𝓝[b.north] p] l := by
    refine Evo.local_unique (v := v) n t i.hem.dense (i.dep n t (h.mono fun _ e n =>
      (e.2.2.2.2 n).2.2.2.1.metric)) ?_
    filter_upwards [h] with y ⟨cu,cl,cv,g,r⟩
    refine ⟨cu,cl,cv,g,fun n => ?_⟩
    obtain ⟨th,e,f,_,_,d⟩ := r n
    exact ⟨th,e,f,d⟩
  filter_upwards [h, eventually_nhdsWithin_iff.mp eq] with y hy e n
  obtain ⟨_,_,_,m,m',_⟩ := hy.2.2.2.2 n
  exact m.by_raw m' (e n)

lemma OpenInput.compare [CoreAPI] (i : OpenInput b a d) :
    Compare b a univ := by
  intro p s n
  have t := meet s n
  obtain ⟨x,rfl⟩ : ∃ x : V 3, tx 0 x = p := ⟨sp p, by rw [← t]; exact tx_sp _⟩
  obtain ⟨u,l,v,h⟩ := i.collar s t
  have eq : u =ᶠ[𝓝 (tx 0 x)] l := by
    obtain ⟨cu,cl,cv,_,r⟩ := h.self_of_nhds
    refine CoreAPI.unique (cu.of_le (by decide)) (cl.of_le (by decide))
      (cv.of_le (by decide)) (r trivial).1
      (h.mono fun _ e => (e.2.2.2.2 trivial).2.1)
      (h.mono fun _ e => (e.2.2.2.2 trivial).2.2.1)
      (h.mono fun _ e => e.2.2.2.1) ?_
    exact (((continuous_const.tx continuous_id).tendsto x).eventually h).mono
      fun _ e => (e.2.2.2.2 trivial).2.2.2.2.2 rfl
  filter_upwards [h, eq] with y hy e n
  obtain ⟨_,_,_,m,m',_⟩ := hy.2.2.2.2 n
  exact m.by_raw m' e

/-! ## Smooth gluing -/

lemma cover (hp : p ∈ b.K) : p ∈ b.south ∨ p ∈ b.north :=
  (lt_or_ge (p 0) 0).imp (in_south hp) (fun t => ⟨hp,t⟩)

def Germ (c a : Cap) (p : V 4) := ∀ᶠ y in 𝓝 p, Same c a y

namespace Germ
variable (g : Germ c a p)
include g

lemma near : ∀ᶠ y in 𝓝 p, Germ c a y := eventually_eventually_nhds.mpr g
lemma atPt : Same c a p := Eventually.self_of_nhds g
lemma metric : c.g =ᶠ[𝓝 p] a.g := Eventually.mono g fun _ => Same.metric
lemma omega : c.Ω =ᶠ[𝓝 p] a.Ω := Eventually.mono g fun _ => Same.omega
lemma divided : c.d =ᶠ[𝓝 p] a.d := Eventually.mono g fun _ => Same.divided

lemma physical : c.physical =ᶠ[𝓝 p] a.physical := by
  filter_upwards [show ∀ᶠ y in 𝓝 p, Same c a y from g] with y h
  rw [Cap.physical, Cap.physical, h.metric, h.omega]

lemma vacuum (h : a.Vacuum ∞ p) : c.Vacuum ∞ p := h.congr g.metric g.omega g.divided

lemma smooth (h : Smooth a p) : Smooth c p :=
  ⟨g.atPt.metric.symm ▸ h.sliced, h.metric.congr_of_eventuallyEq g.metric,
    h.omega.congr_of_eventuallyEq g.omega, h.divided.congr_of_eventuallyEq g.divided⟩

end Germ

lemma regular (h : a.Vacuum ∞ p) : Smooth a p :=
  ⟨h.sliced.self_of_nhds, h.cd_g, h.cd_Ω, h.cd_d⟩

def blend (b a : Cap) (χ : V 4 → ℝ) : Cap where
  g p := χ p • a.g p + (1 - χ p) • b.g p
  Ω p := χ p • a.Ω p + (1 - χ p) • b.Ω p
  d p := χ p • a.d p + (1 - χ p) • b.d p

namespace blend

variable {χ : V 4 → ℝ}

lemma zero (e : χ p = 0) : Same (blend c a χ) c p := by
  constructor <;> simp [blend, e]

lemma one (e : χ p = 1) : Same (blend c a χ) a p := by
  constructor <;> simp [blend, e]

lemma both (h : Same a c p) : Same (blend c a χ) c p := by
  constructor <;>
    simp only [blend, h.metric, h.omega, h.divided, ← add_smul, add_sub_cancel, one_smul]

lemma regular (d : ContDiff ℝ ∞ χ)
    (ha : ∀ᶠ y in 𝓝 p, Smooth a y) (hc : ∀ᶠ y in 𝓝 p, Smooth c y)
    (e : Same a c p) :
    ∀ᶠ y in 𝓝 p, Smooth (blend c a χ) y := by
  have g : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (blend c a χ).g y := by
    filter_upwards [ha,hc] with y a b
    exact (d.contDiffAt.smul a.metric).add
      ((contDiffAt_const.sub d.contDiffAt).smul b.metric)
  have s := hc.self_of_nhds.sliced
  rw [← (both (χ := χ) e).metric] at s
  have sy := g.self_of_nhds.continuousAt.tendsto.eventually_sliced s
    ((ha.and hc).mono fun _ h => (h.1.sliced.isSymm.smul _).add (h.2.sliced.isSymm.smul _))
  filter_upwards [ha,hc,g,sy] with y a b g s
  exact ⟨s, g,
    (d.contDiffAt.smul a.omega).add ((contDiffAt_const.sub d.contDiffAt).smul b.omega),
    (d.contDiffAt.smul a.divided).add ((contDiffAt_const.sub d.contDiffAt).smul b.divided)⟩

end blend

structure Glued (b : Region) (a : Cap) (d : Data) (c : Cap) : Prop extends Pieces b a d where
  left {p : V 4} : p ∈ b.south → Germ c a p
  right {p : V 4} : p ∈ b.north → Same c b.c p
  north {p : V 4} : p ∈ b.north → ∀ᶠ y in 𝓝 p, Smooth c y

lemma glue (i : Pieces b a d) (m : Compare b a D) (sub : b.north ⊆ D) :
    ∃ c, Glued b a d c ∧ (∀ p ∈ b.north, ∀ᶠ y in 𝓝 p, y ∈ D → Same c b.c y) := by
  let good := interior {y | Smooth a y ∧ (y ∈ D → Same a b.c y)}
  have cl : IsClosed b.north := i.closed.inter (isClosed_le continuous_const ctime)
  obtain ⟨χ, hχ, _, one, zero⟩ := exists_contDiff_cutoff_of_isClosed
    (s := b.south) (t := b.north \ good)
    isClosed_closure (cl.sdiff isOpen_interior) (by
      refine disjoint_left.mpr fun p hp e => e.2 (mem_interior_iff_mem_nhds.mpr ?_)
      exact ((i.south_solution hp).mono fun _ => regular).and (m p hp e.1))
  let c := blend b.c a χ
  have N p (hp : p ∈ b.north) :
      (∀ᶠ y in 𝓝 p, Smooth c y) ∧ (∀ᶠ y in 𝓝 p, y ∈ D → Same c b.c y) := by
    by_cases g : p ∈ good
    · have n : ∀ᶠ y in 𝓝 p, Smooth a y ∧ (y ∈ D → Same a b.c y) :=
        mem_interior_iff_mem_nhds.mp g
      exact ⟨blend.regular hχ (n.mono fun _ => And.left) (i.north_regular hp)
          (n.self_of_nhds.2 (sub hp)),
        n.mono fun _ h d => blend.both (h.2 d)⟩
    · have e : Germ c b.c p :=
        (zero.filter_mono (nhds_le_nhdsSet (show p ∈ b.north \ good from ⟨hp,g⟩))).mono fun _ => blend.zero
      exact ⟨(e.near.and (i.north_regular hp)).mono fun _ h => h.1.smooth h.2,
        Eventually.mono e fun _ h _ => h⟩
  exact ⟨c, ⟨i, fun hp => (one.filter_mono (nhds_le_nhdsSet hp)).mono fun _ => blend.one,
      fun hp => (N _ hp).2.self_of_nhds (sub hp), fun hp => (N _ hp).1⟩,
    fun p hp => (N p hp).2⟩

/-! ## Shape -/

namespace Glued
variable (j : Glued b a d c)
include j

lemma foot_zero (h : b.foot x ∉ b.south) : b.H x = 0 := by
  rcases (j.H_nonpos x).eq_or_lt with e | e
  · exact e
  · exact (h (in_south (j.horizontal x) e)).elim

lemma foot_north (h : b.foot x ∉ b.south) : b.foot x ∈ b.north :=
  (cover (j.horizontal x)).resolve_left h

lemma free_near (h : b.foot x ∉ b.south) :
    ∀ᶠ y in 𝓝 x, b.H y = 0 ∧ b.L y = 1 := by
  have ct : Continuous b.foot := j.cd_H.continuous.tx continuous_id
  have cl : IsClosed b.south := isClosed_closure
  exact ((ct.tendsto x).eventually (cl.isOpen_compl.eventually_mem h)).mono
    fun _ n => ⟨j.foot_zero n, j.L_inner _ n⟩

lemma negative_off (hp : p ∈ b.K) (n : p ∉ b.south) :
    ∀ᶠ y in 𝓝 p, y 0 < 0 → y ∉ b.K ∧ b.s y < 0 := by
  rcases ((cover hp).resolve_left n).2.eq_or_lt with t | t
  · have z : tx 0 (sp p) = p := by rw [t]; exact tx_sp _
    have fh := j.free (z.symm ▸ hp) (z.symm ▸ n)
    have f : b.foot (sp p) ∉ b.south := by rw [Region.foot, fh, z]; exact n
    have cl : IsClosed b.south := isClosed_closure
    filter_upwards [((continuous_sp).tendsto p).eventually (j.free_near f),
      cl.isOpen_compl.eventually_mem n] with y e n t
    refine ⟨fun h => n (in_south h t), ?_⟩
    simpa only [Region.s, e.1, e.2, one_mul, sub_zero]
  · exact (ctime.continuousAt.eventually (lt_mem_nhds t)).mono
      fun _ h e => (not_lt_of_ge h.le e).elim

/-- Combine local shape formulas; `P` the shared test (Ω and, if present, w). -/
lemma shape {P : V 4 → Prop} (hp : p ∈ b.K)
    (neg : p ∈ b.south → ∀ᶠ q in 𝓝 p, 0 ≤ a.Ω q ↔ P q)
    (pos : p ∈ b.north → ∀ᶠ q in 𝓝 p, q ∈ b.north ↔ 0 ≤ q 0 ∧ P q) :
    ∀ᶠ q in 𝓝 p, q ∈ b.K ↔ 0 ≤ b.s q ∧ P q := by
  let E := fun q => q ∈ b.K ↔ 0 ≤ b.s q ∧ P q
  have l : ∀ᶠ q in 𝓝 p, q 0 < 0 → E q := by
    by_cases h : p ∈ b.south
    · filter_upwards [j.south_shape h, neg h] with q e n t
      exact (e t.le).trans (and_congr_right' n)
    · filter_upwards [j.negative_off hp h] with q r t
      exact iff_of_false (r t).1 (fun h => (r t).2.not_ge h.1)
  rcases lt_or_ge (p 0) 0 with t | t
  · filter_upwards [l, ctime.continuousAt.eventually (gt_mem_nhds t)] with q h t using h t
  filter_upwards [l, pos ⟨hp,t⟩] with q n e
  rcases lt_or_ge (q 0) 0 with t | t
  · exact n t
  have s : 0 ≤ b.s q := mul_nonneg (j.L_pos _).le (sub_nonneg.mpr ((j.H_nonpos _).trans t))
  exact ⟨fun h => ⟨s,(e.mp ⟨h,t⟩).2⟩, fun h => (e.mpr ⟨t,h.2⟩).1⟩

/-! ## Horizontal bottom -/

lemma normal (h : b.s p = 0) : Normal b c p := by
  by_cases s : p ∈ b.south
  · rw [Normal, (j.left s).atPt.metric]
    exact j.normal_south h s
  have e : p 0 = b.H (sp p) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (j.L_pos _).ne')
  have k := j.horizontal (sp p)
  rw [Region.foot, ← e, tx_sp] at k
  rw [Normal, (j.right ((cover k).resolve_left s)).metric]
  exact j.normal_inner h s

lemma height (x : V 3) : Tendsto b.atHeight (𝓝 (tx 0 x)) (𝓝 (b.foot x)) := by
  have ct : Continuous b.atHeight :=
    ((ctime.div (j.cd_L.continuous.comp continuous_sp)
      (fun _ => (j.L_pos _).ne')).add (j.cd_H.continuous.comp continuous_sp)).tx continuous_sp
  have e : b.atHeight (tx 0 x) = b.foot x := by simp [Region.atHeight, Region.foot]
  rw [← e]; exact ct.tendsto _

lemma chart (h : b.foot x ∉ b.south) :
    b.atHeight =ᶠ[𝓝 (tx 0 x)] id := by
  have ct := continuous_sp.tendsto (tx 0 x)
  rw [sp_tx] at ct
  filter_upwards [ct.eventually (j.free_near h)] with y e
  rw [Region.atHeight, e.1, e.2, div_one, add_zero, tx_sp, id_eq]

lemma vac (s : p ∈ b.south) : ∀ᶠ y in 𝓝 p, c.Vacuum ∞ y := by
  filter_upwards [(j.left s).near, j.south_solution s] with _ g v using g.vacuum v

lemma smooth (hp : p ∈ b.K) : ∀ᶠ y in 𝓝 p, Smooth c y :=
  (cover hp).elim (fun s => (j.vac s).mono fun _ => regular) j.north

lemma whole [SecondAPI]
    (data : ∀ x : V 3, tx 0 x ∈ b.north → b.c.Ω (tx 0 x) ≠ 0 →
      Coord.sliceData c.physical 0 x = Coord.sliceData b.c.physical 0 x) :
    Region.Whole {b with c} d where
  compact_part := j.compact_part
  regular hp := (j.smooth hp).mono fun _ s =>
    ⟨s.sliced.toLorentz, s.metric, s.omega, s.divided⟩
  time hp _ := (j.smooth hp).self_of_nhds.sliced
  wedge {p} hp t := by
    change NullPair (c.g p)
    rw [(j.left (in_south hp t)).atPt.metric]
    exact j.wedge hp t
  cd_H := j.cd_H
  H_nonpos := j.H_nonpos
  cd_L := j.cd_L
  L_pos := j.L_pos
  horizontal := j.horizontal
  normal h := j.normal h
  radius := j.radius
  far_shape := j.far_shape
  far_wedge := j.far_wedge
  far_model hp r :=
    let l := j.left (in_south hp (j.far_wedge hp r))
    ⟨l.metric.trans (j.far_model hp r).1, l.omega.trans (j.far_model hp r).2⟩
  inner h := by
    filter_upwards [j.inner h] with y e
    change c.Ω (b.foot y) = _ ∧
      Coord.sliceData (Coord.pullback b.atHeight c.physical) 0 y = _
    by_cases s : b.foot y ∈ b.south
    · refine ⟨(j.left s).atPt.omega.trans (e.1 s).1,
        (Coord.sliceData_congr ?_).trans (e.1 s).2⟩
      filter_upwards [(j.height y).eventually (j.left s).physical] with z m
      rw [Coord.pullback, Coord.pullback, m]
    · have z : b.foot y = tx 0 y := by rw [Region.foot, j.foot_zero s]
      have n := j.foot_north s
      have p := Coord.pullback_congr (j.chart s) c.physical
      rw [Coord.pullback_id] at p
      rw [z] at n ⊢
      rw [(j.right n).omega, Coord.sliceData_congr p,
        data y n ((e.2 s).1.trans_ne one_ne_zero)]
      exact e.2 s

end Glued

lemma Germ.scri (g : Germ c a p) (h : a.Ω p = 0 → Outflow a a.Ω p)
    (z : c.Ω p = 0) : Outflow c c.Ω p := by
  rw [g.atPt.omega] at z
  have e : Coord.gradUp c.g c.Ω p = Coord.gradUp a.g a.Ω p := by
    simp only [Coord.gradUp, pd, g.atPt.metric, g.omega.fderiv_eq]
  rw [Outflow, e, g.atPt.metric]
  exact h z

lemma solves {b : Region} (v : b.c.Vacuum ∞ p) (h : b.c.Ω p ≠ 0) : b.Solves p :=
  ⟨v.ricci.self_of_nhds h, v.divided.self_of_nhds h⟩

/-! ## Closed case -/

lemma Glued.equations (j : Glued b a d c) (i : ClosedInput b a d)
    (hp : p ∈ interior b.K) (pos : 0 < c.Ω p) :
    Region.Solves { b with c } p := by
  by_cases s : p ∈ b.south
  · exact solves (j.vac s).self_of_nhds pos.ne'
  have r : ∀ᶠ q in 𝓝 p, q ∈ b.north := by
    have cl : IsClosed b.south := isClosed_closure
    filter_upwards [mem_interior_iff_mem_nhds.mp hp, cl.isOpen_compl.eventually_mem s]
      with q k n using (cover k).resolve_left n
  have g : Germ c b.c p := r.mono fun _ => j.right
  change Coord.ricci c.physical p = 0 ∧ c.d p = c.Ω p • defect 0 c.physical p
  rw [g.atPt.omega] at pos ⊢
  rw [g.atPt.divided, Coord.ricci_congr g.physical, defect_congr g.physical]
  exact i.equations (mem_interior_iff_mem_nhds.mpr r) pos

lemma cone [SecondAPI] (j : Glued b a d c) (i : ClosedInput b a d) :
    Region.Cone {b with c} d := by
  have m : Hem.Match b.c b.north b.v c :=
    ⟨i.hem, fun hp => (j.north hp).mono fun _ => Smooth.good,
      fun _ hp => (j.right hp).metric.symm, fun _ hp => (j.right hp).omega.symm⟩
  have v := m.pastShape
  refine {
    toWhole := j.whole (fun _ hp n => (m.data hp n).symm)
    vertex := v.vertex.1
    vertex_box := v.time_pos
    Ω_zero := v.Ω_zero
    crit := v.crit
    hess := v.hess
    equations := j.equations i
    shape hp h := j.shape (P := fun q => 0 ≤ c.Ω q) hp
      (fun s => (j.left s).omega.mono fun q e => by rw [e])
      (fun n => v.local_iff n h)
    scri hp h := (cover hp).elim
      (fun s => (j.left s).scri (j.south_scri s)) (fun n => v.scri n h)
    cone_iff := ?_
  }
  have t : ∀ᶠ q in 𝓝 b.v, 0 ≤ q 0 := ctime.continuousAt.eventually (le_mem_nhds v.time_pos)
  exact (t.and v.cone_iff).mono fun q h =>
    ⟨fun k => h.2.mp ⟨k,h.1⟩, fun e => (h.2.mpr e).1⟩

/-! ## Top -/

lemma top [SecondAPI] (j : Glued b a d c) (i : OpenInput b a d)
    (u : ∀ p ∈ b.north, Germ c b.c p) : Region.Top {b with c} d where
  toWhole := j.whole (fun _ hp _ => Coord.sliceData_congr (u _ hp).physical)
  shape {p} hp := by
    refine j.shape (P := fun q => 0 ≤ c.Ω q ∧ 0 ≤ b.w q) hp ?_ ?_
    · intro s
      have w := (i.smooth hp).self_of_nhds.continuousAt.eventually
        (le_mem_nhds (i.before s))
      filter_upwards [(j.left s).omega,w] with q e w
      rw [e]; exact (and_iff_left w).symm
    · intro n
      filter_upwards [(u _ n).omega,i.shape n] with q e h
      rw [e]; exact h
  scri hp := (cover hp).elim (fun s => (j.left s).scri (j.south_scri s))
    (fun n => (u _ n).scri (i.scri n))
  smooth := i.smooth
  top {p} hp z := by
    have n := (cover hp).resolve_left (fun s => (i.before s).ne' z)
    have e := (j.right n).metric
    simpa only [Coord.gradUp, e] using i.top n z
  equations {p} hp := by
    have v : ∀ᶠ y in 𝓝 p, c.Vacuum ∞ y := by
      rcases cover hp with s | n
      · exact j.vac s
      · filter_upwards [(u _ n).near, i.equations n] with y g v using g.vacuum v
    exact v.mono fun _ r => ⟨r.dense.self_of_nhds, solves r⟩

public theorem assemble [CoreAPI] [SecondAPI] [EvolutionAPI] [DivAPI] : Theory where
  glueClosed i := by
    obtain ⟨_,j,_⟩ := glue i.toPieces i.compare (fun _ => id)
    exact ⟨_,cone j i, fun _ => j.right, fun _ s => (j.left s).atPt⟩
  glueOpen i := by
    obtain ⟨_,j,r⟩ := glue i.toPieces i.compare (subset_univ _)
    exact ⟨_,top j i (fun p hp => (r p hp).mono fun _ e => e trivial),
      fun _ => j.right, fun _ s => (j.left s).atPt⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Long.Seam.assemble

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Long.Seam
