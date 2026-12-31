module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.GeometryCornerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.GeometryOverlapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door.Pattern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Slab to chamber

At the seam of a draw, near the cut, we can conjugate rays
to the E chart by a map with C¹ convergence. This uses exact
vacuum overlap: see `Overlap`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Bichar Cyl Set Filter Ultra
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Bichar.Change

def comp (D C : Change) : Change where
  f := D.f ∘ C.f
  w := fun z => D.w (C.f z) * C.w z
  σ := D.σ * C.σ

variable [ChangeAPI] {C D : Change} {g h k : Met} {z : V 4}

lemma At.comp (d : D.At h k (C.f z)) (c : C.At g h z) :
    (D.comp C).At g k z := by
  have j {x} (c : C.At g h x) (d : D.At h k (C.f x)) :
      (D.comp C).jac x = D.jac (C.f x) * C.jac x :=
    jacmat_comp (d.cd.differentiableAt (by decide)) (c.cd.differentiableAt (by decide))
  refine ⟨c.source, d.target, d.cd.comp _ c.cd,
    (d.cd_w.comp _ (c.cd.of_le (by decide))).mul c.cd_w, mul_pos d.pos c.pos,
    by simp [Change.comp, mul_pow, d.sign, c.sign], ?_, ?_⟩
  · filter_upwards [c.eventually, c.cd.continuousAt.eventually d.eventually] with x c d
    rw [c.eqn.eq_of_nhds, metric, d.eqn.eq_of_nhds, metric, ← pull_mul, metric]
    rw [frame, frame, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← j c d]
    rfl
  · obtain ⟨v, hv, ht⟩ := c.positive
    have hn := hv.1
    rw [c.pull_jac, smul_bil, bil_pull] at hn
    have hw : bil (h (C.f z)) (C.σ • (C.jac z *ᵥ v)) (C.σ • (C.jac z *ᵥ v)) ≤ 0 := by
      rw [bil_smul_left, bil_smul_right, ← mul_assoc, ← sq, c.sign, one_mul]
      exact nonpos_of_mul_nonpos_right hn.le (pow_pos c.pos _)
    refine ⟨v, hv, ?_⟩
    have e := d.oriented hw ht
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← j c d, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc] at e
    exact e

end Bichar.Change

namespace DeckStat

namespace RawLite

variable {U U' : Set (V 4)} {g : Hy Met} {g₀ g₁ : Met}

lemma mono (h : RawLite U g g₀) (hs : U' ⊆ U) : RawLite U' g g₀ where
  regular hx := h.regular (hs hx)
  metric hx := h.metric (hs hx)
  flow hp := h.flow (hp.mono hs)

lemma congr (h : RawLite U g g₀) (he : ∀ z ∈ U, g₁ =ᶠ[𝓝 z] g₀) : RawLite U g g₁ where
  regular hx := (h.regular hx).congr (he _ hx)
  metric hx cx ht := by
    rw [(he _ hx).eq_of_nhds]
    exact h.metric hx cx ht
  flow hp cs ce ct hs ht := by
    obtain ⟨hp', eq⟩ := hp.congr (fun z hz => (he z hz).symm)
    rw [← eq]
    exact h.flow hp' cs ce ct hs ht

lemma of_lite (h : Lite uf @g g₀ U) : RawLite U g g₀ where
  regular hx := h.regular _ hx
  metric hx cx _ := ⟨cx.index_pair.ev (h.eventually_regular _ hx),
    cx.index_pair.map (h.metric _ hx).tendsto⟩
  flow hp cs ce ct _ _ := by
    have q := (cs.prodMk (ce.prodMk ct)).index_pair
    exact ⟨q.ev (h.lives (_, _, _) hp), q.map (h.flow (_, _, _) hp).tendsto⟩

end RawLite

namespace Corner

open Attach.Door

variable (C : Corner)

/-- Effective cap. -/
abbrev cap₀ := C.P.c .future

abbrev pat : Hy Pattern := C.P.pat C.d.ℓ
abbrev pat₀ := C.P.pat 0

lemma tiny : Near (𝓝 0) C.M⁻¹ :=
  tendsto_inv_atTop_zero.comp C.bigM.tendsto

lemma offset : Near (𝓝 0) C.d.ℓ :=
  squeeze_zero_norm' (C.draw.mono fun hi => hi.small.le) C.tiny.tendsto

lemma pat_good : Ev C.pat.Good :=
  C.ready.good.stable_offset C.offset.tendsto

lemma live₀ : Live C.g₀ := C.lite.regular

lemma live : Ev (Live C.g) := by
  filter_upwards [C.cd, C.good] with i cd good x hx
  exact ⟨(cd _ hx).of_le (by decide), (isOpen_X.eventually_mem hx).mono good⟩

lemma upright : Ev (C.pat.Upright (met C.g)) :=
  C.ready.upright.stable C.ready.good C.live₀.good C.good
    (fun _ hx => (C.lite.metric _ hx).tendsto) C.offset.tendsto

lemma draw60 : Ev (C.d.Valid 60 C.P C.U (met C.g) C.M C.s) :=
  C.draw.mono fun hi => hi.of_le (le_max_right ..)

lemma Ω {x₀} (hx : x₀ ∈ C.U) {x : Hy (V 4)} (cx : Near (𝓝 x₀) x) (ht : Ev (0 ≤ x 0)) :
    NearJet 1 C.d.c.Ω C.cap₀.Ω x x₀ := by
  have ham : Ev (x ∈ above C.U) := (cx.open C.collar.op hx).and ht
  refine .of_jnorm_sub cx ?_ ((C.collar.regular hx).cd_Ω.of_le (by decide)) ?_
  · filter_upwards [C.draw60, ham] with i d hx
    exact ((d.future.vacuum hx).self_of_nhds.cd_Ω).of_le (by decide)
  · refine squeeze_zero' (Eventually.of_forall fun _ => jnorm_nonneg ..) ?_ C.tiny.tendsto
    filter_upwards [C.draw, ham] with i d hx using (d.Ω hx).le

/-! ## Pulling the physical metric -/

open Render.Gas

/-- Unit weight, future sign. -/
def lift (f : V 4 → V 4) : Change := ⟨f, fun _ => 1, 1⟩

section

variable {f : V 4 → V 4} {g : Met} {x : V 4}

lemma lifted : (lift f).metric g = Coord.pullback f g := by
  ext
  simp only [Change.metric, Change.frame, lift, one_smul]
  rfl

lemma ready_lift {H} (tr : Transfer (g (f x)) (jacmat f x) 1 H 1)
    (cd : ContDiffAt ℝ 3 f x) (reg : Regular g (f x)) :
    (lift f).Ready g x ∧ H = (lift f).metric g x := by
  have e : pull (g (f x)) (jacmat f x) = H := by simpa using tr.eqn
  have he : H = (lift f).metric g x := by rw [lifted]; exact e.symm
  refine ⟨⟨reg, cd, contDiffAt_const, zero_lt_one, one_pow _, he ▸ tr.chart, ?_⟩, he⟩
  let v := sliceNormal H
  have hv := tr.chart.sliceNormal_time
  have hc := (tr.causal_iff v).mpr (tr.chart.good.causal_of_time hv)
  rw [one_smul] at hc
  refine ⟨v, by rw [← he]; exact hv, mul_pos zero_lt_one (tr.ambient.causal_pos hc ?_)⟩
  intro hz
  have hn : bil H v v < 0 := hv.1
  change jacmat f x *ᵥ v = 0 at hz
  rw [← e, bil_pull, hz] at hn
  simp [bil] at hn

lemma enters [ChangeAPI] (r : (lift f).Ready g x) :
    Enters g f 1 ((lift f).metric g) x := by
  refine ⟨r.toAt.cd, ?_⟩
  filter_upwards [r.eventually_ready] with z rz
  have e : pull (g (f z)) (jacmat f z) = (1 : ℝ) • ((lift f).metric g z) := by
    rw [one_smul, lifted]
    rfl
  obtain ⟨v, hv, ht⟩ := rz.positive
  exact .of_causal rz.toAt.target.sliced rz.sliced zero_lt_one e (one_mul _)
    (rz.sliced.good.causal_of_time hv) (rz.sliced.good.ne_zero hv) ht.le

end

def read₀ : Change := lift (C.P.χ .future)

/-- Same reading map, translated in time. -/
def readCap : Hy Change :=
  lift (fun x => C.read₀.f x + tx C.d.ℓ 0)

abbrev right : Hy Met := C.readCap.metric (met C.g)

structure Reads (x : V 4) : Prop where
  cd : ContDiffAt ℝ 60 C.read₀.f x
  xmem : C.read₀.f x ∈ X
  zone : C.read₀.f x ∈ interior C.zone
  ready : C.read₀.Ready (met C.g₀) x
  eq : C.cap₀.g x = C.read₀.metric (met C.g₀) x

variable {y₀ : V 3} (hy : y₀ ∈ C.P.disk .future)

include hy in
lemma reads : ∀ᶠ x in 𝓝 (tx 0 y₀), C.Reads x := by
  have xm : C.P.χ .future (tx 0 y₀) ∈ X := by
    rw [← Function.comp_apply (f := C.P.χ .future) (g := tx 0),
      ((C.ready.works _).slice hy).eq_of_nhds]
    exact Side.chart_ne _ C.ready.good y₀
  have h := (C.ready.works _).match_disk hy
  filter_upwards [h, h.self_of_nhds.2.1.continuousAt.eventually (isOpen_X.eventually_mem xm)]
    with x hx xm
  have r := ready_lift hx.2.2.1 (hx.2.1.of_le (by decide)) (C.live₀ _ xm)
  exact ⟨hx.2.1, xm, hx.1, r.1, r.2⟩

namespace Reads
open SmoothBranching.Extensions Ultra.NearJet.Extensions

variable {C} {x₀ : V 4} (r : C.Reads x₀)
include r

lemma jet {x : Hy (V 4)} (cx : Near (𝓝 x₀) x) :
    NearJet 60 C.readCap.f C.read₀.f x x₀ := by
  have ct : Near (𝓝 (0 : V 4)) (tx C.d.ℓ 0) := by
    simpa using near_tx C.offset (.const 0)
  have cj := (r.cd.nearJet (n := 60) cx).add (.const ct cx)
  simpa only [add_zero] using! cj

lemma tends : Change.TendsAt 2 uf (fun _ => C.readCap) C.read₀ x₀ :=
  ⟨TendsCAt.of_nearJet (n := 3) fun _ cx => (r.jet cx).of_le (by decide),
    contDiffAt_const.tendsCAt, .of_forall fun _ => rfl⟩

variable [ChangeAPI] {x : Hy (V 4)}

lemma stable (cx : Near (𝓝 x₀) x) : Ev (C.readCap.Ready (met C.g) x) :=
  cx.index_pair.ev (r.ready.stable r.tends C.lite.toBaseLimit r.xmem)

lemma vac [CurvatureAPI] (cx : Near (𝓝 x₀) x) :
    Ev (∀ᶠ z in 𝓝 x, Overlap.Vac C.right z) := by
  have cm := r.jet cx
  have pos := cm.near.open (isOpen_X.inter isOpen_interior) (And.intro r.xmem r.zone)
  filter_upwards [cm.cd, pos, C.cd, C.vac, r.stable cx] with i hc pos cd vac r
  filter_upwards [hc.eventually (by decide), hc.continuousAt.eventually
      ((isOpen_X.inter isOpen_interior).eventually_mem pos), r.eventually_ready]
    with z hc pos r
  refine ⟨r.sliced, ?_, ?_⟩
  · exact C.readCap.cd_metric (hc.of_le (by decide)) contDiffAt_const (cd _ pos.1)
  · have hm : Coord.IsMetricAt 2 (met C.g) (C.readCap.f z) :=
      ⟨r.target.cd, r.target.sliced_near.mono (fun _ hz => hz.isSymm), r.target.sliced.det_ne⟩
    have ric := hm.ricci_pullback r.cd (isUnit_iff_ne_zero.mp r.toAt.jac_unit)
    rw [Coord.pullback, vac _ pos.1 (interior_subset pos.2)] at ric
    change Coord.ricci ((lift _).metric _) z = 0
    rw [lifted]
    exact ric.trans (by simp [pull])

end Reads

/-- The chamber plateau with the same translation as the reading map. -/
lemma read_slice₀ (hy : y₀ ∈ C.P.disk .future) :
    C.read₀.f ∘ tx 0 =ᶠ[𝓝 y₀] C.pat₀.plusChart ∘ tx 0 :=
  (C.ready.works _).slice hy

lemma read_slice {y : Hy (V 3)}
    (he : C.read₀.f ∘ tx 0 =ᶠ[𝓝 y₀] C.pat₀.plusChart ∘ tx 0)
    (cy : Near (𝓝 y₀) y) :
    Ev (C.readCap.f ∘ tx 0 =ᶠ[𝓝 y] C.pat.plusChart ∘ tx 0) := by
  filter_upwards [cy.ev he.eventuallyEq_nhds] with i hi
  filter_upwards [hi] with z hz
  simp only [Function.comp_apply] at hz
  change C.read₀.f (tx 0 z) + tx _ _ = C.pat.plusChart _
  rw [hz, Pattern.plus_bottom, Pattern.plus_bottom, ← tx_add, add_zero]
  simp [pat, pat₀, Pattern.plus, Plan.pat, add_comm]

section

variable (ha : rad y₀ = C.P.a)
include ha

lemma a_mem : y₀ ∈ C.P.disk .future :=
  C.ready.mem_disk.mpr (by
    rw [ha]
    exact ⟨by linarith only [C.ready.D_pos, C.ready.a_lt], fun _ => le_rfl⟩)

lemma a_U : tx 0 y₀ ∈ C.U := C.collar.sub (C.a_mem ha).1

lemma a_R : rad y₀ < C.P.R := by
  rw [ha]
  linarith only [C.ready.a_lt, C.ready.D_pos, C.ready.D_lt]

lemma a_reads : C.Reads (tx 0 y₀) := (C.reads (C.a_mem ha)).self_of_nhds

variable [ChangeAPI]

lemma seam [CurvatureAPI] {x : Hy (V 4)} (cx : Near (𝓝 (tx 0 y₀)) x) (ht : Ev (0 ≤ x 0)) :
    Ev (∀ᶠ z in 𝓝 x,
      Overlap.Seam C.d.c.g C.d.c.physical C.right C.d.c.Ω z) := by
  have one := ((C.ready.works _).one (C.a_mem ha).1 (C.a_R ha).le).self_of_nhds
  have pos := (C.Ω (C.a_U ha) cx ht).near.ev_pos (one.symm ▸ zero_lt_one)
  filter_upwards [C.draw60, cx.open C.collar.op (C.a_U ha), ht, pos, (C.a_reads ha).vac cx]
    with i d xu ht pos h
  have v := d.future.vacuum ⟨xu, ht⟩
  have cont := v.self_of_nhds.cd_Ω.continuousAt
  filter_upwards [v, h, cont.eventually (eventually_gt_nhds pos)] with z v h pos
  exact ⟨⟨v.physical_sliced pos.ne',
      (v.physical_isMetricAt pos.ne').contDiffAt.of_le (by decide),
      v.ricci.self_of_nhds pos.ne'⟩,
    h, pos, v.cd_Ω.of_le (by decide), by
    rw [Cartan.Cap.physical, inv_pow, smul_inv_smul₀ (pow_pos pos _).ne']⟩

lemma data [SecondAPI] {y : Hy (V 3)} (cx : Near (𝓝 (tx 0 y₀)) (tx 0 y)) :
    Ev (Coord.sliceData C.d.c.physical 0 y = Coord.sliceData C.right 0 y) := by
  have cy : Near (𝓝 y₀) y := by simpa using near_sp cx
  have cr := cy.map_nhds continuous_rad.continuousAt
  have aD : rad y₀ < 2 * C.P.D := by linarith only [ha, C.ready.a_lt, C.ready.D_pos]
  filter_upwards [C.draw, cx.open C.collar.op (C.a_U ha), cr.ev_lt (.const _) (C.a_R ha),
    cr.ev_lt (.const _) aD, C.read_slice (C.read_slice₀ (C.a_mem ha)) cy, C.live,
    C.pat_good, C.upright, (C.a_reads ha).stable cx]
    with i d hx yr yd eq live good upright ready
  rw [(d.future.inner ⟨hx, by simp⟩ yr.le).self_of_nhds.2]
  refine ((d.seam .future yd.le).eq_of_nhds).trans ?_
  have ag : Agrees (met C.g) C.readCap.f C.pat.plusChart 1 1 C.right
      (Side.future.metric C.pat (met C.g)) y :=
    ⟨enters ready,
      ⟨(good.cd_plusChart.of_le (by decide)).contDiffAt, Side.transfer_near .future good live.good
        (fun _ h => (live _ h).cd.continuousAt) upright y⟩,
      eq⟩
  have t := ready.target
  exact (ag.data ⟨t.cd.of_le (by decide), t.sliced_near.mono (fun _ h => h.isSymm), t.sliced.det_ne⟩
    rfl).symm

lemma setting [CurvatureAPI] [SecondAPI] (raw : RawLite C.U C.d.c.g C.cap₀.g) :
    ∃ A, Overlap.Setting (tx 0 y₀) A C.cap₀.g C.d.c.g C.d.c.physical C.right C.d.c.Ω := by
  obtain ⟨A, sub, op, a⟩ := mem_nhds_iff.mp (inter_mem (C.collar.op.mem_nhds (C.a_U ha))
    (C.reads (C.a_mem ha)))
  refine ⟨A, tx_zero .., (op.eventually_mem a).mono fun _ hx _ => hx,
    raw.mono (sub.trans inter_subset_left), ?_, C.seam ha, C.data ha⟩
  have r {x} (hx : x ∈ A) : C.Reads x := (sub hx).2
  have lite := C.lite.changeLite op (fun _ hx => (r hx).xmem) (fun _ hx => (r hx).ready)
    (fun _ hx => (r hx).tends)
  exact (RawLite.of_lite lite).congr (fun _ hx => (op.eventually_mem hx).mono fun _ hz => (r hz).eq)

end

/-! ## Passing into chamber coordinates -/

def outside : Set (V 4) := {z ∈ domI | 0.126 < rad (sp (toE z))}

lemma outside_open : IsOpen outside := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have cont := continuous_rad.continuousAt.comp
    (continuous_sp.continuousAt.comp (contDiffAt_toE hz.1).continuousAt)
  exact inter_mem (isOpen_domI.mem_nhds hz.1) (cont (lt_mem_nhds hz.2))

lemma outside_a (ha : rad y₀ = C.P.a) : C.read₀.f (tx 0 y₀) ∈ outside := by
  have q : C.pat₀.Q = 1 := zero_add _
  have hrad : 0.126 < rad (ofDisk (C.pat₀.Q⁻¹ • y₀)) := by
    rw [q, inv_one, one_smul]
    have hy := C.plate _ (rad_angle y₀)
    rw [← ha, rad_smul_angle] at hy
    rw [← hy]
    exact lt_trans (by norm_num) (C.shell₀.bounds _ _).1
  have eq := (C.read_slice₀ (C.a_mem ha)).eq_of_nhds
  simp only [Function.comp_apply, Pattern.plus_bottom] at eq
  rw [eq]
  refine ⟨C.pat₀.plus_mem (rad_pos_iff.mp (ha.symm ▸ C.ready.radius.1)), ?_⟩
  rwa [(C.ready.good.disk_high hrad.le).2, sp_tx]

def enter : Change := (atlas .e).inverse toE

/-- Effective chamber reading. -/
def E₀ : Change := enter.comp C.read₀

variable [ChangeAPI]

lemma enter_at {g : Fabric} (h : Live g) {z} (hz : z ∈ outside) :
    enter.At (met g) (ge g) z := by
  have c := h.atlas_at (c := .e) (toE z) (h.good.temporal_e (radiusAt_half.trans hz.2))
  have d := (contDiffAt_toE (ofE_mem (toE z))).of_le (m := 2) (by decide)
  have e : (atlas .e).f (toE z) = z := ofE_toE hz.1
  simpa only [e] using! c.inverse d (Eventually.of_forall fun _ => toE_ofE _)

lemma E₀_at (ha : rad y₀ = C.P.a) :
    C.E₀.At C.cap₀.g (ge C.g₀) (tx 0 y₀) := by
  refine (enter_at C.live₀ (C.outside_a ha)).comp ?_
  have a := (C.a_reads ha).ready.toAt
  have eq := (C.reads (C.a_mem ha)).mono fun _ r => r.eq
  exact { a with
    source := a.source.congr eq
    eqn := eq
    positive := by
      obtain ⟨v, hv, ht⟩ := a.positive
      exact ⟨v, by rw [eq.self_of_nhds]; exact hv, ht⟩ }

structure Passage (P : Pattern) (g h : Met) (E : Change) (x : V 4) : Prop where
  sign : E.σ = 1
  at_point : E.At g h x
  slice : x 0 = 0 → E.f ∘ tx 0 =ᶠ[𝓝 (sp x)] toE ∘ P.plusChart ∘ tx 0

/-- Chamber readings through a neighborhood of the effective cut point. -/
theorem passage [CurvatureAPI] [SecondAPI] [Overlap.API]
    (ha : rad y₀ = C.P.a) (raw : RawLite C.U C.d.c.g C.cap₀.g) :
    ∃ E : Hy Change, ∀ᶠ x₀ in 𝓝 (tx 0 y₀),
      Passage C.pat₀ C.cap₀.g (ge C.g₀) C.E₀ x₀ ∧
      ∀ {x : Hy (V 4)}, Near (𝓝 x₀) x → Ev (0 ≤ x 0) →
        Ev (Passage C.pat C.d.c.g (ge C.g) E x) ∧ NearJet 1 E.f C.E₀.f x x₀ := by
  obtain ⟨_, s⟩ := C.setting ha raw
  obtain ⟨f, h⟩ := Overlap.API.gauge s
  refine ⟨enter.comp (C.readCap.comp ⟨f, C.d.c.Ω, 1⟩), ?_⟩
  have sl := (C.read_slice₀ (C.a_mem ha)).eventuallyEq_nhds
  have spc : Tendsto sp (𝓝 (tx 0 y₀)) (𝓝 y₀) := by simpa using continuous_sp.tendsto (tx 0 y₀)
  filter_upwards [h, (C.E₀_at ha).eventually, C.reads (C.a_mem ha), spc.eventually sl,
    (C.a_reads ha).cd.continuousAt.eventually (outside_open.eventually_mem (C.outside_a ha))]
    with x₀ hx a r sl o
  refine ⟨⟨one_mul _, a, fun _ => sl.mono fun _ e => congrArg toE e⟩, ?_⟩
  intro x cx ht
  obtain ⟨g, jet⟩ := hx x cx ht
  have j := jet.andThen ((r.jet jet.near).of_le (by decide))
  refine ⟨?_, j.post ((enter_at C.live₀ o).cd.of_le (by decide))⟩
  filter_upwards [g, j.near.open outside_open o, r.stable jet.near, C.live,
    C.read_slice sl (near_sp cx)] with i hv o r live sl
  refine ⟨(one_mul _).trans (one_mul _), ?_, fun hz => ?_⟩
  · apply Change.At.comp (h := met C.g)
    · exact enter_at live o
    · apply Change.At.comp (h := C.right)
      · exact r.toAt
      · exact hv.1
  filter_upwards [sl, hv.2 hz] with y hy ey
  exact congrArg toE ((congrArg C.readCap.f ey).trans hy)

end Corner
end DeckStat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
