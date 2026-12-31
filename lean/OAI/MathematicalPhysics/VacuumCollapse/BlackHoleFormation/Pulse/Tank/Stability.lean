module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSolveAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNearTends
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.EmbarkConv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankLate
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Refinish
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCongr
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram.Seam
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace.Constraints

/-!
# AP stability in a Tank

Translate perturbations of Embark and shear into perturbations of
AP data, then apply AP stability (ordinary and conormal) and
regularity improvement. We use trace theory to keep exact compatibility
while prescribing exactly the shear.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Pulse.Tank
open Set Filter AP AP.Scri
open AP.Ram (inlet small_lt)
open AP.Refinish (cast_le)
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Stability
open SmoothBranching SmoothBranching.Extensions

open Function (uncurry)

/-- The AP input: left face datum, scri datum computed from the
shear and the inherited charges; use the old collar for the corner. -/
def deck (T : Tank) (e : Embark) (S : Param → Beam) : Ram.Deck Param where
  left p := e.inlet.left (p.w, p.u)
  bot z := fill (broadcast 1 T.L (S z) T.a e.inlet.bill)
  corner := e.u

abbrev problem (T : Tank) (e : Embark) (c : Param → Chest) (z : Param) : Problem :=
  (deck T e (fun y => (c y).S)).problem (lapse T.L) z

/-! ## Agreement at the incoming face -/

structure Band (T : Tank) (δ r : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < r
  flat (v) : v ∈ Embark.band T.a δ → T.L =ᶠ[𝓝 v] level

variable {T : Tank} {Z δ r : ℝ} {e : Embark} {S : Param → Beam} {c : Param → Chest}
variable {k : ℕ} {z : Param} {p : Pt}

lemma small {P : ℝ → Prop} {a : ℝ} (h : ∀ᶠ v in 𝓝 a, P v) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v ∈ Embark.band a δ, P v :=
  Box.collar_Icc fun _ hx => (hx.2.antisymm hx.1) ▸ h

lemma little (run : T.Runs k Z e.inlet c) (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Band T δ r := by
  filter_upwards [small run.flat_start.eventuallyEq_nhds, self_mem_nhdsWithin, small_lt hr]
    with _ g pos lt using ⟨pos, lt, g⟩

namespace Band
variable (b : Band T δ r) (good : e.Good k T.a r)
include b

lemma coincide {s : Beam} (dock : T.DockAt e r s) {v : ℝ} {q : Q}
    (hv : v ∈ Embark.band T.a δ) (hq : q ≠ 0) : s =ᶠ[𝓝 (v, q)] e.S := by
  have g : Embark.band T.a r ∈ 𝓝 v :=
    Icc_mem_nhds ((sub_lt_sub_left b.lt _).trans_le hv.1)
      (hv.2.trans_lt (by gcongr; exact b.lt))
  filter_upwards [continuousAt_fst.eventually g, continuousAt_snd.eventually_ne hq]
    with _ h1 h2 using dock _ h1 _ h2

include good

lemma shrink : e.Good k T.a δ := good.shrink b.pos b.lt.le

lemma live {s : Beam} (dock : T.DockAt e r s) (live : Live T.L s (Ici T.a)) :
    Live T.L s (Ici (T.a - δ)) := by
  have either {v} (h : v ∈ Ici (T.a - δ)) : T.a ≤ v ∨ v ∈ Embark.band T.a δ :=
    (le_total _ _).imp_right fun h' => ⟨h, h'.trans (Embark.band_mem b.pos.le).2⟩
  refine ⟨fun hv => ?_, fun hv q hq => ?_, fun hv q hq => ?_, live.spin⟩
  · exact (either hv).elim (fun g => live.cdL g) fun g =>
      contDiff_level.contDiffAt.congr_of_eventuallyEq (b.flat _ g)
  · rcases either hv with g | g
    · exact live.pos g q hq
    · rw [tilt, (b.flat _ g).self_of_nhds, level, aim_time]
      exact zero_lt_one
  · exact (either hv).elim (fun g => live.cdS g q hq) fun g =>
      ((b.shrink good).live.cdS g q hq).congr_of_eventuallyEq
        (b.coincide dock g hq)

lemma full (hp : p ∈ e.ribbon T.a δ) : FullAt 1 (lapse T.L) e.u p := by
  refine ((b.shrink good).full hp).congr .rfl ?_
  filter_upwards [continuousAt_fst.fst.eventually (b.flat _ hp.1)] with q hq
  exact congrArg (fun t => aim t (n q.u)) hq.symm

lemma base {s : Beam} (dock : T.DockAt e r s)
    (hp : p ∈ e.ribbon T.a δ) (hw : p.w = 0) :
    e.u p = broadcast 1 T.L s T.a e.inlet.bill (p.v, p.u) := by
  have inc : uIcc T.a p.v ⊆ Embark.band T.a δ :=
    uIcc_subset_Icc (Embark.band_mem b.pos.le) hp.1
  have py : pay 1 T.L s T.a e.inlet.bill (p.v, p.u) =
      pay 1 level e.S T.a e.inlet.bill (p.v, p.u) :=
    Trace.pay_congr _ hp.2.2
      (fun _ hv hq => ⟨b.flat _ (inc hv), b.coincide dock (inc hv) hq⟩) (fun _ _ => rfl)
  rw [broadcast, py,
    Trace.emit_congr 1 (b.flat _ hp.1) (b.coincide dock hp.1 hp.2.2), ← broadcast,
    ← (b.shrink good).bottom hp.1 hp.2.2, ← hw]

lemma stub (dock : T.DockAt e r (S z)) :
    ((deck T e S).problem (lapse T.L) z).Solves k (Ram.stub (T.box Z) δ) e.u := by
  have mem {p} (hp : p ∈ (Ram.stub (T.box Z) δ).set) : p ∈ e.ribbon T.a δ :=
    ⟨⟨(Embark.band_mem b.pos.le).1.trans hp.1.1, hp.1.2⟩,
      ⟨hp.2.1.1, hp.2.1.2.trans (le_add_of_nonneg_left
        (good.cargo.bound (rad_n hp.2.2)).1.le)⟩, hp.2.2⟩
  refine ⟨good.equiv, fun _ hp => (b.shrink good).cd (mem hp), ?_⟩
  exact fun _ hp => ⟨b.full good (mem hp), (b.shrink good).left (mem hp),
    b.base good dock (mem hp)⟩

end Band

/-- The inherited solution agrees with the new one on a narrow band
just after the initial face, through (and just past) the edge or Tank top,
whichever comes first.

`Ingress.unique` uses the old solution as principal part; this yields
a band uniform for the parameter family. -/
lemma seam (good : e.Good 2 T.a r)
    (run : T.Runs 2 Z e.inlet c) (dock : T.Dock e r c) : T.Seam e c := by
  obtain ⟨d, pos, m⟩ := run.loads
  let B := (T.box Z).grow d
  let h := fun u => min (e.edge (n u)) (T.W T.a)
  have lo : T.a ∈ Icc T.a Z := left_mem_Icc.mpr run.good.time.le
  have ca : ContinuousAt T.W T.a :=
    (run.good.cd_top T.a lo).self_of_nhds.continuousAt
  have g : ∀ᶠ v in 𝓝 T.a, v < Z ∧ T.W T.a - d / 2 < T.W v :=
    (gt_mem_nhds run.good.time).and
      (ca.eventually (lt_mem_nhds (sub_lt_self _ (half_pos pos))))
  obtain ⟨δ, b, top, size⟩ :=
    ((little run good.width).and ((small g).and (small_lt (half_pos pos)))).exists
  have old {p} (hp : p ∈ inlet T.a h δ) : p ∈ e.ribbon T.a δ :=
    ⟨⟨(Embark.band_mem b.pos.le).1.trans hp.1.1, hp.1.2⟩,
      ⟨hp.2.1.1, hp.2.1.2.trans (by gcongr; exact min_le_left ..)⟩, hp.2.2⟩
  have mem {p} (hp : p ∈ inlet T.a h δ) : p ∈ B.set := by
    have gt := top _ (old hp).1
    refine ⟨⟨hp.1.1, gt.1.le.trans (le_add_of_nonneg_right pos.le)⟩,
      ⟨hp.2.1.1, hp.2.1.2.trans ?_⟩, hp.2.2⟩
    change h p.u + δ ≤ T.W p.v + d
    exact (add_le_add ((min_le_right ..).trans (sub_lt_iff_lt_add.mp gt.2).le) size.le).trans
      (by rw [add_assoc, add_halves])
  have reg (q) (hq : q ≠ 0) : ContinuousAt h q ∧ 0 ≤ h q :=
    ⟨((good.cargo.edge (rad_n hq)).continuousAt.comp (contDiffAt_n (m := 2) hq).continuousAt).min
        continuousAt_const,
      le_min (good.cargo.bound (rad_n hq)).1.le (run.good.depth _ lo).le⟩
  have live := (run.at zero_mem_params).slab.live
  obtain ⟨ε, hε, use⟩ := Ram.Ingress.unique 1 (lapse T.L) e.u T.a h δ
    reg b.pos (spinZero_n.comp (fun x => min (e.edge x) (T.W T.a))) good.equiv
    (fun _ hp => ⟨(live.cd_lapse hp.1.1 hp.2.2).of_le (cast_le 2),
      (b.shrink good).cd (old hp), b.full good (old hp)⟩)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [m d ⟨pos.le, le_rfl⟩, dock] with z l dock' p hp pv pw
  refine use _ l.slab.equiv ?_ ⟨⟨pv, hp.1.2⟩, ⟨hp.2.1.1, ?_⟩, hp.2.2⟩
  · intro q hq
    refine ⟨l.slab.cd _ (mem hq), l.slab.full _ (mem hq), fun hv => ?_, fun hw => ?_⟩
    · exact (l.left ⟨mem hq, hv⟩).trans ((b.shrink good).left (old hq) hv).symm
    · exact (l.bottom ⟨mem hq, hw⟩).trans (b.base good dock' (old hq) hw).symm
  · simpa only [h, min_add_add_right] using le_min hp.2.1.2 pw

/-! ## AP data from the shear -/

lemma bottom_tends {o : ℕ∞ω} (ho : o ≠ ω) {E : ℕ → Embark} {D : ℕ → Param → Beam}
    (q : p.u ≠ 0)
    (bill : TendsCAt (o + 4) atTop (fun i => (E i).inlet.bill) e.inlet.bill p.u)
    (along : ∀ v ∈ uIcc T.a p.v, tilt T.L (v, p.u) ≠ 0 ∧ ContDiffAt ℝ (o + 4) T.L v ∧
      TendsCAt (o + 4) atTop (fun i => uncurry (D i)) (uncurry S) (z, v, p.u)) :
    TendsCAt o atTop (fun i => uncurry (deck T (E i) (D i)).bot)
      (uncurry (deck T e S).bot) (z, p) := by
  have hin : Ingoing o atTop z (fun _ _ => 1) (fun _ => 1)
      (fun _ _ => T.L) (fun _ => T.L) D S T.a (fun i _ => (E i).inlet.bill)
      (fun _ => e.inlet.bill) (p.v, p.u) :=
    ⟨ho, q, contDiffAt_const.tendsCAt, fun v hv =>
      let ⟨a, b, c⟩ := along v hv
      ⟨a, (b.fun_comp _ contDiffAt_snd).tendsCAt, c⟩,
      contDiffAt_snd.tendsCAt.andThen (x := (z, p.u)) bill⟩
  have m : ContDiffAt ℝ o (fun x : Param × Pt => (x.1, x.2.v, x.2.u)) (z, p) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.fst.prodMk contDiffAt_snd.snd)
  exact m.tendsCAt.andThen hin.tBroadcast

namespace Data
variable (h : Data T e r S z) (good : e.Good k T.a r)
include h good

lemma equiv : IsEquiv ((deck T e S).bot z) :=
  Trace.equiv_broadcast _ _ _ h.live.spin good.cargo.inlet.cash

lemma scri (hp : p ∈ ((T.box Z).grow δ).base) : ScriAt 1 (lapse T.L) ((deck T e S).bot z) p := by
  have hw : p.w = 0 := hp.2
  rw [show p = here (p.v, p.u) by simp only [here, ← hw]]
  exact (Trace.sound 1 (p := (p.v, p.u))
    (h.live.mono (ordConnected_Ici.uIcc_subset le_rfl hp.1.1.1))
    good.cargo.inlet.cash hp.1.2.2).eqs

lemma smooth (b : Band T δ r) (hv : T.a ≤ p.v) (hq : p.u ≠ 0) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (lapse T.L) q ∧ ContDiffAt ℝ ∞ ((deck T e S).bot z) q := by
  have w := b.live good h.dock h.live
  have i := sub_lt_self T.a b.pos
  filter_upwards [continuousAt_fst.fst.eventually (le_mem_nhds (i.trans_le hv)),
    continuousAt_snd.eventually_ne hq] with q v u
  exact ⟨w.cd_lapse v u, contDiffAt_fill (Trace.sound 1 (p := (q.v, q.u))
    (w.mono (ordConnected_Ici.uIcc_subset i.le v)) good.cargo.inlet.cash u).cdTrace⟩

lemma joint (hv : T.a ≤ p.v) (hq : p.u ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry (deck T e S).bot) (z, p) := by
  refine (bottom_tends (o := ∞) (D := fun _ => S) (E := fun _ => e) ?_ hq
    (good.cargo.inlet.cash.cd hq).tendsCAt ?_).contDiffAt
  · simp
  · rw [uIcc_of_le hv]
    exact fun _ v => ⟨h.live.ne v.1 hq, h.live.cdL v.1, (h.cd _ v.1 hq).tendsCAt⟩

end Data

section Load
variable (l : T.LoadAt k e.inlet c ((T.box Z).grow δ) z)
include l

/-- The family solves the AP problem for the prescribed shear and Inlet. -/
lemma solves : (problem T e c z).Solves k ((T.box Z).grow δ) (c z).u :=
  ⟨l.slab.equiv, l.slab.cd, fun _ hp => ⟨l.slab.full _ hp,
    fun v => l.left ⟨hp, v⟩, fun w => l.bottom ⟨hp, w⟩⟩⟩

lemma fenced : (problem T e c z).Fenced ((T.box Z).grow δ) (c z).u :=
  ⟨fun _ hp => l.top_speed hp, fun ne => (ne rfl).elim⟩

lemma data (dock : T.DockAt e r (c z).S) : Data T e r (fun y => (c y).S) z :=
  ⟨dock, l.slab.live, fun _ => l.S_joint, fun _ => l.tail_joint⟩

end Load

/-- The deck is admissible; in particular corner compatibility is
provided by the old solution. -/
lemma sound {U : Set Param}
    (b : Band T δ r)
    (bound : ∀ p ∈ ((T.box Z).grow δ).axis, p.w ≤ 2)
    (good : e.Good k T.a r)
    (g : ∀ z ∈ U, Data T e r S z) :
    Ram.Sound k U (T.box Z) δ (lapse T.L) (deck T e S) where
  left_spin _ := good.cargo.inlet.spin
  left_cd p hp :=
    (good.cargo.inlet.cd (p := (p.w, p.u)) ⟨hp.1.2.1.1, bound _ hp⟩ hp.1.2.2).fun_comp p
      (f := fun q : Pt => (q.w, q.u)) (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  equiv _ hz := (g _ hz).equiv good
  cd _ hp := ((g _ hp.1).joint good hp.2.1.1.1 hp.2.1.2.2).of_le (cast_le k)
  scri _ hz _ := (g _ hz).scri good
  corner _ hz := b.stub good (g _ hz).dock

/-! ## Smooth approximants -/

lemma seed (good : e.Good k T.a r) (run : T.Runs k Z e.inlet c)
    (dock : T.Dock e r c) (hz : z ∈ params) :
    ∃ δ > 0, Refinish.Seed k δ (problem T e c z) ((T.box Z).grow δ) (c z).u e.u := by
  obtain ⟨d, pos, l⟩ := run.loads
  obtain ⟨δ, b, hδ⟩ := ((little run good.width).and (small_lt (half_pos pos))).exists
  have m := (l δ ⟨b.pos.le, hδ.le.trans (half_le_self pos.le)⟩).self_of_nhdsSet z hz
  have x : δ + δ ≤ d := (add_le_add hδ.le hδ.le).trans (add_halves d).le
  have m' := (l (δ + δ) ⟨add_nonneg b.pos.le b.pos.le, x⟩).self_of_nhdsSet z hz
  have t := data m (Filter.Eventually.self_of_nhdsSet dock z hz)
  refine ⟨δ, b.pos,
    { good := m.good
      zero := rfl
      pos := b.pos
      inv := isInv_lapse T.L
      lapse := fun p _ => fderiv_lapse_dw T.L p
      equiv := t.equiv good
      scri := ?_
      smooth := fun _ hp => (t.smooth good b hp.1.1 hp.2.2).mono fun _ h => h.1
      bottom := fun _ hp => (t.smooth good b hp.1.1.1 hp.1.2.2).mono fun _ h => h.2
      sol := by rw [Box.grow_grow]; exact solves m'
      fence := fenced m
      stub_sol := b.stub (Z := Z) good t.dock
      local_smooth := fun _ => good.smooth }⟩
  rw [Box.grow_grow]
  exact fun _ => t.scri good

/-- Smooth approximants also coat the original solution at scri. -/
lemma improved {u : ℕ → Pt → State} (pos : 0 < δ)
    (run : T.Runs k Z e.inlet c) (hz : z ∈ params)
    (g : Refinish.Result k (problem T e c z) ((T.box Z).grow δ) (c z).u u) :
    T.Coat Z (c z) ∧ Chest.Approx k Z (c z) := by
  obtain ⟨b, hb, smooth⟩ := g.late
  have inc := (T.box Z).subset_grow pos.le
  have late := run.late hz
  refine ⟨?_, late, b, hb, ?_⟩
  · obtain ⟨i, eq, h⟩ := smooth.exists
    refine ⟨_, eq, fun p hp => ?_⟩
    filter_upwards [(h _ (inc hp.1)).2.1, run.good.tidy.nhds_grow hp.1 pos,
      continuousAt_snd.eventually_ne hp.1.2.2,
      continuousAt_fst.snd.eventually (ge_mem_nhds (hp.2.trans_lt hb))]
      with q cd near nz low
    exact ⟨cd, fun v w => (h _ (near ⟨v, w, nz⟩)).2.2 low⟩
  · intro a ha
    let d : ℕ → Chest := fun i => ⟨u i, (c z).S⟩
    have n : ∀ᶠ i in atTop,
        Chest.FamilyNear k Z (fun _ => d i) (fun _ => c z) a := by
      refine Chest.FamilyNear.of_ram (m := 2) (by decide) ?_ ?_ ha
      · intro x hx
        have hp := run.late_subset hx.2
        exact contDiffAt_snd.tendsCAt.andThen (g.tends x.2 (inc hp)
          ⟨run.neg.trans_le ((by norm_num : (0 : ℝ) ≤ 0.01).trans hx.2.1.1),
           hp.1.2.trans_lt (lt_add_of_pos_right _ pos)⟩
          (hp.2.1.2.trans_lt (lt_add_of_pos_right _ pos)))
      · intro x hx
        exact (((late.tail hx.2.1 hx.2.2).of_le (cast_le k)).fun_comp x contDiffAt_snd).tendsCAt
    obtain ⟨i, ni, eq, h⟩ := (n.and smooth).exists
    refine ⟨d i, ?_, ni.at zero_mem_params, rfl,
      fun _ hp => (h _ (inc (run.late_subset hp))).2.2⟩
    have s := (run.at hz).slab
    have s' : (d i).OnBox ∞ (T.box Z) T.L := by
      refine ⟨eq, fun _ hp => (h _ (inc hp)).1,
        fun _ hp => (h _ (inc hp)).2.1, s.live, ?_, s.tail⟩
      intro v q hv hq
      obtain ⟨r, t⟩ := s.trace hv hq
      exact ⟨r, ((h _ (inc ⟨hv, ⟨le_rfl, (run.good.depth _ hv).le⟩, hq⟩)).2.2 hb.le).trans t⟩
    exact s'.late (run.neg.le.trans (by norm_num)) le_rfl run.late_subset run.flat_end

/-! ## Perturbations -/

variable {E : ℕ → Embark} {D : ℕ → Param → Beam}

lemma shear (h : T.Change k r e c E D) (hz : z ∈ params) (hv : T.a ≤ p.v) (hq : p.u ≠ 0) :
    ∀ᶠ y in 𝓝 (z, p), ∀ v ∈ uIcc T.a y.2.v,
      TendsCAt k atTop (fun i => uncurry (D i)) (fun x => (c x.1).S x.2) (y.1, v, y.2.u) := by
  refine eventually_ball_Icc (tendsto_const_nhds.min continuousAt_snd.fst.fst.tendsto)
    (tendsto_const_nhds.max continuousAt_snd.fst.fst.tendsto) ?_
  rw [min_eq_left hv, max_eq_right hv]
  intro v ht
  rw [← nhds_prod_eq]
  exact (continuousAt_fst.fst.prodMk (continuousAt_snd.prodMk continuousAt_fst.snd.snd)).eventually
    (h.tends _ ⟨hz, ht.1, hq⟩)

/-- Bottom-trace convergence from input convergence. The charges at
the start are recovered from the collar; the shear along each generator
is known on a neighborhood. -/
lemma bottom (b : Band T δ r) (good : e.Good (k + 6) T.a r)
    (g : Data T e r (fun y => (c y).S) 0)
    (h : T.Change (k + 6) r e c E D) :
    StrongNear k atTop (fun i => uncurry (deck T (E i) (D i)).bot)
      (uncurry (deck T e (fun y => (c y).S)).bot) (params ×ˢ (T.box Z).base) := by
  rintro ⟨z, p⟩ ⟨hz, ⟨hp, _, hq⟩, _⟩
  have v₀ := sub_lt_self T.a b.pos
  filter_upwards [shear h hz hp.1 hq,
    continuousAt_snd.fst.fst.eventually (le_mem_nhds (v₀.trans_le hp.1)),
    continuousAt_snd.snd.eventually_ne hq] with y sh hy ny
  have hk : (k : ℕ∞ω) + 4 ≤ ↑(k + 6 : ℕ) := by exact_mod_cast (by omega : k + 4 ≤ k + 6)
  refine bottom_tends (by simp) ny ?_ ?_
  · have bill : TendsCAt (k + 4 : ℕ) atTop (fun i => (E i).inlet.bill) e.inlet.bill y.2.u := by
      exact h.conv.bill good h.good (by omega) ny
    simpa using bill
  · intro v hv
    have m := b.live good g.dock g.live
    have t : v ∈ Ici (T.a - δ) := ordConnected_Ici.uIcc_subset v₀.le hy hv
    exact ⟨m.ne t ny, (m.cdL t).of_le (hk.trans (cast_le _)), (sh v hv).of_le hk⟩

/-- The input perturbation yields a suitable `Scene`. We work with
six spare orders for trace theory in the convergence argument. -/
lemma scene (good : e.Good (k + 6) T.a r)
    (run : T.Runs (k + 6) Z e.inlet c) (dock : T.Dock e r c)
    (h : T.Change (k + 6) r e c E D) :
    ∃ U δ, Ram.Scene k params U (T.box Z) δ (lapse T.L)
      (deck T e (fun y => (c y).S)) (fun i => deck T (E i) (D i)) (fun y => (c y).u) := by
  have hk : k ≤ k + 6 := by omega
  have m := run.lower hk
  have cv := h.conv.lower hk
  obtain ⟨d, pos, l⟩ := m.loads
  obtain ⟨δ, b, size⟩ := ((little run good.width).and (small_lt pos)).exists
  obtain ⟨U, op, su, new⟩ := parameter_margin ((tendsto_snd.eventually
    ((l δ ⟨b.pos.le, size.le⟩).and dock)).and h.data)
  obtain ⟨_, both⟩ := new.exists
  have old z hz := (both z hz).1.1
  have ref z hz := data (old z hz) (both z hz).1.2
  have o := old _ (su zero_mem_params)
  have bound (p) (hp : p ∈ ((T.box Z).grow δ).axis) : p.w ≤ 2 :=
    hp.1.2.1.2.trans (o.top_bound hp.1.1).le
  refine ⟨U, δ,
    { compact := isCompact_params
      opened := op
      subset := su
      good := m.good
      null := rfl
      pos := b.pos
      inv := isInv_lapse T.L
      lapse := fun p hp =>
        ⟨(o.slab.live.cd_lapse hp.1.1 hp.2.2).of_le (cast_le k), fderiv_lapse_dw T.L p⟩
      ref := sound b bound (good.lower hk) ref
      cd := fun _ hp => (old _ hp.1).u_joint hp.2
      sol := fun _ hz => solves (old _ hz)
      clear := fun _ hz _ hp => (m.at hz).top_speed hp
      perturb := ?_
      left := ?_
      bottom := bottom b good (ref 0 (su zero_mem_params)) h
      corner := ?_ }⟩
  · filter_upwards [new, h.good] with i hi he
    exact sound b bound (he.lower hk) fun z hz => (hi z hz).2
  · rintro p ⟨hp, pos⟩
    have c (x : Pt) : ContDiffAt ℝ k (fun y : Pt => (y.w, y.u)) x :=
      contDiffAt_fst.snd.prodMk contDiffAt_snd
    have w := bound p ⟨(T.box Z).subset_grow b.pos.le hp.1, hp.2⟩
    exact ((c p).continuousAt.eventually (cv.left _ ⟨⟨pos, w⟩, hp.1.2.2⟩)).mono
      fun y ty => (c y).tendsCAt.andThen ty
  · obtain ⟨n, npos, -, t⟩ := cv.corner
    exact ⟨n, npos, fun _ hp => t _ ⟨hp.1.2, hp.2.2, hp.2.1.2.2⟩⟩

/-- Read back a stable family from AP stability. -/
lemma reply {n : ℕ} {u : ℕ → Param → Pt → State} (run : T.Runs n Z e.inlet c)
    (h : T.Change n r e c E D)
    (p : Ram.Progress k params (T.box Z) (lapse T.L) (fun i => deck T (E i) (D i))
      (fun y => (c y).u) u) :
    ∃ d, T.Reply k Z c E D d := by
  obtain ⟨d, pos, l⟩ := run.loads
  obtain ⟨δ, hδ, a⟩ := p.solves
  refine ⟨fun i y => ⟨u i y, D i y⟩, fun _ _ => rfl, ?_, p.tends, p.power⟩
  filter_upwards [a.curry, h.data.curry] with i b new
  refine ⟨run.neg, run.flat_start, run.flat_end, run.width, min d δ, lt_min pos hδ,
    fun s hs => ?_⟩
  obtain ⟨hd, he⟩ := le_min_iff.mp hs.2
  filter_upwards [new, b, l s ⟨hs.1, hd⟩] with z g hz o
  obtain ⟨cd, w, f⟩ := hz
  have inc := (T.box Z).grow_mono he
  refine
    { good := o.good
      slab := {
        equiv := w.equiv
        full := fun _ hp => (w.onSet _ (inc hp)).full
        ev_cd := fun _ hp => (w.cd _ (inc hp)).eventually (by simp)
        live := g.live
        trace := ?_
        tail := fun hv hq =>
          (g.tail _ hv hq).fun_comp _ (contDiffAt_const.prodMk contDiffAt_id) }
      top_bound := o.top_bound
      top_speed := f s ⟨hs.1, he⟩ _
      u_joint := fun hp => cd _ (inc hp)
      S_joint := g.cd _
      tail_joint := g.tail _
      left := fun hp => (w.onSet _ (inc hp.1)).left hp.2
      bottom := fun hp => (w.onSet _ (inc hp.1)).bot hp.2 }
  intro v q hv hq
  have m : ((v, (0 : ℝ)), q) ∈ ((T.box Z).grow δ).set :=
    inc ⟨hv, ⟨le_rfl, (o.good.depth _ hv).le⟩, hq⟩
  exact ⟨pay 1 T.L (D i z) T.a (E i).inlet.bill (v, q), (w.onSet _ m).bot rfl⟩

/-! ## Assembly -/

public theorem contract [SolveAPI]
    [GoursatAPI] : PerturbAPI where
  change k := by
    obtain ⟨n, hn, m⟩ := Ram.stability k
    refine ⟨n + 6, by omega, fun good run dock h => ?_⟩
    obtain ⟨_, _, s⟩ := scene good run dock h
    obtain ⟨_, p⟩ := m s
    exact reply run h p
  seam := seam
  improve k := by
    obtain ⟨n, hn, m⟩ := Refinish.approximate k
    refine ⟨n, hn, fun good run dock _ hz => ?_⟩
    obtain ⟨_, pos, s⟩ := seed good run dock hz
    obtain ⟨_, p⟩ := m s
    exact improved pos (run.lower (by omega)) hz p

end Stability
end Pulse.Tank
end

public section

namespace Assembly.Main
open Pulse
attribute [scoped instance] Tank.Stability.contract
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
