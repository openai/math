module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabGearKeeper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.RackProof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear.BreezeProof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonShift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCountable
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear

/-!
# Stationary chamber geometry for renewal

Produce the package of renewal geometry hypotheses in I from
site data including the marked bridge geometry. It will work on
the .133 disk. Show persistence at undetuned stations; we apply
sheet and bridge transfer independently, not claiming persistence
of the marked configuration. Cf. Hb, Hc and He.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Gear

open Filter Set SmoothBranching.Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Code Cal SmoothBranching.Geometry SmoothBranching.Ultra

/-- Concretize the reference warm condition: add a little slack
to the frequency assumption. -/
public structure Winter (θ : Turf) (P κ : ℝ) (src : Phase) (g : Met) (r : Rack)
    : Prop extends WarmLaws θ P κ src g r where
  slack : ∃ ν : ℝ, ν < 1.05 / θ.S ∧ Zephyr P ν g disk

@[expose, instance_reducible] public def climate : Climate := ⟨Winter⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Gear.climate

/-! ## Rebuilding the sheet setting and DAG -/

namespace Winter
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.UPar

variable {θ : Turf} {P κ : ℝ} {src : Phase} {g : Met} {r : Rack}

local notation "R" => (0.133 : ℝ)
local notation "D" => Geometry.shell 0 R

lemma setup (hr : ∀ z, sp z ∈ disk → Regular g z)
    (ha : Radial g R) : Setup g 0 R :=
  ⟨le_rfl, by norm_num, fun z h => hr z h.2.2, fun h => (h rfl).elim,
    fun z _ => ha z⟩

lemma inside {s : Sheet} (h : IBand s) (t x) : s.r t x ∈ Ioo 0 R :=
  Ioo_subset_Ioo (by norm_num) (by norm_num) (h t x)

lemma reindex {c : Circuit} {s : Sheet} {b b' : Node → Phase}
    (h : Hb.DAG c P R g s b) (e : EqOn b' b c.nodes) :
    Hb.DAG c P R g s b' where
  setting := h.setting
  gentle := h.gentle
  bridge x hx := e hx ▸ h.bridge x hx
  distinct := h.distinct.congr e.symm
  inside x hx := e hx ▸ h.inside x hx
  past t z hu hr := (h.past t z hu hr).imp_right fun ⟨x,hx,v⟩ => ⟨x,hx,e hx ▸ v⟩
  future t z hu hr := (h.future t z hu hr).imp_right fun ⟨x,hx,v⟩ => ⟨x,hx,e hx ▸ v⟩
  links t z hu x hx y hy := by rw [e hx,e hy]; exact h.links t z hu x hx y hy

/-! ## From site data -/

lemma interior_keep : interior (sp ⁻¹' disk) ⊆ sp ⁻¹' interior disk := by
  intro z hz
  apply mem_interior_iff_mem_nhds.mpr
  have h := (continuous_const (y := z 0)).tx continuous_id |>.tendsto (sp z)
  rw [id_eq, tx_sp] at h
  filter_upwards [h.eventually (show ∀ᶠ y in 𝓝 z, sp y ∈ disk from
    mem_interior_iff_mem_nhds.mp hz)]
  simp

lemma generous (h : θ.Valid) : 200004 ≤ θ.G ∧ 200004 ≤ θ.a ∧
    200004 ≤ θ.M ∧ 10^12 ≤ θ.Λ ∧ (0 : ℝ) < θ.S := by
  upar at h.tower

lemma hasQuick {d : Hb.Design} {c : Circuit}
    (hd : d.Good c θ.Λ) {i} (hi : i ∈ c.nodes) (hp : 0 < P)
    {w : Hb.Setting} (h : ∀ b ∈ w.win.tests, Hb.Pinched (d.rate i) d.gap P b) :
    Quick θ P w := by
  have le : 0.9 * θ.Λ ≤ d.rate i - d.gap := by
    linarith [(hd.rate i hi).1, hd.gap.1, hd.gap.2]
  intro b hb v
  by_cases hv : v = 0
  · simp [hv]
  constructor
  · refine ((h b hb).stable v hv).2.le.trans ?_
    gcongr
    linarith
  · refine le_trans ?_ ((h b hb).unstable v hv).1.le
    gcongr

public theorem keeperAPI [SiteCore] [HeaderFace] [BreezeAPI] [Hb.DAGAPI] :
    @KeeperAPI climate _ := by
  let := climate
  constructor
  · intro env _ s h hd hm _ hn k hw _ hk
    obtain ⟨hG, -, hM, large, hS⟩ := generous h.farm.turf
    let r : Rack := ⟨env.circuit.nodes, k.setting⟩
    have z := h.breeze_i
    have cd := h.cd_i
    have ja : 200000 ≤ env.farm.j := by unfold Farm.j; omega
    have setting : s.shell.sheet.Setting s.i s.P 0 R :=
      { h.setting with
        inside := inside h.front.band
        setup := setup z.reg (i_radial h)
        cd := fun _ _ => cd.contDiffAt.of_le (by
          exact_mod_cast (show 3 ≤ env.farm.j by omega)) }
    have lt : 1.01 / (env.θ.S : ℝ) < 1.05 / env.θ.S :=
      (div_lt_div_iff_of_pos_right hS).mpr (by norm_num)
    change Winter _ _ _ _ _ r
    refine {
      slack := ⟨_,lt,z⟩
      turf := h.farm.turf
      large
      positive := h.κ_pos
      planned := h.front.planned
      zephyr := z.mono lt.le
      cd := fun _ _ => cd.contDiffAt.of_le (by exact_mod_cast ja)
      compact := r.nodes.finite_toSet.isCompact_biUnion fun i hi => (hw.setting i hi).compact
      keep := iUnion₂_subset fun i hi =>
        (hk.accepts.bridges.keep i hi).trans interior_keep
      pass := hk.accepts.bridges.pass
      pinned := fun i hi => ⟨hk.calibrated.cell i hi, hk.calibrated.zero i hi, z.period⟩
      zero := hk.calibrated.zero
      setting := fun i hi => { hw.setting i hi with
        plot := fun hb => (hw.setting i hi).plot (by omega) }
      quick := fun i hi => hasQuick hd hi h.P_pos (by
        rw [show r.slot = k.setting from rfl, hw.tests i hi]
        exact fun _ hb => hb rfl)
      enclosure := ?_ }
    refine ⟨⟨_,_,_,_,_,_⟩, ?_, hm.valid, ?_, h.front.band, ?_, h.gentle,
      h.pole, h.periodic_src, h.periodic_sink, ?_⟩
    · rfl
    · rfl
    · exact h.front.reg.of_le (by exact_mod_cast (show 200000 ≤ _ from
        le_trans (by decide) hG))
    · exact reindex
        (hm.dag.restrict (by norm_num [Sector.R]) (fun _ _ => rfl) setting ⟨_,h.gentle⟩)
        (fun i hi => hk.represents.bridge i hi)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Gear.Winter.keeperAPI

/-! ## Locality -/

lemma slow (h : θ.Valid) : Frame.common θ.a ≤ 0.0001 ∧
    200003 * Frame.common θ.a ≤ 0.01 := by
  unfold Frame.common
  upar at h.tower

def Planned (θ : Turf) (κ : ℝ) :=
  |κ⁻¹ + 1/2 - θ.Splan| < (θ.S : ℝ)⁻¹

lemma capped (h : θ.Valid) (p : Planned θ κ) : κ ≤ 1 := by
  unfold Planned at p
  have s : (θ.S : ℝ)⁻¹ ≤ θ.Splan - 2 := by upar at h.tower
  by_contra! gt
  linarith [(abs_lt.mp p).1, inv_lt_one_of_one_lt₀ gt]

structure Ready (θ : Turf) (P : ℝ) (r : Rack) (g : Met) : Prop where
  slack : ∃ ν : ℝ, ν < 1.05 / θ.S ∧ Zephyr P ν g disk
  radial : Radial g R
  cd : ∀ z ∈ D, ContDiffAt ℝ 3 g z
  cdKeep : ∀ z ∈ r.keep, ContDiffAt ℝ 200000 g z
  pass : ∀ n ∈ r.nodes, (r.slot n).pass g
  zero : ∀ n ∈ r.nodes, r.detune g n = 0

structure Crown (θ : Turf) (P : ℝ) (c : Circuit) (g : Met)
    (κ : ℝ) (e : Enclosure) : Prop where
  circuit : e.circuit = c
  planned : Planned θ κ
  band : IBand e.sheet
  facing : ∀ t x, 0 < e.sheet.facing t x
  reg : e.sheet.Reg 200000
  pole : e.sheet.Pole g P θ.a e.north e.south κ e.b e.k

variable {g' : Met} {κ' : ℝ} {e e' : Enclosure} {c : Circuit}

def north (e : Enclosure) := e.sheet.phase 0 (e.north 0)

lemma Ready.zephyr (rd : Ready θ P r g') : Zephyr P (1.05 / θ.S) g' disk :=
  let ⟨_,lt,z⟩ := rd.slack; z.mono lt.le

lemma Ready.pinned (rd : Ready θ P r g') (w : Winter θ P κ src g r) :
    ∀ n ∈ r.nodes, (r.cell g' n).Pinned P g' :=
  fun n hn => ⟨(w.setting n hn).valid (rd.pass n hn), rd.zero n hn, rd.zephyr.period⟩

variable [Sheet.PoleAPI]

lemma Crown.gentle (cr : Crown θ P c g' κ' e') (h : θ.Valid) :
    e'.sheet.Gentle g' (-1) κ' :=
  cr.pole.laws.gentle (slow h).1 (capped h cr.planned)

lemma Crown.graph (cr : Crown θ P c g' κ' e') (h : θ.Valid) (rd : Ready θ P r g') :
    Hb.GraphSetup P R g' e'.sheet :=
  ⟨⟨cr.pole.valid, cr.pole.periodic, cr.facing, inside cr.band,
    setup rd.zephyr.reg rd.radial, rd.cd⟩, _, cr.gentle h⟩

lemma changeover (w : Winter θ P κ src g r)
    (o : e.OK θ P κ src g r) (rd : Ready θ P r g')
    (cr : Crown θ P e.circuit g' κ' e')
    (d : Hb.DAG e.circuit P R g' e'.sheet (r.bridge g')) :
    Winter θ P κ' (north e') g' r :=
  { w with
    positive := cr.pole.numbers.valid.κ_pos
    planned := cr.planned
    enclosure := ⟨e', cr.circuit.symm ▸ o.nodes, cr.circuit.symm ▸ o.valid, rfl,
      cr.band, cr.reg, cr.gentle w.turf, cr.pole, cr.pole.laws.periodic_src,
      cr.pole.laws.periodic_sink, cr.circuit.symm ▸ d⟩
    slack := rd.slack
    zephyr := rd.zephyr
    cd := rd.cdKeep
    pass := rd.pass
    zero := rd.zero
    pinned := rd.pinned w }

variable [ZephyrAPI]

lemma localize [Hb.DAGAPI] (w : Winter θ P κ src g r)
    (hp : Function.Periodic g' (tx P 0))
    (hr : ∀ z, sp z ∈ disk → Regular g' z)
    (hc : ∀ z, sp z ∈ disk → ContDiffAt ℝ 3 g' z)
    (he : ∀ z, sp z ∈ disk → g' z = g z) :
    Winter θ P κ src g' r := by
  obtain ⟨e,o⟩ := w.enclosure
  obtain ⟨_,lt,z⟩ := w.slack
  have germ x (hx : sp x ∈ interior disk) : g =ᶠ[𝓝 x] g' :=
    (continuous_sp.continuousAt.eventually
      (show ∀ᶠ y in 𝓝 (sp x), y ∈ disk from
       mem_interior_iff_mem_nhds.mp hx)).mono fun _ h => (he _ h).symm
  have same i hi := (w.setting i hi).localized (w.pass i hi)
    (fun x hx => germ x (w.keep (r.sub hi hx)))
  have rd : Ready θ P r g' := {
    slack := ⟨_,lt,z.eqOn hp hr he⟩
    radial := fun x hx => by
      unfold RadialAt
      rw [he x hx.le]
      exact o.dag.setting.setup.outer _ hx
    cd := fun x hx => hc x hx.2
    cdKeep := fun x hx => (w.cd x hx).congr_of_eventuallyEq (germ _ (w.keep hx)).symm
    pass := fun i hi => (same i hi).1
    zero := fun i hi => by
      unfold Rack.detune Rack.cell
      rw [← (same i hi).2]; exact w.zero i hi }
  have cr : Crown θ P e.circuit g' κ e := by
    refine ⟨rfl,w.planned,o.band,o.dag.setting.facing,o.reg,
      o.pole.laws.congr (funext hp) (fun t x _ => germ _ (interior_disk ?_))⟩
    rw [Sheet.pt, sp_tx, o.pole.valid.rad_phase]
    exact (inside o.band t x).2
  have gs := cr.graph w.turf rd
  rw [o.src_eq]
  apply changeover w o rd cr
  refine reindex (o.dag.restrict le_rfl (fun x hx => he x hx.2)
    gs.setting gs.gentle) (fun i hi => ?_)
  unfold Rack.bridge Rack.cell
  rw [← (same i (o.nodes ▸ hi)).2]

/-! ## Persistence through the ultrafilter -/

section

omit [Sheet.PoleAPI] [ZephyrAPI]

lemma uniform {K : Set (V 3)} (hp : 0 < P) (hk : IsCompact K)
    {q : Hy (ℝ × V 3 → Prop)}
    (per : Ev (∀ x, Function.Periodic (fun t => q (t,x)) P))
    (local_q : ∀ t x, x ∈ K → ∀ᶠ z in uf ×ˢ 𝓝 (t,x), @q z.1 z.2) :
    Ev (∀ t x, x ∈ K → q (t,x)) := by
  have he : Ev (∀ y ∈ Icc 0 (0+P) ×ˢ K, q y) := by
    apply (isCompact_Icc.prod hk).eventually_all
    exact fun ⟨_,_⟩ h => local_q _ _ h.2
  filter_upwards [he,per] with _ h p t x hx
  obtain ⟨m,hm,-⟩ := existsUnique_add_zsmul_mem_Ico hp t 0
  exact ((p x).zsmul m t).mp (h (_,_) ⟨⟨hm.1,hm.2.le⟩,hx⟩)

lemma state_pass {s : Sheet} {s' : Hy Sheet} {gi : Hy Met}
    (hp : 0 < P)
    (tr : Sheet.Tracks 0 s' 0 s)
    (per : Ev (s'.Periodic gi P)) (can : Ev (s'.Canonical))
    (band : IBand s) (face : ∀ t x, 0 < s.facing t x) :
    Ev (IBand s' ∧ ∀ t x, 0 < s'.facing t x) := by
  let good (y : ℝ × V 3) (v : ℝ × V 3) :=
    v.1 ∈ Ioo 0.0995 0.104 ∧ 0 < v.2 ⬝ᵥ y.2
  let q : Hy (ℝ × V 3 → Prop) := fun y => good y (s'.state y)
  have pe : Ev (∀ x, Function.Periodic (fun t => q (t,x)) P) :=
    per.mono fun p x t => by dsimp only [q]; rw [p.state_period]
  have lo t x (hx : rad x = 1) : ∀ᶠ z in uf ×ˢ 𝓝 (t,x), @q z.1 z.2 := by
    have c := (tr (t,x) hx).tendsto
    simp only [Sheet.shift_zero] at c
    have f := face t x
    rw [Sheet.facing, angle_eq hx] at f
    have u : Tendsto (fun z => z.2.2) (uf ×ˢ 𝓝 (t,x)) (𝓝 x) :=
      (continuous_snd.tendsto (t,x)).comp tendsto_snd
    have a := ((continuous_fst.dotProduct continuous_snd).tendsto _).comp (c.snd_nhds.prodMk_nhds u)
    exact (c.fst_nhds.eventually (isOpen_Ioo.eventually_mem (band t x))).and
      (a.eventually (lt_mem_nhds f))
  filter_upwards [uniform hp (isCompact_rad_eq 1) pe lo, can] with i u c
  have h t x := u t (angle x) (rad_angle x)
  dsimp only [q] at h
  unfold Sheet.Canonical at c
  simp only [c] at h
  exact ⟨fun t x => (h t x).1, fun t x => (h t x).2⟩

lemma per_cd (f : Met) {v} (p : Function.Periodic f v) (k : ℕ∞ω) :
    Function.Periodic (fun z => ContDiffAt ℝ k f z) v := by
  have back {w} (e : Function.Periodic f w) {z} (h : ContDiffAt ℝ k f (z+w)) :
      ContDiffAt ℝ k f z :=
    (h.comp z (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (e y).symm)
  intro z
  exact propext ⟨back p, fun h => back p.neg (by simpa)⟩

end

structure Test (P : ℝ) (r : Rack) (src : Phase) (g : Met)
    (gi : Hy Met) (ki : Hy ℝ) (xi : Hy Phase) : Prop where
  tends : TendsCOn 10000000 uf @gi g univ
  symm : Ev (∀ z, (gi z).IsSymm)
  period : Ev (Function.Periodic gi (tx P 0))
  near : Near (𝓝 src) xi
  ret : Ev (Lives gi 0 xi P ∧ pRay gi 0 xi P = xi ∧
    mult gi 0 xi P = Real.exp (P * ki))
  zero : Ev (∀ n ∈ r.nodes, r.detune gi n = 0)

def room (g : Met) := {z | Regular g z}

omit [Sheet.PoleAPI] [ZephyrAPI] in
lemma room_disk (w : Winter θ P κ src g r) : sp ⁻¹' disk ⊆ room g :=
  w.zephyr.reg

namespace Test

variable {gi : Hy Met} {ki : Hy ℝ} {xi : Hy Phase}
    (t : Test P r src g gi ki xi)
include t

section
omit [Sheet.PoleAPI] [ZephyrAPI]

lemma smooth (m : ℕ∞ω) (hm : m ≤ 10000000) {U} :
    TendsCOn m uf @gi g U :=
  fun _ _ => (t.tends _ trivial).of_le hm

lemma base : BaseLimit uf @gi g (room g) :=
  baseLimit_of_symm
    (isOpen_iff_mem_nhds.mpr fun _ h => (show Regular _ _ from h).eventually)
    (t.smooth 2 (by decide)) (fun _ h => (show Regular _ _ from h).sliced)
    (fun _ _ => (tendsto_fst.eventually t.symm).mono fun _ h => h _)

lemma cd (hp : 0 < P) : Ev (∀ z, sp z ∈ disk → ContDiffAt ℝ 200000 gi z) := by
  let q : Hy (ℝ × V 3 → Prop) := fun y => ContDiffAt ℝ 200000 gi (tx y.1 y.2)
  have pe : Ev (∀ x, Function.Periodic (fun t => q (t,x)) P) :=
    t.period.mono fun p x s => by
      simpa only [← tx_add, add_zero] using per_cd _ p 200000 (tx s x)
  have lo s x (_ : x ∈ disk) : ∀ᶠ z in uf ×ˢ 𝓝 (s,x), @q z.1 z.2 :=
    (tendsto_fst.prodMk (((continuous_fst.tx continuous_snd).tendsto (s,x)).comp
      tendsto_snd)).eventually
      ((t.tends (tx s x) trivial).eventually_contDiffAt (by decide) (by decide))
  filter_upwards [uniform hp compact_disk pe lo] with _ u z hz
  simpa only [q, tx_sp] using u (z 0) _ hz

lemma nearby (w : Winter θ P κ src g r) :
    Nearby θ P κ src g r uf @gi :=
  ⟨w.toWarmLaws, t.smooth _ (by decide),
    fun z hz => t.base.eventually_regular _ (w.toWarmLaws.regular z hz)⟩

end

variable (w : Winter θ P κ src g r) (o : e.OK θ P κ src g r)
include w o

omit [Sheet.PoleAPI] in
lemma ready : Ev (Ready θ P r gi) := by
  obtain ⟨_,lt,z⟩ := w.slack
  have hs := (generous w.turf).2.2.2.2
  obtain ⟨ν,hν,hlt⟩ := exists_between (max_lt lt (div_pos (by norm_num) hs))
  have hp := w.toWarmLaws.pos
  have hz := z.persists (room_disk w) t.base (t.smooth _ (by decide))
    t.period (max_lt_iff.mp hν).2 (max_lt_iff.mp hν).1
  have ha := ZephyrAPI.radial o.dag.setting.setup.outer (by norm_num) hp
    (fun _ e => room_disk w e.le) t.base t.period
  have pass : Ev (∀ n ∈ r.nodes, (r.slot n).pass gi) :=
    (eventually_all_finset _).mpr fun n hn => ((t.nearby w).cells hn).1
  filter_upwards [hz,ha,pass,t.cd hp,t.zero] with _ hz ha pass cd zero
  exact ⟨⟨ν,hlt,hz⟩, ha, fun z h => (cd z h.2).of_le (by decide),
    fun z h => cd z (interior_subset (w.keep h)), pass, zero⟩

omit [Sheet.PoleAPI] [ZephyrAPI] in
lemma fixed :
    Sheet.FixedModel 200000 True gi Corr.unit g e.sheet (room g) P where
  valid := o.pole.valid
  periodic := o.pole.periodic
  inside _ _ _ := room_disk w (by
    change rad (sp _) ≤ _
    rw [Sheet.pt, sp_tx, o.pole.valid.rad_phase]
    exact (inside o.band _ _).2.le)
  metric_period := t.period.mono fun p => funext p
  corr_period := .of_forall rfl
  weak := (plus_of_tends t.base (t.smooth _ (by decide))).toWeak
  regular y _ :=
    ((t.tends y trivial).eventually_contDiffAt (by decide) (by decide)).and
      (.of_forall fun _ => Corr.regular_unit ..)
  higher _ := ⟨t.smooth _ (by decide), .of_forall rfl⟩

omit [ZephyrAPI] in
lemma coronation [Sheet.TransferAPI] [Sheet.RayAPI] :
    ∃ (ei : Hy Enclosure) (ki' : Hy ℝ),
      Ev (Crown θ P e.circuit gi ki' ei) ∧
      Sheet.Tracks 200000 ei.sheet 0 e.sheet ∧
      Hb.MovesPoles P e.north e.south uf (@gi)
        (fun _ => ei.sheet) (fun _ => ei.north) (fun _ => ei.south) := by
  have f := t.fixed w o
  obtain ⟨s,hs,-⟩ := f.strict (by decide) (by norm_num)
    (o.pole.laws.strict (by exact_mod_cast (slow w.turf).2))
  obtain ⟨n,m,hn,hm,ns⟩ :=
    (f.tracksWindow hs).fixed_NS f.periodic (hs.periodic.and f.corr_period)
      (by norm_num) o.pole.ns
  have per : Ev (Function.Periodic n P ∧ Function.Periodic m P) := by
    filter_upwards [ns,hs.valid,hs.periodic] with _ a b c
    exact a.periodic b c (by norm_num)
  obtain ⟨x,b,k,pp,hx,-⟩ := o.pole.transfer hs.valid hs.periodic per.left per.right ns
    f.window hs.tracks hs.ordinary hn hm
  let ei : Hy Enclosure := ⟨e.circuit,s,n,m,b,k⟩
  have state := state_pass w.toWarmLaws.pos hs.ordinary hs.periodic
    (hs.valid.mono fun v => v.canonical) o.band o.dag.setting.facing
  have plan : Ev (Planned θ x) :=
    (((hx.tendsto.inv₀ w.positive.ne').add_const _).sub_const _).abs.eventually
      (gt_mem_nhds w.planned)
  refine ⟨ei,x,?_,hs.higher trivial,⟨?_,hn.center,hm.center⟩⟩
  · filter_upwards [state,plan,hs.reg,pp] with _ a b c d
    exact ⟨rfl,b,a.1,a.2,c,d⟩
  · filter_upwards [ns,per] with _ a b
    exact ⟨a,b.1,b.2⟩

omit [Sheet.PoleAPI] in
lemma moves [Hb.CellAPI] [Hb.EndAPI] :
    Hb.MovesBridges e.circuit P (r.bridge g) uf @gi (fun _ => r.bridge gi) where
  trip := (t.ready w o).mono fun rd _ hx =>
    (rd.pinned w _ (o.nodes ▸ hx)).about.closedRay.toRoundTrip
  bridge _ hx := (t.nearby w).bridge (o.nodes ▸ hx)

lemma persists [Hb.CellAPI] [Hb.EndAPI] [Hb.GraphPersistenceAPI]
    [Sheet.TransferAPI] [Sheet.RayAPI] :
    Ev (Winter θ P ki xi gi r) := by
  obtain ⟨ei,x,cr,tr,poles⟩ := t.coronation w o
  have rd := t.ready w o
  have sg : Hb.GraphStrong P R g e.sheet uf @gi (fun _ => ei.sheet) := by
    refine ⟨?_, t.smooth _ (by decide), ?_⟩
    · filter_upwards [cr,rd] with _ a b using a.graph w.turf b
    · simpa only [Sheet.shift_zero] using
        TendsCOn.of_le tr (show 1 ≤ (200000 : ℕ∞ω) by decide)
  have box : Hb.Boxed e.circuit P g (r.bridge g) :=
    fun _ hx => ⟨_,(w.pinned _ (o.nodes ▸ hx)).about⟩
  have ss : Hb.TwoPoles P g e.sheet e.north e.south :=
    ⟨o.pole.ns,o.periodic_north,o.periodic_south⟩
  have source := (sg.neighbor o.dag.setup).source ss poles (o.src_eq ▸ t.near)
    (t.ret.mono fun ⟨live,q,_⟩ => ⟨q ▸ live.rad_pRay,live,q⟩)
  filter_upwards [(o.dag.strong box sg (t.moves w o)).1, rd, cr, t.ret, source]
    with i d rd cr ret eq
  have eqk : (ki : ℝ) = x := by
    have v := ret.2.2
    rw [eq, mul_comm] at v
    exact mul_right_cancel₀ w.toWarmLaws.pos.ne'
      (Real.exp_injective (v.symm.trans cr.pole.m_src))
  rw [eq, eqk]
  exact changeover w o rd cr d

end Test

public theorem provider [Hb.DAGAPI] [Hb.CellAPI] [Hb.EndAPI] [Hb.GraphPersistenceAPI]
    [Sheet.TransferAPI] [Sheet.RayAPI] :
    @ClimateAPI climate := by
  let := climate
  constructor
  · exact fun w => w.toWarmLaws
  · exact fun w _ hp hr hc he => localize w hp hr hc he
  · intro θ P κ src g r w ι l gi ki xi ht hs hp hx hr hz
    change Winter _ _ _ _ _ _ at w
    obtain ⟨L,_,le,ht,hx,hs,hp,hr,hz⟩ := (ht.coarsen.and (hx.coarsen.and
      (hs.coarsen.and (hp.coarsen.and (hr.coarsen.and hz.coarsen))))).exists
    refine .filter_mono le (eventually_iff_near.mpr fun i hi => ?_)
    obtain ⟨_,o⟩ := w.enclosure
    refine Test.persists ?_ w o
    exact ⟨fun _ h => (ht _ h).reindex hi.tendsto, hi.tendsto.eventually hs,
      hi.tendsto.eventually hp, hx.comp hi.tendsto, hi.tendsto.eventually hr,
      hi.tendsto.eventually hz⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Gear.Winter.provider

end Winter

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear
