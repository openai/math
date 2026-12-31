module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic.Marked
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonParameter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.HorizonBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# The incidence test

Put together:

* cluster separation criterion from multiplicity flags;
* two dimension tests, dimensions 3 and 5;
* if the incidence involves a ray constrained to be marked, separate
  the reservation cases with the help of the lower-dimensional tests.
* At a reservation with a slot missing, the independence designed
  at that gate prevents a three-direction cluster failure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Hb hiding Phase Program
open Code Bichar Geometry Cal Stab Kick Filter Topology Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

open Leaf Cluster

section
open scoped Hall Battery

variable [Battery] {u : Arena}

namespace Place
open scoped Ultra.UPar

variable (a : Place u)

/-!
## Horizon stages

To account for the horizon target we need *recipes*, defined on
the ambient space, to read relevant data about the sheet. The issue
is to prohibit putative incidence failures despite getting inputs
from infinity (frame and leaf data; here horizon data). In particular
we want countably many fixed recipes and we want silence, just as for
the stamped leaves.

Get the recipes by the horizon persistence theorem plus Lindelöf.
Not only does persistence apply through each center in the arena:
at *any* core near this center, its reading is exact by band uniqueness;
and the phase at an angle stays fixed whenever there is metric
agreement on the corresponding generator to the future (isolation
for persistence). See `fits`.
-/

/-! A metric family through the center's site; only its values in the keyhole matter. -/

open Classical in
def edit (v : u.panel.Space) : Met := if v = a.e then a.i else u.panel.metric v

lemma edit_agree (v) : EqOn (a.edit v) (u.panel.metric v) keyhole := by
  unfold edit
  split
  · subst v; exact a.agree
  · exact fun _ _ => rfl

@[simp] lemma edit_self : a.edit a.e = a.i := by simp [edit]

lemma edit_period (v) : Bichar.shift a.P (a.edit v) = a.edit v := by
  unfold edit
  split
  · exact a.dag.setting.periodic.metric
  · rw [← a.period]
    exact v.1.shape.period

def visor (v : u.panel.Space) := a.H.persist (a.edit v)

lemma visor_self : a.visor a.e = a.H := by rw [visor, a.edit_self, a.sheet.persist]

structure Nearby (δ : ℝ) (v : u.panel.Space) : Prop where
  success : a.H.Success (a.edit v) 4 a.P (-1) δ
  smooth : ∀ t x, rad x = 1 →
    ContDiffAt ℝ 3 (fun z => (a.visor z.1).state z.2) (v, t, x)

lemma nearby [Sheet.ParameterAPI] : ∃ δ, ∀ᶠ v in 𝓝 a.e, a.Nearby δ v := by
  have per (v) := a.edit_period v
  have good : a.H.Valid (a.edit a.e) := a.edit_self ▸ a.sheet
  have period : a.H.Periodic (a.edit a.e) a.P := a.edit_self ▸ a.dag.setting.periodic
  have strict : a.H.Strict (a.edit a.e) (-1) (4+3) := by
    rw [a.edit_self]
    exact a.site.header.strict.of_le (by upar at a.site.header.farm.turf.tower)
  refine (Sheet.persist_banach (n := 3) (by decide) (by decide) (by simp)
    good period strict (.of_forall per) ?_).imp fun δ he =>
    he.2.mono fun v hv => ⟨hv.1, hv.2⟩
  intro t x _
  have key := a.court.key (a.sheet.gap_pt t x).le
  have e : ∀ᶠ z in 𝓝 (a.e, a.H.pt t x), z.2 ∈ keyhole :=
    continuousAt_snd (Court.open_keyhole.mem_nhds key)
  constructor
  · refine (u.panel.metric_cd.contDiffAt.of_le ?_).congr_of_eventuallyEq ?_
    · norm_cast; have := high (u := u); omega
    · exact e.mono fun z hz => a.edit_agree _ hz
  · filter_upwards [a.screen.toBase.path.sliced _ key, e] with z hz he
    rwa [a.edit_agree _ he]

open Ultra in
lemma visor_band {δ} (he : ∀ᶠ v in 𝓝 a.e, a.Nearby δ v) :
    ∀ᶠ v in 𝓝 a.e, IBand (a.visor v) := by
  refine eventually_iff_near.mpr fun v hv => ev_forall.mpr fun t => ev_forall.mpr fun x => ?_
  obtain ⟨t₀, n, ht⟩ := Sheet.recenter a.pos t
  obtain ⟨x₀, hx₀, hx⟩ := Sheet.near_angle (x := angle x) (.of_forall (rad_angle _))
  have c := (he.self_of_nhds.smooth t₀ x₀ hx₀).continuousAt.fst.tendsto.comp
    (hv.tendsto.prodMk_nhds (ht.tendsto.prodMk_nhds hx.tendsto))
  rw [a.visor_self] at c
  filter_upwards [hv.ev he, c.eventually (isOpen_Ioo.mem_nhds
    (a.site.header.front.band t₀ x₀))] with i h hi
  change ((a.visor v).state (t+n • a.P, angle x)).1 ∈ Ioo 0.0995 0.104 at hi
  have can : (a.visor v).Canonical := h.success.valid.canonical
  have per : Function.Periodic (fun s => (a.visor v).state (s, x)) a.P :=
    fun s => h.success.periodic.state_period s _
  have e : (a.visor v).state (t+n • a.P, x) = _ := per.zsmul n t
  rw [can, e] at hi
  exact hi

omit [Battery] in
lemma borrow {g f : Met} {s e t} (h : Lives g s e t)
    (eq : ∀ r ∈ uIcc s t, f =ᶠ[𝓝 (tx r (pRay g s e r).1)] g) :
    Lives f s e t ∧ pRay f s e t = pRay g s e t := by
  have tr : Through g {z | f =ᶠ[𝓝 z] g} s e t := ⟨h, eq⟩
  obtain ⟨tr, e⟩ := tr.congr (fun _ he => he)
  exact ⟨tr.lives, congrArg normed e⟩

omit [Battery] in
lemma across {g f : Met} {h : Sheet} (v : h.Valid g) (band : IBand h)
    (e : EqOn f g keyhole) : h.Valid f := by
  have key t x : tx t (h.phase t x).1 ∈ keyhole := by
    simp only [keyhole, mem_ofPred, sp_tx, v.rad_phase]
    exact (band t x).2.trans (by norm_num)
  have tr s x t := borrow (v.lives s x t) (f := f) fun r _ => by
    rw [v.invariant]
    exact e.eventuallyEq_of_mem (Court.open_keyhole.mem_nhds (key ..))
  refine { v with
    conormal := ?_
    lives := fun s x t => (tr s x t).1
    invariant := ?_ }
  · intro s x w
    rw [← v.conormal, Sheet.cov, Sheet.cov, Bichar.cov, Bichar.cov, e (key ..)]
  · intro s x t
    unfold Sheet.step
    rw [(tr ..).2]
    exact v.invariant ..

variable {a} {b : End} {y : Generic.Shot}

lemma Flight.eye (h : a.Flight b y) (c : Place u) (t) {x} (hx : rad x = 1) :
    ∀ᶠ v in a.silence b y, ∀ r ≥ t,
      c.edit v =ᶠ[𝓝 (tx r (pRay a.i t (a.H.phase t x) r).1)] a.i := by
  let f : Fiber := ⟨t, a.H.phase t x, Ici t⟩
  have gap r : a.H.gap (tx r (pRay a.i t (a.H.phase t x) r).1) = 0 := by
    rw [a.sheet.invariant]; exact a.sheet.gap_pt ..
  have clear : a.ClearFiber f :=
    ⟨⟨isClosed_Ici, fun _ _ => a.sheet.lives .., fun _ _ => (gap _).le,
      .inl (bddBelow_Ici ..), .inr (.inr ⟨x, rfl, hx⟩)⟩, a.sheet.unit ..⟩
  have apart : a.Apart b y f := by
    intro k e r _ hr
    change a.Move _ (y.time, a.d.dir b y) (t, a.H.phase t x) at e
    have eq : pRay a.i y.time (a.d.dir b y) (r + k * a.P) = _ :=
      (e.follows (a.sheet.lives t x r)).2
    apply (h.strict (a.attack_lt hr)).ne
    rw [eq, a.shift_gap]
    exact gap r
  filter_upwards [a.quiet clear apart] with v hv r hr
  have k := Court.open_keyhole.mem_nhds (a.court.key (gap r).le)
  exact ((c.edit_agree v).eventuallyEq_of_mem k).trans <|
    (hv r hr).trans (a.agree.symm.eventuallyEq_of_mem k)

structure FitsH (a : Place u) (F : u.panel.Space → Sheet) : Prop where
  eq : F a.e = a.H
  smooth : ∀ t x, rad x = 1 → ContDiffAt ℝ 3 (fun z => (F z.1).state z.2) (a.e, t, x)
  state {b : End} {y : Generic.Shot} : a.Flight b y → ∀ t x, rad x = 1 →
    ∀ᶠ v in a.silence b y, (F v).state (t, x) = a.H.state (t, x)

lemma fits {c : Place u} {δ} (he : ∀ᶠ v in 𝓝 a.e, c.Nearby δ v)
    (band : IBand (c.visor a.e)) : a.FitsH c.visor := by
  have h := he.self_of_nhds
  have eq : c.visor a.e = a.H :=
    a.site.header.sheet_unique (c.visor a.e) (across h.success.valid band
      (a.agree.trans (c.edit_agree _).symm)) band
  have cl : c.H.Close δ a.H := eq ▸ h.success.close
  refine ⟨eq, h.smooth, ?_⟩
  intro b y fly t x hx
  filter_upwards [he.filter_mono a.near, fly.eye c t hx] with v hv he
  have suc := hv.success
  rw [← a.sheet.state_phase]
  have keep : a.H.phase t x = (c.visor v).phase t (angle (a.H.phase t x).1) := by
    refine suc.isolates _ _ (a.sheet.unit ..) ?_
    intro r hr
    obtain ⟨life, e⟩ := borrow (a.sheet.lives t x r) fun s hs =>
      he s ((uIcc_of_le (by linarith : t ≤ r)).subset hs).1
    refine ⟨life, ?_⟩
    rw [e, a.sheet.invariant, a.sheet.defect_other c.sheet.canonical,
        ← dist_eq_norm, dist_comm]
    exact cl ..
  rw [a.sheet.angle_phase, angle_eq hx] at keep
  rw [keep]
  exact (suc.valid.state_phase ..).symm

open scoped Weyl in
theorem via_visor [Sheet.ParameterAPI] {P : Place u → Prop}
    (hp : ∀ F, ∀ᶠ a in typical u, a.FitsH F → P a) :
    ∀ᶠ a in typical u, P a := by
  let U (c : Place u) :=
    interior {p | ∀ b : Place u, b.page = p → b.FitsH c.visor}
  have cover : range (page (u := u)) ⊆ ⋃ c, U c := by
    rintro _ ⟨c, rfl⟩
    refine mem_iUnion.mpr ⟨c, mem_interior_iff_mem_nhds.mpr ?_⟩
    obtain ⟨δ, h⟩ := c.nearby
    have t : Tendsto (fun p => u.G (p, 0)) (𝓝 c.page) (𝓝 c.e) :=
      c.screen.fine.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    filter_upwards [t.eventually h.eventually_nhds, t.eventually (c.visor_band h)]
    rintro p h h' b rfl
    exact fits h h'
  obtain ⟨r, hr, h⟩ :=
    (isLindelof_iff_lindelofSpace.mpr inferInstance).elim_countable_subcover U
      (fun _ => isOpen_interior) cover
  have := hr.to_subtype
  filter_upwards [eventually_countable_forall.mpr fun c : r => hp c.val.visor]
    with a ha
  obtain ⟨c, hc, he⟩ := mem_iUnion₂.mp (h ⟨a, rfl⟩)
  exact ha ⟨c, hc⟩ (interior_subset he a rfl)

def Helmet (a : Place u) := ∀ t x, rad x = 1 → a.Ward t (a.H.phase t x)

theorem helmet [Sheet.ParameterAPI] : ∀ᶠ a in typical u, a.Helmet := by
  refine via_visor fun F => ?_
  let G (z : u.panel.Space × V 3) :=
    (Real.log (rad z.2), Sheet.toPhase z.2 ((F z.1).state (Real.log (rad z.2), angle z.2)))
  filter_upwards [aiming (u := u) G (by simp)] with a h fit t x hx
  let y := Real.exp t • x
  have r : rad y = Real.exp t := by simp [y, rad_smul, hx]
  have pos : 0 < rad y := r ▸ Real.exp_pos t
  have l : Real.log (rad y) = t := by rw [r, Real.log_exp]
  have e : angle y = x := (angle_smul (Real.exp_pos t) _).trans (angle_eq hx)
  refine h y t _ ⟨(a.sheet.gap_pt ..).le, a.sheet.unit ..⟩ ?_ ?_ ?_
  · simp only [G, l, e, fit.eq, Sheet.phase, Sheet.toPhase, angle_eq hx]
  · have ne := rad_pos_iff.mp pos
    have cl := ((contDiffAt_rad ne (k := 3)).log pos.ne').comp (a.e, y) contDiffAt_snd
    have ca := (contDiffAt_angle ne (k := 3)).comp (a.e, y) contDiffAt_snd
    have cs := (fit.smooth _ _ (rad_angle y)).comp (a.e, y)
      (contDiffAt_fst.prodMk (cl.prodMk ca))
    exact cl.prodMk ((cs.fst.smul ca).prodMk cs.snd)
  · intro z on
    filter_upwards [fit.state on.toFlight t x hx] with v hv
    simp only [G, l, e, hv, Sheet.phase, Sheet.toPhase, angle_eq hx]

def Hood (a : Place u) :=
  ∀ {b x}, a.Mark b x → a.H.gap (a.d.event b x) = 0 → a.Safe b x

open scoped Hb.CountableKeys in
theorem hood [Sheet.ParameterAPI] : ∀ᶠ a in typical u, a.Hood := by
  refine via_visor fun F => ?_
  let G w (z : u.panel.Space × ℝ) := rad (track u w z).1 -
    ((F z.1).state (z.2, angle (track u w z).1)).1
  filter_upwards [eventually_countable_forall.mpr fun w => trigger (G w)]
    with a h fit b x mark gap
  obtain ⟨w, k⟩ := mark.1.line mark.2
  rw [Scene.event, Sheet.gap, RadGraph.gap_tx] at gap
  refine h w k ?_ ?_ ?_ ?_
  · have ne : (track u w (a.e, x.time)).1 ≠ 0 := by
      rw [k.eq]
      apply rad_pos_iff.mp
      rw [sub_eq_zero.mp gap]
      exact a.sheet.pos ..
    exact ((contDiffAt_rad ne).comp (a.e, x.time) k.cd.fst).sub
      ((fit.smooth _ _ (rad_angle _)).comp (a.e, x.time) (contDiffAt_fst.prodMk
        (contDiffAt_snd.prodMk ((contDiffAt_angle ne).comp (a.e, x.time) k.cd.fst)))).fst
  · dsimp only [G]
    rw [fit.eq, k.eq]; exact gap
  · have e : (fun t => G w (a.e, t)) =ᶠ[𝓝 x.time] fun t =>
        a.H.gap (Bichar.event a.i x.time (a.d.dir b x) t) := by
      filter_upwards [k.event] with t ht
      dsimp only [G]
      rw [fit.eq, ← ht, flightEvent, Sheet.gap, RadGraph.gap_tx]; rfl
    rw [e.deriv_eq]
    refine (a.sheet.gap_deriv_pos (k.lives le_rfl) ?_ (a.dag.setting.facing ..) ?_).ne'
    · rw [Bichar.event_self, Sheet.gap, RadGraph.gap_tx]
      exact gap
    · rw [pRay_self]
      exact k.tail.defect
  · intro c y on
    filter_upwards [k.quiet on.fighter, fit.state on.toFlight x.time _ (rad_angle (a.d.dir b x).1)]
      with v hv hv'
    dsimp only [G]
    rw [hv, hv']
    exact gap

end Place

/-! ## The incidence test -/

namespace Place

variable {a : Place u}

lemma here {t q z} (h : a.d.Target t q z) : a.Here t q := by
  cases z
  · obtain ⟨_, rfl⟩ := h
    exact ⟨(a.sheet.gap_pt ..).le, a.sheet.unit ..⟩
  · obtain ⟨_, k, -, rfl, rfl⟩ := h
    exact ⟨(a.tail k.peels).within.le, a.unit k.peels⟩

/-- An incidence with nonempty input, failing separation. Keep one
representative shot per direction (`x`); `π` records the correspondence. -/
structure Party (a : Place u) where
  t : ℝ
  q : Phase
  z : Option Node
  I : Finset ℕ
  w : ℕ → Generic.Shot
  inc : a.d.Incidence t q z I w
  fail : ¬ a.d.Separated t q I w
  ne : I.Nonempty
  m : ℕ
  x : Fin m → Generic.Shot
  π : I → Fin m
  surj : Function.Surjective π
  proj : ∀ i, x (π i) = w i
  inj : Function.Injective (fun j => a.d.dir .unstable (x j))

namespace Party

variable (p : a.Party)

abbrev Reserved := a.d.Reserved p.t p.q p.z p.I p.w

lemma exists_rep : Nonempty (Fin p.m) := ⟨p.π ⟨_, p.ne.choose_spec⟩⟩

lemma card : p.m ≤ 4 := by
  have : p.m ≤ p.I.card := by simpa using Fintype.card_le_of_surjective _ p.surj
  exact this.trans p.inc.card

abbrev e (j) := a.d.dir .unstable (p.x j)

lemma old j : ∃ i ∈ p.I, p.x j = p.w i := by
  obtain ⟨i, rfl⟩ := p.surj j; exact ⟨i, i.2, p.proj i⟩

lemma lone j : a.Lone .unstable (p.x j) := by
  obtain ⟨i, hi, e⟩ := p.old j
  exact e ▸ a.input p.inc hi

lemma time j : (p.x j).time = p.t := by
  obtain ⟨i, hi, e⟩ := p.old j
  exact e ▸ p.inc.time _ hi

lemma pos j : (p.e j).1 = p.q.1 := by
  obtain ⟨i, hi, e⟩ := p.old j
  rw [Party.e, e]; exact p.inc.pos _ hi

lemma event j : a.d.event .unstable (p.x j) = tx p.t p.q.1 :=
  congrArg₂ tx (p.time j) (p.pos j)

lemma diff j : p.e j ≠ p.q := by
  obtain ⟨i, hi, ex⟩ := p.old j
  rw [e, ex]; exact a.target_distinct p.inc hi

structure Sky : Prop where
  none : p.z = .none
  phase : ∃ x, rad x = 1 ∧ p.q = a.H.phase p.t x

structure Land (y : Generic.Shot) : Prop where
  node : p.z = .some y.node
  lone : a.Lone .stable y
  dir : a.d.dir .stable y = p.q
  time : y.time = p.t

lemma casesAim : p.Sky ∨ ∃ y, p.Land y := by
  have h := p.inc.target
  cases hz : p.z <;> rw [hz] at h
  · obtain ⟨x, hx⟩ := h
    refine .inl ⟨hz, angle x, rad_angle _, hx.symm.trans ?_⟩
    change a.H.phase _ _ = _
    simp only [Sheet.phase, Sheet.toPhase, angle_eq (rad_angle x)]
    rw [show a.H.state _ = _ from a.sheet.canonical p.t x]
  obtain ⟨y, hy, rfl, ht, hd⟩ := h
  have h := p.inc
  rw [hz, ← ht, ← hd] at h
  exact .inr ⟨y, hz, (a.lone_pair h hy p.ne.choose_spec).2, hd, ht⟩

lemma here : a.Here p.t p.q := Place.here p.inc.target

lemma ward (sh : a.Shield) (hh : a.Helmet) : a.Ward p.t p.q := by
  rcases p.casesAim with s | ⟨y, l⟩
  · obtain ⟨x, h, e⟩ := s.phase
    rw [e]; exact hh _ _ h
  · rw [← l.dir, ← l.time]; exact sh y l.lone

abbrev book (j) := a.book .unstable (p.x j).node
abbrev Blind (j) := (p.book j).Blind (p.x j).a
abbrev Simple (j) := (p.book j).Regular (p.x j).a
abbrev Marked (j) := a.Mark .unstable (p.x j)
abbrev Lit (j) := a.On .unstable (p.x j) p.t p.q.1

def rep (j : Fin p.m) : Rep := ⟨p.x j, p.book j, central (p.x j)⟩

lemma dir j : (p.rep j).dir = p.e j := (p.lone j).dir

lemma cards j (h : ¬ p.Blind j) : (p.rep j).Cards a.d p.t p.q where
  time := p.time j
  pos := (p.dir j).symm ▸ p.pos j
  unit := (p.dir j).symm ▸ (p.lone j).unit
  ne := (p.dir j).symm ▸ p.diff j
  good := (p.lone j).good
  peels k := (p.lone j).peeled (of_decide_eq_false k)
  laws := (p.lone j).laws
  regular := h
  film := by
    rw [← p.time j]
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (p.lone j).germ]
      with w hw
    exact congrArg (fun q : Phase => (q.1, cov a.i (p.x j).time q)) hw.symm

lemma flags [ClusterAPI] (h : ∀ j, ¬ p.Blind j) :
    ∃ f : Fin p.m → Flag, (∀ j, (f j).Rules (flag (f j) (p.x j)) (p.book j)) ∧
      (4 ≤ ∑ j, (f j).m ∨ ((∑ j, (f j).m) = 3 ∧
        ∃ n : V 4, (∃ i, n i = 1) ∧ cov a.i p.t p.q ⬝ᵥ n = 0 ∧
          ∀ j, (f j).Glints (flag (f j) (p.x j)) (p.book j)
            (a.i (tx p.t p.q.1)) n p.q.1)) :=
  ClusterAPI.flags (d := a.d) (x := p.w) (t := p.t) (q := p.q) p.rep p.ne p.inc.card p.here.unit
    (fun i hi => ⟨p.π ⟨i, hi⟩, p.proj ⟨i, hi⟩⟩)
    (fun i j e => p.inj ((p.dir i).symm.trans (e.trans (p.dir j))))
    p.here.slice p.here.cd (fun j => p.cards j (h j)) p.fail

lemma split j : p.Marked j ∨ p.Lit j := by
  by_cases h : a.Fighter .unstable (p.x j)
  · exact .inr ⟨p.lone j, h, p.time j, p.pos j⟩
  · exact .inl ⟨p.lone j, h⟩

/-- The two dimension tests force a mark. -/
lemma marker [ClusterAPI] (h : a.Ward p.t p.q) : ∃ j, p.Marked j := by
  by_contra! none
  have lit j := (p.split j).resolve_left (none j)
  have sep : a.Separate (fun _ => .unstable) p.x := ⟨p.inj, by simp⟩
  have nb j : ¬ p.Blind j := fun k =>
    (by decide : ¬ 4 ≤ (3:ℕ)) (h.plain.single (lit j) rfl ((lit j).blind k))
  obtain ⟨f, r, big | ⟨s, n, unit, c, g⟩⟩ := p.flags nb
  · have := h.plain _ _ sep (fun _ => rfl) lit (fun j => (f j).m)
      (fun j => (lit j).flag_fee (r j))
    omega
  · have := h.plane n unit c _ _ sep (fun _ => rfl) lit (fun j => 2 * (f j).m)
      (fun j => (lit j).bonus (r j) (g j))
    rw [← Finset.mul_sum, s] at this
    omega

omit [Battery] in
lemma regular_not_blind {d : Book} {x} (h : d.Regular x) : ¬ d.Blind x := by
  intro blind
  let f w := (d.dir ⟨x.i, x.x.1, w⟩).1
  let k z : Wing := (x.x.2.1, z)
  obtain ⟨v, hv⟩ := exists_ne (0 : Hb.Side)
  apply hv
  have : ((0, v) : Wing) = 0 := by
    apply h.1
    change fderiv ℝ f x.x.2 (0, v) = fderiv ℝ f x.x.2 0
    rw [map_zero]
    by_cases hd : DifferentiableAt ℝ f x.x.2
    · have kd := (hasFDerivAt_const (𝕜 := ℝ) (x := x.x.2.2) x.x.2.1).prodMk (hasFDerivAt_id ..)
      have e := ((show DifferentiableAt ℝ f (k x.x.2.2) from hd).hasFDerivAt.comp _ kd).fderiv
      change fderiv ℝ (f ∘ k) _ = _ at e
      rw [show fderiv ℝ (f ∘ k) _ = _ from blind] at e
      exact DFunLike.congr_fun e.symm v
    · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
  exact congrArg Prod.snd this

/-- If regular, need at least three distinct directions; with just
three, they lie in some hyperplane through the target covector. -/
def Triple :=
  p.m = 3 ∧ ∃ n : V 4, (∃ i, n i = 1) ∧ cov a.i p.t p.q ⬝ᵥ n = 0 ∧
    ∀ j, cov a.i p.t (p.e j) ⬝ᵥ n = 0

lemma triple [ClusterAPI] (s : ∀ j, p.Simple j) :
    p.m = 4 ∨ p.Triple := by
  obtain ⟨f, r, h⟩ := p.flags (fun j => regular_not_blind (s j))
  have one j := (r j).simple (s j)
  rw [show ∑ j, (f j).m = p.m by simp [one]] at h
  rcases h with h | ⟨h, n, u, c, g⟩
  · exact .inl (p.card.antisymm h)
  · refine .inr ⟨h, n, u, c, fun j => ?_⟩
    rw [Bichar.cov, p.pos j, ← p.dir j]
    exact (g j).1

lemma other [ClusterAPI] (s : ∀ j, p.Simple j) (j) : ∃ k : Fin p.m, k ≠ j := by
  have h : 1 < p.m := (p.triple s).elim (fun e => by omega) (fun e => by rw [e.1]; decide)
  have : Nontrivial (Fin p.m) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using h)
  exact exists_ne j

lemma simple_of_visible {j} (v : (p.book j).Visible (p.x j).a) : p.Simple j :=
  ((p.lone j).laws.regular_iff v.valid).mpr v

/-! ## Cases involving marks

Goal: deduce a `Home`, i.e. some gate accounting for the target and
all inputs. `marker` gave us that at least one input is a Mark.

* Horizon target (`Sky`). A marked crossing triggers — the event
  admits a recipe without free parameters, quiet for any fighter
  that could be here — so all inputs must be marked. By geometry
  and crossing visibility this implies projection is regular, so
  we need at least three inputs; already two distinct marks return
  us to a write gate.
* Leaf target (`Land`). If target is unmarked, there is no more room
  for unmarked inputs (one-dimensional recipe from marked input).
  Moreover each (marked) input is regular or we trigger again (fault).
  Thus need three; already two distinct marks trigger. So target is
  marked; thus all marked, then gate by geometric isolation.
-/

structure Home (g : Gate) (n : ℤ) : Prop where
  mem : g ∈ a.d.c.gates
  time : p.t = a.p.gateTime g + n * a.P
  slot : ∀ j, ∃ s, (p.x j).node = a.d.c.tip ⟨g, s⟩ ∧
    p.e j = a.p.ray (inCord ⟨g, s⟩)
  logic : g.Emits → p.z = .some g.start ∧ p.q = a.p.ray (outCord g)
  write : g.kind = .write → p.Sky

lemma safe (j) (h : a.Safe .unstable (p.x j)) (b y) : ¬ a.On b y p.t p.q.1 := by
  rw [← p.time j, ← p.pos j]
  exact h _ _

lemma all_marked {j} (h : a.Safe .unstable (p.x j)) k : p.Marked k :=
  (p.split k).resolve_right (p.safe _ h _ _)

lemma clash (pol : a.Polite) {j k} (m : p.Marked j) (l : p.Marked k) (ne : j ≠ k) :
    a.Safe .unstable (p.x j) :=
  pol.clash m l ((p.time _).trans (p.time _).symm)
    ((p.pos _).trans (p.pos _).symm) (fun e => ne (p.inj e))

def back (k : ℤ) := p.t + k * a.P

lemma slide (k l) : p.back k + ((l-k:ℤ) : ℝ) * a.P = p.back l := by
  simp only [back, Int.cast_sub, sub_mul]
  abel

structure Returns (j : Fin p.m) (i : Terminal) (k : ℤ) : Prop where
  mem : i ∈ a.d.c.terms
  node : (p.x j).node = a.d.c.tip i
  life : a.p.followsTo a.i (inCord i) (p.back k)
  eq : a.p.along a.i (inCord i) (p.back k) = p.e j

lemma returns {j} (m : p.Marked j) : ∃ i k, p.Returns j i k := by
  obtain ⟨i, hi, n, e⟩ := m.1.inCord m.2
  obtain ⟨k, h⟩ := e.symm
  refine ⟨_, k, hi, n, ?_, ?_⟩ <;> rw [back, ← p.time j]
  · exact h.lives
  · exact h.eq

lemma undo {t k} (h : p.back k = t) : p.t = t + ((-k:ℤ) : ℝ) * a.P := by
  rw [← h, back, Int.cast_neg, neg_mul, add_neg_cancel_right]

lemma simple_gate {j i} (hi : i ∈ a.d.c.terms) (node : (p.x j).node = a.d.c.tip i)
    {n : ℤ} (time : p.t = a.p.gateTime i.gate + n * a.P)
    (eq : p.e j = a.p.ray (inCord i)) : p.Simple j := by
  let x := Socket.arm (.into i)
  have ma := a.d.c.into_mem_arms.mpr hi
  have hx := a.d.c.arm_mem_sockets.mpr ma
  have cal := a.mount.calibrated
  have rep := a.mount.represents
  have htip := a.geo.valid.tip_mem hi
  refine p.simple_of_visible ((p.lone j).visible_of (k := n) ?_
    (cal.reads x hx).visible ?_ ((rep.ray x hx).trans eq.symm))
  · rw [node]
    exact a.about htip
  · have h := (cal.event x hx).trans (MarkAPI.event cal.basic rep
      (a.d.c.arm_mem_cords.mpr ma))
    have t := congrFun h 0
    rw [Address.event, Hb.Program.event, tx_zero, tx_zero] at t
    rw [t, p.time]; exact time

variable {p}

lemma Home.simple {g n} (h : p.Home g n) (j) : p.Simple j := by
  obtain ⟨s, u, v⟩ := h.slot j
  exact p.simple_gate (a.d.c.mem_terms.mpr h.mem) u h.time v

namespace Returns

variable {j : Fin p.m} {i : Terminal} {k : ℤ} (r : p.Returns j i k)
include r

lemma at_gate (ht : p.back k = a.p.gateTime i.gate) : p.e j = a.p.ray (inCord i) := by
  rw [← r.eq, ht]
  exact (a.geo.cord
    (a.d.c.arm_mem_cords.mpr (a.d.c.into_mem_arms.mpr r.mem))).self

lemma onSheet (s : p.Sky) : a.p.OnSheet a.i a.H (inCord i) (p.back k) := by
  obtain ⟨_, _, e⟩ := s.phase
  refine ⟨r.life, ?_⟩
  rw [r.eq, p.pos j, back, a.shift_gap, e]
  exact a.sheet.gap_pt ..

lemma crossing (s : p.Sky) : p.back k = a.p.crossTime a.i a.H i :=
  (a.geo.behavior r.mem).onSheet.mp (r.onSheet s)

lemma write (s : p.Sky) (w : i.gate.kind = .write) :
    p.back k = a.p.gateTime i.gate :=
  (r.crossing s).trans ((a.geo.behavior r.mem).write w)

lemma simple (s : p.Sky) : p.Simple j := by
  by_cases w : i.gate.kind = .write
  · exact p.simple_gate r.mem r.node (p.undo (r.write s w)) (r.at_gate (r.write s w))
  obtain ⟨_, _, c, b, v, t, d⟩ := a.site.crossing i r.mem w
  refine p.simple_of_visible ((p.lone j).visible_of (k := -k) ?_ v ?_ ?_)
  · rw [r.node]; exact ⟨c, b⟩
  · rw [t, p.time]; exact p.undo (r.crossing s)
  · refine d.trans ?_
    change a.p.along a.i (inCord i) (a.p.crossTime a.i a.H i) = _
    rw [← r.crossing s, r.eq]

lemma linked (s : p.Sky) {j' i' k'} (d : p.Returns j' i' k') (ne : j ≠ j') :
    i.gate = i'.gate ∧ i.gate.kind = .write := by
  have h := a.geo.distinct_crossing i r.mem i' d.mem (k'-k) (p.back k)
  change a.p.OnSheet a.i a.H (inCord i) _ → a.p.OnSheet a.i a.H (inCord i')
    (p.back k + ((k'-k:ℤ) : ℝ) * a.P) → _ at h
  rw [p.slide] at h
  refine (h (r.onSheet s) (d.onSheet s) ?_).resolve_left ?_
  · change (a.p.along a.i _ _).1 = (a.p.along a.i _ _).1
    rw [r.eq, d.eq, p.pos, p.pos]
  · rintro rfl
    apply ne
    apply p.inj
    change p.e j = p.e j'
    rw [← r.eq, ← d.eq, r.crossing s, d.crossing s]

end Returns

theorem Sky.home [ClusterAPI] (s : p.Sky) (h : a.Hood) {j} (m : p.Marked j) :
    ∃ g n, p.Home g n := by
  have all := p.all_marked (h m (by
    obtain ⟨_, _, e⟩ := s.phase
    rw [p.event, e]
    exact a.sheet.gap_pt ..))
  have simple l : p.Simple l := by
    obtain ⟨_, _, r⟩ := p.returns (all l)
    exact r.simple s
  obtain ⟨l, ne⟩ := p.other simple j
  obtain ⟨i, k, r⟩ := p.returns m
  obtain ⟨_, _, d⟩ := p.returns (all l)
  have w := (r.linked s d ne.symm).2
  refine ⟨i.gate, -k, a.d.c.mem_terms.mp r.mem, p.undo (r.write s w), ?_,
    fun h => (h w).elim, fun _ => s⟩
  intro b
  by_cases bx : b = j
  · subst b; exact ⟨i.slot, r.node, r.at_gate (r.write s w)⟩
  obtain ⟨c, _, v⟩ := p.returns (all b)
  have e := (r.linked s v (Ne.symm bx)).1
  rw [e]
  exact ⟨c.slot, v.node, v.at_gate (v.write s (e ▸ w))⟩

theorem Land.marked [ClusterAPI] {y} (l : p.Land y) (pol : a.Polite) {j} (m : p.Marked j) :
    a.Mark .stable y := by
  refine ⟨l.lone, fun f => ?_⟩
  have lit : a.On .stable y p.t p.q.1 := ⟨l.lone, f, l.time, congrArg Prod.fst l.dir⟩
  have one : a.Limit (fun _ => True) p.t p.q.1 0 1 := by
    rw [← p.time j, ← p.pos j]; exact pol.one m
  have all k : p.Marked k := (p.split k).resolve_right (fun h => one.not_both h lit)
  have simple k : p.Simple k := by
    by_contra h
    exact p.safe _ (pol.fault (all k) h) _ _ lit
  obtain ⟨k, ne⟩ := p.other simple j
  exact p.safe k (p.clash pol (all k) m ne) _ _ lit

theorem Land.home [ClusterAPI] {y} (l : p.Land y) (pol : a.Polite) {j} (m : p.Marked j) :
    ∃ g n, p.Home g n := by
  have mark := l.marked pol m
  have u : (a.d.dir .stable y).1 = p.q.1 := congrArg Prod.fst l.dir
  have all := p.all_marked (pol.clash m mark ((p.time _).trans l.time.symm)
    ((p.pos _).trans u.symm) (by rw [l.dir]; exact p.diff j))
  obtain ⟨g, hg, n, e⟩ := l.lone.outCord mark.2
  obtain ⟨k, h⟩ := e.symm
  have life : a.p.followsTo a.i (outCord g) (p.back k) := by
    rw [back, ← l.time]; exact h.lives
  have eq : a.p.along a.i (outCord g) (p.back k) = p.q := by
    rw [back, ← l.time, ← l.dir]; exact h.eq
  have forced v : p.back k = a.p.gateTime g ∧
      ∃ s, (p.x v).node = a.d.c.tip ⟨g, s⟩ ∧ p.e v = a.p.ray (inCord ⟨g, s⟩) := by
    obtain ⟨i, o, r⟩ := p.returns (all v)
    have gatelaw := a.geo.isolated_gate i r.mem g hg (k-o) (p.back o) r.life
    rw [p.slide] at gatelaw
    obtain ⟨rfl, t, z⟩ := gatelaw life
      (by rw [r.eq, eq, p.pos])
    exact ⟨(sub_eq_zero.mp z).symm ▸ t, i.slot, r.node, r.at_gate t⟩
  rw [(forced j).1] at eq
  have ray : p.q = a.p.ray (outCord g) := eq.symm.trans (a.geo.cord
    (a.d.c.arm_mem_cords.mpr (a.d.c.away_mem_arms.mpr hg))).self
  obtain ⟨mg, w⟩ := a.d.c.mem_emitters.mp hg
  exact ⟨g, -k, mg, p.undo (forced j).1, fun v => (forced v).2,
    fun _ => ⟨l.node.trans (congrArg Option.some n), ray⟩, fun h => (w h).elim⟩

theorem home [ClusterAPI] (p : a.Party) (pol : a.Polite) (sh : a.Shield)
    (hh : a.Helmet) (h : a.Hood) : ∃ g n, p.Home g n := by
  obtain ⟨_, m⟩ := p.marker (p.ward sh hh)
  rcases p.casesAim with s | ⟨_, l⟩
  · exact s.home h m
  · exact l.home pol m

/-! ## Playing slots

Regularity at home: `Home.simple`. Need at least three distinct
inputs. With four we have the reservation; with three, one unused
slot. -/

def Seats (p : a.Party) (g : Gate) (s : Fin p.m → Fin 4) :=
  ∀ j, (p.x j).node = a.d.c.tip ⟨g, s j⟩ ∧ p.e j = a.p.ray (inCord ⟨g, s j⟩)

lemma Home.seats {g n} (h : p.Home g n) : ∃ s, p.Seats g s :=
  Classical.skolem.mp h.slot

lemma Seats.inj {g s} (h : p.Seats g s) : Function.Injective s :=
  fun i j e => p.inj (((h i).2.trans (congrArg (fun b => a.p.ray (inCord ⟨g, b⟩)) e)).trans
    (h j).2.symm)

lemma Home.four {g n} (h : p.Home g n) (m : p.m = 4) : p.Reserved := by
  obtain ⟨s, seats⟩ := h.seats
  have card := p.inc.card.antisymm (by
    simpa [m] using Fintype.card_le_of_surjective _ p.surj)
  have bij : Function.Bijective (s ∘ p.π) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨seats.inj, by simp [m]⟩).comp
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨p.surj, by simp [m, card]⟩)
  let slot i := if hi : i ∈ p.I then s (p.π ⟨i, hi⟩) else 0
  have atSlot i (hi : i ∈ p.I) : slot i = (s ∘ p.π) ⟨i, hi⟩ := dite_eq_left hi
  refine ⟨g, h.mem, n, slot, h.time, card, ⟨fun _ _ => trivial, ?_, ?_⟩, ?_, h.logic,
    fun e => (h.write e).none⟩
  · intro i hi j hj eq
    rw [atSlot i hi, atSlot j hj] at eq
    exact congrArg Subtype.val (bij.1 eq)
  · intro v _
    obtain ⟨⟨i, hi⟩, rfl⟩ := bij.2 v
    exact ⟨i, hi, atSlot i hi⟩
  · intro i hi
    rw [atSlot i hi, ← show _ = p.w i from p.proj ⟨i, hi⟩]
    exact seats _

lemma Seats.three {g s} (h : p.Seats g s) (m : p.m = 3) : ∃ i, ∀ k ≠ i, ∃ j, s j = k := by
  let A := Finset.univ.image s
  have : A.card = 3 := (Finset.card_image_of_injective _ h.inj).trans (by simp [m])
  obtain ⟨i, e⟩ := Finset.card_eq_one.mp (show Aᶜ.card = 1 by simp [Finset.card_compl, this])
  refine ⟨i, fun k ne => ?_⟩
  have x : k ∈ A := by simpa using show k ∉ Aᶜ from e ▸ by simpa using ne
  simpa [A] using x

end Party

/-! ## Slot independence

A frame transpose at the gate sends each participating covector,
up to scalar, to its design vector. At a logic gate these are five
prescribed vectors; at a write gate, the target vector is red. We have
by design the independence of any three inputs together with target,
contradicting their lying in a hyperplane. -/

open Matrix

section
omit [Battery]

/-- Image of a hyperplane by M. -/
def flat (M : Mat 4 4) (n : V 4) :=
  (LinearMap.ker (dotProductB n).toLinearMap).map M.mulVecLin

variable {M : Mat 4 4} {n : V 4}

lemma flat_mem {v} (e : v ⬝ᵥ n = 0) : M *ᵥ v ∈ flat M n :=
  ⟨v, (dotProduct_comm _ _).trans e, rfl⟩

lemma flat_excludes {x : Fin 4 → V 4} {y : V 4} {i}
    (hn : ∃ j, n j = 1) (ind : LinearIndependent ℝ (Function.update x i y))
    (hx : ∀ k ≠ i, x k ∈ flat M n) (hy : y ∈ flat M n) : False := by
  have all : ⊤ ≤ flat M n := by
    rw [← ind.span_eq_top_of_card_eq_finrank (by simp)]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    by_cases h : k = i
    · rwa [h, Function.update_self]
    · rw [Function.update_of_ne h]
      exact hx _ h
  have sur : Function.Surjective M.mulVecLin := fun z =>
    let ⟨w, _, e⟩ := all (Submodule.mem_top (x := z))
    ⟨w, e⟩
  obtain ⟨j, h⟩ := hn
  let u : V 4 := Pi.single j (1:ℝ)
  obtain ⟨w, k, e⟩ := all (Submodule.mem_top (x := M.mulVecLin u))
  have : n ⬝ᵥ u = 0 := by
    have hw := LinearMap.injective_iff_surjective.mpr sur e
    rw [← hw]
    exact k
  simp [u, h] at this

end

variable (a)

abbrev scope := u.panel.kit.scan a.j a.i (u.panel.z a.e) 0
abbrev sample := a.scope.sample a.j a.i (u.panel.z a.e)
abbrev lens g := (a.sample.frame g)ᵀ

lemma jobGood : a.j.Good := a.site.job
lemma scope_geo : a.scope.Geometry a.j a.i (u.panel.z a.e) 0 :=
  MarkAPI.geometry a.jobGood a.mount.calibrated.basic

omit [Battery] in
lemma cov_norm (g : Met) (t e) :
    cov g t e = rad e.2 • cov g t (normed e) := by
  change wav _ _ = _ • wav (g (tx t e.1)) (SmoothBranching.dir e.2)
  rw [← wav_smul _ _ (rad_nonneg _), rad_smul_dir]

lemma normal_flat [ReadingAPI] {x : Arm} (hx : x ∈ a.d.c.arms) {n : V 4}
    (e : cov a.i (a.p.gateTime x.gate) (a.p.ray (.arm x)) ⬝ᵥ n = 0) :
    a.j.d.normal x ∈ flat (a.lens x.gate) n := by
  have cal := a.mount.calibrated
  have rep := a.mount.represents
  have ma := a.d.c.arm_mem_cords.mpr hx
  have hs := a.d.c.arm_mem_sockets.mpr hx
  let z := a.sample.gate x.gate
  let k := grad (a.sample.U (.arm x)) z
  have reg : a.sample.Regular a.j.base := a.scope_geo.regular
  have wk : Wav (a.i z) k :=
    let h := (reg.optical _ hs).self_of_nhds
    ⟨h.1, h.2⟩
  have dv : normed ((a.p.ray (.arm x)).1, sp k) = a.p.ray (.arm x) := by
    have he := MarkAPI.event cal.basic rep ma
    have hv := (a.scope_geo.direction _ hs).symm.trans (rep.ray _ hs)
    change z = tx _ _ at he
    have s : sp z = (a.p.ray (.arm x)).1 := by rw [he, sp_tx]
    rw [← s]; exact hv
  have he : z = tx (a.p.gateTime x.gate) (a.p.ray (.arm x)).1 :=
    MarkAPI.event cal.basic rep ma
  have kg : k = cov a.i (a.p.gateTime x.gate) ((a.p.ray (.arm x)).1, sp k) := by
    unfold cov
    dsimp only
    rw [← he]
    exact wk.eq (reg.metric _ ma).sliced
  have normal : a.lens x.gate *ᵥ k = a.j.d.normal x :=
    ReadingAPI.phase_grad a.jobGood.base reg (ReadingAPI.rows_base a.jobGood cal.rows) hx
  rw [← normal]
  apply flat_mem
  rw [kg, cov_norm, dv, smul_dotProduct, e, smul_zero]

lemma clock_eq {g} (hg : g ∈ a.d.c.gates) :
    u.panel.z a.e (.gateTime g) = a.p.gateTime g := by
  have x : Arm.into ⟨g, 0⟩ ∈ a.d.c.arms :=
    a.d.c.into_mem_arms.mpr (a.d.c.mem_terms.mpr hg)
  have ev : a.sample.gate g = a.p.event (.arm (.into ⟨g, 0⟩)) :=
    MarkAPI.event a.mount.calibrated.basic a.mount.represents
      (a.d.c.arm_mem_cords.mpr x)
  have t : a.sample.gate g 0 = u.panel.z a.e (.gateTime g) :=
    a.scope_geo.regular.time g hg
  rw [← t, ev, Hb.Program.event, tx_zero]; rfl

lemma red_flat {g} (hg : g ∈ a.d.c.writes) {n : V 4}
    (e : cov a.i (a.p.gateTime g) (pRay a.i 0 a.p.source (a.p.gateTime g)) ⬝ᵥ n = 0) :
    Hb.red ∈ flat (a.lens g) n := by
  obtain ⟨c, pos, r⟩ := a.scope_geo.write_cov g hg
  have src : a.scope.source = a.p.source := a.mount.represents.source
  rw [a.clock_eq (a.d.c.mem_writes.mp hg).1, src] at r
  have h : c • Hb.red ∈ flat (a.lens g) n := by
    rw [← r]; apply flat_mem
    rw [cov_norm, ← pRay, smul_dotProduct, e, smul_zero]
  exact (Submodule.smul_mem_iff _ pos.ne').mp h

namespace Party.Home

variable {a} {p : a.Party} {g : Gate} {k : ℤ} (h : p.Home g k)
include h

lemma red (w : g.kind = .write) : p.q = pRay a.i 0 a.p.source (a.p.gateTime g) := by
  obtain ⟨j⟩ := p.exists_rep
  obtain ⟨s, -, e⟩ := h.slot j
  let t := a.p.gateTime g
  have pos : p.q.1 = (pRay a.i 0 a.p.source t).1 := by
    rw [← p.pos j, e]
    exact a.geo.marks.write _ (a.d.c.mem_terms.mpr h.mem) w
  obtain ⟨x, hx, eq⟩ := (h.write w).phase
  have per : Function.Periodic (fun s => a.H.phase s x) a.P := fun s =>
    congrArg _ (a.dag.setting.periodic.state_period s x)
  have et : p.t = t + k • a.P := by rw [h.time, zsmul_eq_mul]
  have qx : p.q = a.H.phase t x := eq.trans (by rw [et]; exact per.zsmul k t)
  let y := a.s.shell.src t
  have ry : pRay a.i 0 a.p.source t = a.H.phase t y := (a.geo.red_all t).2
  rw [qx, ry] at pos
  have hy : rad y = 1 := a.geo.poles.ns.sourcePole.orbit.rad t
  have xy : x = y := by
    rw [← angle_eq hx, ← a.sheet.angle_phase t, pos, a.sheet.angle_phase, angle_eq hy]
  exact qx.trans (by rw [xy]; exact ry.symm)

lemma cov_eq (x) : cov a.i (a.p.gateTime g) x = cov a.i p.t x := by
  rw [h.time, ← cov_shift, a.periodic]

lemma not_triple [ReadingAPI] (reserve : Reserve u.env.plan) : ¬ p.Triple := by
  rintro ⟨m, n, hn, qt, eq⟩
  obtain ⟨s, seats⟩ := h.seats
  obtain ⟨i, full⟩ := seats.three m
  have in_flat : ∀ l ≠ i, a.j.d.phase g (.some l) ∈ flat (a.lens g) n := by
    intro l ne
    obtain ⟨j, rfl⟩ := full l ne
    apply a.normal_flat (x := .into ⟨g, _⟩)
      (a.d.c.into_mem_arms.mpr (a.d.c.mem_terms.mpr h.mem))
    change cov a.i (a.p.gateTime g) (a.p.ray (inCord _)) ⬝ᵥ _ = _
    rw [← (seats j).2, h.cov_eq, eq]
  by_cases w : g.kind = .write
  · have write := a.d.c.mem_writes.mpr ⟨h.mem, w⟩
    have design := a.jobGood.2.choose_spec.write g write
    apply flat_excludes hn (design.indep i) in_flat
    apply a.red_flat write
    rw [← h.red w, h.cov_eq, qt]
  · have logic := a.d.c.mem_emitters.mpr ⟨h.mem, w⟩
    apply flat_excludes hn (reserve g logic i) in_flat
    apply a.normal_flat (a.d.c.away_mem_arms.mpr logic)
    change cov a.i (a.p.gateTime g) (a.p.ray (outCord _)) ⬝ᵥ _ = _
    rw [← (h.logic w).2, h.cov_eq, qt]

end Party.Home

variable {a}

theorem Party.finish [ClusterAPI] [ReadingAPI] (reserve : Reserve u.env.plan)
    (p : a.Party) (pol : a.Polite) (sh : a.Shield) (hh : a.Helmet) (h : a.Hood) :
    p.Reserved := by
  obtain ⟨_, _, m⟩ := p.home pol sh hh h
  exact m.four ((p.triple m.simple).resolve_right (m.not_triple reserve))

lemma empty {t q z w} (h : a.d.Target t q z) : a.d.Separated t q ∅ w := by
  intro r _
  have pos := dist_pos.mpr (Ne.symm (here h).cov_ne)
  obtain ⟨δ, hδ, e⟩ := exists_between pos
  exact ⟨δ, hδ, fun _ _ _ _ _ _ _ _ _ => by rw [Finset.sum_empty]; exact e⟩

lemma to_clear (tr : a.d.Tracing) (done : ∀ p : a.Party, p.Reserved) : a.d.Clear := by
  refine ⟨tr, ?_⟩
  intro t q z I w h
  apply or_iff_not_imp_left.mpr
  intro nr
  rcases I.eq_empty_or_nonempty with rfl|ne
  · exact empty h.target
  by_contra fail
  classical
  let f (i : I) := w i
  let m := Fintype.card (range f)
  let e : range f ≃ Fin m := Fintype.equivFin _
  let p : a.Party := {
    t, q, z, I, w, inc := h, fail, ne, m
    x := fun j => (e.symm j).val
    π := e ∘ rangeFactorization f
    surj := e.surjective.comp rangeFactorization_surjective
    proj := fun i => by
      rw [Function.comp_apply, e.symm_apply_apply]
      rfl
    inj := by
      intro i j d
      obtain ⟨k, hk⟩ := (e.symm i).property
      obtain ⟨l, hl⟩ := (e.symm j).property
      dsimp only at d
      rw [← hk, ← hl] at d
      exact e.symm.injective (Subtype.ext (hk.symm.trans
        ((h.agree _ k.2 _ l.2 d).trans hl)))
  }
  exact nr (done p)

end Place

open Place

variable [ClusterAPI] [ReadingAPI] [Sheet.ParameterAPI]

theorem clear (reserve : Reserve u.env.plan) : ∀ᶠ a in typical u, a.d.Clear := by
  filter_upwards [sharp, polite, shield, helmet, hood] with a t pol sh hh h
  exact to_clear t.tracing (fun p => p.finish reserve pol sh hh h)

theorem api : OpticsAPI where
  optical u good reserve := by
    filter_upwards [eventually_comap.mp (clear (u := u) reserve)] with page h has
    let a : Place u := ⟨page, good, has⟩
    change (optics a.star.cmd a.s).Clear ∧ (optics a.star.cmd a.s).NoCenter
    rw [a.scene]
    exact ⟨h a rfl, a.noCenter⟩

end

/-- Provider for station optics. -/
theorem opticsAPI [Stadium] [SiteCore] [SiteData] [Entrance]
    [SiteAssets] [BeamAPI] [ScreenAPI] [HeaderFace] [GalleryAPI]
    [Sheet.RayAPI] [EndAPI] [DAGAPI] [CellAPI] [WingAPI]
    [MarkAPI] [Tracks] [RangeAPI] [Basic] [Activity] [Response] [TransferAPI]
    [ClusterAPI] [ReadingAPI] [Sheet.ParameterAPI] :
    OpticsAPI := by
  let : Hall := Hall.mk
  let : Battery := Battery.mk
  exact api

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Optic.opticsAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic
