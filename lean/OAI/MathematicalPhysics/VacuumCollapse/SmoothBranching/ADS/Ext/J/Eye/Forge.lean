module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Gift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DFareBirth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Installing optical patches

A plate can show a reference Hamiltonian in the annular chart.
Suppose we have already paid for the energy fit and now run
one of the station normalizations on that reference. Here:

* Pull the plate into the scene.
* Carry through the normalization paths by precomposition.
* Install the resulting stamp, preserving both its frame
  and its license.

In particular, the changes are supported in the scene, and the motion and
fee costs are explicit. This is common to junction and emission.
See ADS dstations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

/-- Scene extent, in Cartesian coordinates. -/
def Here (s : Ray.Scene) (X : X4) : Prop :=
  |s.ann.level X - s.center| ≤ 0.01 * s.center

/-- The input Hamiltonian in the scene is actually the reference
of the plate, pulled into chart. -/
def Shows (s : Ray.Scene) (H : Ray.Graph) (p : Plate K) : Prop :=
  ∀ z ∈ Plate.slit, s.On z → H z = p.H (Plate.qchart s.ann.toSpine z)

open Classical in
/-- Use the annular chart through the scene. -/
def draw (s : Ray.Scene) (p : Plate K) : Ray.Graph := fun z =>
  if s.On z then p.H (Plate.qchart s.ann.toSpine z) else 0

theorem draw_shows (s : Ray.Scene) (p) : Shows s (draw s p) p := by
  intro _ _ hz
  exact ite_eq_left hz

structure Lot (s : Ray.Scene) (t : Ray.Tempo) : Prop where
  regular : s.ann.Regular s.width
  pos : 0 < s.center
  near : ∀ p, |s.ann.x p - s.center| ≤ 0.01 * s.center → s.ann.Near p
  whole : IntK t.m

namespace Mount

open T.Glide
open scoped Matrix
variable {s : Ray.Scene} {t : Ray.Tempo} {p : Plate K} {z : Ray.Point}

omit [Request] [Design] [Forecast] in
theorem rot0 (z : Ray.Point) : Plate.rot 0 z = z := by
  have h (x : X4) : AxK.rot 0 x = x := by
    rw [AxK.rot, K.sin_zero, K.cos_zero, one_mul, one_mul, zero_mul, zero_mul, sub_zero, zero_add]
    ext i; fin_cases i <;> rfl
  rw [Plate.rot, h, h, ksp_ktx]

omit [Request] [Design] [Forecast] in
theorem time {h : Ray.Graph} (hp : t.Periodic h) : Plate.Time t.freq h := by
  intro a ha z hz
  apply hp _ hz
  constructor
  · simpa [Plate.Turn, Turn] using ha
  all_goals simp [Turn]

omit [Request] [Design] [Forecast] in
theorem spin {h : Ray.Graph} (hp : t.Periodic h) : Plate.Graft.Deck h 1 t.m := by
  intro a ha z hz
  apply hp _ hz
  constructor
  · simp [Turn]
  · simpa [Plate.Turn, Turn] using ha
  all_goals simp [Turn]

omit [Request] [Design] [Forecast] in
theorem decks {h : Ray.Graph} (m : IntK t.m) (hp : t.Periodic h) : Plate.Decks h := by
  constructor
  · intro a ha
    apply spin hp
    rw [Plate.Turn, mul_div_assoc]
    exact m.mul (by rwa [Plate.Turn, one_mul] at ha)
  · intro a ha z hz
    apply hp _ hz
    constructor
    · simp [Turn]
    · simp [Turn]
    · simp
    · simpa [Plate.Turn, Turn] using ha

variable (L : Lot s t)
include L

theorem wide {x} (h : |s.ann.x x - s.center| ≤ 0.01 * s.center) : s.ann.Wide x := by
  apply lt_trans (L.near x h)
  linarith only [L.regular.near_small, L.regular.near.pos]

theorem band (h : s.On z) : z.1 ∈ s.ann.band := wide L h

theorem level {q : Ray.Point} (hq : q.1 ∈ s.ann.band) :
    s.ann.level (Plate.qchart s.ann.toSpine q).1 = s.ann.x (q.1 2) := by
  rw [Ann.level, Plate.qchart]
  dsimp only
  rw [L.regular.pitch_chart hq]

variable [Plate.GraftTheory]

theorem chart : Plate.Coordinates s.ann.toSpine s.width :=
  Plate.coordinates L.regular.toRegular

theorem normalize {w : Ray.Point} (hw : w ∈ Plate.slit) (here : Here s w.1) :
    ∃ q ∈ Plate.slit, s.On q ∧ Plate.qchart s.ann.toSpine q = w := by
  obtain ⟨q, hq, rfl⟩ := (chart L).onto (show w.1 ∈ s.ann.tube from wide L here)
  refine ⟨_, ((chart L).slit_iff hq).mp hw, ?_, rfl⟩
  rwa [Ray.Scene.On, ← level L hq]

omit [Plate.GraftTheory] L in
theorem on_move (v : X4) (e : v 2 = 0) (q : Ray.Point) :
    (s.On (q.1 + v, q.2) ↔ s.On q) := by
  simp only [Ray.Scene.On, Pi.add_apply, e, add_zero]

omit [Plate.GraftTheory] L in
theorem on_longitude (a : K) (h : s.On z) : s.On (Plate.Graft.slide 1 a z) :=
  (on_move _ (by simp) z).mpr h

omit [Plate.GraftTheory] L [Request] [Design] [Forecast] in
theorem longitude (a : K) (q : Ray.Point) :
    (slide 0 a q.1, q.2) = Plate.Graft.slide 1 a q := by
  have e : ![0,a,0,0] = Pi.single 1 a := by
    funext i; fin_cases i <;> simp
  rw [slide, e]; rfl

theorem conic (h : Plate.Conic p.H) : Plate.Conic (draw s p) := by
  intro z hz r hr
  by_cases g : s.On z
  · rw [draw_shows s p z hz g, draw_shows s p _ (Plate.zoom_slit hz hr) g,
      (chart L).zoom_eq, h (((chart L).slit_iff (band L g)).mpr hz) hr]
  · rw [draw, draw, ite_eq_right g, ite_eq_right (show ¬ s.On (Plate.zoom r z) from g), mul_zero]

theorem periodic (h : Plate.Time t.freq p.H) (g : Plate.Spin t.m p.H) :
    t.Periodic (draw s p) := by
  intro q hq v hv
  by_cases k : s.On q
  case neg =>
    rw [draw, draw, ite_eq_right k, ite_eq_right ((on_move v hv.pitch q).not.mpr k)]
  rw [draw_shows s p q hq k, draw_shows s p (q.1+v,q.2) hq ((on_move v hv.pitch q).mpr k)]
  let j := Plate.shift (v 0) q
  let b := Plate.Graft.slide 1 (v 1) j
  have jk : s.On j := (on_move _ (by simp) q).mpr k
  have bk : s.On b := on_longitude _ jk
  have e : (q.1+v,q.2) = Plate.Graft.slide 3 (v 3) b := by
    refine Prod.ext (funext ?_) rfl
    intro i; fin_cases i <;> simp [Plate.Graft.slide, b, j, Plate.shift, hv.pitch]
  rw [e, (chart L).loop_eq (band L bk) (v 3) (by rw [Plate.Turn, one_mul]; exact hv.circuit)]
  unfold b
  rw [(chart L).rot_eq (band L jk), g _ hv.axial _ (((chart L).slit_iff (band L jk)).mpr hq)]
  unfold j
  rw [(chart L).shift_eq (band L k), h _ hv.time _ (((chart L).slit_iff (band L k)).mpr hq)]

/-! ## Neighborhoods -/

omit [Plate.GraftTheory] L [Request] [Design] [Forecast] in
theorem slit_nhds (hz : z ∈ Plate.slit) :
    ∀ᶠ y in nhdsZ z, y ∈ Plate.slit := by
  obtain ⟨d,g⟩ := exists_exact (show z.2 ≠ 0 from hz)
  filter_upwards [disc_mem_nhdsZ d] with y hy
  exact show y.2 ≠ 0 from by
    simpa only [Prod.snd_sub, add_sub_cancel] using (g.add (mem_disc.mp hy).snd).ne_zero

omit [Plate.GraftTheory] L [Request] [Design] [Forecast] in
theorem ball {d : K} (pos : 0 < d) (z : Ray.Point) :
    ∀ᶠ y in nhdsZ z, ∀ i, |y.1 i - z.1 i| ≤ d := by
  obtain ⟨b,g⟩ := exists_exact pos.ne'
  filter_upwards [disc_mem_nhdsZ b] with y hy
  intro i
  exact le_trans (((mem_disc.mp hy).fst.apply i).abs_lt g.low).le (abs_of_pos pos).le

omit [Plate.GraftTheory] in
theorem abs_depth {p p' d : K} (h : |p - p'| ≤ d) :
    |s.ann.x p - s.ann.x p'| ≤ d := by
  rw [Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right, abs_mul,
    abs_of_pos L.regular.a.pos]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) L.regular.a_le) h

omit [Plate.GraftTheory] in
theorem depth_nhds (hz : ¬Here s z.1) :
    ∀ᶠ y in nhdsZ z, ¬Here s y.1 := by
  unfold Here at *
  rw [not_le] at hz
  let d := |s.ann.level z.1 - s.center| - 0.01 * s.center
  have pos : 0 < d := sub_pos.mpr hz
  have len := L.regular.len.pos
  filter_upwards [ball (show 0 < d / 200 * s.ann.len by positivity) z] with y hy
  have h := L.regular.pitch_lip _ _ _ hy
  rw [← mul_assoc, mul_div_cancel_right₀ _ len.ne'] at h
  have g : |s.ann.level z.1 - s.ann.level y.1| ≤ 100 * (d/200) := by
    rw [abs_sub_comm]; exact abs_depth L h
  apply not_le.mpr
  linarith only [abs_sub_le (s.ann.level z.1) (s.ann.level y.1) s.center, hz, show
    |s.ann.level z.1 - s.ann.level y.1| ≤
      100*((|s.ann.level z.1 - s.center| - 0.01*s.center)/200) from g]

omit [Plate.GraftTheory] in
theorem error_condition {G : Plate.Family K} {H : Ray.Graph}
    (h : Shows s H p) (g : Ray.Small s t G) (v : K) (hv : Price 0 v)
    (z) (hz : z ∈ Plate.band) (_ : z.1 ∈ s.ann.band) :
    (∀ᶠ y in nhdsZ z, H y = p.H (Plate.qchart s.ann.toSpine y)) ∨
      (∀ᶠ y in nhdsZ z, G v y = 0) := by
  have ds := slit_nhds (Plate.band_subset_slit hz)
  have k := L.pos
  have dr := ball (show 0 < 0.002 * s.center by positivity) z
  by_cases e : |s.ann.x (z.1 2) - s.center| ≤ 0.006 * s.center
  · left
    filter_upwards [dr, ds] with y hy sy
    apply h y sy
    exact (abs_sub_le _ (s.ann.x (z.1 2)) _).trans
      ((add_le_add (abs_depth L (hy 2)) e).trans (by linarith only [k]))
  · right
    filter_upwards [dr, ds] with y hy sy
    by_contra u
    apply e
    have d := abs_depth L (hy 2)
    rw [abs_sub_comm] at d
    exact (abs_sub_le _ (s.ann.x (y.1 2)) _).trans
      ((add_le_add d (g.support sy v hv u)).trans (by linarith only [k]))

/-! ## Mounting -/

structure Installed (s : Ray.Scene) (t : Ray.Tempo) (F : Plate.Family K) : Prop where
  stream : Plate.Stream (1000*s.width) s.paid F
  spin (v) : Price 0 v → Plate.Spin t.m (F v)
  time (v) : Price 0 v → Plate.Time t.freq (F v)
  off (v) : Price 0 v → ∀ z ∈ Plate.slit, ¬Here s z.1 → F v z = 0

variable {F : Plate.Family K}

omit L [Plate.GraftTheory] in
theorem stream (h : Ray.Small s t F) : Plate.Stream s.width s.paid F :=
  ⟨h.conic, h.hol, h.lifts, h.paid⟩

omit [Plate.GraftTheory] in
theorem extent (h : Ray.Small s t F) {v} (hv : Price 0 v)
    (hz : z ∈ Plate.slit) (k : F v z ≠ 0) : s.On z :=
  (h.support hz v hv k).trans (by linarith only [L.pos])

omit [Plate.GraftTheory] in
theorem portable (h : Ray.Small s t F) : Plate.Portable s.ann.toSpine F :=
  ⟨fun _ hv => decks L.whole (h.periodic _ hv),
    fun _ hv _ hz k => L.near _ (extent L h hv hz k)⟩

theorem paths :
    Plate.MountPaths s.ann.toSpine s.width :=
  Plate.mount_paths L.regular.toRegular

theorem installs (h : Ray.Small s t F) :
    Installed s t (Plate.mountPath s.ann.toSpine F) where
  stream := (paths L).stream (stream h) (portable L h)
  time _ hv := (chart L).mount_time ((portable L h).decks _ hv) (time (h.periodic _ hv))
  spin _ hv := (chart L).mount_spin ((portable L h).decks _ hv) (spin (h.periodic _ hv))
  off v hv w hw g := by
    by_cases k : w.1 ∈ s.ann.tube
    swap
    · exact (chart L).mount_empty _ k
    obtain ⟨q, hq, rfl⟩ := (chart L).onto k
    have sq := ((chart L).slit_iff hq).mp hw
    rw [Plate.mountPath, (chart L).mount_eq ((portable L h).decks _ hv) hq sq]
    rw [Here, level L hq] at g
    by_contra u
    exact g (extent L h hv sq u)

omit L [Plate.GraftTheory] [Request] [Design] [Forecast] in
theorem mount_zero (b : Spine K) : Plate.mount b 0 = 0 := by
  funext z
  rw [Plate.mount]
  split <;> rfl

/-! ## Execution -

Each station may use one or more homotopy steps. Throughout them, our chart
Hamiltonian only has to agree with the reference in the scene. Away from
the scene interior we won't be checking a meaningful equation of either.
-/

structure Standing (t : Ray.Tempo) (u : ℝ) (p : Plate K) : Prop where
  valid : p.Valid u
  timeS : Plate.Time t.freq p.S
  spinS : Plate.Spin t.m p.S
  timeH : Plate.Time t.freq p.H
  spinH : Plate.Spin t.m p.H

structure Budget (s : Ray.Scene) (u : ℝ) : Prop where
  pos : 0 < u
  width : 1000 * s.width ≤ u
  paid : 100 * u ≤ s.paid

structure Edit (s : Ray.Scene) (u : ℝ) (p q : Plate K) : Prop where
  pay : Plate.Paid (s.paid - 10*u) (q.S - p.S)
  fee : Plate.Paid s.fee (q.target - p.target)
  off : ∀ z ∈ Plate.slit, ¬Here s z.1 → q.S z = p.S z ∧ q.H z = p.H z

variable {u : ℝ} {D G : Plate.Family K}

section
omit L [Plate.GraftTheory] [Request] [Design] [Forecast]

theorem time_iff {ν} {f : Plate.Fn K} : Plate.Time ν f ↔
    ∀ a, Plate.Turn ν a → Plate.Like a 0 f f := by
  simp only [Plate.Time, Plate.Like, Plate.rigid, Function.comp_apply, rot0]

theorem spin_iff {m} {f : Plate.Fn K} : Plate.Spin m f ↔
    ∀ a, Plate.Turn m a → Plate.Like 0 a f f := by
  have g (z : Plate.Pt K) : Plate.shift 0 z = z := by simp [Plate.shift]
  simp only [Plate.Spin, Plate.Like, Plate.rigid, Function.comp_apply, g]

end

omit L [Plate.GraftTheory] in
theorem stands (hp : Standing t u p) (hd : Installed s t D) (hg : Installed s t G)
    (r : Plate.Precomposed u s.paid p G 0 1 (fun v => p.H + D v)) :
    Standing t u (Plate.precompose p G 0 1 (p.H + D 1)) where
  valid := r.valid
  timeS := time_iff.mpr fun _ ha =>
    r.equiv (time_iff.mp hp.timeS _ ha) (fun v hv => time_iff.mp (hg.time v hv) _ ha)
  spinS := spin_iff.mpr fun _ ha =>
    r.equiv (spin_iff.mp hp.spinS _ ha) (fun v hv => spin_iff.mp (hg.spin v hv) _ ha)
  timeH _ ha z hz := by
    change (p.H + D 1) _ = (p.H + D 1) z
    rw [Pi.add_apply, hp.timeH _ ha _ hz, hd.time 1 Price.one _ ha _ hz, Pi.add_apply]
  spinH _ ha z hz := by
    change (p.H + D 1) _ = (p.H + D 1) z
    rw [Pi.add_apply, hp.spinH _ ha _ hz, hd.spin 1 Price.one _ ha _ hz, Pi.add_apply]

omit [Plate.GraftTheory] in
theorem edits [Plate.Theory] (hp : Standing t u p)
    (hd : Installed s t D) (hg : Installed s t G)
    (r : Plate.Precomposed u s.paid p G 0 1 (fun v => p.H + D v))
    (err : ∀ v, Price 0 v → Plate.Paid s.fee (Plate.error (fun a => p.H + D a) G v)) :
    Edit s u p (Plate.precompose p G 0 1 (p.H + D 1)) where
  pay := r.change_S
  fee := r.target err
  off z hz out := by
    constructor
    · apply r.kept hz
      intro v hv
      have k := hp.valid.read.src_map.slit_mem hz
      have out' : ¬Here s (Plate.src p.S z).1 := out
      filter_upwards [depth_nhds L out', slit_nhds k] with y hy ky
      exact hg.off v hv y ky hy
    · change (p.H + D 1) z = p.H z
      rw [Pi.add_apply, hd.off _ Price.one _ hz out, add_zero]

section
variable [Plate.Theory] [Plate.PrecomposeTheory]

theorem step {H H' : Ray.Graph} (bu : Budget s u)
    (hp : Standing t u p) (h : Shows s H p) (r : Ray.Route s t H H') :
    ∃ q, Standing t u q ∧ Shows s H' q ∧ Edit s u p q := by
  obtain ⟨D,G,d,g,d0,rfl,err⟩ := r
  let I := Plate.mountPath s.ann.toSpine D
  let J := Plate.mountPath s.ann.toSpine G
  let T v := p.H + I v
  have i := installs L d
  have j := installs L g
  have w : Plate.Stream u (-u) T :=
    hp.valid.graph.stream.add (i.stream.mono bu.width (by linarith only [bu.pos, bu.paid]))
  have w0 : T 0 = p.H := by
    change p.H + Plate.mount _ (D 0) = _
    rw [d0, mount_zero, add_zero]
  have k : Plate.Precomposed u s.paid p J 0 1 T :=
    Plate.precomposed bu.pos bu.paid Price.zero Price.one hp.valid
      (j.stream.mono bu.width le_rfl) w (fun _ _ => congrFun w0 _)
  refine ⟨_, stands hp i j k, ?_, edits L hp i j k ?_⟩
  · intro z hz hsz
    change (H + D 1) z = (p.H + Plate.mount _ (D 1)) _
    rw [Pi.add_apply, h z hz hsz, Pi.add_apply,
      (chart L).mount_eq ((portable L d).decks _ Price.one) (band L hsz) hz]
  · exact (paths L).error_paid (stream d) (stream g) (portable L d) (portable L g)
      hp.valid.graph (error_condition L h g) err

theorem execute {H H' : Ray.Graph} (bu : Budget s u)
    (hp : Standing t u p) (h : Shows s H p)
    (r : Relation.ReflTransGen (Ray.Route s t) H H') :
    ∃ q, Standing t u q ∧ Shows s H' q ∧ Edit s u p q := by
  induction r with
  | refl =>
    exact ⟨p, hp, h, by rw [sub_self]; exact .zero,
      by rw [sub_self]; exact .zero, fun _ _ _ => ⟨rfl,rfl⟩⟩
  | tail _ r ih =>
    obtain ⟨q,g,h₁,e₁⟩ := ih
    obtain ⟨q',g',h₂,e₂⟩ := step L bu g h₁ r
    refine ⟨q', g', h₂, e₂.pay.sub_trans e₁.pay, e₂.fee.sub_trans e₁.fee, ?_⟩
    intro z hz out
    rw [(e₂.off z hz out).1, (e₂.off z hz out).2]
    exact e₁.off z hz out

end

/-! ## Protecting the result -/

omit L [Plate.GraftTheory] [Request] [Design] [Forecast] in
theorem loosen {g : Plate.Graft K} {w w' p a μ b}
    (h : g.OK w p a μ b) (e : w ≤ w') : g.OK w' p a μ b :=
  { h with
    regular_cover := h.regular_cover.mono e
    regular_H := h.regular_H.mono e
    regular_Y := h.regular_Y.mono e }

omit L [Plate.GraftTheory] [Request] [Design] [Forecast] in
theorem cover_decks {g : Plate.Graft K} {w p a}
    (h : g.AnnFit w p a) : Plate.Decks g.cover :=
  ⟨fun _ _ z hz => h.axial z hz _, h.loop_cover⟩

variable [Ray.Rule] [Block] {rule : Plate.Rule} {d : Plate.Date} {a : Hall K} {y : Slip}

open Ultra

/-- Raw inputs for framing the gift, and geometry clearance. -/
structure Lease (s : Ray.Scene) (t : Ray.Tempo) (rule : Plate.Rule)
    (d : Plate.Date) (a : Hall K) (y : Slip) : Prop where
  hall : s.ann = a.ann
  regular : a.ann.Regular s.bill
  reef (x) : a.ann.Quiet (a.ann.pitch x) → Plate.Reef a x
  link : a.ann.Link d.hall.ann
  q : 1 ≤ (Ray.frame s t).q
  lo : 0 ≤ (Ray.frame s t).lo
  hi : (Ray.frame s t).hi ≤ a.ann.a * a.ann.quiet / 2
  width : 1000 * s.bill ≤ y.x * c 84
  size : a.d ^ SmoothBranching.ADS.s 350 ≤ 1/2
  raw : ∃ r : Hy (Plate.Frame ℝ), (Ray.frame s t).Link r ∧
    Ev (r.Sane → Plate.Dated d.hall d.slip r ∧
      ∀ stamp, stamp.frame = r →
        Ray.Rule.lic d.hall.ann.a d.hall.ann.pdag stamp →
          rule d.site (Plate.mountStamp d.hall.ann.toSpine stamp))

theorem badge (lease : Lease s t rule d a y)
    {H} (h : Shows s H p) (g : Ray.Gift s t H) :
    ∃ b, Plate.Birth rule d a y b ∧ Plate.Marked b p.H ∧
      b.frame = Ray.frame s t ∧
      ∀ z ∈ Plate.slit, Here s z.1 → b.g.cover z ≠ 1 → Plate.AxialAt p.H z := by
  obtain ⟨r, link, raw⟩ := lease.raw
  have metaLink := lease.link
  rw [← lease.hall] at metaLink
  obtain ⟨stamp, f, eqn, sane, lic, fit, ink, mark, cover⟩ :=
    g _ _ metaLink.a metaLink.pdag r link
  let stamp' : Hy Plate.Stamp := Plate.mountStamp d.hall.ann.toSpine stamp
  have mount := Plate.mount_graft lease.regular lease.link lease.q lease.lo lease.hi
    lease.reef (lease.hall ▸ fit) ink
  rw [← lease.hall] at mount
  let b : Plate.Badge := ⟨stamp', Ray.frame s t, f.mountIn s.ann.toSpine⟩
  have legal : Ev (Plate.Dated d.hall d.slip stamp.frame ∧ rule d.site stamp') := by
    refine (raw.and ((eqn.and sane).and lic)).mono ?_
    rintro _ ⟨r',⟨e,n⟩,k⟩
    rw [← e] at r'
    exact ⟨(r' n).1, (r' n).2 _ rfl k⟩
  have birth : Plate.Birth rule d a y b := {
    dated := legal.mono fun k => k.1
    legal := legal.mono fun k => k.2
    link := {
      lo := link.lo.congr (eqn.mono fun e => congrArg _ e.symm)
      hi := link.hi.congr (eqn.mono fun e => congrArg _ e.symm)
      q := link.q.congr (eqn.mono fun e => congrArg _ e.symm)
      freq := link.freq.congr (eqn.mono fun e => congrArg _ e.symm)
      m := link.m.congr (eqn.mono fun e => congrArg _ e.symm)
    }
    ok := loosen (mount.1 _ _ lease.size) lease.width
    ink := fun _ i => mount.2 _ (lease.width.trans_lt i)
  }
  have covers {q : Ray.Point} (hq : q ∈ Plate.slit) (hq' : s.On q) :
      b.g.cover (Plate.qchart s.ann.toSpine q) = f.cover q :=
    (chart L).mount_eq (cover_decks fit) (band L hq') hq
  refine ⟨b,birth,?_,rfl,?_⟩
  · intro w hw
    by_cases k : b.g.ZeroAt w
    · rw [k.1, k.2.1, zero_mul]
    have inside := (birth.ok.support _ hw k).1
    have here : Here s w.1 := by
      have x := L.pos
      have cq := lease.q
      rw [Here, lease.hall, abs_le, ← Hall.level]
      change (Ray.frame s t).Inside _ at inside
      obtain ⟨lo, hi⟩ := inside
      unfold Ray.frame at cq lo hi
      dsimp only at cq lo hi
      have i := inv_nonneg.mpr (zero_le_one.trans cq)
      constructor <;> linarith only [x, i, lo, hi]
    obtain ⟨q, hq, hq', rfl⟩ := normalize L hw here
    rw [covers hq hq', ← h q hq hq', ← mark q hq' hq]
    exact (chart L).mount_eq ⟨fit.longitude_H, fit.loop_H⟩ (band L hq') hq
  · intro z hz here condition θ
    obtain ⟨q, hq, hq', rfl⟩ := normalize L hz here
    rw [covers hq hq'] at condition
    rw [← h q hq hq', ← (chart L).rot_eq (band L hq'),
      ← h (Plate.Graft.slide 1 θ q) hq (on_longitude θ hq'), ← longitude]
    by_contra k
    exact condition (cover q hq' hq ⟨θ,k⟩)

end Mount

/-! ## Forge

We can install a stamp when the scene is on an eligible plot.
Eligibility is very permissive between price scales used for
A-annulus junction and later emission.
-/

open Ultra D T.Glide

structure Plot (r : Purse) (s : Ray.Scene) : Prop where
  menu : s.m = r.y.page
  weight : s.weight = r.y.f
  ann : s.ann = r.h.ann
  center : 0 < s.center
  price : Price (s.fy ((s.v 233)⁻¹)) s.center
  low : Low (s.fy ((s.v 229)⁻¹)) s.center

def tempo (r : Purse) : Ray.Tempo := ⟨r.y.time.merged, r.h.mz⟩

abbrev brass (r : Purse) : ℝ := r.z.x * (r.y.page.v 241.8 : ℝ)⁻¹

variable [Block] [Ray.Rule]

structure Forge (r : Purse) (rule : Plate.Rule) (d : Plate.Date) : Prop where
  stride : r.y.f = r.z.x
  next : Menu.Next r.y.page r.z.page
  regular : r.h.ann.Regular (brass r)
  mz_pos : 0 < r.h.mz
  mz : Price (r.z.x * -(r.y.page.v 231 : ℝ)⁻¹) r.h.mz
  mz_int : IntK r.h.mz
  merged_pos : 0 < r.y.time.merged
  merged : Price 0 r.y.time.merged
  reef (x) : r.h.ann.Quiet (r.h.ann.pitch x) → Plate.Reef r.h x
  size : r.h.d ^ s 350 ≤ 1/2
  main : r.h.lane = .main → 0 < r.h.d ^ s 640 ∧
    Low (r.z.x * (r.y.page.v 234 : ℝ)⁻¹) (r.h.d ^ s 640)
  X_pos : 0 < r.z.X
  X : ExactPrice (-r.z.x) r.z.X
  diam : 0 < r.z.dial.Ldiam
  hall : r.h.ann.Link d.hall.ann
  read_d : Reads r.h.d d.hall.d
  read_lane : Ev (d.hall.lane = r.h.lane)
  read_mz : Reads r.h.mz d.hall.mz
  read_X : Reads r.z.X d.slip.X
  roll : ∃ ν : Hy ℝ, Reads r.y.time.merged ν ∧ Ev (∃ z : ℤ, ν / d.slip.time.inherited = z)
  mint : Ev (∀ u, u.frame.Sane → 0 ≤ u.frame.lo →
    u.frame.hi ≤ d.hall.ann.a * d.hall.ann.quiet/2 →
    Ray.Rule.lic d.hall.ann.a d.hall.ann.pdag u →
    rule d.site (Plate.mountStamp d.hall.ann.toSpine u))

namespace Forge

variable {r : Purse} {rule : Plate.Rule} {d : Plate.Date} {s : Ray.Scene}
variable (f : Forge r rule d) (p : Plot r s)
include f p

theorem weight : s.weight = r.z.x := p.weight.trans f.stride

theorem bass : brass r = s.geo := by
  rw [brass, Ray.Scene.geo, Params.fy, Params.v, f.weight p, p.menu]

theorem tempo_valid : (tempo r).Valid s.toParams where
  freq_pos := f.merged_pos
  freq_price := f.merged
  m_pos := f.mz_pos
  m_price := by
    rw [Params.fy, Params.b', Params.v, f.weight p, p.menu]; exact f.mz
  m_int := f.mz_int

theorem geo : s.ann.Regular s.geo := by
  rw [p.ann, ← f.bass p]; exact f.regular

omit [Request] [Design] [Forecast] [Block] [Ray.Rule] f p in
theorem beat {a b : K} (g : 0 < b) {i} (lo : Low i b) (h : High i a) : a < b :=
  (le_abs_self _).trans_lt ((h.abs_lt lo).trans_eq (abs_of_pos g))

theorem room : 8 * s.center < s.ann.a * s.ann.quiet := by
  apply beat (mul_pos (f.geo p).a.pos (f.geo p).quiet.pos) (i := s.geo + s.geo)
  · apply Low.mul
    · ezprice [(f.geo p).a.pos, (f.geo p).a.inv]
    · ezprice [(f.geo p).quiet.pos, (f.geo p).quiet.inv]
  · exact ((Price.ofNat 8).mul p.price).high (by eprice [s.weight_pos])

theorem quiet {u} (h : |s.ann.x u| ≤ 4 * s.center) : s.ann.Quiet u := by
  have d := (f.geo p).a.pos
  rw [Ann.x, abs_mul, abs_of_pos d] at h
  apply lt_of_le_of_lt (abs_sub_le _ s.ann.pdag _)
  apply lt_of_mul_lt_mul_left _ d.le
  rw [mul_add]
  have k := mul_le_mul_of_nonneg_left (f.geo p).pdag d.le
  linarith only [k, h, p.center, f.room p]

theorem lot : Lot s (tempo r) where
  regular := (f.geo p).mono (by eprice [s.weight_pos])
  pos := p.center
  near u h := by
    apply (f.geo p).quiet_near
    apply f.quiet p
    rw [abs_le] at h ⊢
    constructor <;> linarith only [h, p.center]
  whole := f.mz_int

/-! ### The year's frame -/

local notation "F" => Ray.frame s (tempo r)

theorem floor : Plate.floorLevel r.z.X < (F).lo := by
  have h : 2 * Plate.floorLevel r.z.X < s.center := by
    apply beat p.center p.low
    unfold Plate.floorLevel Plate.hem
    rw [Params.fy, f.weight p]
    ezprice [f.X, r.z.pos]
  change _ < s.center * (1 - 0.002)
  linarith only [h,p.center]

theorem top (lane : r.h.lane = .main) : (F).hi < r.h.d ^ SmoothBranching.ADS.s 640 := by
  have h : 2 * s.center < r.h.d ^ SmoothBranching.ADS.s 640 := by
    apply beat (f.main lane).1 (f.main lane).2
    rw [← f.weight p, ← p.menu]
    exact ((Price.ofNat 2).mul p.price).high (by eprice [s.weight_pos])
  change s.center * (1 + 0.002) < _
  linarith only [h,p.center]

theorem q_high : (F).q < r.z.X ^ c 80 := by
  apply beat (pow_pos f.X_pos _) (f.X.pow _).low
  exact (ExactPrice.mon _).price.high (by rw [← f.weight p]; eprice [s.weight_pos])

theorem fence : (F).hi < r.h.ann.a * r.h.ann.quiet/2 := by
  rw [← p.ann]
  change s.center * (1+0.002) < _
  linarith only [p.center, f.room p]

theorem lease : Mount.Lease s (tempo r) rule d r.h r.z where
  hall := p.ann
  regular := f.regular.mono (by rw [f.bass p]; eprice [s.weight_pos])
  reef := f.reef
  link := f.hall
  q := le_of_lt (beat (mon_pos _) (ExactPrice.mon _).low <|
    Price.one.high (by eprice [s.weight_pos]))
  lo := mul_nonneg p.center.le (by norm_num)
  hi := (f.fence p).le
  width := by rw [← f.weight p]; eprice [s.weight_pos]
  size := f.size
  raw := by
    obtain ⟨ν,freq,g⟩ := f.roll
    let fr : Hy (Plate.Frame ℝ) := ⟨rep (F).lo, rep (F).hi, rep (F).q, ν, d.hall.mz⟩
    have link : (F).Link fr := ⟨.rep _, .rep _, .rep _, freq, f.read_mz⟩
    refine ⟨_,link,?_⟩
    have rf : Reads (Plate.floorLevel r.z.X) (Plate.floorLevel d.slip.X) :=
      ((Reads.ofNat _).pow _).mul ((f.read_X.pow _).inv (pow_ne_zero _ f.X_pos.ne'))
    have h : Ev (d.hall.lane = .main → fr.hi < d.hall.d ^ SmoothBranching.ADS.s 640) := by
      by_cases e : r.h.lane = .main
      · exact (link.hi.ev_lt (f.read_d.pow _) (f.top p e)).mono fun k _ => k
      · exact f.read_lane.mono fun k l => (e (k.symm.trans l)).elim
    have area := (link.lo.ev_pos (mul_pos p.center (by norm_num))).and <|
      link.hi.ev_lt (((f.hall.a).mul f.hall.quiet).div (Reads.ofNat _) (by norm_num))
        (f.fence p)
    refine Ev.mono ((area.and f.mint).and (g.and ((freq.ev_pos f.merged_pos).and
      ((rf.ev_lt link.lo (f.floor p)).and (h.and
        (link.q.ev_lt (f.read_X.pow _) (f.q_high p))))))) ?_
    rintro _ ⟨⟨⟨lo,hi⟩,m⟩,k,a,b,e,j⟩ sane
    exact ⟨⟨sane,b.le,fun l => (e l).le,j.le,a,k,rfl⟩,
      fun u eq => m u (eq.symm ▸ sane) (eq.symm ▸ lo.le) (eq.symm ▸ hi.le)⟩

variable [Plate.GraftTheory] {b : Plate K} {φ : K} {l u : ℝ} {w : Wind r.active}

theorem stamp {H} (h : Shows s H b) (g : Ray.Gift s (tempo r) H) :
    ∃ v, Plate.Birth rule d r.h r.z v ∧ Plate.Marked v b.H ∧
      v.frame = F ∧
      ∀ z ∈ Plate.slit, Here s z.1 → v.g.cover z ≠ 1 → Plate.AxialAt b.H z :=
  Mount.badge (f.lot p) (f.lease p) h g

theorem conic (h : Plate.Conic b.H) : Plate.Conic (draw s b) :=
  Mount.conic (f.lot p) h

theorem periodic (hp : r.Keel l u b) : (tempo r).Periodic (draw s b) :=
  Mount.periodic (f.lot p) hp.timeH hp.spinH

section
omit [Plate.GraftTheory]

omit p in
theorem cap (l₁ : l ≤ 1) (x) : r.tier l x ≤ r.z.x * r.y.page.v 241 := calc
  _ ≤ r.tier 1 x := r.tier_mono l₁ _
  _ ≤ (8+2*1) * (r.z.x * r.z.page.ratio * r.z.page.v 234.5 * (10^32)^31 * 10^15) :=
    r.tier_le zero_le_one le_rfl _
  _ ≤ r.z.x * r.z.page.v 240.5 := by eprice [r.z.pos]
  _ ≤ r.z.x * r.y.page.v 241 :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr <|
      (f.next.small _).trans <| by eprice []) r.z.pos.le

theorem covers (l₂ : l ≤ 0.5) (x) : r.tier l x ≤ s.fee := by
  refine (f.cap (l₂.trans (by norm_num)) x).trans ?_
  rw [← p.menu, ← f.weight p]
  eprice [s.weight_pos]

theorem buffer (l₂ : l ≤ 0.5) (w₂ : u ≤ r.width 78) :
    r.stipend l ≤ s.paid - 10*u := calc
  _ ≤ r.stipend 0.5 := r.stipend_mono l₂
  _ ≤ s.paid - 10*r.width 78 := by
    rw [Purse.stipend, Purse.width, ← f.weight p, ← p.menu]
    eprice [s.weight_pos]
  _ ≤ _ := by gcongr

theorem budget (w₁ : r.width 75 ≤ u) (w₂ : u ≤ r.width 78) :
    Mount.Budget s u where
  pos := lt_of_lt_of_le (by eprice [r.z.pos]) w₁
  width := le_trans (by rw [Purse.width, ← f.weight p]; eprice [s.weight_pos]) w₁
  paid := (mul_le_mul_of_nonneg_left w₂ (by norm_num)).trans (by
    rw [Purse.width, ← f.weight p]; eprice [s.weight_pos])

theorem lee {q} (hp : r.Lee φ l u w b)
    (hq : Mount.Standing (tempo r) u q) (k : Mount.Edit s u b q)
    (w₂ : u ≤ r.width 78) (l₂ : l ≤ 0.5) : r.Lee φ l u w q where
  valid := hq.valid
  timeS := hq.timeS
  spinS := hq.spinS
  timeH := hq.timeH
  spinH := hq.spinH
  small z hz e := by
    rw [← sub_add_cancel (q.S z) (b.S z)]
    exact ((k.pay z hz).mono (f.buffer p l₂ w₂)).add (hp.small z hz e)
  pays x hx ξ unit cone :=
    ((k.fee _ (Purse.band unit x)).mono (f.covers p l₂ x)).sub_trans
      (hp.pays x hx ξ unit cone)

end

variable [Plate.Theory] [Plate.PrecomposeTheory]

theorem path {H H'}
    (hp : r.Lee φ l u w b) (h : Shows s H b)
    (g : Relation.ReflTransGen (Ray.Route s (tempo r)) H H')
    (w₁ : r.width 75 ≤ u) (w₂ : u ≤ r.width 78) (l₂ : l ≤ 0.5) :
    ∃ q, r.Lee φ l u w q ∧ Shows s H' q ∧ Mount.Edit s u b q := by
  obtain ⟨q,hq,h',edit⟩ := Mount.execute (f.lot p) (f.budget p w₁ w₂)
    ⟨hp.valid,hp.timeS,hp.spinS,hp.timeH,hp.spinH⟩ h g
  exact ⟨q, f.lee p hp hq edit w₂ l₂,h',edit⟩

omit [Plate.GraftTheory] [Plate.Theory] [Plate.PrecomposeTheory] in
theorem outside {z : Plate.Pt K} (out : ¬Here s z.1) (θ : K) :
    ¬Here s (Plate.rot θ z).1 := by
  rwa [Plate.rot, Here, Ann.level, (f.geo p).pitch_rot]

theorem install {lo hi : K} {H}
    (hp : r.Lee φ l u w b)
    (g₁ : lo < 0.99 * s.center) (g₂ : 1.01 * s.center < hi)
    (calm : r.Calm lo b)
    (axis : ∀ z ∈ Plate.slit, z.1 ∈ r.box hi → ¬Here s z.1 → Plate.AxialAt b.H z)
    (h : Shows s H b)
    (gift : ∃ H', Relation.ReflTransGen (Ray.Route s (tempo r)) H H' ∧ Ray.Gift s (tempo r) H')
    (w₁ : r.width 75 ≤ u) (w₂ : u ≤ r.width 78) (l₂ : l ≤ 0.5) :
    ∃ q, r.Lee φ l u w q ∧ r.Dent rule d hi lo b q ∧ r.Calm lo q := by
  obtain ⟨_,k,g⟩ := gift
  obtain ⟨q,hq,h',e⟩ := f.path p hp h k w₁ w₂ l₂
  obtain ⟨v,birth,m,fr,cover⟩ := f.stamp p h' g
  have area {x} (hx : Here s x) : x ∈ r.box hi ∧ lo < r.h.level x := by
    rw [Here,p.ann,← Hall.level,abs_le] at hx
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [g₁,g₂,p.center,hx,f.diam]
  refine ⟨q,hq,⟨?_,v,birth,m,?_,?_,?_⟩,?_⟩
  · intro z hz out
    have eq := e.off z hz (fun i => out (area i).1)
    exact ⟨eq.1.symm,eq.2.symm⟩
  · rw [fr]; change lo < _ * (1 - 0.002)
    linarith only [g₁,p.center]
  · rw [fr]; change _ * (1 + 0.002) < hi
    linarith only [g₂,p.center]
  · intro z hz hx gap
    by_cases i : Here s z.1
    · exact cover z hz i gap
    intro θ
    have ht := Purse.rot_slit hz θ
    rw [(e.off z hz i).2,(e.off _ ht (f.outside p i _)).2,axis z hz hx i θ]
  · intro z hz hx
    have n : ¬Here s z.1 := fun i => (area i).2.not_ge ((le_abs_self _).trans hx)
    rw [(e.off z hz n).1]
    exact calm z hz hx

end Forge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye
