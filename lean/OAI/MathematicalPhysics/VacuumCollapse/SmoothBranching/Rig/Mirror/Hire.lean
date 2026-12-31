module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror.Allegro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNBearing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMSafetyFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Build.WindAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Adapter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorDilation

/-!
# Through the weak placement

* Studio: preparing the challenge.
* Assembly: using the challenge and proving `TransitionAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions Ultra.Extensions
open scoped Ultra.UPar

/-!
# Weak stage: calibration studio and choice of directions

After the strong placement (Xl, Ni; also Ag), we have a base success,
with two reserved grids (old and extended). Set up its tunable disk
as a new placement background. A client then chooses interest points
(emitter vertices). We will accommodate placement requests even with
the vertices wiggling and the background varying in the disk. Here:

* The studio, including a new mask for the extended grid.
* An aperture choice at each interest vertex. These launches will
  avoid all other interest vertices and dirt. The filled-hole
  geometry is appropriate here.
* A pair of focus flashes through a red event (Ap).
* `offer`: offer macroscopic margins (including for the wiggle)
  and beam centers to the client. These guarantee the full geometry
  tests for weak placement, before the client has to set profiles.
  In particular the clearances: normalize at an emitter; a flight
  encounter near dirt or another emitter would happen at negative
  time comparable to the normalization scale, by shortness of
  cavity returns. At the limit, sight and strong convergence
  identify the ray, excluding either type of encounter.
-/

section

open Cal Cyl _root_.Set _root_.Filter Geometry Ultra
open scoped Matrix.Norms.Elementwise Topology FastInstances FastInstances.Elementwise

/-! ## Studio -/

structure Shelf where
  p : Pad
  Z : Set (V 4)
  Y : Set (V 4)
  μ : V 4 → ℝ
  D : Pin.Device

namespace Desk

variable [SiteCore] {m : Brief} (d : Desk m) (a : Shelf) (I : ℕ)

structure Studio : Prop extends d.Base where
  valid : m.Valid
  high : High m I
  stage_eq : d.stage = a.p.stage a.Y
  wing_eq : d.wing = a.p.wing a.Z a.Y
  ready : a.p.Ready m d.s.shell a.Z a.Y d.s.program
  mask : a.p.Mask d.s.p a.Y a.μ
  period_eq : ∀ u, (d.bg u).p = d.s.p
  move : ∀ u, d.bg u = d.s.shell.move (d.bg u).g
  dwells : ∀ u ∈ d.disk, Dwells m.φ 0.200 (d.bg u)
  read : ∀ u ∈ d.disk, m.φ.pinned = true → a.D.read (d.bg u).e d.s.P = u.1
  sound : ∀ u ∈ d.disk, Sound m.φ d.s.p a.D (d.bg u).g
  guard : ∀ u ∈ d.disk, a.p.a.Guard m.φ (d.bg u)
  high_tracks : Tracks I d.disk (Shell.g ∘ d.bg)
  high_tracks_f : Tracks I d.disk (Shell.f ∘ d.bg)

namespace Studio

variable {d a I} (h : d.Studio a I) {u : m.Zone}
include h

lemma good : a.p.Good m.φ := h.ready.good

lemma disk : d.disk ∈ 𝓝 (0 : m.Zone) :=
  Metric.closedBall_mem_nhds _ h.radius

lemma center : (0 : m.Zone) ∈ d.disk := mem_of_mem_nhds h.disk

lemma seed : Header m.φ 0.200 d.s.shell :=
  h.zero ▸ h.header 0 h.center

lemma strict : Buried (d.bg u) a.Z (a.p.pit / 16) := by
  rw [h.move u]
  exact h.ready.tight.move _

lemma cover (hu : u ∈ d.disk) : a.p.Cover m.φ (d.bg u) a.Z :=
  ⟨h.good, ⟨_, h.header u hu⟩, h.guard u hu, (h.period_eq u).symm ▸ h.ready.grid,
    h.good.buried_loose h.strict⟩

lemma safe_stage : d.stage ⊆ a.p.stage a.Z := by
  rw [h.stage_eq]
  intro z hz
  refine ⟨hz.1, Armor.notMem_tent.mpr ?_⟩
  exact fun y hy => Armor.notMem_tent.mp hz.2 _ (h.ready.sub hy)

lemma safe_wing : d.wing ⊆ a.p.stage a.Z := by
  rw [h.wing_eq]
  exact inter_subset_left

lemma strong (hu : u ∈ d.disk) :
    StrongShell m.φ (𝓝[d.disk] u) d.bg (d.bg u) :=
  ⟨.of_forall fun y => (h.period_eq y).trans (h.period_eq u).symm,
    eventually_mem_nhdsWithin.mono fun _ hy => (h.header _ hy).coated,
    h.high_tracks.of_le h.high.base u hu,
    h.high_tracks_f.of_le h.high.base u hu⟩

lemma strong_zero : StrongShell m.φ (𝓝 0) d.bg d.s.shell := by
  simpa only [nhdsWithin_eq_nhds.mpr h.disk, h.zero] using h.strong h.center

lemma pref (hu : u ∈ d.disk) {ε : ℝ} (he : 0 < ε) :
    Pref m.φ d.s.p (u.1 / ε) (d.bg u).g :=
  ⟨fun hx => (h.sound u hu).minus fun b => show a.D.read (d.bg u).e d.s.P < 0 by
     rw [h.read u hu b, (div_eq_iff he.ne').mp hx, neg_one_mul]
     exact neg_neg_of_pos he,
   fun hx => (h.sound u hu).plus fun b => show 0 < a.D.read (d.bg u).e d.s.P by
     rwa [h.read u hu b, (div_eq_iff he.ne').mp hx, one_mul]⟩

end Studio

/-! ## Base motion -/

section

variable {s : Site} {h : ℕ}

omit [SiteCore] in
lemma lines :
    let j := m.job .base s.p
    ∀ {D : Dials} {x : Dials.X j} {a : Dials.A j},
    Armed m.φ 0.200 h j s D x a →
    ∃ (g : m.Zone → Probe.Cell s.p h) (z : m.Zone → (Hb.Knob → ℝ)),
      (g 0).val = s.g ∧
      D.kit.Mounted j Weak.tube s.i (z 0) s.program ∧
      ∀ᶠ u in 𝓝 0, ContinuousAt g u ∧ ContinuousAt z u ∧
        Render.Reg (cut 0.200) s.p (g u).val ∧
        (m.φ.pinned = true → D.pin.read (ge (g u).val) s.P = u.1) ∧
        (∀ i : m.c.nodes, D.kit.detune j (gi (g u).val) i = u.2.1 i) ∧
        (∀ i : j.rows,
          D.kit.eval j (gi (g u).val) (z u) 0 0 i = u.2.2 i) := by
  intro j D x a ha
  obtain ⟨w, hw, hw', hc, ht⟩ := ha.disc
  let f : m.Zone → Dials.Y j := fun u => (fun _ => u.1, u.2.1, u.2.2, 0)
  have hf : Continuous f := .prodMk (continuous_pi fun _ => continuous_fst)
    (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_const))
  refine ⟨fun u => (w (f u)).1, fun u => Dials.inputs j x (w (f u)).2,
    hw, ?_, ?_⟩
  · change D.kit.Mounted _ _ _ (Dials.inputs j x (w 0).2) _
    rw [hw']
    exact ha.mounted.kit
  have hz : Tendsto f (𝓝 0) (𝓝 0) := hf.continuousAt
  filter_upwards [hz.eventually ht, hz.eventually (hc.eventually (by decide))]
    with u ⟨he, hr⟩ hc
  have hu := hc.continuousAt.comp hf.continuousAt
  have h0 := congrArg Prod.fst he
  have h1 := congrArg (fun y => y.2.1) he
  have h2 := congrArg (fun y => y.2.2.1) he
  obtain ⟨z₀, z₁, z₂⟩ := ha.mounted.zero
  simp only [Prod.fst_add, Prod.snd_add, z₀, z₁, z₂, zero_add] at h0 h1 h2
  exact ⟨hu.fst, continuousAt_pi.mpr fun k =>
    (Dials.contDiff_inputs j 0 k).continuous.continuousAt.comp
      (continuousAt_const.prodMk hu.snd),
    hr, fun b => congrFun h0 ⟨(), b⟩, congrFun h1, congrFun h2⟩

end

theorem studio [SiteBridge] [AccessAPI] [Pin.SignAPI] [Armor.API]
    {I h} (hm : m.Valid) (high : High m I) (hi : I ≤ h) (room : Room m h I) :
    ∃ (d : Desk m) (a : Shelf), d.Studio a I := by
  obtain ⟨s, hs, hf, p, Z, Y, hp⟩ := room
  obtain ⟨μ, mask⟩ := hp.good.mask hp.new
  have hg := hs.disk.isCd
  obtain ⟨D, _, _, ha⟩ := hs.disk
  obtain ⟨g, z, g₀, mount, hline⟩ := lines ha
  let b := fun u => s.shell.move (g u).val
  have zero : b 0 = s.shell := by rw [show b 0 = s.shell.move s.g by rw [← g₀], Shell.move_self]
  have hj := high.base.trans hi
  have hd := hs.heart.dwells
  have strong : StrongShell m.φ (𝓝 0) b s.shell := by
    refine hd.header.coated.strong_move (.of_forall fun u => (g u).echo)
      (.of_forall fun u => (g u).isCd.of_le (Nat.cast_le.mpr hj)) ?_
    have ht := Cyc.tends hline.self_of_nhds.1
    rw [g₀] at ht
    exact fun x hx => (ht x hx).of_le (Nat.cast_le.mpr hj)
  have dw : ∀ᶠ u in 𝓝 0, Dwells m.φ 0.200 (b u) := by
    filter_upwards [hd.strong strong, hline] with u he hu
    exact he hu.2.2.1.vac
  have center : Center m.φ s.p D.pin s.g _ := ⟨ha.tangent, ha.mounted.pin⟩
  have sound := center.sound hs.heart (g := fun u => (b u).g) (dw.mono fun _ h => h.output)
    (fun x hx => (strong.tends x hx).of_le (Nat.cast_le.mpr (U_le_j _)))
  have guard := hp.good.armor.strong hp.guard hd.header strong
  obtain ⟨r, hr, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((dw.and (guard.and sound)).and hline)
  let d : Desk m := ⟨s, D.kit, b, z, r, p.stage Y, p.wing Z Y⟩
  let a : Shelf := ⟨p, Z, Y, μ, D.pin⟩
  have tracks : Tracks h d.disk (Shell.g ∘ d.bg) :=
    fun _ hu => Cyc.tends (near hu).2.1.continuousWithinAt
  have fake : Tracks I d.disk (Shell.f ∘ d.bg) := by
    intro u hu x hx
    have hb := hg.of_le (Nat.cast_le.mpr hi)
    change TendsCAt _ _ (fun y => s.f + ((b y).g - s.g)) (s.f + ((b u).g - s.g)) x
    exact (hf.contDiffAt hx).tendsCAt.add
      ((tracks.of_le hi _ hu x hx).sub (hb.contDiffAt hx).tendsCAt)
  have measurements {u} (hu : u ∈ d.disk) := (near hu).2.2.2.2
  have old := hp.toCover
  have new := old.mono hp.sub hp.new
  have base : d.Base :=
    { marked := hs.assets.marked
      stage := ⟨new.periodic_stage, new.isOpen_stage,
        fun _ hz => hz.1.trans hp.good.narrow⟩
      wing := ⟨old.periodic_wing hp.new, old.isOpen_wing,
        fun _ hz => hz.1.1.trans hp.good.narrow⟩
      disjoint := hp.good.wing_disjoint
      spare := hp.spare
      hinges := hp.hinges
      works := ⟨_, ha.works⟩
      mounted := mount
      radius := hr
      zero := zero
      period := fun _ _ => rfl
      header := fun _ hu => (near hu).1.1.header
      tracks := tracks.of_le (high.covers.trans hi)
      tracks_f := fake.of_le high.covers
      cont := fun _ hu => (near hu).2.2.1.continuousWithinAt
      detune := fun _ hu => (measurements hu).2.1
      rows := fun _ hu => (measurements hu).2.2 }
  exact ⟨d, a, base, hm, high, rfl, rfl, hp, mask, fun _ => rfl, fun _ => rfl,
    fun _ hu => (near hu).1.1, fun _ hu => (measurements hu).1,
    fun _ hu => (near hu).1.2.2, fun _ hu => (near hu).1.2.1,
    tracks.of_le hi, fake⟩

/-! ## Aperture -/

omit [SiteCore] in
lemma unit_dir {p : V 3} (hp : rad p = 1) : dir p = p := by simp [dir, hp]

open MeasureTheory in
omit [SiteCore] in
lemma dodge {p : V 3} (hp : rad p = 1) {S : Set (V 3)} (hc : S.Countable) :
    ∃ᶠ q in 𝓝 p, rad q = 1 ∧ q ∉ S := by
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by by_contra! h; exact hn (funext h)
  obtain ⟨j, hj⟩ := exists_ne i
  let f (t : ℝ) := p + t • Pi.single j (1 : ℝ)
  have hi' (t) : f t i = p i := by simp [f, hj.symm]
  have hne (t) : f t ≠ 0 := fun he => hi (by rw [← hi' t, he]; rfl)
  have ht : Tendsto f (𝓝 0) (𝓝 p) := by
    simpa [ContinuousAt, f] using (show Continuous f by unfold f; fun_prop).continuousAt (x := 0)
  have hd := (contDiffAt_dir (k := 0) hn).continuousAt.tendsto.comp ht
  rw [unit_dir hp] at hd
  have inj : Function.Injective (dir ∘ f) := by
    intro t u h
    have e := congrFun h i
    simp only [Function.comp_apply, dir, Pi.smul_apply, smul_eq_mul, hi'] at e
    have e' := inv_injective (mul_right_cancel₀ hi e)
    have ht : f t = f u := by
      change dir (f t) = dir (f u) at h
      rw [← rad_smul_dir (f t), h, e', rad_smul_dir]
    simpa [f] using congrFun ht j
  intro h
  have he : (dir ∘ f) ⁻¹' S ∈ 𝓝 (0 : ℝ) := by
    filter_upwards [hd.eventually h] with t ht
    exact not_not.mp fun he => ht ⟨rad_dir (hne t), he⟩
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp he
  exact (ho.measure_pos volume ⟨_, h0⟩).ne' (((hc.preimage inj).mono hU).measure_zero volume)

/-- Cart position at echo index `k` (positive expands). -/
def echo (c : Cart) (j : ℕ) (k : ℤ) : V 4 :=
  (c.v j).x + tx (-(k * d.s.P)) 0

/-- Beam center and launch momentum direction. -/
structure Choice (c : Cart) (i : ℕ) (n p : V 3) : Prop where
  unit : rad n = 1
  aperture : IsRound (d.s.i (c.v i).x) ((c.v i).E.col 0) 0.0001 → n 0 < 0
  dir : SmoothBranching.dir (sp ((c.v i).k n)) = p
  sight : Sight m.φ d.s.shell (c.v i).x p
  clear : ∀ j ∈ c.slots, ∀ k : ℤ, (i, 0) ≠ (j, k) →
    ¬FakeX 0.200 d.s.shell (c.v i).x p (ofI (d.echo c j k))

section

variable {d a I} (h : d.Studio a I) {c : Cart} (hc : d.Valid c)
include h hc

lemma Studio.slot {i} (hi : i ∈ c.slots) :
    (c.v i).x ∈ a.p.stage a.Z := by
  by_cases ht : i ∈ c.tiny
  · exact h.safe_stage (hc.stage i ht)
  · exact h.safe_wing (hc.wing i (Finset.mem_sdiff.mpr ⟨hi, ht⟩))

lemma different {i j} {k : ℤ} (hi : i ∈ c.slots) (hj : j ∈ c.slots)
    (hne : (i, 0) ≠ (j, k)) : ofI (d.echo c j k) ≠ ofI (c.v i).x := by
  intro he
  have e := congrArg toI he.symm
  rw [toI_ofI, toI_ofI, echo] at e
  obtain rfl : i = j := hc.apart _ hi _ hj (-k) (by simpa using e)
  have hk := congrFun e 0
  rw [Pi.add_apply, tx_zero, left_eq_add, neg_eq_zero, mul_eq_zero] at hk
  have : k = 0 := by exact_mod_cast hk.resolve_right h.seed.P_pos.ne'
  exact hne (by rw [this])

lemma Studio.choose [BeamAPI] {i} (hi : i ∈ c.slots) : ∃ n p, d.Choice c i n p := by
  let bad (x : V 4) := {p | rad p = 1 ∧ Sight m.φ d.s.shell (c.v i).x p ∧
    x ≠ ofI (c.v i).x ∧ FakeX 0.200 d.s.shell (c.v i).x p x}
  have B := h.seed.beams
  have hb (x) : (bad x).Subsingleton := by
    rintro p ⟨hp, hs, -, hh⟩ q ⟨hq, hs', hn, hh'⟩
    have v := B.visionX hs'
    rw [← unit_dir hp, ← unit_dir hq]
    exact v.unique (v.fake.mpr hh') hn hs ((B.visionX hs).fake.mpr hh)
  have hb' : (⋃ j, ⋃ k, bad (ofI (d.echo c j k))).Countable :=
    countable_iUnion fun _ => countable_iUnion fun _ => (hb _).countable
  have seat := hc.seat _ hi
  let v := dir (sp ((c.v i).k axis))
  have hv : rad (-v) = 1 := by rw [rad_neg]; exact rad_dir (seat.sp_k_ne rad_axis)
  obtain ⟨q, hq, hq', hs⟩ := h.ready.toCover.sight (h.slot hc hi) hv
  have gap : rad (v + q) < 0.1 := by
    rw [add_comm, ← sub_neg_eq_add]
    exact hq'.trans (by norm_num)
  have near := (continuous_rad.comp (continuous_const (y := v) |>.add continuous_id))
    |>.continuousAt (x := q) |>.eventually (ge_mem_nhds gap)
  have sees := (continuousAt_const.prodMk continuousAt_id).eventually (B.sight_nhds hs)
  obtain ⟨p, ⟨hp, clear⟩, ng, sight⟩ := ((dodge hq hb').and_eventually (near.and sees)).exists
  have s := sight hs.tube
  refine ⟨_, p, seat.rad_view s.ne, fun hr =>
    (seat.aperture hr hp ng).trans (by norm_num),
    (seat.dir_sp_k_view s.ne).trans (unit_dir hp), s, fun j hj k hn hf => ?_⟩
  exact clear (mem_iUnion₂.mpr ⟨j, k, hp, s, different h hc hi hj hn, hf⟩)
end

/-! ## Focus -/

structure Torch (m : Brief) where
  red : m.Zone → Vertex
  one : Flash
  two : Flash

/-- Frame at one red event. -/
structure Held (s : Shell) (v : Vertex) : Prop where
  seat : Seat (met s.g) v
  center : v.x = ofI (s.redPoint 0)

/-- Continuity and alignment at the specified background. -/
structure Torch.Here (t : Torch m) (u : m.Zone) : Prop where
  cont : ContinuousAt t.red u
  held : Held (d.bg u) (t.red u)

/-- Flashes available while the background and slots move. -/
structure Fire (c : Cart) (t : Torch m) : Prop where
  radiant : Build.Radiant t.one t.two
  here : ∀ᶠ u in 𝓝 0, t.Here d u
  focus : ∃ B₀ > 1, ∀ᶠ u in 𝓝 0, ∀ B ≥ B₀, ∀ k : Kit,
    k.g = (d.bg u).g → k.period = d.s.p →
    k.mid ∈ Icc (cut 0.182) (cut 0.200) →
    k.slots = c.slots →
    (∀ j ∈ c.slots, dist (k.v j).x (ofI (c.v j).x) ≤ B₀⁻¹) →
    k.red = t.red u → k.FocusGood m.θ.S B t.one ∧ k.FocusGood m.θ.S B t.two

omit [SiteCore] in
lemma Held.mem {s : Shell} {v : Vertex} (h : Held s v) : v.x ∈ X := by
  rw [h.center]
  exact ofI_ne _

lemma Held.inset [HeaderFace] {s : Shell} {v : Vertex} (h : Held s v)
    {φ : Farm} {r} (hs : Header φ r s) : Inset 0.117 v.x := by
  rw [h.center]
  refine .of ?_
  rw [height, Shell.redPoint, sp_tx, Shell.red, hs.setting.valid.rad_phase]
  exact (hs.front.band _ _).2.le.trans (by norm_num)

section

variable {g : Bichar.Met} {v : Vertex}

omit [SiteCore] in
lemma bearing {ι : Type} {l : Filter ι} {w : ι → Vertex} {n : ι → V 3} {n₀}
    (s : Seat g v) (hn : rad n₀ = 1)
    (h : Tendsto w l (𝓝 v)) (ht : Tendsto n l (𝓝 n₀)) :
    Tendsto (fun i => dir (sp ((w i).k (n i)))) l (𝓝 (dir (sp (v.k n₀)))) :=
  (contDiffAt_dir (k := 0) (s.sp_k_ne hn)).continuousAt.tendsto.comp
    (continuous_sp.continuousAt.tendsto.comp (Vertex.tendsto_k h ht s.det_ne))

omit [SiteCore] in
lemma radiant [Build.WindAPI] (s : Seat g v)
    {U : Set (V 3)} (ho : IsOpen U) (hp : ∃ p ∈ U, rad p = 1) :
    ∃ c₁ c₂, Build.Radiant c₁ c₂ ∧ ∀ᶠ w : Vertex in 𝓝 v,
      dir (sp (w.k (dir c₁.ξ))) ∈ U ∧ dir (sp (w.k (dir c₂.ξ))) ∈ U := by
  obtain ⟨p, hp, hq⟩ := hp
  have hn : p ≠ 0 := by rintro rfl; simp at hq
  have h := bearing s (s.rad_view hn) tendsto_const_nhds tendsto_id
  rw [s.dir_sp_k_view hn, unit_dir hq] at h
  obtain ⟨V, hv, hvo, hvn⟩ := mem_nhds_iff.mp (h (ho.mem_nhds hp))
  obtain ⟨c₁, c₂, h₁, h₂, hr⟩ := Build.WindAPI.radiant V hvo ⟨_, hvn, s.rad_view hn⟩
  exact ⟨c₁, c₂, hr,
    ((bearing s (rad_dir hr.good₁.freq) tendsto_id tendsto_const_nhds).eventually
      (ho.eventually_mem (hv h₁))).and
    ((bearing s (rad_dir hr.good₂.freq) tendsto_id tendsto_const_nhds).eventually
      (ho.eventually_mem (hv h₂)))⟩

end

namespace Studio

variable [HeaderStrong] {d a I} (h : d.Studio a I)
include h

lemma flame :
    ∃ v : m.Zone → Vertex, ∀ᶠ u in 𝓝 0, ContinuousAt v u ∧ Held (d.bg u) (v u) := by
  let x := fun u => ofI ((d.bg u).redPoint 0)
  let g := fun u => met (d.bg u).g (x u)
  have hs : ∀ᶠ u in 𝓝 (0 : m.Zone), Sliced (g u) ∧ ContinuousAt g u ∧ ContinuousAt x u := by
    filter_upwards [eventually_eventually_nhds.mpr h.disk] with u hu
    have strong := h.strong hu.self_of_nhds
    rw [nhdsWithin_eq_nhds.mpr (show d.disk ∈ 𝓝 u from hu)] at strong
    have hh := h.header _ hu.self_of_nhds
    have face := hh.faceConvergence strong
    have red := (face.red 0 trivial).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
    have point := (txCLE 3).continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds red.fst_nhds)
    have hx : ContinuousAt x u :=
      contDiff_ofI.continuous.continuousAt.tendsto.comp point
    exact ⟨hh.base.good _ (ofI_ne _),
      (tendsCOn_met strong.tends _ (ofI_ne _)).tendsto.comp (tendsto_id.prodMk hx), hx⟩
  obtain ⟨v, seat, -, -⟩ :=
    exists_seat (g := fun _ => g 0) (x := 0) hs.self_of_nhds.1 zero_lt_one
  obtain ⟨F, -, hd, ht⟩ := seat.track_any
  refine ⟨fun u => ⟨x u, F (g u), v.L⟩, ?_⟩
  filter_upwards [hs, hs.self_of_nhds.2.1.eventually ((hd.eventually (by decide)).and ht)]
    with u h ⟨hd, hs⟩
  have se := hs h.1
  exact ⟨Vertex.tendsto_mk h.2.2 (hd.continuousAt.comp h.2.1) tendsto_const_nhds,
    ⟨se.pos, se.pull, se.future, h.1⟩, rfl⟩

lemma fire [FocusClearAPI] [Build.WindAPI] {c} (hc : d.Valid c) : ∃ t, d.Fire c t := by
  let Z := (fun j => ofI (c.v j).x) '' c.slots
  have fin : Z.Finite := c.slots.finite_toSet.image _
  have tube : Z ⊆ Sector.tube m.φ.rho := by
    rintro _ ⟨i, hi, rfl⟩
    exact Inset.of ((h.slot hc hi).1.trans h.good.narrow).le
  obtain ⟨_, stable⟩ := h.ready.toCover.stable
  obtain ⟨U, ho, hp, B₀, hb, focus⟩ :=
    FocusClearAPI.patch h.seed (stable.valid h.seed) fin tube 0 h.strong_zero
  obtain ⟨v, hv⟩ := h.flame
  obtain ⟨c₁, c₂, hr, lit⟩ := radiant hv.self_of_nhds.2.seat ho hp
  refine ⟨⟨v, c₁, c₂⟩, hr, hv.mono (fun _ h => ⟨h.1, h.2⟩), B₀, hb, ?_⟩
  filter_upwards [hv, focus, hv.self_of_nhds.1.eventually lit] with u vu fire lit
  intro B hB k hg hp hm he hs hv
  change k.red = v u at hv
  have f := fire B hB k hg hp hm
    (fun j hj => ⟨_, mem_image_of_mem _ (he ▸ hj), hs j (he ▸ hj)⟩)
    0 (by rw [sub_self, abs_zero]; exact inv_nonneg.mpr (by linarith only [hb]))
    (hv ▸ vu.2.center)
  exact ⟨f _ (hv ▸ lit.1), f _ (hv ▸ lit.2)⟩

end Studio

/-! ## Vertex test at one scale, lifted by echo -/

open Bichar

section

/-- Angle test for unit direction launches (normalization not needed). -/
def Angle (k : Kit) (B : ℝ) (i : ℕ) (p : V 3) : Prop :=
  ∃ n ∈ (k.beam i).area, dist p (dir (sp ((k.v i).k n))) ≤ B⁻¹

/-- Points joined on the fake geometry in a beam direction. -/
def Joined (k : Kit) (B : ℝ) (i : ℕ) (x y : V 4) : Prop :=
  y = x ∨ ∃ p, Angle k B i p ∧ RayOn (met k.f) X x p y

def Test (φ : Farm) (k : Kit) (B : ℝ) (i : Lift) : Prop :=
  ∀ x, Around B⁻¹ (k.vertex i).x x →
    (∀ p, Angle k B i.1 p → Inset φ.rho x ∧ 0 ≤ φ.ok (sp (toI x)) (-dir p)) ∧
    ∀ y, Joined k B i.1 x y →
      k.Agree B y ∧ ∀ j, k.has j → i ≠ j → ¬Around B⁻¹ (k.vertex j).x y

namespace Test

variable {φ : Farm} {k : Kit} {B : ℝ}

omit [SiteCore] in
lemma scale {x y : V 4} {i : ℕ} {r}
    (hr : 0 < r) (he : dilate r k.f = k.f)
    (h : Joined k B i x y) : Joined k B i (r • x) (r • y) := by
  rcases h with rfl|⟨p, hp, ray⟩
  · exact .inl rfl
  refine .inr ⟨p, hp, ?_, ?_⟩
  · rw [sp_smul]
    change Through _ _ (_ * _) (blow r (sp x, p)) (_ * _)
    rw [← through_X_dilate hr, he]
    exact ray.through
  · rw [sp_smul, sp_smul]
    change (Bichar.ray _ (_ * _) (blow r (sp x, p)) (_ * _)).1 = _
    rw [ray_dilate hr, blow_fst, ← met_dilate, he, ray.pos]

omit [SiteCore] in
lemma lift (hg : Echo k.period k.g) (hf : Echo k.period k.f) {i t}
    (h : Test φ k B (i, 0)) : Test φ k B (i, t) := by
  let r : ℝ := 2 ^ (-t * (k.period : ℤ))
  have hr : 0 < r := by unfold r; positivity
  have near {x y} (e : Around B⁻¹ x y) : Around B⁻¹ (r • x) (r • y) := by
    rw [Around, ← smul_sub, norm_smul, rad_smul, mul_left_comm B⁻¹]
    exact mul_le_mul_of_nonneg_left e (norm_nonneg r)
  have vert (j n) : r • (k.vertex (j, n)).x = (k.vertex (j, -t+n)).x := by
    change dy (-t * _) (dy _ _) = dy _ _
    rw [← dy_add, ← add_mul]
  intro x hx
  have hx' := near hx
  rw [vert, neg_add_cancel] at hx'
  obtain ⟨tube, clear⟩ := h _ hx'
  constructor
  · intro p hp
    obtain ⟨ht, hs⟩ := tube p hp
    have hm := (Sector.mem_tube_smul hr).mp ht
    exact ⟨hm, sp_toI_smul hr hm.1 ▸ hs⟩
  intro y hy
  obtain ⟨agree, avoids⟩ := clear _ (scale hr (hf.dilate_pow _) hy)
  constructor
  · intro z hz
    rw [← hf.int_mul (-t) z, ← hg.int_mul (-t) z]
    exact agree _ (near hz)
  rintro ⟨j, n⟩ hj hn hy'
  refine avoids (j, -t+n) hj (fun he => hn ?_) (vert j n ▸ near hy')
  obtain ⟨rfl, e⟩ := Prod.mk.inj he
  rw [show n = t by omega]

lemma weak [BeamAPI] {b : ℝ} (hg : Echo k.period k.g) (hf : Echo k.period k.f)
    (he : Flight.Envelope φ 0.200 k.f b) (hb : b ≤ B) (hB : 0 < B)
    (hm : k.mid ∈ Icc (cut 0.182) (cut 0.200))
    (hw : ∀ i ∈ k.slots, Ready k.cap B k.f (k.v i))
    (hr : Ready k.cap B k.g k.red)
    (mask : k.MaskGood B)
    (hfoc : k.FocusGood φ.θ.S B k.flash1 ∧ k.FocusGood φ.θ.S B k.flash2)
    (h : ∀ i ∈ k.slots, Test φ k B (i, 0)) : k.WeakTests φ.θ.S B := by
  have test {i} (hi : k.has i) : Test φ k B i := lift hg hf (h _ hi)
  have start {i u x p} (hl : k.Launch B k.beams i u x p) :
      Around B⁻¹ (k.vertex i).x x ∧ Angle k B i.1 (dir p) ∧ Flight.TubeStart φ u x p := by
    obtain ⟨hi, hl⟩ := hl
    have hx : Around B⁻¹ (k.vertex i).x x := by
      rw [Around, ← div_eq_inv_mul]
      exact hl.near
    obtain ⟨n, hn, -, ha⟩ := hl.angle
    have ha' : Angle k B i.1 (dir p) := ⟨n, hn, ha⟩
    obtain ⟨ht, hs⟩ := (test hi x hx).1 _ ha'
    exact ⟨hx, ha', ht, hl.unit, fun _ => by simpa using hs⟩
  have refl (x : V 4) : Around B⁻¹ x x := by
    rw [Around, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (rad_nonneg _)
  refine ⟨⟨hw, fun _ _ _ _ h => he.cone hm hb (start h).2.2,
    fun _ _ _ _ _ _ _ h g => he.unique hm hb (start h).2.2 (start g).2.2⟩,
    ?_, ?_, ?_, mask, hr, hfoc.1, hfoc.2⟩
  · intro i hi j hj hn
    exact le_of_not_gt fun he =>
      ((test hj _ (refl _)).2 _ (.inl rfl)).2 i hi hn.symm he.le
  · intro i hi
    rw [← Kit.vertex_zero]
    exact ((test (i := (i, 0)) hi _ (refl _)).2 _ (.inl rfl)).1
  intro i u x p hl q hq
  obtain ⟨hx, ha, -⟩ := start hl
  exact (test hl.1 _ hx).2 _ (.inr ⟨_, ha,
    rayOn_dir.mpr (RayOn.of_through (hq.2.mono (fun _ h => h.1)))⟩)

end Test
end

/-! ## Limiting flights -/

section
omit [SiteCore]

variable {B : Hy ℝ} {x y : Hy (V 4)}

lemma inv_near (h : Near atTop B) : Near (𝓝 0) B⁻¹ :=
  tendsto_inv_atTop_zero.comp h.tendsto

lemma inv_mem (h : Near atTop B) : Ev (B⁻¹ ∈ Icc 0 0.01) := by
  filter_upwards [h.ev (eventually_ge_atTop 0),
    (inv_near h).ev (ge_mem_nhds (by norm_num : (0 : ℝ) < 0.01))] with i hp hu
  exact ⟨inv_nonneg.mpr hp, hu⟩

lemma close {E : Type*} [PseudoMetricSpace E] {x y : Hy E} {x₀} {δ : Hy ℝ}
    (hx : Near (𝓝 x₀) x) (hd : Near (𝓝 0) δ) (h : Ev (dist y x ≤ δ)) : Near (𝓝 x₀) y :=
  hx.trans_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (h.mono (by intro i; rw [dist_comm]; exact id)) hd)

lemma close_by (hB : Near atTop B) {x₀} (hx : Near (𝓝 x₀) x) (h : Ev (By B⁻¹ x y)) :
    Near (𝓝 x₀) y := by
  apply close hx _ ((h.and (inv_mem hB)).mono fun h => by_dist h.2 h.1)
  simpa using! ((inv_near hB).tendsto.const_mul 2).mul
    (continuous_rad.continuousAt.tendsto.comp hx.tendsto)

lemma cavity_by (hB : Near atTop B) {v w} (hw : v < w) (hb : w ≤ 0.117)
    (hx : Ev (Inset v x)) (h : Ev (By B⁻¹ x y)) : Ev (y ∈ cavity w) := by
  obtain ⟨K, _, hK⟩ := neighbor
  have hd : Near (𝓝 0) (K * B⁻¹) := by simpa using! (inv_near hB).tendsto.const_mul K
  filter_upwards [hx, h, inv_mem hB, hd.ev (gt_mem_nhds
    (by linarith only [hw] : 0 < (w - v) / 2))] with i hx h hi hs
  obtain ⟨hy, hd⟩ := hK (hx.mono (hw.le.trans hb)) hi h
  have ht := (height_near _ _).trans_lt
    (show height (toI x) + 2 * dist (toI y) (toI x) < w by linarith only [hd, hs, hx.2])
  exact Inset.cavity ⟨hy, le_rfl⟩ (ht.le.trans hb) ht

lemma negative {φ r s z p} (h : VisionX φ r s z p) {t} (ht : t < 0) :
    ∃ y, y 0 = t ∧ FakeX r s z p y := by
  have through : Through (met s.g) (Sector.stage r) (ofI z 0) (sp (ofI z), p) t := by
    rcases le_total t (ofI z 0) with hl | hl
    · exact h.past hl
    obtain ⟨b, _, hb, e⟩ := h.exit
    apply hb.sub (Icc_subset_uIcc ⟨hl, ?_⟩)
    by_contra! h
    have hp := e.symm ▸ cut_pos r
    rw [lat, tx_zero] at hp
    exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg (h.trans ht).le (rad_nonneg _))
  exact ⟨_, tx_zero .., h.fake.mp (RayOn.of_through through)⟩

lemma time_window {x₀} (hz : Inset 0.117 x₀) (hx : Near (𝓝 x₀) x)
    (hy : Ev (|y 0 - x 0| ≤ 0.1 * rad x)) :
    ∃ t < 0, Near (𝓝 t) (y 0) := by
  have hn := hz.neg le_rfl
  have hr := hz.rate le_rfl
  rw [abs_of_neg hn] at hr
  have xc := (continuous_apply 0).continuousAt.tendsto.comp hx.tendsto
  have rc := (continuous_rad.continuousAt.tendsto.comp hx.tendsto).const_mul 0.1
  have lo := (xc.sub rc).eventually (le_mem_nhds
    (show 2 * x₀ 0 < _ by linarith only [hn, hr]))
  have hi := (xc.add rc).eventually (ge_mem_nhds
    (show _ < x₀ 0 / 2 by linarith only [hn, hr]))
  have mem : Ev (y 0 ∈ Icc (2 * x₀ 0) (x₀ 0 / 2)) := by
    filter_upwards [lo, hi, hy] with i lo hi h
    obtain ⟨l, u⟩ := abs_le.mp h
    exact ⟨lo.trans (by dsimp; linarith only [l]), (show y 0 ≤ x 0 + 0.1 * rad x by
      linarith only [u]).trans hi⟩
  obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_near mem
  exact ⟨t, by linarith only [ht.2, hn], h⟩

lemma contact {φ r s z p} (h : VisionX φ r s z p)
    {k : Hy Kit} {i : ℕ} (hl : Lite uf (fun _ => met k.f) (met s.f) X) {w}
    (hs : Ev (Short 0.1 w (met k.f)))
    (ha : ∀ q : Hy (V 3), Ev (Angle k B i q) → Near (𝓝 p) q)
    (hz : Inset 0.117 (ofI z)) (hx : Near (𝓝 (ofI z)) x) (hx' : Ev (x ∈ cavity w))
    (hy : Ev (y ∈ cavity w)) (hj : Ev (Joined k B i x y)) :
    ∃ v ∈ domI, FakeX r s z p v ∧ Near (𝓝 v) y := by
  rcases ev_or.mp hj with e | hj
  · exact ⟨_, ofI_mem _, h.fake.mp h.start, hx.tendsto.congr' (e.mono Eq.symm)⟩
  obtain ⟨q, hq⟩ := ev_exists.mp hj
  obtain ⟨qa, qr⟩ := ev_and.mp hq
  have pos : Ev (tx (y 0) (ray (met k.f) (x 0) (sp x, q) (y 0)).1 = y) :=
    qr.mono fun h => by rw [h.pos, tx_sp]
  have bound : Ev (|y 0 - x 0| ≤ 0.1 * rad x) := by
    filter_upwards [hs, hx', qr, hy, pos] with a sh hx hr hy e
    apply sh _ hx q _ hr.through
    rwa [Flight.pos, e]
  obtain ⟨t, hn, ht⟩ := time_window hz hx bound
  obtain ⟨v, rfl, hv⟩ := negative h hn
  have lim := hl.tendsto_ray (hv.through.mono (fun _ h => h.1))
    ((continuous_apply 0).continuousAt.tendsto.comp hx.tendsto)
    ((continuous_sp.continuousAt.tendsto.comp hx.tendsto).prodMk_nhds (ha q qa)) ht
  have ht' := tendsto_tx₄ ht.tendsto lim.fst_nhds
  rw [hv.pos, tx_sp] at ht'
  exact ⟨v, .inr hn, hv, ht'.congr' pos⟩

end

/-! ## Offers: macroscopic budget before profiles -/

structure Plan where
  c : Cart
  n : ℕ → V 3
  p : ℕ → V 3
  t : Torch m

structure Ask where
  u : m.Zone
  v : ℕ → Vertex
  profile : ℕ → Profile

variable (P : Plan (m := m)) (B : ℝ) (z : Ask (m := m))

structure Plan.Valid : Prop where
  cart : d.Valid P.c
  choice : ∀ i ∈ P.c.slots, d.Choice P.c i (P.n i) (P.p i)
  fire : d.Fire P.c P.t

def Plan.beam (i : ℕ) : Rig.Beam := ⟨P.n i, P.n i, B⁻¹⟩

def Plan.offer : Offer where
  cap i := (P.beam B i).area
  window i := {v | dist (Vertex.equiv v) (Vertex.equiv (P.c.v i)) < B⁻¹}
  tol := B⁻¹

structure Ask.Good : Prop where
  small : dist z.u 0 < B⁻¹
  seat : ∀ i ∈ P.c.slots, Seat (d.bg z.u).i (z.v i)
  window : ∀ i ∈ P.c.slots, z.v i ∈ (P.offer B).window i
  cap : ∀ i ∈ P.c.slots, (z.profile i).Support (P.beam B i).area

def Plan.pack : Kit where
  period := d.s.p
  cap := cut 0.198
  cap0 := cut 0.200
  g := (d.bg z.u).g
  f := (d.bg z.u).f
  mask := a.μ
  slots := P.c.slots
  tiny := P.c.tiny
  v i := (z.v i).phys
  profile := z.profile
  amp := fun _ => 1
  beam := P.beam B
  red := P.t.red z.u
  flash1 := P.t.one
  flash2 := P.t.two
  ramp := 1

/-- Pay every ask with a pointwise kit. -/
structure Reward : Prop where
  disk : z.u ∈ d.disk
  weak : Placement.Weak m.θ.S B (P.pack d a B z)
  here : P.t.Here d z.u
  tube : ∀ i, (P.pack d a B z).has i → Inset a.p.w ((P.pack d a B z).vertex i).x

structure Deal : Prop where
  valid : P.Valid d
  bound : 1 ≤ B
  viable : d.Viable P.c (P.offer B)
  reward : ∀ z : Ask, z.Good d P B → d.Reward a P B z

omit [SiteCore] in
lemma mid_mem : (P.pack d a B z).mid ∈ Icc (cut 0.182) (cut 0.200) :=
  ⟨(cut_lt (b := 0.198)).le.trans (left_lt_add_div_two.mpr cut_lt).le,
   (add_div_two_lt_right.mpr cut_lt).le⟩

structure Session (B : Hy ℝ) (z : Hy Ask) : Prop where
  studio : d.Studio a I
  plan : P.Valid d
  large : Near atTop B
  ask : Ev (z.Good d P B)

namespace Session

variable {d a I P} {B : Hy ℝ} {z : Hy Ask} (h : d.Session a I P B z)
include h

local notation "k" => P.pack d a B z
local notation "s" => d.bg z.u

lemma zero : Near (𝓝 0) z.u :=
  close tendsto_const_nhds (inv_near h.large) (h.ask.mono fun h => h.small.le)

lemma disk : Ev (z.u ∈ d.disk) := h.zero.ev h.studio.disk

lemma header : Ev (Header m.φ 0.200 s) := h.disk.mono fun hu => h.studio.header _ hu

lemma lite : Lite uf (fun _ => met (k).f) (met d.s.f) X := by
  have hj : (2 : WithTop ℕ∞) ≤ m.φ.j := by
    have hf := h.studio.valid
    have : 2 ≤ m.φ.j := by upar at hf.farm.turf.tower
    exact_mod_cast this
  have ht : TendsCOn 2 uf (fun _ => met (k).f) (met d.s.f) X :=
    fun x hx => (tendsCOn_met (h.studio.strong_zero.reindex h.zero).tends_f _ hx).of_le hj
  apply (plus_of_tends ?_ ht).toLite
  refine baseLimit_of_sliced isOpen_X ht h.studio.seed.base_f.good ?_
  intro x hx
  filter_upwards [tendsto_fst.eventually h.header,
    tendsto_snd.eventually (isOpen_X.eventually_mem hx)] with i hd hm
  exact hd.base_f.good _ hm

variable {i : ℕ} (hi : i ∈ P.c.slots)
include hi

lemma vertex : Near (𝓝 (P.c.v i)) (z.v i) := by
  apply Vertex.homeo.isInducing.tendsto_nhds_iff.mpr
  exact close tendsto_const_nhds (inv_near h.large) (h.ask.mono fun h => (h.window i hi).le)

lemma phys : Near (𝓝 (P.c.v i).phys) ((k).v i) :=
  Vertex.continuous_phys.continuousAt.tendsto.comp (h.vertex hi)

lemma event : Near (𝓝 (P.c.v i).x) (z.v i).x :=
  Vertex.continuous_x.continuousAt.tendsto.comp (h.vertex hi)

lemma here : Near (𝓝 (ofI (P.c.v i).x)) ((k).v i).x :=
  Vertex.continuous_x.continuousAt.tendsto.comp (h.phys hi)

lemma slot : (P.c.v i).x ∈ a.p.stage a.Z := h.studio.slot h.plan.cart hi

omit hi in
lemma small : a.p.w ≤ 0.117 := h.studio.good.main.le.trans (by norm_num)

lemma safe : Ev ((z.v i).x ∈ a.p.stage a.Z) :=
  (h.event hi).ev (h.studio.ready.toCover.isOpen_stage.eventually_mem (h.slot hi))

lemma tube : Ev (∀ n, Inset a.p.w ((k).vertex (i, n)).x) :=
  (h.safe hi).mono fun hs _ => (Inset.of hs.1.le).scale (by positivity)

omit hi in
lemma front {x} (hx : x ∈ a.p.stage a.Z) : InFront x :=
  inside_frame (inside_117 (hx.1.le.trans h.small))

lemma base : Seat (met d.s.g) (P.c.v i).phys :=
  (h.plan.cart.seat i hi).phys (h.front (h.slot hi))

lemma seat : Ev (Seat (met (k).f) ((k).v i)) := by
  filter_upwards [h.disk, h.ask, h.safe hi] with j hu ha hs
  have eq := Shell.notMem_dirty.mp ((h.studio.cover hu).clean hs)
  exact ((ha.seat i hi).congr eq.self_of_nhds).phys (h.front hs)

lemma angle (q : Hy (V 3)) (hq : Ev (Angle k B i q)) : Near (𝓝 (P.p i)) q := by
  obtain ⟨n, hn⟩ := ev_exists.mp hq
  have hn' : Near (𝓝 (P.n i)) n := by
    apply close tendsto_const_nhds (inv_near h.large)
    filter_upwards [hn] with j hn
    have hn := hn.1
    change min (rad (n - P.n i)) (rad (n - P.n i)) ≤ _ at hn
    rw [min_self] at hn
    rw [dist_eq_norm]
    exact (norm_le_rad _).trans hn
  have hp := h.plan.choice i hi
  have ht := bearing (h.base hi) hp.unit (h.phys hi) hn'
  rw [Vertex.sp_phys_k _ (h.front (h.slot hi)), hp.dir] at ht
  exact close ht (inv_near h.large) (hn.mono fun h => h.2)

omit h hi [SiteCore] in
lemma location [UIdx] (i n) :
    toI ((k).vertex (i, n)).x = (z.v i).x + tx (-(n * d.s.P)) 0 := by
  rw [vertex_shift _ (ofI_mem _), toI_ofI]
  change toI (ofI _) + _ = _
  rw [toI_ofI]
  rfl

lemma wing (hnt : i ∉ P.c.tiny) :
    Ev (∀ n, toI ((k).vertex (i, n)).x ∈ a.p.wing a.Z a.Y) := by
  rw [← h.studio.wing_eq]
  have hx := h.plan.cart.wing i (Finset.mem_sdiff.mpr ⟨hi, hnt⟩)
  filter_upwards [(h.event hi).ev (h.studio.wing.isOpen.eventually_mem hx)] with j hw n
  rw [location]
  have he : tx (-(n * d.s.P)) 0 = (-n) • tx d.s.P (0 : V 3) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero, Int.cast_neg, neg_mul]
  rw [he]
  exact ((h.studio.wing.periodic.zsmul _) _).mpr hw

/-- A converging target can be taken at a fixed echo. -/
lemma target {n : Hy ℤ} {v} (hv : v ∈ domI)
    (hv' : Near (𝓝 v) ((k).vertex (i, n)).x) :
    ∃ u : ℤ, Ev (n = u) ∧ v = ofI (d.echo P.c i u) := by
  have ht : Near (𝓝 (toI v)) ((z.v i).x + tx (-(n * d.s.P)) 0) := by
    simpa only [Function.comp_def, location] using!
      (contDiffAt_toI hv).continuousAt.tendsto.comp hv'.tendsto
  have hr := (continuous_apply 0).continuousAt.tendsto
    |>.comp ((h.event hi).tendsto.sub ht.tendsto)
  let r := ((P.c.v i).x - toI v) 0 / d.s.P
  have hc : Near (𝓝 r) (Int.cast n) := by
    apply (hr.div_const d.s.P).congr
    intro j
    simp [h.studio.seed.P_pos.ne']
  have emb := Int.isClosedEmbedding_coe_real
  obtain ⟨u, hu⟩ := emb.isClosed_range.mem_of_tendsto hc.tendsto
    (.of_forall fun _ => mem_range_self _)
  have ht' : Tendsto (@n) uf (𝓝 u) :=
    emb.tendsto_nhds_iff.mpr (by rw [hu]; exact hc)
  have hn : Ev (n = u) :=
    ht'.eventually (show ∀ᶠ x in 𝓝 u, x = u by simp [nhds_discrete])
  refine ⟨u, hn, ?_⟩
  have lim : Near (𝓝 (d.echo P.c i u)) ((z.v i).x + tx (-(n * d.s.P)) 0) := by
    apply ((h.event hi).tendsto.add tendsto_const_nhds).congr'
    filter_upwards [hn] with j hj
    rw [hj]
  rw [← tendsto_nhds_unique ht.tendsto lim.tendsto, ofI_toI hv]

/-- Control of linked points on flights. -/
lemma clear [BeamAPI] {x y : Hy (V 4)}
    (hx : Near (𝓝 (ofI (P.c.v i).x)) x) (hx' : Ev (Inset a.p.w x))
    (hy : Ev (Joined k B i x y)) :
    Ev ((k).Agree B y ∧ ∀ j, (k).has j → (i, 0) ≠ j → ¬Around B⁻¹ ((k).vertex j).x y) := by
  have hg := h.studio.good
  have hw : a.p.w < 4 * a.p.w := by linarith only [hg.width]
  have hb : 4 * a.p.w ≤ 0.117 := by linarith only [hg.main]
  have hs : Ev (Short 0.1 (4 * a.p.w) (met (k).f)) :=
    h.header.mono fun h => hg.short h
  have hp := h.plan.choice i hi
  have vision := h.studio.seed.beams.visionX hp.sight
  have limit := fun hy' => contact vision h.lite hs (h.angle hi)
    (.of ((h.slot hi).1.le.trans h.small)) hx (hx'.mono fun h => h.cavity (hw.le.trans hb) hw)
    hy' hy
  have agree : Ev ((k).Agree B y) := by
    simp only [Kit.Agree, ev_forall, ev_imp]
    intro w near
    by_contra ne
    have hn : Ev ((s).g w ≠ (s).f w) := (ev_not.mpr ne).mono fun h => Ne.symm h
    have inset : Ev (Inset (2 * a.p.w) w) := by
      filter_upwards [h.disk, hn] with j hu hn
      exact (h.studio.cover hu).chamber hn
    obtain ⟨v, hv, fake, lim⟩ := limit (cavity_by h.large (by linarith only [hg.width]) hb
      inset (near.mono fun h => .inr h))
    have lim' := close_by h.large lim (near.mono fun h => .inl h)
    apply vision.clean (vision.fake.mpr fake)
    apply d.s.shell.isClosed_dirty.mem_of_tendsto
      ((contDiffAt_toI hv).continuousAt.tendsto.comp lim'.tendsto)
    filter_upwards [hn] with j hn
    have dirty := h.studio.strict.chamber hn
    rw [h.studio.move, Shell.move_dirty] at dirty
    exact dirty
  have spots : Ev (∀ j ∈ P.c.slots, ∀ n, (i, 0) ≠ (j, n) →
      ¬Around B⁻¹ ((k).vertex (j, n)).x y) := by
    apply (eventually_all_finset _).mpr
    intro j hj
    change Ev _
    rw [ev_forall]
    intro n
    rw [ev_imp]
    intro ne
    apply ev_not.mpr
    intro near
    obtain ⟨v, hv, fake, lim⟩ := limit (cavity_by h.large hw hb
      ((h.tube hj).mono fun h => h n) (near.mono fun h => .inl h))
    have lim' := close_by h.large lim (near.mono fun h => .inr h)
    obtain ⟨u, hu, rfl⟩ := h.target hj hv lim'
    apply hp.clear j hj u _ fake
    obtain ⟨_, e, hn⟩ := (hu.and ne).exists
    rwa [← e]
  filter_upwards [agree, spots] with l ha hs
  exact ⟨ha, fun j hj => hs j.1 hj j.2⟩

lemma test [BeamAPI] : Ev (Test m.φ k B (i, 0)) := by
  unfold Test
  rw [ev_forall]
  intro x
  simp only [Kit.vertex_zero]
  rw [ev_imp]
  intro hx
  have close := close_by h.large (h.here hi) (hx.mono fun h => .inl h)
  have chamber : Near (𝓝 (P.c.v i).x) (toI x) := by
    simpa only [Function.comp_def, toI_ofI] using!
      (contDiffAt_toI (ofI_mem _)).continuousAt.tendsto.comp close.tendsto
  have inset : Ev (Inset a.p.w x) := by
    filter_upwards [close.ev (isOpen_domI.eventually_mem (ofI_mem _)),
      (continuous_height.continuousAt.tendsto.comp chamber.tendsto).eventually
        (ge_mem_nhds (h.slot hi).1)] with j hd ht
    exact ⟨hd, ht⟩
  rw [ev_and]
  constructor
  · rw [ev_forall]
    intro q
    rw [ev_imp]
    intro hq
    filter_upwards [inset, (chamber.tendsto.prodMk_nhds (h.angle hi q hq)).eventually
      (h.studio.seed.beams.sight_nhds (h.plan.choice _ hi).sight)] with j ht hs
    have tt := ht.mono h.studio.good.narrow.le
    exact ⟨tt, (hs tt.2).score.le⟩
  rw [ev_forall]
  intro y
  rw [ev_imp]
  exact h.clear hi close inset

omit hi

lemma high {x : Hy ℝ} {c} (hx : Near (𝓝 c) x) : Ev (x ≤ B) := by
  filter_upwards [hx.ev (ge_mem_nhds (lt_add_one c)), h.large.ev (eventually_ge_atTop (c+1))]
    with j l r
  exact l.trans r

lemma bounds {x : Hy ℝ} {c} (hx : Near (𝓝 c) x) (hc : 0 < c) :
    Ev (x ∈ Icc B⁻¹ B) := by
  filter_upwards [(inv_near h.large).tendsto.eventually_lt hx hc, h.high hx] with j l r
  exact ⟨l.le, r⟩

lemma ready {v : Hy Vertex} {f : Hy Fabric} {w : Vertex}
    (hx : Ev (Inset 0.117 v.x)) (hs : Ev (Seat (met f) v))
    (ht : Near (𝓝 w) v) (hl : 0 < w.L) (hm : w.x ∈ X) :
    Ev (Ready (k).cap B f v) := by
  have hp : 0 < rad w.x := lt_of_le_of_ne (rad_nonneg _) (Ne.symm (rad_eq_zero.not.mpr hm))
  have small : Near (𝓝 0) (2 / B) := by
    simpa [div_eq_mul_inv] using! (inv_near h.large).tendsto.const_mul 2
  filter_upwards [hx, hs, small.ev (ge_mem_nhds (cut_pos 0.198)),
    h.bounds (Vertex.continuous_L.continuousAt.tendsto.comp ht.tendsto) hl,
    h.bounds ((continuous_rad.comp Vertex.continuous_x).continuousAt.tendsto.comp ht.tendsto) hp,
    h.high (Vertex.continuous_E.norm.continuousAt.tendsto.comp ht.tendsto)]
    with j hx hs hu hl hr hf
  refine ⟨hs.good ?_, ?_, hr, hl, hf⟩
  · rw [← ofI_toI hx.1]
    exact ofI_ne _
  · exact (div_nonpos_of_nonpos_of_nonneg (hx.neg le_rfl).le (rad_nonneg _)).trans
      (sub_nonneg.mpr hu)

lemma tube_all : Ev (∀ i, (k).has i → Inset a.p.w ((k).vertex i).x) := by
  have hh : Ev (∀ i ∈ P.c.slots, ∀ n, Inset a.p.w ((k).vertex (i, n)).x) :=
    (eventually_all_finset _).mpr fun _ hi => h.tube hi
  exact hh.mono fun h i hi => h i.1 hi i.2

lemma mask : Ev ((k).MaskGood B) := by
  have dark := h.studio.mask.dark h.studio.good h.studio.ready.new
  have hw : Ev (∀ i ∈ P.c.slots \ P.c.tiny,
      ∀ n, toI ((k).vertex (i, n)).x ∈ a.p.wing a.Z a.Y) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    obtain ⟨hi, ht⟩ := Finset.mem_sdiff.mp hi
    exact h.wing hi ht
  filter_upwards [h.large.ev dark, h.tube_all, hw] with j dark tube hw
  exact dark.maskGood h.studio.ready.sub h.studio.strict rfl rfl rfl
    fun i hi => ⟨(tube _ hi.1).1, hw _ (Finset.mem_sdiff.mpr hi) _⟩

lemma torch : Ev (P.t.Here d z.u) := h.zero.ev h.plan.fire.here

lemma focus : Ev ((k).FocusGood m.θ.S B (k).flash1 ∧ (k).FocusGood m.θ.S B (k).flash2) := by
  obtain ⟨b, hb, hf⟩ := h.plan.fire.focus
  have he : Ev (∀ i ∈ P.c.slots, dist ((k).v i).x (ofI (P.c.v i).x) ≤ b⁻¹) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    exact (h.here hi).ev (Metric.closedBall_mem_nhds _ (inv_pos.mpr (zero_lt_one.trans hb)))
  filter_upwards [h.zero.ev hf, h.large.ev (eventually_ge_atTop b), he] with j hf hb he
  exact hf B hb k rfl rfl (mid_mem ..) rfl he rfl

variable [BeamAPI] [HeaderFace] [Flight.EnvelopeAPI]

lemma weak : Ev ((k).WeakTests m.θ.S B) := by
  have hw : Ev (∀ i ∈ P.c.slots, Ready (k).cap B (k).f ((k).v i)) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply h.ready _ (h.seat hi) (h.phys hi) (h.base hi).pos (ofI_ne _)
    exact (h.safe hi).mono fun g => .of (g.1.le.trans h.small)
  have hr : Ev (Ready (k).cap B (k).g (k).red) := by
    have base := h.plan.fire.here.self_of_nhds
    exact h.ready ((h.torch.and h.header).mono fun h => h.1.held.inset h.2)
      (h.torch.mono fun h => h.held.seat)
      (base.cont.tendsto.comp h.zero.tendsto) base.held.seat.pos base.held.mem
  have tests : Ev (∀ i ∈ P.c.slots, Test m.φ k B (i, 0)) :=
    (eventually_all_finset _).mpr fun _ hi => h.test hi
  obtain ⟨b, hb, env⟩ := h.studio.seed.strong_envelope h.studio.strong_zero
  filter_upwards [h.zero.ev env, h.large.ev (eventually_ge_atTop b), hw, hr, h.mask, h.focus, tests,
    h.header] with j env hu hw hr mask focus tests hd
  have hp : (s).p = (k).period := h.studio.period_eq _
  exact Test.weak (hp ▸ hd.echo) (hp ▸ hd.echo_f) env hu
    (zero_lt_one.trans_le (hb.trans hu)) (mid_mem ..) hw hr mask focus tests

lemma reward [HeaderWorld] [SiteBridge] : Ev (d.Reward a P B z) := by
  filter_upwards [h.ask, h.disk, h.weak, h.torch, h.tube_all, h.large.ev (eventually_ge_atTop 0)]
    with j ask disk weak torch tube hb
  have hd := h.studio.header _ disk
  have hp : (s).p = (k).period := h.studio.period_eq _
  exact ⟨disk,
    ⟨weak, hp ▸ (h.studio.dwells _ disk).reg, hd.ma,
      ⟨hd.base_f, hp ▸ hd.echo_f, hd.isCd_f.at_zero⟩,
      h.studio.mask.echo, h.studio.mask.zero, h.plan.cart.sub,
      fun _ hi => ⟨(h.plan.choice _ hi).unit, (h.plan.choice _ hi).unit, inv_nonneg.mpr hb⟩,
      ask.cap, h.plan.fire.radiant.good₁, h.plan.fire.radiant.good₂⟩,
    torch, tube⟩

end Session

namespace Studio

variable {d a I P} (h : d.Studio a I)
include h

lemma viable (hp : P.Valid d) : ∀ᶠ B in atTop, d.Viable P.c (P.offer B) := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_inv_atTop_zero.eventually (ge_mem_nhds h.radius)] with B hb hr
  have hs := inv_pos.mpr hb
  refine ⟨⟨hs, hr⟩, fun _ _ => ?_, fun i hi => ?_⟩
  · exact Vertex.homeo.continuous.continuousAt (Metric.ball_mem_nhds _ hs)
  refine ⟨_, mem_interior_iff_mem_nhds.mpr ?_, (hp.choice i hi).unit, (hp.choice i hi).aperture⟩
  change {x | min (rad (x - P.n i)) (rad (x - P.n i)) ≤ B⁻¹} ∈ _
  simp only [min_self]
  exact (continuous_rad.comp (continuous_id.sub continuous_const)).continuousAt
    (ge_mem_nhds (by simpa))

theorem offer [BeamAPI] [HeaderFace] [HeaderWorld] [HeaderStrong] [SiteBridge]
    [Flight.EnvelopeAPI] [FocusClearAPI] [Build.WindAPI] {c} (hc : d.Valid c) :
    ∃ P B, P.c = c ∧ d.Deal a P B := by
  choose! n p choice using fun i hi => h.choose hc (i := i) hi
  obtain ⟨t, fire⟩ := h.fire hc
  let P : Plan := ⟨c, n, p, t⟩
  have hp : P.Valid d := ⟨hc, choice, fire⟩
  have pay : ∀ᶠ B in atTop, ∀ z : Ask, z.Good d P B → d.Reward a P B z := by
    apply eventually_iff_near.mpr
    intro B hb
    simp only [ev_forall, ev_imp]
    intro z hz
    exact Session.reward (I := I) ⟨h, hp, hb, hz⟩
  obtain ⟨B, hb, hv, hp'⟩ := ((eventually_ge_atTop 1).and ((h.viable hp).and pay)).exists
  exact ⟨P, B, rfl, hp, hb, hv, hp'⟩

end Studio
end Desk
end

/-!
# Assembly through weak placement

Continue the two-placement proof of the station construction (Ni,
Xl, Ag; focus as in Ap). We have a studio with viable offers.
Issue geometric placement requests for the profile orders over any
compact parameter set.

* Use a window tending to infinity and a sufficiently small pitch,
  actual wavelength smaller still; restrict the parameter set to
  the pin strip on that scale.
* Over that entire strip, every possible leaf (even without vacuum,
  throughout the ramp) gets lens payload and armor. At full ramp,
  get winding too, and an optical reply to the order.
* In the absence of the desired station, surgery gives a barrier,
  contradicting the challenge law.

Conclusion: `TransitionAPI`.
-/

section

open Cal Cyl _root_.Set _root_.Filter Geometry Ultra Bichar
open scoped Matrix.Norms.Elementwise Topology FastInstances FastInstances.Elementwise

namespace Desk

/-! ## Order to request -/

variable [SiteCore] {m : Brief} {X : Type}

structure Ticket (m : Brief) (X : Type) where
  d : Desk m
  a : Shelf
  P : Plan (m := m)
  B : ℝ
  K : Set X
  y : X → m.Zone
  c : Weak.Cast X

namespace Ticket

variable (q : Ticket m X)

def ask (x : X) : Ask (m := m) := ⟨q.y x, q.c.v x, q.c.profile x⟩

def kit (x : X) := q.P.pack q.d q.a q.B (q.ask x)

def lot : KitFamily X where
  K := q.K
  d := q.kit
  slots := q.P.c.slots
  tiny := q.P.c.tiny
  beam := q.P.beam q.B

def hall : Placement.Hall := ⟨q.d.s.p, cut 0.200, cut 0.198⟩

def bg (x : X) : Shell := q.d.bg (q.y x)

def panel (r : ℝ) : Panel X :=
  ⟨limited q.K q.y r, pin q.y r, q.d.s.p, 0.196, 0.197, .top, q.d.won⟩

def May (J : ℕ) (W b r : ℝ) (x : X) (t : Shell) :=
  WeakLeaf m.φ J W b r (q.kit x) t

def MayTurn (J : ℕ) (W b r : ℝ) (x : X) (l : ℝ) (t : Shell) :=
  WeakLeaf m.φ J W b r (turn (q.kit x) l) t

omit [SiteCore] in
@[simp] lemma turn_iff (J W b r x t) :
    q.MayTurn J W b r x 1 t ↔ q.May J W b r x t := by
  rw [MayTurn, turn_one]
  rfl

variable [TopologicalSpace X]

structure Book (J I : ℕ) : Prop where
  studio : q.d.Studio q.a I
  deal : q.d.Deal q.a q.P q.B
  order : q.d.Order q.P.c (q.P.offer q.B) q.K q.y q.c
  high : High m J

variable {q} {J I : ℕ}

namespace Book

variable (h : q.Book J I) {x : X}
include h

lemma slots {i} (hi : i ∈ q.P.c.slots) : i ∈ q.c.slots := h.order.slots.symm ▸ hi

lemma match_kit : Weak.Adapter.Matches q.c q.d.s.P x (q.kit x) :=
  ⟨rfl, h.order.slots.symm, h.order.tiny.symm, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma reward (hx : x ∈ q.K) : q.d.Reward q.a q.P q.B (q.ask x) :=
  h.deal.reward _ ⟨h.order.maps hx,
    fun _ hi => h.order.good.seat x hx _ (h.slots hi), h.order.window _ hx, h.order.cap _ hx⟩

lemma maps : MapsTo q.y q.K q.d.disk :=
  fun _ hx => (h.reward hx).disk

lemma tracks : Tracks I q.K (Shell.g ∘ q.bg) :=
  h.studio.high_tracks.pull h.order.cont h.maps

lemma steady : q.lot.Steady I where
  compact := h.order.comp
  slots _ _ := rfl
  tiny _ _ := rfl
  beam _ _ := rfl
  quiet _ _ := rfl
  g := h.tracks
  f := h.studio.high_tracks_f.pull h.order.cont h.maps
  Y _ _ _ _ := contDiffAt_const.tendsCAt
  mask _ _ _ hx := ((h.studio.mask.cd _ hx).of_le (WithTop.coe_le_coe.mpr le_top)).tendsCAt
  v _ hi := Vertex.continuous_phys.comp_continuousOn (h.order.good.cont _ (h.slots hi))
  amp _ _ := continuousOn_const
  red _ hx := ((h.reward hx).here.cont).tendsto.comp (h.order.cont _ hx)
  flash1 := continuousOn_const
  flash2 := continuousOn_const
  ramp := continuousOn_const

lemma request : Placement.WeakRequest I m.θ.S q.B q.hall q.lot where
  hall := ⟨h.studio.seed.p_pos, le_of_lt cut_lt, cut_lt, le_of_lt cut_lt⟩
  steady := h.steady
  inside _ _ := ⟨rfl, rfl, rfl⟩
  profile _ hi := h.order.good.family _ (h.slots hi)
  weak _ hx := (h.reward hx).weak

lemma period : (q.bg x).p = q.d.s.p := h.studio.period_eq _

lemma read (hx : x ∈ q.K) : m.φ.pinned = true → q.a.D.read (q.bg x).e (q.bg x).P = (q.y x).1 := by
  rw [Shell.P, h.period]
  exact h.studio.read _ (h.maps hx)

lemma header [HeaderWorld] (hx : x ∈ q.K) : Header m.φ 0.197 (q.bg x) :=
  (h.studio.header _ (h.maps hx)).mono (by norm_num) (by norm_num)

/-- Dirt control for a possible leaf over a kit, including when turned down. -/
lemma buried {W b r l t} (ht : q.MayTurn J W b r x l t) :
    Buried t q.a.Y (3 * q.a.p.pit / 4) :=
  h.studio.mask.buried h.studio.good h.studio.ready.sub h.studio.strict ht.zero ht.clean

lemma coated {W b r l t} (ht : q.MayTurn J W b r x l t) : Coated m.φ t :=
  ht.coated h.high (h.studio.good.clean (h.buried ht) h.studio.ready.new.tube)

end Book

/-! ## Leaf control over the pin strip -/

structure Zooming (W b r : Hy ℝ) : Prop where
  wide : Near atTop W
  pitch : Near (𝓝[>] 0) b
  small : Near (𝓝[>] 0) r

structure Ride (q : Ticket m X) (J I : ℕ) (W b r : Hy ℝ) (x₀ : X)
    (x : Hy X) (t : Hy Shell) : Prop extends q.Book J I, Zooming W b r where
  base : x₀ ∈ q.K
  strip : Ev (x ∈ (q.panel r).K)
  near : Near (𝓝 x₀) x
  leaf : Ev (∃ l, q.MayTurn J W b r x l t)

variable {W b r : Hy ℝ}

namespace Ride

variable {x₀ : X} {x : Hy X} {t : Hy Shell} (h : q.Ride J I W b r x₀ x t)
include h

lemma mem : Ev (x ∈ q.K) := h.strip.mono fun h => h.1

lemma within : Near (𝓝[q.K] x₀) x := h.near.within h.mem

lemma y : Near (𝓝[q.d.disk] (q.y x₀)) (q.y x) :=
  h.within.map ((h.order.cont x₀ h.base).tendsto_nhdsWithin h.maps)

lemma disk : q.y x₀ ∈ q.d.disk := h.maps h.base

lemma strong : StrongShell m.φ uf (fun _ => q.bg x) (q.bg x₀) :=
  (h.studio.strong h.disk).reindex h.y

lemma center : ∃ e, Center m.φ (q.bg x₀).p q.a.D (q.bg x₀).g e := by
  rw [h.period]
  apply (h.studio.sound _ h.disk).zero
  have hz : |(q.y x₀).1| ≤ 0 := le_of_tendsto_of_tendsto
    h.y.of_within.fst.tendsto.abs (zero_near h.small) (h.strip.mono fun h => h.2)
  exact fun b => (h.studio.read _ h.disk b).trans (abs_nonpos_iff.mp hz)

lemma t_period : Ev (t.p = q.d.s.p) :=
  h.leaf.mono fun ⟨_, ht⟩ => ht.period

variable [HeaderWorld] [Flight.PayloadAPI]

lemma payload : ∃ e, Center m.φ (q.bg x₀).p q.a.D (q.bg x₀).g e ∧
    Flight.LensPayload m.φ 0.197 (q.bg x₀) e (q.bg x) t r := by
  obtain ⟨e, he⟩ := h.center
  obtain ⟨l, ht⟩ := ev_exists.mp h.leaf
  have trial : Flight.Trial m.φ 0.197 (q.bg x₀) e (q.bg x) t b r W
      (turn (q.kit x) l) := {
    seed := h.header h.base
    tangent := he.tangent
    bg := h.strong
    same := h.t_period.mono fun he => he.trans h.period.symm
    coated := ht.mono fun ht => h.coated ht
    ma := ht.mono fun ht => ht.ma
    kit := .of_forall ⟨h.period.symm, rfl, rfl⟩
    tube := h.mem.mono fun hx i hi =>
      ((h.reward hx).tube i hi.1).mono (h.studio.good.main.le.trans (by norm_num))
    margin := ⟨cut 0.198, cut_lt, .of_forall le_rfl⟩
    b_small := h.pitch
    r_small := h.small
    wide := h.wide }
  exact ⟨e, he, Flight.PayloadAPI.weak ⟨trial, ht.mono fun ht => ⟨_, _, ht.tests.lens⟩⟩⟩

lemma safe : Ev (Header m.φ 0.197 t) := by
  obtain ⟨_, _, hp⟩ := h.payload
  exact hp.limit.header

lemma strict [SiteBridge] :
    Ev (|(q.panel r).pin x| = 1 → ¬∃ e, Tangency m.φ.zone q.d.s.p t.g e) := by
  obtain ⟨_, he, hp⟩ := h.payload
  have hx : Ev (m.φ.pinned = true → |(q.panel r).pin x| = 1 →
      1 ≤ |q.a.D.read (q.bg x).e (q.bg x).P / r|) := by
    filter_upwards [h.mem] with i hx hb he
    rw [h.read hx hb]
    exact he.ge
  filter_upwards [exclude hp.pin h.studio.valid.farm.proper he.device zero_lt_one hx,
    h.t_period] with i h hp
  rwa [← hp]

lemma cover [Armor.API] : Ev (q.a.p.Cover m.φ t q.a.Y) := by
  obtain ⟨_, _, hp⟩ := h.payload
  have hg := h.studio.good
  have guard := Armor.API.weak hg.armor (h.studio.guard _ h.disk) hp.limit
  filter_upwards [h.safe, h.t_period, guard, h.leaf] with i hs he guard ⟨_, ht⟩
  exact ⟨hg, ⟨_, hs⟩, guard, he.symm ▸ h.studio.ready.new, h.buried ht⟩

lemma winds [HeaderFace] [HeaderStrong]
    (ht : Ev (q.May J W b r x t)) : Ev t.Winds := by
  obtain ⟨_, _, hp⟩ := h.payload
  have seed := h.header h.base
  have red := (seed.faceConvergence (h.studio.strong h.disk)).red
  have torch := (h.reward h.base).here
  have hm := h.studio.valid
  have j : 2 ≤ m.φ.j := by upar at hm.farm.turf.tower
  have g : 1 ≤ m.φ.θ.G := by upar at hm.farm.turf.tower
  apply h.deal.valid.fire.radiant.effect (φ := m.φ) (s₀ := q.bg x₀) (s := q.bg x)
    (v₀ := (q.kit x₀).red) (v := (q.kit x).red) (b := b) (r := r) (L := W)
  refine ⟨seed,
    fun _ hx => (h.strong.tends _ hx).of_le (Nat.cast_le.mpr j),
    fun _ hu => ((red _ hu).reindex h.y).of_le (Nat.cast_le.mpr g), h.safe,
    torch.held.seat.good torch.held.mem, torch.held.center,
    h.mem.mono (fun hx => (h.reward hx).here.held.center),
    torch.cont.tendsto.comp h.y.of_within.tendsto,
    h.small, zero_near h.pitch, h.wide, hp.red, ?_⟩
  filter_upwards [ht] with i leaf z hz
  have read := leaf.tests.read.focus z hz
  rw [show (q.kit x).ramp = 1 from rfl, mul_one] at read
  exact (jnorm_mono (j.trans h.high.base)).trans read

lemma assets [HeaderFace] [HeaderStrong] [Armor.API]
    (ht : Ev (q.May J W b r x t)) :
    Ev (∀ p, q.d.won x t p → Assets m .top ⟨t, p⟩) := by
  filter_upwards [h.winds ht, h.cover] with i hw hc p hp
  exact hc.assets hp.1 (h.studio.stage_eq ▸ hp.2) (fun _ => hw)

lemma response [FirstCountableTopology X] [ChangeAPI]
    [Profile.WaveTheory] [Profile.PotentialTheory] (ht : Ev (q.May J W b r x t)) :
    q.d.Payload q.y q.c r x₀ x t := by
  obtain ⟨_, _, hp⟩ := h.payload
  refine ⟨⟨_, _, _, hp.limit⟩, hp.lite, hp.tends, hp.red, ?_⟩
  apply Weak.Adapter.Data.reply
    (K := q.K) (g := Shell.i ∘ q.bg) (b := b) (B := W) (d := q.kit x) (G := t.g) (F := t.f)
  have hh : Ev (Header m.φ 0.197 (q.bg x)) := h.mem.mono fun hx => h.header hx
  have ij : m.order + 2 ≤ I :=
    (Nat.add_le_add_left (by decide : 2 ≤ 100) _).trans h.studio.high.order
  have ji : m.order + 1 ≤ J :=
    (Nat.add_le_add_left (by decide : 1 ≤ 100) _).trans h.high.order
  have hg := h.tracks.of_le ij x₀ h.base
  have tend : TendsCOn (m.order + 2 : ℕ) uf (fun _ => (q.bg x).i) (q.bg x₀).i Weak.tube :=
    fun _ _ => (tendsCOn_back (WithTop.coe_le_coe.mpr le_top) hg .i _ trivial).reindex h.within
  have sub : Weak.tube ⊆ {z | rad (sp z) < 0.14} :=
    fun _ hz => (show rad (sp _) < 0.112 from hz).trans (by norm_num)
  have slice {s} (hs : Header m.φ 0.197 s) := fun z (hz : z ∈ Weak.tube) =>
    hs.base.sliced_i (show rad (sp z) < 0.14 from sub hz).le
  have op := Weak.Adapter.tube_open
  have lite : Lite uf (fun _ => (q.bg x).i) (q.bg x₀).i Weak.tube := by
    have t₂ : TendsCOn 2 uf (fun _ => (q.bg x).i) (q.bg x₀).i Weak.tube :=
      fun _ hz => (tend _ hz).of_le (by exact_mod_cast Nat.le_add_left 2 m.order)
    apply (plus_of_tends (baseLimit_of_sliced op t₂ (slice (h.header h.base)) ?_) t₂).toLite
    intro z hz
    filter_upwards [tendsto_fst.eventually hh, tendsto_snd.eventually (op.eventually_mem hz)]
      with i hs hx
    exact slice hs _ hx
  have tests := ht.mono fun ht => weak_tests_lower ht.tests h.high.covers
  refine ⟨h.order.comp, h.order.good, h.studio.seed.P_pos,
    by unfold Brief.order; omega, h.base, h.within, h.small.ev self_mem_nhdsWithin,
    zero_near h.small, zero_near h.pitch, h.wide,
    .of_forall rfl, .of_forall h.match_kit, .of_forall (cut_pos 0.198).le,
    tests.mono (fun h => h.lens), tend, lite, hp.lite.mono op sub,
    hh.mono (fun hs => hs.live), h.safe.mono (fun hs => hs.live),
    ?_, ?_, tests.mono (fun h => h.read.tiny)⟩
  · filter_upwards [h.mem] with i hx z hz
    exact (contDiffAt_met ((h.tracks _ hx z hz).contDiffAt.of_le
      (by exact_mod_cast le_trans (Nat.le_succ _) ij))).contDiffWithinAt
  · filter_upwards [ht] with i ht z hz
    exact (contDiffAt_met ((ht.isCd.contDiffAt hz).of_le
      (by exact_mod_cast ji))).contDiffWithinAt

end Ride

/-! ## Hiring -/

open TopologicalSpace

namespace Book

variable (h : q.Book J I)
include h

lemma ready [SiteBridge] [HeaderWorld] [HeaderFace] [HeaderStrong] [Armor.API] [Flight.PayloadAPI]
    [T2Space X] (hz : Zooming W b r) :
    Ev ((q.panel r).Ready m q.lot (q.MayTurn J W b r)) := by
  have all : Ev (∀ x ∈ (q.panel r).K, ∀ l t, q.MayTurn J W b r x l t →
      Header m.φ 0.197 t ∧
      (|(q.panel r).pin x| = 1 → ¬∃ e, Tangency m.φ.zone q.d.s.p t.g e) ∧
      (q.May J W b r x t → ∀ p, q.d.won x t p → Assets m .top ⟨t, p⟩)) := by
    apply ev_forall.mpr; intro x
    apply ev_imp.mpr; intro hx
    apply ev_forall.mpr; intro l
    apply ev_forall.mpr; intro t
    apply ev_imp.mpr; intro ht
    have mem : Ev (x ∈ q.K) := hx.mono fun hx => hx.1
    obtain ⟨x₀, h₀, near⟩ := h.order.comp.exists_near mem
    have ride : q.Ride J I W b r x₀ x t := ⟨h, hz, h₀, hx, near, ht.mono fun ht => ⟨_, ht⟩⟩
    exact ride.safe.and (ride.strict.and (ev_imp.mpr ride.assets))
  filter_upwards [all, hz.small.ev self_mem_nhdsWithin] with i ha hr
  have sub : (q.panel r).K ⊆ q.K := fun _ hx => hx.1
  have comp := h.order.comp
  exact {
    compact := comp.of_isClosed_subset
      (h.order.cont.fst.abs.preimage_isClosed_of_isClosed comp.isClosed isClosed_Iic) sub
    subset := sub
    cont := (h.order.cont.fst.div_const _).mono sub
    pos := h.studio.seed.p_pos
    period := fun _ _ => rfl
    rad := by norm_num [panel]
    plus := by norm_num [panel]
    kind := fun _ _ => show Render.SameCutKind (cut 0.196) (cut 0.198) from
      .inl ⟨⟨cut_pos _, cut_lt_one (by norm_num)⟩, cut_pos _, cut_lt_one (by norm_num)⟩
    cap := fun _ _ => (cut_lt (a := 0.196) (b := 0.198)).le
    pref := fun _ hx => h.studio.pref (h.maps hx.1) hr
    header := fun _ hx _ _ _ ht => (ha _ hx _ _ ht).1
    strict := fun _ hx he _ _ _ ht => (ha _ hx _ _ ht).2.1 he
    assets := fun _ hx _ ht => (ha _ hx _ _ ht).2.2 (by rwa [← turn_iff])
  }

omit h [SiteCore] in
lemma zoom {P : ℝ → ℝ → ℝ → Prop}
    (h : ∀ W ≥ 1, ∃ᶠ b in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioc 0 b, P W b r) :
    ∃ W b r : Hy ℝ, Zooming W b r ∧ Ev (P W b r) := by
  have fr : ∃ᶠ z in scales, ∃ r ∈ Ioc 0 z.2, P z.1 z.2 r := by
    intro no
    obtain ⟨W, hW, hn⟩ := ((eventually_ge_atTop 1).and no.curry).exists
    exact h W hW hn
  by_contra no
  apply fr
  exact eventually_iff_near.mpr fun z hz => ev_not.mpr fun hp => by
    obtain ⟨r, hr⟩ := ev_exists.mp hp
    have hb : Near (𝓝[>] 0) z.2 := tendsto_snd.comp hz.tendsto
    exact no ⟨_, _, r, ⟨tendsto_fst.comp hz.tendsto, hb, small_near hb (hr.mono fun h => h.1)⟩,
      hr.mono fun h => h.2⟩

theorem trouble [HeaderWorld] [HeaderFace] [HeaderStrong]
    [SiteBridge] [AccessAPI] [Armor.API] [Flight.PayloadAPI] [Damping.TransferAPI]
    [Profile.WaveTheory] [Profile.PotentialTheory] [ChangeAPI]
    [MetrizableSpace X] [Nonempty X] [SecondCountableTopology X]
    {n} (supply : Supply m n J I) (surgeon : Surgeon m n J)
    (no : ¬∃ s, Medal m n .top 0.196 s) :
    ∃ r u, q.d.Trouble q.K q.y q.c r u := by
  obtain ⟨i, hi, pay⟩ := supply.placement
  have frequent := pay.weak _ h.deal.bound _ _ (weak_ramp h.request)
  obtain ⟨W, b, r, hz, hp⟩ : ∃ W b r : Hy ℝ, Zooming W b r ∧
      Ev (Placement.HasWeak J i m.θ.S (· + Probe.toll) W b r (ramp q.lot)) := by
    refine zoom (P := fun W b r => Placement.HasWeak J i m.θ.S (· + Probe.toll) W b r (ramp q.lot))
      fun W hW => ((frequent W hW).and_eventually loose_width).mono ?_
    rintro b ⟨⟨r, hr, hp⟩, loose⟩
    exact ⟨r, (loose J h.high.length hr).2, hp⟩
  have bad : Ev (∃ u : Bad X, u.Legal m.φ 0.196 q.d.s.p m.order
      (q.panel r).K (q.panel r).pin q.d.won ∧
      ∀ t ∈ u.T, q.May J W b r (u.σ t) (u.shell t)) := by
    filter_upwards [hp, h.ready hz, hz.small.ev self_mem_nhdsWithin] with k hp ready hr
    exact (Panel.weak h.high surgeon hr hi ready hp).resolve_left
      fun ⟨_, _, s, hs, _⟩ => no ⟨s, hs⟩
  obtain ⟨u, hu⟩ := ev_exists.mp bad
  refine ⟨r, u, hz.small, hu.mono fun h => h.1, ?_⟩
  intro x₀ h₀ t ht near
  have leaf : Ev (q.May J W b r (u.σ t) (u.shell t)) :=
    (hu.and ht).mono fun h => h.1.2 _ h.2
  have ride : q.Ride J I W b r x₀ (u.σ t) (u.shell t) :=
    ⟨h, hz, h₀, (hu.and ht).mono (fun h => h.1.1.maps h.2), near,
      leaf.mono fun h => ⟨1, (turn_iff ..).mpr h⟩⟩
  exact ride.response leaf

end Book
end Ticket

theorem hire [HeaderWorld] [HeaderFace] [HeaderStrong]
    [SiteBridge] [AccessAPI] [Armor.API] [Flight.PayloadAPI] [Damping.TransferAPI]
    [Profile.WaveTheory] [Profile.PotentialTheory] [ChangeAPI]
    [Flight.EnvelopeAPI] [BeamAPI] [FocusClearAPI] [Build.WindAPI]
    {d : Desk m} {a J I n} (studio : d.Studio a I) (high : High m J)
    (supply : Supply m n J I) (surgeon : Surgeon m n J)
    (no : ¬∃ s, Medal m n .top 0.196 s) :
    d.Hire := by
  refine ⟨studio.toBase, fun c hc => ?_⟩
  obtain ⟨P, B, rfl, deal⟩ := studio.offer hc
  refine ⟨_, deal.viable, ?_⟩
  intro X _ _ _ K y cast order
  have book : (Ticket.mk d a P B K y cast).Book J I := ⟨studio, deal, order, high⟩
  exact book.trouble supply surgeon no

end Desk

public theorem transition [SiteCore] [HeaderWorld] [HeaderFace] [HeaderStrong]
    [SiteBridge] [AccessAPI] [Armor.API] [Flight.PayloadAPI] [Damping.TransferAPI]
    [Profile.WaveTheory] [Profile.PotentialTheory] [ChangeAPI]
    [Flight.EnvelopeAPI] [BeamAPI] [FocusClearAPI] [Build.WindAPI]
    [ClockAPI] [Sector.API] [Pin.SignAPI] [Flight.RecutAPI] [StrongLaw] [WeakLaw] :
    TransitionAPI where
  reach m _ _ _ _ hm high weak strong host surgeon := by
    have room := allegro hm high weak.le strong host surgeon
    obtain ⟨d, _, studio⟩ := Desk.studio hm (high.mono weak.le) (Nat.le_of_succ_le weak.top) room
    by_contra no
    exact WeakLaw.exclude m d hm (Desk.hire studio high weak surgeon no)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Mirror.transition

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Mirror
