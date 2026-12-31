module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.StampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Scanner
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.SpaceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.IVEastRebaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskSight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLease
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Voltage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Tactic.ScopedNS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Camera

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Endowing a family of stamps with a scanner

Choose uniform field capture over the disk. The damping settings are
already fixed, and we just recenter to restore the gauge (even when
scanning a nearby site outside the laser disk). We'll have a stable
station both before and after recentering; keeping track of both of
these stations makes persistence easy.
-/

set_option autoImplicit false

noncomputable section

/-!
## Reading the west station field

Extend the spacetime chamber data to a field on the
whole torus: saturate pointwise and extend by clipping the coordinates.
Only inside the chamber does the decoded metric have to match the
spacetime. This prescription reads nearby spacetimes too.
-/

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open _root_.Filter _root_.Set Cyl SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

variable {p k : ℕ} {g : Fabric} {c : East.Capture}

abbrev Packed (p k : ℕ) (g : Fabric) := (Cyc.gauge p k).mem g

theorem Packed.echo (h : Packed p k g) : Echo p g :=
  let ⟨_, b⟩ := h
  b.1

theorem Packed.lower {j : ℕ} (h : Packed p k g) (hj : j ≤ k) :
    Packed p j g :=
  by simpa [Packed] using (Cyc.lower hj (Cyc.mk g h)).mem

theorem Packed.near (h : Packed p k g) :
    ∀ᶠ f in (Cyc.gauge p k).around g, Packed p k f :=
  (Cyc.valid ..).around_mem h

theorem Packed.view (h : Packed p k g) :
    TendsCOn k ((Cyc.gauge p k).around g) gi (gi g) univ := by
  have hf : (cdGauge k).Tendsto id ((Cyc.gauge p k).around g) g :=
    fun _ he => ((Cyc.valid p k).around_ball he).mono fun _ b => b.2
  have hc := of_cdGauge_tendsto (by simpa using (Cyc.mk g h).isCd) hf
  exact tendsCOn_back (WithTop.coe_le_coe.mpr le_top) hc .i

def Clear (c : East.Capture) (g : Fabric) : Prop :=
  ∀ z, sp z ∈ ki → c.Sharp (gi g z)

private def slab (P : ℝ) := txCLE 3 '' (Icc 0 (0 + P) ×ˢ ki)

private theorem slab_compact (P : ℝ) : IsCompact (slab P) :=
  (isCompact_Icc.prod (isCompact_rad_le _)).image (txCLE 3).continuous

private theorem slab_mem {P : ℝ} {z} (h : z ∈ slab P) : sp z ∈ ki := by
  rcases h with ⟨⟨t, x⟩, ⟨_, hx⟩, rfl⟩
  rw [txCLE_apply, sp_tx]; exact hx

private theorem of_slab (hp : 0 < shift p) (he : Echo p g)
    (h : ∀ z ∈ slab (shift p), c.Sharp (gi g z)) : Clear c g := by
  intro z hz
  have per : Function.Periodic (fun t => gi g (tx t (sp z))) (shift p) := fun t => by
    simpa [← tx_add] using he.back .i (tx t (sp z))
  obtain ⟨t, ht, eq⟩ := (per.image_Icc hp 0).symm.subset (mem_range_self (z 0))
  simp only [tx_sp] at eq
  rw [← eq]
  exact h _ ⟨(t, _), ⟨ht, hz⟩, txCLE_apply _⟩

theorem Packed.clear (h : Packed p k g) (hp : 0 < shift p) (hc : Clear c g) :
    ∀ᶠ f in (Cyc.gauge p k).around g, Clear c f := by
  have hs : ∀ᶠ f in (Cyc.gauge p k).around g, ∀ z ∈ slab (shift p), c.Sharp (gi f z) := by
    apply (slab_compact _).eventually_forall_within
    intro z hz
    exact ((h.view z trivial).tendsto.mono_left
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)).eventually
      (c.isOpen_sharp.eventually_mem (hc _ (slab_mem hz)))
  exact (h.near.and hs).mono fun _ p => of_slab hp p.1.echo p.2

/-- Capture the chamber data with one fixed smooth device over a
compact family of spacetimes. -/
theorem capture [ClipAPI] {X : Type} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → Fabric}
    (hp : 0 < shift p)
    (hf : ∀ x ∈ K, Packed p k (f x))
    (hc : ∀ x ∈ K, Tendsto f (𝓝[K] x) ((Cyc.gauge p k).around (f x)))
    (hs : ∀ x ∈ K, ∀ z, sp z ∈ ki → Sliced (gi (f x) z)) :
    ∃ c : East.Capture, c.Valid ∧ ∀ x ∈ K, Clear c (f x) := by
  let S := K ×ˢ slab (shift p)
  have ct : ContinuousOn (fun w => gi (f w.1) w.2) S := by
    rintro ⟨x, z⟩ ⟨hx, _⟩
    rw [ContinuousWithinAt, nhdsWithin_prod_eq]
    have hm : Tendsto id (𝓝[slab (shift p)] z) (𝓝 z) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ht := ((hf x hx).view z trivial).tendsto.comp ((hc x hx).prodMap hm)
    exact ht
  have hi := (hK.prod (slab_compact _)).image_of_continuousOn ct
  obtain ⟨_, c, _, good, sharp⟩ := (East.Capture.exists_sharp hi (by
    rintro _ ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    exact hs x hx z (slab_mem hz))).exists
  exact ⟨c, good, fun x hx => of_slab hp (hf x hx).echo
    (fun z hz => sharp _ ⟨(x, z), ⟨hx, hz⟩, rfl⟩)⟩

private def bend (z : V 4) := tx (z 0) (PDE.clipRad 0.2 0.3 (sp z))

private theorem smooth : ContDiff ℝ ∞ bend :=
  (contDiff_apply ℝ ℝ 0).tx
    ((PDE.contDiff_clipRad (by norm_num) (by norm_num) (by norm_num)).comp contDiff_sp)

/-- West station field. -/
def field (c : East.Capture) (g : Fabric) : U :=
  Ground.curry (c.snap ∘ gi g ∘ bend)

theorem ready (hc : c.Valid) (g) : Ready c.γ univ (field c g) :=
  fun _ _ _ => hc.safe _

theorem Clear.same (h : Clear c g) (z) (hz : sp z ∈ ki) :
    gi g z = Reduced.decode ((field c g).uncurry z) := by
  have : rad (sp z) ≤ 0.2 := le_trans hz (by norm_num)
  rw [field, Ground.uncurry_curry, Function.comp_apply, Function.comp_apply, bend,
    PDE.clipRad_eq (by norm_num) (by norm_num) (by norm_num) this, tx_sp]
  exact ((h z hz).decode (back_symm ..)).symm

private theorem per (c : East.Capture) (g : Fabric) : (field c g).Per univ :=
  fun t _ x i => by
    have e : PDE.clipRad 0.2 0.3 (x + Micro.grid i) = PDE.clipRad 0.2 0.3 x :=
      PDE.isPeriodic_clipRad _ _ x i
    simp [field, Ground.curry, bend, e]

theorem Packed.periodic (h : Packed p k g) (c : East.Capture) :
    Function.Periodic (field c g) (shift p) := by
  intro t
  funext x
  simp [field, Ground.curry, bend]
  apply congrArg c.snap
  simpa only [← tx_add, add_zero] using h.echo.back .i (tx t (PDE.clipRad 0.2 0.3 x))

theorem Packed.tends (h : Packed p k g) (hc : c.Valid) :
    TendsCOn k ((Cyc.gauge p k).around g) (fun f => (field c f).uncurry)
      (field c g).uncurry univ := by
  have le : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  simp only [field, Ground.uncurry_curry]
  intro z _
  exact (((smooth.of_le le).contDiffAt (x := z)).tendsCAt.andThen
    (h.view _ trivial)).andThen (hc.cd.of_le le).contDiffAt.tendsCAt

theorem Packed.profile (h : Packed p k g) (hc : c.Valid) :
    Profile k (field c g) :=
  ⟨contDiff_iff_contDiffAt.mpr (fun z => (h.tends hc z trivial).contDiffAt),
    fun t => per c g t trivial⟩

theorem Packed.iso [Bank.SpaceAPI] (h : Packed p k g)
    (hp : 0 < shift p) (hc : c.Valid) :
    (Iso k univ).Tendsto (field c) ((Cyc.gauge p k).around g) (field c g) :=
  fun _ he => ((Bank.SpaceAPI.tendsto_cyclic hp (h.tends hc)
    (h.near.mono fun _ hf => ⟨per _ _, hf.periodic c⟩)
    ⟨per _ _, h.periodic c⟩).2 _ he).mono fun _ hi => hi.2

end

/-! ## The two stations -/

section
open scoped Ultra.UPar
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open Stabilization Stabilization.Branching.Cal Cyl Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology FastInstances

variable {θ : Turf} {d p : ℕ} {c : East.Capture} {s : Setup} {g : Fabric}

abbrev scanning (p : ℕ) (c : East.Capture) (s : Setup) (a : Emitter d) (b : Receiver d) :
    Scanner d :=
  ⟨p, c.γ, fun g => s.recenter (-1) (field c g), field c, a, b⟩

abbrev height (θ : Turf) := 90 * θ.S / 100

theorem high (h : θ.Valid) : 600000 + 1 ≤ height θ := by
  unfold height; upar at h.tower

structure Both (θ : Turf) (p : ℕ) (c : East.Capture) (s : Setup) (g : Fabric) : Prop where
  camera : c.Valid
  clear : Clear c g
  packed : Packed p (height θ) g
  first : West.Stable θ c.γ (shift p) (height θ) s (field c g)
  second : West.Stable θ c.γ (shift p) 600000 (s.recenter (-1) (field c g)) (field c g)

namespace Both

variable [Bank.SpaceAPI] [West.BaseAPI]
  (h : Both θ p c s g) {f : Hy Fabric}
include h

theorem close (hf : Near ((Cyc.gauge p (height θ)).around g) f) :
    West.Close (shift p) (height θ) s (field c g) s (field c f) := by
  have pack : Ev (Packed p (height θ) f) := hf h.packed.near
  refine { h.first.toBase.close_self with
    profile := pack.mono fun q => q.profile h.camera
    periodic := pack.mono fun q => q.periodic c
    field := ?_ }
  have := h.packed.iso (zero_lt_one.trans_le h.first.one) h.camera
  exact Iso_valid.evValid.little_one.mpr fun ε he => hf (this ε he)

variable [Ha.RebaseAPI]

theorem close₂ (hf : Near ((Cyc.gauge p (height θ)).around g) f) :
    West.Close (shift p) 600000 (s.recenter (-1) (field c g)) (field c g)
      (s.recenter (-1) (field c f)) (field c f) :=
  have hi := high h.first.valid
  (h.first.toBase.mono (by decide) hi).recenter_close (ready h.camera g) ((h.close hf).lower hi)

theorem near : ∀ᶠ f in (Cyc.gauge p (height θ)).around g, Both θ p c s f := by
  have := Scanner.around_countable (Cyc.valid p (height θ)) g
  refine eventually_iff_near.mpr fun x hx => ?_
  have pack : Ev (Packed p (height θ) x) := hx h.packed.near
  have sharp : Ev (Clear c x) :=
    hx (h.packed.clear (zero_lt_one.trans_le h.first.one) h.clear)
  filter_upwards [sharp, pack, h.first.persist (h.close hx), h.second.persist (h.close₂ hx)]
    with _ clear pk fst snd
  exact ⟨h.camera, clear, pk, fst, snd⟩

theorem valid {a : Emitter d} {b : Receiver d} (sa : a.Good) (sb : b.Good) :
    (scanning p c s a b).Valid θ g :=
  ⟨h.second, sa, sb, ready h.camera g, s.C_recenter .., h.clear.same, h.close₂⟩

end Both

/-! ## Reading an actual station -/

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] {e : Env}

abbrev Station (e : Env) (s : Console e.θ) := Fitted e true s

namespace Station

variable {s : Console e.θ} (h : Station e s)
include h

theorem glued (z) (hz : sp z ∈ ki) :
    gi s.site.g z = Reduced.decode (s.u.uncurry z) :=
  h.latch.deck.duet.story.mantle.i z hz

theorem period : s.P = shift s.site.p :=
  h.latch.deck.duet.story.period

theorem valid : e.θ.Valid :=
  h.latch.deck.duet.story.legit.farm.turf

theorem one : 1 ≤ s.P :=
  h.latch.deck.duet.play.one

theorem fine [SightAPI] : Packed s.site.p (98 * e.θ.S / 100) s.site.g :=
  Cyc.mem_of_echo h.good.header.p_pos h.good.header.echo h.latch.deck.cd

variable [PaletteAPI]

theorem sliced (z) (hz : sp z ∈ ki) : Sliced (gi s.site.g z) := by
  rw [h.glued z hz, Reduced.sliced_decode]
  exact h.latch.palette.outline.fort.hallI.good _ _ hz

theorem same (hc : Clear c s.site.g) (t) :
    EqOn (field c s.site.g t) (s.u t) ki := by
  intro x hx
  have ht : sp (tx t x) ∈ ki := by simpa
  have aux q (hq : gi s.site.g (tx t x) = Reduced.decode q) :
      Reduced.encode (gi s.site.g (tx t x)) = q := by
    have hs := h.sliced _ ht
    rw [hq] at hs ⊢
    exact Reduced.encode_decode ((Reduced.sliced_decode _).mp hs)
  simpa only [uncurry_tx] using
    (aux _ (hc.same _ ht)).symm.trans (aux _ (h.glued _ ht))

theorem initial (hv : c.Valid) (hc : Clear c s.site.g) :
    West.Stable e.θ c.γ (shift s.site.p) (height e.θ) s.setup s.u := by
  have fort := h.latch.palette.outline.fort
  have armor := fort.armorI
  rw [← h.period]
  refine ⟨⟨h.valid, (Nat.le_succ _).trans (high h.valid), h.one, ?_, ?_,
    armor.damped, armor.zephyr⟩, armor.stable⟩
  · simpa only [height, Nat.mul_comm 90] using fort.hallI
  · intro t x hx
    rw [← h.same hc _ hx]
    exact ready hv _ t x trivial

theorem zero [BarrierAPI] (t x) (hx : x ∈ ki) :
    s.setup.shrink.C s.u t x = 0 :=
  (h.latch.palette.outline.fort.clear (by
    exact_mod_cast show 1000000 ≤ e.θ.S * 90 / 100 from by upar at h.valid.tower)).1 t x hx

variable [SightAPI] [BarrierAPI] [West.BaseAPI] [Ha.RebaseAPI]
  (hv : c.Valid) (hc : Clear c s.site.g)
include hv hc

local notation "u*" => field c s.site.g

theorem adjust :
    Both e.θ s.site.p c s.setup s.site.g ∧
      ∀ t, ∀ x ∈ ki, s.setup.localS t x = (s.setup.recenter (-1) u*).localS t x := by
  have pk : Packed s.site.p (height e.θ) s.site.g :=
    h.fine.lower (by unfold height; omega)
  obtain ⟨first, eq⟩ := (h.initial hv hc).change_extension
    (pk.profile hv) (pk.periodic c) (fun t _ hx => (h.same hc t hx).symm)
  have zero t x (hx : x ∈ ki) : s.setup.shrink.C u* t x = 0 :=
    (eq _ _ hx).symm.trans (h.zero t x hx)
  exact ⟨⟨hv, hc, pk, first, (first.mono (by decide) (high h.valid)).recenter
    (ready hv _) le_rfl zero⟩, fun t x hx => by
      rw [Setup.recenter_localS]
      change _ = s.setup.localS t x + PDE.Ein.target (-s.setup.shrink.C u* t x)
      rw [zero t x hx, neg_zero]
      exact (add_zero _).symm⟩

variable [ClipAPI]
local notation "r*" => s.setup.recenter (-1) u*

/-- Compatibility with equations in the scanner's station.
Inside the chamber, only the damping-zero unmodified raw operator
is needed. -/
theorem matched :
    Conversion.Matched s.toTake (West.ret c.γ (shift s.site.p) West.cut r* u*) := by
  obtain ⟨both, hs⟩ := h.adjust hv hc
  refine ⟨rfl, h.period.symm, fun w t x hx => ?_⟩
  change (Reactor.machine c.γ (West.cell r* u*)).raw w t x = _
  rw [Reactor.machine_raw, Take.dF, h.latch.deck.cues.k, He.Damp.op_off,
    add_zero, h.latch.deck.duet.play.shrink]
  have clip : MatchClip c.γ (r*).shrink u* :=
    ClipAPI.match_ready (ready hv _) (fun _ _ => trivial)
  refine (clip.deval (ready hv _ t x trivial)).trans ?_
  exact (Ha.RebaseAPI.dF ((h.initial hv hc).mono le_rfl (by
    exact (Nat.le_succ _).trans (high h.valid)))
    both.second ⟨_, rfl⟩ (fun t _ hx => (h.same hc t hx).symm) hs w t x hx).symm

theorem actual [Bank.SpaceAPI] {a : Emitter d} {b : Receiver d} {y}
    (disk : y ∈ disk) (st : Stamp e.farm s.site.shell s.toTake a b y) :
    (scanning s.site.p c s.setup a b).Actual e.farm s.site.shell s.toTake y :=
  have both := (h.adjust hv hc).1
  ⟨both.valid st.send st.recv, both.near.mono (fun _ q => q.valid st.send st.recv),
    disk, h.latch.deck.duet.play.toBasic, h.latch.ready, h.same hc,
    h.latch.deck.cues.hem.laid.inside, h.matched hv hc, st⟩

end Station

/-- Apply scanner results all over the gain disk. -/
public theorem assembly [ClipAPI] [PaletteAPI] [BarrierAPI] [SightAPI]
    [West.BaseAPI] [Ha.RebaseAPI] [Bank.SpaceAPI] [PencilAPI]
    [Conversion.API] [Stab.StateAPI] [Return.API] [PinAPI] [LawAPI] :
    StampAPI where
  assemble {e} {p s} h := by
    have stations x (hx : x ∈ disk) : Station e (s x) := h.fitted x hx
    have one : 1 ≤ shift p := by
      have z : (0 : Mat e.n) ∈ disk := by simp [disk]
      rw [← h.period 0 z, ← (stations 0 z).period]
      exact (stations 0 z).one
    have fine x (hx : x ∈ disk) :
        Packed p (98 * e.θ.S / 100) (s x).site.g := by
      rw [← h.period x hx]; exact (stations x hx).fine
    obtain ⟨c, hv, hc⟩ := capture (isCompact_closedBall ..) (zero_lt_one.trans_le one)
      fine h.continuous fun x hx => (stations x hx).sliced
    obtain ⟨a, b, st⟩ := h.stamp
    let scan := scanning p c (s 0).setup a b
    have act x (hx : x ∈ disk) :
        scan.Actual e.farm (s x).site.shell (s x).toTake x := by
      have := (stations x hx).actual hv (hc x hx) hx (st x hx)
      rwa [h.period x hx, h.setup x hx] at this
    exact ⟨⟨p, fun x => (s x).site.shell, scan.G⟩, ⟨one, fun x hx =>
      ⟨h.period x hx, fine x hx, h.continuous x hx, (act x hx).close, (act x hx).vicinity⟩⟩,
      fun x hx => (act x hx).lights, fun _ => rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Pole.Camera.assembly

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Camera
