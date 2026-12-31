module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacLoader
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.StabPhiCross
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Room.Residual
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopResponseAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Rerecord
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Room

open scoped Names

open_stabilization_methods

/-!
# Reset residual estimates and profile construction
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 2048

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Set Branching.Ground SmoothBranching.Ground Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Phi Branching.Micro SmoothBranching.Micro
open scoped SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

/-!
## Assembling the ordinary profiles

Supplies `StackAPI`. To enter the budgeted cube estimates from ordinary
profiles, the devices are:

* low period and settings bounds (`compress`);
* `Take.Familiar`: entering `Report` as long as we have `CheckB`;
* near-reference lens compactness, for deeper estimates involving
  evolution and/or cusp matching (`secure`).

Also set up the one-axis method here for comparing messages. See Hc, Hf.
-/

section BandSection

variable {θ : Turf} {B : Hy Ultra.Box}

local notation "pt" => Box.unit ∅

theorem point_dim (k : ℕ) : Ev ((pt).dim ≤ k) :=
  .of_forall (Nat.zero_le _)

theorem unif_box {E : Type} [AddCommGroup E] [Module ℝ E] {g : Gauge E} (hg : g.Valid)
    {x : E} (hx : g.mem x) :
    x ≲g[g.box B] 1 :=
  (hg.bound_const hx).const_box hg.evValid _

theorem norm_box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) :
    z ≲g[Gauge.ofNorm.box B] 1 :=
  unif_box Gauge.ofNorm_valid ⟨_, le_rfl⟩

section

variable {k : ℕ} {τ : Take θ} {p : Props}

/-- Conditions with a fixed standard reference, without slots or renewal;
we use this also on straight lines of fields. -/
structure Snip (p : Props) (τ : Take θ) (k : ℕ) (w : Take θ) : Prop where
  period : w.P = τ.P
  damp : w.damp = τ.damp
  cut : w.cut = τ.cut
  shrink : w.scene = w.setup.shrink
  keys : τ.setup.Keys w.setup
  studio : StudioI w.scene w.damp w.k w.u k w.P
  ready : Ready p.γ ki w.u

variable [Cusp.Engine] {w : HC (Take θ)}

theorem compress [RegAPI] (ref : τ.Live k) (l : θ.pct 89 ≤ k)
    (d : Ev (B.dim ≤ θ.B)) (h : Ev (B.At (Snip p τ k w)))
    (two : Ev (∃ a b : ℝ, B.At (w.k = a ∨ w.k = b)))
    (freq : w.k⁻¹ ≲g[Gauge.ofNorm.box B] 1)
    (wires : w.setup.wires ≲g[(Setup.iso k).box B] 1)
    (low : w.u ≲g[(Low θ θ.xlo univ).box B] 1) :
    Cloth .base B p k w := by
  have hw : w.u ≲g[(Iso 1 univ).box B] 1 := low.fit_box_iso (by turf_pay ref.valid)
  have hc : Ev (B.At (w.u.Class 2 univ)) :=
    low.fit_box_mem.mono fun g _ hv => low_class ref.valid (g hv)
  exact {
    valid := ref.valid
    dim := d
    level := l
    slow := ⟨⟨_, .of_forall rfl⟩, ⟨_, .of_forall rfl⟩,
      Budget.base.of_bound (.const _), Budget.base.of_bound (.const _)⟩
    period := ⟨_, ref.one, h.mono (fun g _ hv => (g hv).period)⟩
    damp := ⟨_, h.mono (fun g _ hv => (g hv).damp)⟩
    cut := ⟨_, ref.reg.pos, h.mono (fun g _ hv => (g hv).cut)⟩
    two := two
    freq := freq
    shrink := h.mono fun g _ hv => (g hv).shrink
    keys := ⟨_, h.mono (fun g _ hv => (g hv).keys)⟩
    studio := h.mono fun g _ hv => (g hv).studio
    wires := wires
    ready := h.mono fun g _ hv => (g hv).ready
    smooth := hc
    per := low.fit_box_mem.mono fun g _ hv => WS_per (g hv).choose_spec
    low := low
    values := fun _ _ _ hs => (hw.vertex hs).al_value _ _
    touch := ⟨univ, .of_forall (fun _ => subset_univ _), fun s _ hs _ =>
      ((hw.vertex hs).iso_j1
        ((ev_at.mp hc s hs).mono fun g => g.of_le (by decide)) (.of_forall .univ)).al_value _ _⟩ }

structure Slip (τ : Take θ) (k : ℕ) (σ : Hy (Take θ)) : Prop where
  live : Ev (σ.Live k)
  period : Ev (σ.P = τ.P)
  damp : Ev (σ.damp = τ.damp)
  cut : Ev (σ.cut = τ.cut)
  keys : Ev (τ.setup.Keys σ.setup)
  wires : σ.setup.wires - τ.setup.wires ≺₀g[Setup.iso k] 1
  low : σ.u - τ.u ≺₀g[Low θ θ.xlo univ] 1

variable {σ : Hy (Take θ)}

theorem Slip.snip {C : ℝ} (h : Slip τ k σ) (hc : Ev (CheckB p σ C)) :
    Ev (Snip p τ k σ) :=
  filter_all _i => ⟨¡(h.period), ¡(h.damp), ¡(h.cut), (¡(h.live)).shrink, ¡(h.keys),
    (¡(h.live)).studio, (¡hc).ready⟩

theorem Slip.home [RegAPI] (h : Slip τ k σ) (ref : τ.Live k) (l : θ.pct 89 ≤ k) :
    τ.Home σ := by
  have e : 500000 ≤ k := le_trans (by turf_pay ref.valid) l
  exact {
    ref := ref.of_le (by exact_mod_cast e)
    actual := h.live.mono fun g => g.of_le (by exact_mod_cast e)
    period := h.period
    damp := h.damp
    keys := h.keys
    wires := h.wires.map (.of_forall fun _ g => Setup.iso_of_le g e)
    field := h.low.fit_iso (by turf_pay ref.valid) }

theorem Slip.refl (h : τ.Live k) : Slip τ k τ :=
  ⟨.of_forall h, .of_forall rfl, .of_forall rfl, .of_forall rfl, .of_forall (.refl _),
    wiresOK.zero.congr (.of_forall (sub_self _).symm),
    WS_evValid.zero.congr (.of_forall (sub_self _).symm)⟩

theorem Slip.congr {z : Hy (Take θ)} (h : Slip τ k σ) (e : Ev (σ = z)) :
    Slip τ k z where
  live := filter_all _i => (¡e) ▸ ¡(h.live)
  period := filter_all _i => (¡e) ▸ ¡(h.period)
  damp := filter_all _i => (¡e) ▸ ¡(h.damp)
  cut := filter_all _i => (¡e) ▸ ¡(h.cut)
  keys := filter_all _i => (¡e) ▸ ¡(h.keys)
  wires := h.wires.congr (e.mono fun e => congrArg (fun t => t.setup.wires - τ.setup.wires) e)
  low := h.low.congr (e.mono fun e => congrArg (fun t => t.u - τ.u) e)

theorem neighborSlip (h : Neighbor τ σ) : Slip τ (2 * θ.S) σ :=
  ⟨h.basic.mono (fun g => g.toLive.of_le le_top), h.fixed.mono And.left,
    h.fixed.mono (·.2.2), h.fixed.mono (·.2.1), h.keys, h.wires, h.low⟩

theorem variantSlip (v : θ.Valid) (h : Variant p τ σ) : Slip τ (θ.pct 90) σ :=
  ⟨h.live, h.fixed.mono And.left, h.fixed.mono (·.2.2.1), h.fixed.mono (·.2.1),
    h.setup.keys, h.setup.wires, h.low.ws_of_le (by turf_pay v) le_rfl⟩

theorem wires (h : τ.Live k) : (Setup.iso k).mem τ.setup.wires :=
  h.studio.setup.iso

variable [RegAPI]

theorem trial (h : Original p τ) : Trial p τ :=
  ⟨h.live, h.check, iso_ws h.iso h.live.per (by turf_pay h.live.valid)⟩

variable [FamiliarAPI] [RunAPI]

theorem engage {C : ℝ} (ref : τ.Live k) (l : θ.pct 89 ≤ k)
    (d : Ev (B.dim ≤ θ.B))
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Slip τ k (vertex s w))
    (hc : Ev (B.At (CheckB p w C)))
    (two : Ev (∃ a b : ℝ, B.At (w.k = a ∨ w.k = b)))
    (freq : w.k⁻¹ ≲g[Gauge.ofNorm.box B] 1)
    (wired : w.setup.wires ≲g[(Setup.iso k).box B] 1)
    (low : w.u ≲g[(Low θ θ.xlo univ).box B] 1) :
    PulseBoard .base B p k w where
  toCloth := compress ref l d (ev_at.mpr fun s hs => (h s hs).snip (ev_at.mp hc s hs))
    two freq wired low
  periodic := ev_at.mpr fun s hs => (h s hs).live.mono fun g => g.period
  report s hs := ((h s hs).home ref l).report (ev_at.mp hc s hs)

theorem pulse (h : Trial p τ) : PulseBoard .base pt p (θ.pct 90) τ :=
  let ⟨_, hc⟩ := h.check
  engage h.live (by turf_pay h.live.valid) (point_dim _) (fun _ _ => .refl h.live)
    (.of_forall (fun _ => hc)) (.of_forall ⟨τ.k, τ.k, fun _ _ => .inl rfl⟩)
    (norm_box _) (unif_box Setup.iso_valid (wires h.live))
    (unif_box WS_valid h.low)

/-- Enter the cube estimates with precisely the same setting and low-field
levels on a one-axis link, for comparing two messages. -/
theorem vine (g : Original p τ) (h : Variant p τ σ) :
    Filter.Eventually (fun B => PulseBoard .base B p (θ.pct 90) (daisy τ σ)) (buds .base) := by
  let z : HC (Take θ) := daisy τ σ
  have q := pulse (trial g)
  have s := variantSlip g.live.valid h
  have w := wiresOK.vine (x := z.setup.wires) q.wires.of_const_box s.wires
  have l := WS_evValid.vine (x := z.u) q.low.of_const_box s.low
  obtain ⟨a, ha⟩ := g.check
  obtain ⟨c, hc⟩ := h.check
  filter_upwards [eventually_bud _, w, l] with B b w l
  have e : Ev (B.At (z.k = τ.k)) := (ev_at_singleton b.axes).mpr
    ⟨.of_forall rfl, h.fixed.mono (·.2.2.2)⟩
  refine engage (C := max a c) g.live (by turf_pay g.live.valid) ?_ ?_ ?_ ?_ ?_ w l
  · filter_upwards [b.axes] with _ e
    unfold Box.dim
    rw [e, Finset.card_singleton]; turf_pay g.live.valid
  · intro t ht
    rcases b.split ht with e|e
    · exact (Slip.refl g.live).congr (filter_all _i => congrArg (fun a => vertex a z) (¡e).symm)
    · exact s.congr (filter_all _i => congrArg (fun a => vertex a z) (¡e).symm)
  · exact (ev_at_singleton b.axes).mpr ⟨.of_forall (raise_check ha (le_max_left ..)),
      hc.mono fun g => raise_check g (le_max_right ..)⟩
  · exact e.mono fun f => ⟨τ.k, τ.k, fun _ hv => .inl (f hv)⟩
  · exact (norm_box τ.k⁻¹).box_congr (e.mono fun f _ hv => congrArg _ (f hv).symm)

end

section

variable [Cusp.Engine] {τ : Take θ} {p : Props} {w : HC (Take θ)}

theorem raw (h : τ.Basic) (T : Set ℝ) : Cusp.Raw T τ.tip :=
  ⟨h.reg.base.mono (subset_univ _), (h.slots.of_le (by turf_pay h.valid)).mono (subset_univ _)⟩

variable [RegAPI]

theorem hush (v : θ.Valid) {σ : Hy (Take θ)} (h : Neighbor τ σ) (T : Set ℝ) :
    Cusp.Hush T (σ.tip - τ.tip) where
  r := h.rates
  s := (((Wiring.iso_box_iff.mp (h.wires.const_box wiresOK pt) 0).1.of_const_box.iso_of_le
    (by unfold Cusp.buffer Cusp.N; turf_pay v)).iso_mono
    (.of_forall (fun _ => trivial)))
  u := (h.low.fit_iso (by unfold Cusp.buffer Cusp.N; turf_pay v)).iso_mono
    (.of_forall (fun _ => trivial))
  q := h.slots.map (.of_forall fun _ g => Gauge.cube_mono g (subset_univ _))

variable [Cusp.SecantAPI]

theorem secure (r : τ.Basic) (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) →
    Neighbor τ (vertex s w)) :
    Cusp.Sleeve B univ τ.cut w.tip := by
  refine .periodic r.pos ?_ (ev_at.mpr fun s hs => ?_)
  · exact ((Rerecord.sleeve r.toLive B).mono (subset_univ _)).of_like (fun s hs =>
      Cusp.SecantAPI.like r.valid (.Icc r.pos) isCompact_Icc (raw r _)
        ((h s hs).basic.mono fun g => raw g _) (hush r.valid (h s hs) _))
  · filter_upwards [(h s hs).basic, (h s hs).fixed] with _ g e
    exact e.1 ▸ g.periodic

variable [FamiliarAPI] [RunAPI]

theorem build {C R : ℝ} (r : τ.Basic) (d : Ev (B.dim ≤ θ.B)) (pos : 0 < R)
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Neighbor τ (vertex s w))
    (hc : Ev (B.At (CheckB p w C)))
    (two : Ev (∃ a b : ℝ, B.At (w.k = a ∨ w.k = b)))
    (freq : w.k⁻¹ ≲g[Gauge.ofNorm.box B] 1)
    (wired : w.setup.wires ≲g[(Setup.iso (2 * θ.S)).box B] 1)
    (low : w.u ≲g[(Low θ θ.xlo univ).box B] 1)
    (band : w.slots ≲g[(Gauge.ofNorm.cube 2 univ).box B] 1)
    (rates : w.rates ≲g[Gauge.ofNorm.box B] 1)
    (tape : w.tape ≲g[(Page.ink (θ.S ^ 4) R).box B] 1) :
    Stack .base B p w := by
  have b : Ev (B.At w.Basic) := ev_at.mpr fun s hs => (h s hs).basic
  exact {
    toPulseBoard := engage (r.toLive.of_le le_top) (by turf_pay r.valid) d
      (fun s hs => neighborSlip (h s hs)) hc two freq wired low
    basic := b
    seat := {
      reg := b.mono fun g _ hv => (g hv).reg
      law := b.mono fun g _ hv => (g hv).law
      slots := b.mono fun g _ hv => (raw (g hv) _).qclass
      foot := b.mono fun g _ hv => (g hv).foot
      rates := rates
      band := band
      sleeve := ⟨_, ev_at.mpr (fun s hs => (h s hs).fixed.mono (·.2.1)), secure r h⟩ }
    tape := ⟨_, pos, tape⟩ }

theorem stack (h : Trial p τ) (r : τ.Basic) : Stack .base pt p τ :=
  let ⟨_, hp, ht⟩ := r.tape
  let ⟨_, hc⟩ := h.check
  let ⟨_, hq⟩ := Rerecord.q_mem r.toLive
  build r (point_dim _) hp (fun _ _ => Neighbor.self r) (.of_forall (fun _ => hc))
    (.of_forall ⟨τ.k, τ.k, fun _ _ => .inl rfl⟩) (norm_box _)
    (unif_box Setup.iso_valid (wires (r.toLive.of_le le_top)))
    (unif_box WS_valid h.low)
    (unif_box (Gauge.ofNorm_valid.cube ..) ⟨_, Gauge.cube_of_le hq (by turf_pay r.valid)⟩)
    (norm_box _) (unif_box (Page.ink_valid ..) ⟨_, ht, le_rfl⟩)

end

variable {b : Budget} {k : ℕ} {p : Hy Props} {τ : HC (Take θ)} {s : Hy (Finset ℕ)}
  (hs : Ev (s ⊆ B.axes))
include hs

theorem ptV {H : HC Prop} (h : Ev (B.At H)) : Ev ((pt).At (vertex s H)) :=
  (ev_at.mp h s hs).mono fun g _ _ => g

theorem clothV (h : Cloth b B p k τ) : Cloth b pt p k (vertex s τ) where
  valid := h.valid
  dim := point_dim _
  level := h.level
  slow := h.slow
  period := let ⟨_, a, c⟩ := h.period; ⟨_, a, ptV hs c⟩
  damp := let ⟨_, c⟩ := h.damp; ⟨_, ptV hs c⟩
  cut := let ⟨_, a, c⟩ := h.cut; ⟨_, a, ptV hs c⟩
  two := .of_forall ⟨(vertex s τ).k, 0, fun _ _ => .inl rfl⟩
  freq := (h.freq.vertex hs).const_box normOK _
  shrink := ptV hs h.shrink
  keys := let ⟨_, c⟩ := h.keys; ⟨_, ptV hs c⟩
  studio := ptV hs h.studio
  wires := (h.wires.vertex hs).const_box wiresOK _
  ready := ptV hs h.ready
  smooth := ptV hs h.smooth
  per := ptV hs h.per
  low := (h.low.vertex hs).const_box WS_evValid _
  values _ _ _ _ := h.values s _ _ hs
  touch := let ⟨_, a, c⟩ := h.touch; ⟨_, ptV hs a, fun _ _ _ => c s _ hs⟩

theorem pulseV (h : PulseBoard b B p k τ) : PulseBoard b pt p k (vertex s τ) where
  toCloth := clothV hs h.toCloth
  periodic := ptV hs h.periodic
  report _ _ := h.report s hs

variable [Cusp.Engine]

theorem stackV (h : Stack b B p τ) : Stack b pt p (vertex s τ) where
  toPulseBoard := pulseV hs h.toPulseBoard
  basic := ptV hs h.basic
  seat := {
    reg := ptV hs h.seat.reg
    law := ptV hs h.seat.law
    slots := ptV hs h.seat.slots
    foot := ptV hs h.seat.foot
    rates := (h.seat.rates.vertex hs).const_box normOK _
    band := (h.seat.band.vertex hs).const_box (normOK.cube ..) _
    sleeve :=
      let ⟨_, hc, _, hk, hw, hl⟩ := h.seat.sleeve
      ⟨_, ptV hs hc, _, hk, hw, ptV hs hl⟩ }
  tape := let ⟨_, a, c⟩ := h.tape; ⟨_, a, (c.vertex hs).const_box inkOK _⟩

omit hs

theorem makeStackAPI [RegAPI] [RunAPI] [FamiliarAPI] [Cusp.SecantAPI] : StackAPI where
  pulse := pulse
  variant g h :=
    let ⟨_, b, k⟩ := ((eventually_bud _).and (vine g h)).exists
    pulseV (s := {0}) (b.axes.mono fun e => e.ge) k
  stack := stack
  build _ := build
  vertex k h := stackV h k

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Room.makeStackAPI

end BandSection

/-!
## The messages

Estimates and Taylor expansion for the source operators used in
stabilization. See Hc, Hf and Hg. Builds on the bare gains, now including
the period reset correction; also return to true chamber operators.
Supplies `MessageAPI` (`Relay`) and `TaylorAPI` (`Tune`, `Strike`).
-/

section RelaySection

/-!
### The reset and cut

Supplies `MessageAPI`. See Hc, Hf. Smoothing **before** period
inversion:

* evaluate the portrait term, which already has arbitrary spatial
  regularity;
* combine this with bare message gains and linear gains;
* pass to canonical extensions, and use the boot for waves;
* also give low order controls and high isotropic versions.

We retain some flexibility about the slab of observation to use
these estimates in continuity/differentiation.
-/

section Relay

open scoped AlmanacFast
variable {θ : Turf}

section
variable (p : Props) (τ : Take θ)

def snapshot : Field →ₗ[ℝ] Field :=
  (p.drum τ).portrait (τ.mach p) shopI

theorem push_eq (v : Field) :
    τ.push p v = (τ.mach p).op v - snapshot p τ v :=
  rfl

/-- The input to `canon` in `message`. -/
def leaf : Field := τ.push p τ.u - τ.cF p

/-- The input to `canon` in `echo`. -/
def reply : Field →ₗ[ℝ] Field := τ.push p - (τ.real p).op

theorem leaf_eq : leaf p τ = bare p τ - snapshot p τ τ.u :=
  sub_right_comm _ _ _

theorem reply_eq (v : Field) : reply p τ v = listen p τ v - snapshot p τ v :=
  sub_right_comm _ _ _

end

variable {b : Budget} {B : Hy Ultra.Box} {p : Hy Props} {d : ℕ} {τ : HC (Take θ)}
  {T : Set ℝ} {s : ℝ} {k j : ℕ} {v : HC Field} {a : Hy ℝ}

def Lit (B : Hy Ultra.Box) (p : Hy Props) (τ : HC (Take θ)) (T : Set ℝ) : Prop :=
  Ev (B.At ((p.drum τ).Block T))

theorem pyramid [RegAPI]
    (h : ∀ i ≤ k, v ≲g[b, (WS ((k : ℝ) + 20 - i) i univ).box B] a) :
    v ≲g[b, (Iso k univ).box B] a :=
  (GBound.box_tri_of_ws (fun i hi => (h i hi).box_ws_of_le (by linarith) le_rfl)).box_tri_iso

theorem all_listen : Ev (B.At (Listens τ.setup.span univ)) :=
  .of_forall fun _ _ _ _ => subset_univ _

abbrev Soft (θ : Turf) : Gauge Field :=
  WS (θ.pct 25) (θ.xt / 2) univ

theorem levels (hv : θ.Valid) (h : Level θ k) : θ.xlo ≤ k ∧ k ≤ θ.xhi := by
  rcases h with rfl|rfl <;> turf_pay hv

theorem all_lit : Lit B p τ univ :=
  .of_forall fun _ => Drum.block_univ

theorem cut_ws [ParaPhysAPI] [PanelAPI]
    {R : Hy ℝ → Hy ℝ → Prop} [rel : GRel R b]
    (h : GBound R ((WS s j T).box B) v a) (hs : 5 ≤ s) :
    GBound R ((WS s j T).box B) (canon v) a :=
  h.box_ws_extendPhys shopI.st hs (.of_forall PanelAPI.goodI.out.torOpen.1)

variable [CabinetAPI]

theorem troupe (h : PulseBoard b B p d τ) :
    ∃ D : Hy Drum, Ev (B.At (D = p.drum τ)) ∧
      Drum.Ensemble b B D (τ.mach p) shopI := by
  obtain ⟨P, hP, ep⟩ := h.period
  let D : Hy Drum := { period := P, stencil := ballStencil, n := p.n, len := p.len }
  have e : Ev (B.At (D = p.drum τ)) := by
    filter_upwards [ep] with _ g _ hx
    change D = p.drum τ
    rw [Props.drum, g hx]
  refine ⟨D, e, ?_, h.cabinet.sync⟩
  intro x hx
  have m := h.mild hx
  have o : Ev (D.Open ((vertex x τ).mach p) shopI) :=
    filter_all _i => (¡(ev_at.mp e x hx)).symm ▸ ¡(m.operates)
  refine ⟨o, m.gentle, m.stencil, m.scale, ⟨P, .of_forall rfl⟩, (h.report x hx).plan_para
    (o.mono fun g => g.ready.mono (subset_univ _)) (.of_forall (zero_lt_one.trans_le hP))
    (Bound.const (P - 0))⟩

def Tint (b : Budget) (B : Hy Ultra.Box) (p : Hy Props) (τ : HC (Take θ)) (j : ℕ) : Prop :=
  (τ.mach p).lc ≲g[b, (WS 20 j univ).box B] 1

theorem tint (h : Cloth b B p d τ) (le : j ≤ θ.xt - 1) :
    Tint b B p τ j :=
  h.cabinet.low.lc.box_ws_of_le (by turf_pay h.valid) le

omit [CabinetAPI] in
theorem Tint.six (h : Tint b B p τ j) :
    (τ.mach p).lc ≲g[b, (WS 6 j univ).box B] 1 :=
  GBound.box_ws_of_le h (by norm_num) le_rfl

variable [ResponseAPI]

theorem snap_ws (h : PulseBoard b B p d τ) (color : Tint b B p τ j) (ht : Lit B p τ T)
    (hw : v ≲g[b, (Wave 20 T).box B] a) :
    snapshot p τ v ≲g[b, (WS s j T).box B] a := by
  obtain ⟨D, e, hd⟩ := troupe h
  have hx : Ev (∅ ⊆ B.axes) := .of_forall fun x => Finset.empty_subset _ x
  have lit : Ev (D.Block T) :=
    filter_all _i => (¡(ev_at.mp e _ hx)).symm ▸ ¡(ev_at.mp ht _ hx)
  refine (ResponseAPI.portrait_box hd h.dim
    (GBound.box_ws_mono color (.of_forall fun _ => mem_univ _)) lit hw s).2.box_congr ?_
  filter_upwards [e] with _ g _ hv
  exact congrArg (fun d : Drum => d.portrait (τ.mach p) shopI v) (g hv)

variable [RegAPI]

omit [ResponseAPI] in
theorem tint_more (h : Cloth b B p d τ)
    (le : 20 + j + 20 ≤ d)
    (hu : τ.u ≲g[b, (WS (20 + 2) (j + 1) univ).box B] 1) :
    Tint b B p τ j :=
  (h.cabinet.stock (.of_forall .univ) (by norm_num) (by bill h.valid [le])
    (hu.al_j2x h.smooth (.of_forall .univ))).lc

variable [ClipAPI]

section

variable [WaveRegAPI]

theorem push_ws [He.DampAPI]
    (h : PulseBoard b B p d τ) (color : Tint b B p τ j)
    (ht : Span T) (lit : Lit B p τ T) (hs : 20 ≤ s)
    (hc : Ev (B.At (v.Class 2 T)))
    (hv : v ≲g[b, (WS (s + 2) (j + 2) T).box B] a) :
    τ.push p v ≲g[b, (WS s j T).box B] a :=
  (WS_evValid.box B).sub
    (mach_ws h.toCloth (by linarith only [hs]) ht (visit T color.six) hc hv)
    (snap_ws h color lit (hv.fit_box_wave (lower_cd hc) (.of_forall ht) (by bill h.valid [hs])))

variable [TorBoxAPI] [MoserAPI] [RunAPI]

theorem reply_ws {t : ℝ}
    (h : PulseBoard b B p d τ)
    (ht : Span T) (lit : Lit B p τ T) (hl : Ev (B.At (Listens τ.setup.span T)))
    (le : 20 ≤ s ∧ s ≤ t ∧ t ≤ 2 * s ∧ t + j + 20 ≤ d)
    (hu : τ.u ≲g[b, (WS (t + 2) (j + 1) univ).box B] 1)
    (hc : Ev (B.At (v.Class 2 univ)))
    (hv : v ≲g[b, (WS (s + 2) (j + 1) T).box B] a) :
    reply p τ v ≲g[b, (WS t j T).box B] a := by
  have g := listen_ws h.toCloth (by bill h.valid [le]) le.2.1 le.2.2.1
    (by bill h.valid [le]) ht hl (visit T hu) hc hv
  have color := tint_more h.toCloth (by bill h.valid [le])
    (hu.box_ws_of_le (by bill h.valid [le]) le_rfl)
  exact ((WS_evValid.box B).sub g
    (snap_ws h color lit (hv.fit_box_wave (lower_cd (local_cd T hc)) (.of_forall ht)
      (by bill h.valid [le])))).box_congr (.of_forall fun _ => (reply_eq ..).symm)

theorem reply_soft (h : PulseBoard b B p d τ)
    (hv : v ≲g[b, (Low θ θ.xlo univ).box B] a) :
    reply p τ v ≲g[b, (Soft θ).box B] a :=
  reply_ws (s := θ.pct 25) h .univ all_lit all_listen (by bill h.valid [h.level])
    (h.low.box_ws_of_le (by turf_pay h.valid) (by turf_pay h.valid))
    (ws_cd hv (by turf_pay h.valid))
    (hv.box_ws_of_le (by turf_pay h.valid) (by turf_pay h.valid))

variable [ParaPhysAPI] [PanelAPI]

theorem echo_gain (h : PulseBoard b B p d τ)
    (ht : Span T) (lit : Lit B p τ T) (hl : Ev (B.At (Listens τ.setup.span T)))
    (l : Level θ k)
    (hu : τ.u ≲g[b, (Low θ (k + 4 * θ.cash) univ).box B] 1)
    (hc : Ev (B.At (v.Class 2 univ)))
    (hv : v ≲g[b, (Low θ k T).box B] a) :
    τ.echo p v ≲g[b, (Good θ k T).box B] a := by
  have g := levels h.valid l
  exact cut_ws (reply_ws (s := θ.pct 60) h ht lit hl (by bill h.valid [g, h.level])
    (hu.box_ws_of_le (by turf_pay h.valid) (by turf_pay h.valid))
    hc (hv.box_ws_of_le (by bill h.valid [g]) (by turf_pay h.valid))) (by bill h.valid [g])

theorem echo_iso (h : PulseBoard b B p d τ)
    (hu : τ.u ≲g[b, (Iso (θ.pct 90) univ).box B] 1)
    (hp : Ev (B.At (v.Per univ)))
    (hv : v ≲g[b, (Iso (θ.pct 90) univ).box B] a) :
    τ.echo p v ≲g[b, (Iso (θ.pct 88) univ).box B] a := by
  refine pyramid fun i hi => cut_ws (reply_ws (s := (θ.pct 88 : ℝ) + 20 - i) h
    .univ all_lit all_listen (by bill h.valid [hi, h.level])
    (hu.fit_box_ws h.per (by bill h.valid [hi])) ?_
    (hv.fit_box_ws hp (by bill h.valid [hi]))) (by bill h.valid [hi])
  exact hv.al_class (by turf_pay h.valid)

end

section
variable [WaveRegAPI] [He.DampAPI]

theorem push_soft (h : PulseBoard b B p d τ)
    (hv : v ≲g[b, (Low θ θ.xlo univ).box B] a) :
    τ.push p v ≲g[b, (Soft θ).box B] a :=
  push_ws h (tint h.toCloth (by turf_pay h.valid)) .univ all_lit (by turf_pay h.valid)
    (ws_cd hv (by turf_pay h.valid))
    (hv.box_ws_of_le (by turf_pay h.valid) (by turf_pay h.valid))

theorem push_high (h : PulseBoard b B p d τ) (lev : 2 * θ.S ≤ d)
    (hu : τ.u ≲g[b, (Iso θ.sound univ).box B] 1)
    (hp : Ev (B.At (v.Per univ)))
    (hv : v ≲g[b, (Iso (θ.S + θ.B) univ).box B] a) :
    τ.push p v ≲g[b, (WS ((θ.S : ℝ) + 500) 0 univ).box B] a ∧
      τ.push p v ≲g[b, (Iso (θ.pct 98) univ).box B] a := by
  have hc : Ev (B.At (v.Class 2 univ)) := hv.al_class (by turf_pay h.valid)
  refine ⟨push_ws h (tint h.toCloth (Nat.zero_le _)) .univ all_lit (by turf_pay h.valid)
    hc (hv.fit_box_ws hp (by turf_pay h.valid)), pyramid ?_⟩
  intro i hi
  exact push_ws h
    (tint_more h.toCloth (by bill h.valid [lev, hi]) (hu.fit_box_ws h.per (by bill h.valid [hi])))
    .univ all_lit (by bill h.valid [hi]) hc (hv.fit_box_ws hp (by bill h.valid [hi]))

variable [ParaPhysAPI] [PanelAPI]

theorem send_good (h : PulseBoard b B p d τ)
    (ht : Span T) (lit : Lit B p τ T)
    (hc : Ev (B.At (v.Class 2 T))) (hp : Ev (B.At (v.Per T)))
    (hv : v ≲g[b, (Iso (θ.pct 72) T).box B] a) :
    τ.send p v ≲g[b, (Good θ θ.xhi T).box B] a :=
  cut_ws (push_ws h (tint h.toCloth le_rfl) ht lit (by turf_pay h.valid) hc
    (hv.fit_box_ws hp (by turf_pay h.valid))) (by turf_pay h.valid)

/-- Bootstrap in the period solve. Move portrait, then damping, into the
source, and boot with the pure para machine. The field is recovered by
chamber extension at each step; the source representative only has to
agree on the chamber. -/
theorem boot {f : HC Field} (h : PulseBoard b B p d τ)
    (l : Level θ k) (hc : Ev (B.At (v.Class 2 univ ∧ shopI.FitsOn univ v)))
    (he : Ev (B.At (∀ t, EqOn (τ.push p v t) (f t) shopI.out)))
    (hv : v ≲g[b, (Wave (mins θ k) univ).box B] a)
    (hf : f ≲g[b, (Good θ k univ).box B] a) :
    v ≲g[b, (Plus θ k univ).box B] a := by
  have g := levels h.valid l
  have hk := kit (j := θ.xt - 1) (by bill h.valid [g]) .univ
    (hc.mono fun e _ hx => (e hx).1) (hc.mono fun e _ hx => (e hx).2) hv
  have color := tint h.toCloth le_rfl

  refine (hk.boot_para color.six (.of_forall fun _ _ _ _ _ => (ClipAPI.regular _).coeff_tt ..)
    (cfg h.toCloth) (cfg h.toCloth) (savings h.toCloth) ?_).box_tri_ws
      (by turf_pay h.valid) (by turf_pay h.valid)
  have source := (WS_evValid.box B).add hf
    (snap_ws h color all_lit (hv.fit_wave_le (l.mins_lower h.valid)))
  refine ((Boot.Charge.of_tri
    (source.box_ws_of_le (by turf_pay h.valid) le_rfl).box_ws_tri).sub
      (damp_charge h.toCloth hk)).congr ?_
  filter_upwards [hc, he] with _ hc he _ hx t _ x hx'
  change f t x + snapshot p τ v t x - τ.damp.op τ.k v t x = _
  rw [← he hx t hx', push_eq, mach_op _ _ (hc hx).1]
  simp only [Pi.sub_apply, Pi.add_apply, sub_add_cancel, add_sub_cancel_right]
  rfl

end

variable [MoserAPI] [ParaPhysAPI] [ParaNonlinearAPI]

theorem leaf_good (h : PulseBoard b B p d τ) :
    leaf p τ ≲g[b, (Good θ θ.xhi univ).box B] 1 :=
  ((WS_evValid.box B).sub (bare_good h.toCloth)
    (snap_ws h (tint h.toCloth le_rfl) all_lit
      (h.low.fit_box_wave (lower_cd h.smooth) (.of_forall .univ) (by turf_pay h.valid)))).box_congr
        (.of_forall fun _ => (leaf_eq ..).symm)

theorem makeMessageAPI [PanelAPI] [WaveRegAPI] [He.DampAPI] [RunAPI] [TorBoxAPI] :
    MessageAPI where
  send_message h := cut_ws (leaf_good h) (by turf_pay h.valid)
  boot := boot
  push_low h v := (push_soft h v).fit_box_iso (by turf_pay h.valid)
  push_high := push_high
  echo h l u v := echo_gain h .univ all_lit all_listen l u
    (ws_cd v (by bill h.valid [levels h.valid l])) v

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Room.makeMessageAPI

end Relay

/-!
### Correctness and continuity of messages in the rendering step

Besides the true chamber identities, the cut is canonical so clients
can also treat it as a genuine field globally. For shifts we must
account for both delay and reset. For continuity estimates, we align
*all* little-oh inputs in a single one-dimensional box, using the
same box estimates as for higher variations.
-/

section Tune

variable {θ : Turf}

local notation "m0" => Box.unit ∅

def Clear (f : Field) := (WS 5 3 univ).mem f

section

variable {f : Field} (h : Clear f)
include h

theorem Clear.sub {g : Field} (e : Clear g) : Clear (f - g) :=
  WS_valid.sub_mem h e

theorem Clear.cd [RegAPI] : f.Class 2 univ :=
  ws_class h (by norm_num)

theorem Clear.per : f.Per univ :=
  WS_per h.choose_spec

theorem Clear.spatial (t : ℝ) : (torGauge (sob 5)).mem (f t) :=
  ⟨_, WS_apply h.choose_spec (mem_univ _)⟩

variable [PanelAPI]

theorem Clear.inside (t : ℝ) : EqOn (canon f t) (f t) ki :=
  PanelAPI.projectsI.agree (h.spatial _)

theorem Clear.blank [RegAPI] (e : ∀ t, EqOn (f t) 0 ki) :
    canon f = 0 :=
  funext fun t => (PanelAPI.projectsI.ext (h.per _ (mem_univ _))
    ((h.cd.space (mem_univ _)).continuous)
    (fun _ _ => rfl) continuous_const (e t)).trans (map_zero _)

variable [ParaPhysAPI]

theorem Clear.cut : Clear (canon f) :=
  ⟨_, (WS_extendPhys shopI.st le_rfl).choose_spec.2
    PanelAPI.goodI.out.torOpen.1 h.choose_spec⟩

theorem Clear.out (t : ℝ) : EqOn (canon f t) (f t) shopI.out :=
  out_of_ki (h.inside t) (h.cut.per _ (mem_univ _)) (h.per _ (mem_univ _))

theorem Clear.canonical [RegAPI] : Canon (canon f) := by
  have ok (t : ℝ) : shopI.Canon (canon f t) := PanelAPI.projectsI.idem (h.spatial _)
  have cd : (canon f).Class 1 univ := h.cut.cd.of_le (by decide)
  refine ⟨h.cut.per, fun t ht => ⟨⟨ok t, fun _ e => e.elim⟩, ⟨?_, fun _ e => e.elim⟩⟩⟩
  exact dt_extendPhys PanelAPI.goodI.out .univ cd (fun t _ => h.cut.spatial t)
    (fun t _ => ok t) ht ⟨_, WS_apply (WS_dt h.cut.choose_spec cd .univ) ht⟩ fun _ _ => rfl

end

/-! #### Shifting the machine operators -/

variable {p : Props} {τ : Take θ} {v : Field}

section
variable [RunAPI]

theorem shift {l : Machine SymIx} (hr : l.Ready shopI 200000 univ)
    {P : ℝ} (hp : l.Periodic P) (hv : v.Class 2 univ) :
    l.op (advance P v) = advance P (l.op v) := by
  have g := hr.advance_op hp.aligned (mapsTo_univ _ univ) hr.window_univ hv
  rw [hp.advance] at g
  exact funext fun _ => g (mem_univ _)

variable [ResponseAPI]
theorem push_shift (h : Almanac.Operational τ p) (hv : v.Class 2 univ) :
    τ.push p (advance τ.P v) = advance τ.P (τ.push p v) := by
  have g := ResponseAPI.advance_portrait (τ.mach p) shopI
    h.operates.good.period (hv.of_le (by decide)) 1
  rw [Int.cast_one, one_mul, show (p.drum τ).period = τ.P from rfl] at g
  rw [push_eq, push_eq, shift h.para h.period_para hv, snapshot, ← g]
  rfl

theorem reply_shift (h : Almanac.Operational τ p) (hv : v.Class 2 univ) :
    reply p τ (advance τ.P v) = advance τ.P (reply p τ v) :=
  congrArg₂ (· - ·) (push_shift h hv) (shift h.real h.period_real hv)

end

theorem cF_periodic (h : Almanac.Operational τ p) (hs : τ.scene.Periodic τ.P)
    (hu : Function.Periodic τ.u τ.P) : Function.Periodic (τ.cF p) τ.P := by
  have hd : Function.Periodic τ.u.dt τ.P :=
    congrFun ((dt_advance τ.P τ.u).symm.trans (congrArg dt (funext hu)))
  refine (hs.eval _ hu).add ?_
  have hp : Function.Periodic τ.damp.pulse τ.P := h.period_para.pulse
  intro t
  rw [τ.damp.op_eq, τ.damp.paint_apply, τ.damp.paint_apply, hp t, hu t, hd t]

def Age (P : ℝ) (T : Set ℝ) : Prop :=
  T = univ ∨ ∃ n : ℕ, 0 < n ∧ T = Icc 0 (n * P)

theorem Age.localize {B : Hy Ultra.Box} {σ : HC (Take θ)} {d : ℕ} {T : Set ℝ}
    {P : ℝ} (age : Age P T) (pos : 0 < P)
    (hp : PulseBoard .base B p d σ) (fixed : Ev (B.At (σ.P = P))) :
    Span T ∧ Lit B p σ T ∧ Ev (B.At (Listens σ.setup.span T)) := by
  rcases age with rfl|⟨n, hn, rfl⟩
  · exact ⟨.univ, all_lit, all_listen⟩
  refine ⟨.Icc (by positivity), ?_, ?_⟩
  · filter_upwards [fixed] with _ e _ hx
    change (p.drum σ).Block _
    rw [← e hx]
    exact Drum.block_nat hn
  · filter_upwards [hp.shrink, hp.studio] with _ e g _ hx
    have h := (g hx).periodic.setup.span_pos
    rw [e hx] at h
    exact Listens.Icc_zero h _

theorem iso72cd (valid : θ.Valid) {v : Field}
    (hv : (Iso (θ.pct 72) univ).mem v) :
    v.Class 2 univ :=
  Iso_class (Iso_of_le hv.choose_spec (by turf_pay valid)) isOpen_univ

variable [RegAPI]

theorem twist {L : Field →ₗ[ℝ] Field} {P : ℝ}
    (g : ∀ u : Field, u.Class 2 univ → L (advance P u) = advance P (L u))
    (h : θ.Valid) {w : Cx Field} {z : ℂ} (hw : (Low θ θ.xlo univ).cx.mem w)
    (hz : w.Twist P z) :
    (Cx.map (canon.comp L) w).Twist P z := by
  intro r t
  change shopI.cut (advance P (L (w r)) t) = shopI.cut (L (w (r * z)) t)
  rw [← g _ (low_class h ⟨_, Gauge.cx_apply hw.choose_spec r⟩),
    show advance P (w r) = w (r * z) from funext (hz r)]

variable [Cusp.Engine] [FamiliarAPI] [RunAPI] [CabinetAPI] [ClipAPI] [ResponseAPI]
  [ParaPhysAPI] [PanelAPI] [He.DampAPI] [WaveRegAPI]

section

variable [MoserAPI] [ParaNonlinearAPI]

omit [PanelAPI] in
theorem clear_trial (h : Trial p τ) :
    Clear (leaf p τ) ∧ ∀ v, (Low θ θ.xlo univ).mem v → Clear (τ.push p v) :=
  ⟨((leaf_good (pulse h)).box_ws_of_le (by turf_pay h.live.valid)
    (by turf_pay h.live.valid)).of_const_box.fit_mem, fun _ hv =>
  ((push_soft (pulse h) (unif_box WS_valid hv)).box_ws_of_le
    (by turf_pay h.live.valid) (by turf_pay h.live.valid)).of_const_box.fit_mem⟩

/-- At the base of the variation the (cut) residual vanishes. -/
theorem blank (h : Trial p τ) (he : ∀ t, EqOn (τ.F t) 0 ki) :
    canon (τ.cF p) = 0 := by
  obtain ⟨hl, hp⟩ := clear_trial h
  have g := (hp _ h.low).sub hl
  rw [leaf, sub_sub_cancel] at g
  exact g.blank fun t =>
    ((CabinetAPI.match_clip h.live.studio h.check.choose_spec.ready).cF t).trans (he t)

variable [TorBoxAPI]

theorem correct (h : Trial p τ) : Correct p τ := by
  obtain ⟨hl, hp⟩ := clear_trial h
  have r := pulse h
  have o : Almanac.Operational τ p :=
    ev_const.mp (ev_at.mp r.operational ∅ (.of_forall fun hx => hx))
  have m := CabinetAPI.match_clip h.live.studio h.check.choose_spec.ready
  have hear {v} (hv : (Low θ θ.xlo univ).mem v) : Clear (reply p τ v) :=
    ((reply_soft r (unif_box WS_valid hv)).box_ws_of_le (by turf_pay r.valid)
      (by turf_pay r.valid)).of_const_box.fit_mem
  refine {
    message := fun t => (hl.inside t).trans (fun _ hx => congrArg₂ (· - ·) rfl (m.cF t hx))
    send := fun hv => (hp _ hv).inside
    echo := ?_
    push_per := fun hv => (hp _ hv).per
    push_smooth := fun hv => (hp _ hv).cd
    push_shift := fun hv => congrFun (push_shift o (low_class r.valid hv))
    message_periodic := ?_
    message_out := hl.out
    echo_out := by
      intro v hv t
      rw [← real_op _ _ o.real (low_class r.valid hv)]
      exact (hear hv).out t
    send_canon := fun hv => (hp _ hv).canonical
    echo_canon := fun hv => (hear hv).canonical
    twist := fun hv hz => ⟨twist (fun _ => push_shift o) r.valid hv hz,
      twist (fun _ => reply_shift o) r.valid hv hz⟩ }
  · intro v hv t
    refine ((hear hv).inside t).trans ?_
    rw [reply, LinearMap.sub_apply, real_op _ _ o.real (low_class r.valid hv)]
    exact fun _ hx => congrArg₂ (· - ·) rfl (m.clinF _ _ t hx)
  · have pp : Function.Periodic (τ.push p τ.u) τ.P :=
      congrFun ((push_shift o (low_class r.valid h.low)).symm.trans
        (congrArg (τ.push p) (funext h.live.period)))
    exact fun t => congrArg shopI.cut
      (pp.sub (cF_periodic o h.live.studio.periodic h.live.period) t)

end

variable {σ : Hy (Take θ)} {k : ℕ} {w : Hy Field} {T : Set ℝ}

theorem send_trial (h : Trial p τ) (hp : v.Per univ)
    (hv : (Iso (θ.pct 72) univ).mem v) :
    (Good θ θ.xhi univ).mem (τ.send p v) :=
  (send_good (pulse h) .univ all_lit (.of_forall fun _ => iso72cd h.live.valid hv)
    (.of_forall fun _ => hp) (unif_box Iso_valid hv)).of_const_box.fit_mem

theorem near_send (h : Original p τ) (e : Variant p τ σ) (age : Age τ.P T)
    (hp : v.Per univ) (hv : (Iso (θ.pct 72) univ).mem v)
    (hw : Ev (w.Per univ ∧ (Iso (θ.pct 72) univ).mem w))
    (hd : w - v ≺₀g[Iso (θ.pct 72) T] 1) :
    σ.send p w - τ.send p v ≺₀g[Good θ θ.xhi T] 1 := by
  have f := Iso_evValid.vine_daisy
    ((Iso_valid.bound_const hv).iso_mono (.of_forall fun _ => trivial)) hd
  obtain ⟨B, ⟨b, q⟩, f⟩ := (((eventually_bud _).and (vine h e)).and f).exists
  obtain ⟨ht, lit, _⟩ := age.localize h.live.pos q
    ((ev_at_singleton b.axes).mpr ⟨.of_forall rfl, e.fixed.mono And.left⟩)
  refine (send_good q ht lit (local_cd T ?_) ?_ f).sub_bud WS_evValid b

  · exact (ev_at_singleton b.axes).mpr ⟨.of_forall (iso72cd q.valid hv),
      hw.mono fun g => iso72cd q.valid g.2⟩
  · exact (ev_at_singleton b.axes).mpr ⟨.of_forall (fun t _ => hp t trivial),
      hw.mono fun g t _ => g.1 t trivial⟩

omit [He.DampAPI]

variable [MoserAPI] [TorBoxAPI]

theorem echo_original (h : Original p τ) (hp : v.Per univ)
    (hv : (Iso (θ.pct 90) univ).mem v) :
    (Iso (θ.pct 88) univ).mem (τ.echo p v) :=
  (echo_iso (pulse (trial h)) (unif_box Iso_valid h.iso)
    (.of_forall fun _ => hp) (unif_box Iso_valid hv)).of_const_box.fit_mem

theorem near_echo (h : Original p τ) (e : Variant p τ σ) (age : Age τ.P T)
    (hv : (Low θ θ.xlo univ).mem v)
    (hw : Ev ((Low θ θ.xlo univ).mem w))
    (hd : w - v ≺₀g[Low θ θ.xlo T] 1) :
    σ.echo p w - τ.echo p v ≺₀g[Good θ θ.xlo T] 1 := by
  have f := WS_evValid.vine_daisy
    ((WS_valid.bound_const hv).ws_mono (.of_forall fun _ => trivial)) hd
  have gu : τ.u ≲g[Low θ θ.xhi univ] 1 :=
    WS_valid.bound_const (iso_ws h.iso h.live.per (by turf_pay h.live.valid))
  have g := WS_evValid.vine (x := (daisy τ σ).u) gu e.low
  obtain ⟨B, ⟨b, q⟩, g, f⟩ := (((eventually_bud _).and (vine h e)).and (g.and f)).exists
  obtain ⟨ht, lit, hl⟩ := age.localize h.live.pos q
    ((ev_at_singleton b.axes).mpr ⟨.of_forall rfl, e.fixed.mono And.left⟩)
  refine (echo_gain q ht lit hl (.inl rfl)
    (g.box_ws_of_le (by turf_pay q.valid) le_rfl) ?_ f).sub_bud WS_evValid b
  exact (ev_at_singleton b.axes).mpr ⟨.of_forall (low_class q.valid hv),
    hw.mono fun g => low_class q.valid g⟩

theorem echo_bound (h : Original p τ) (l : Level θ k) :
    ∃ C, ∀ (w : Field) (r : ℝ), Low θ k univ w r →
      Good θ k univ (τ.echo p w) (C * r) := by
  have q := pulse (trial h)
  have g := levels q.valid l
  have hop : (fun [UIdx] => ⇑(τ.echo p)) ≲g[(Low θ k univ).op (Good θ k univ)] 1 := by
    refine (WS_evValid.op_iff WS_evValid).mpr fun x s hx => ?_
    simp only [one_mul]
    have bx := hx.const_box WS_evValid m0
    exact (echo_gain q .univ all_lit all_listen l
      (unif_box WS_valid (iso_ws h.iso h.live.per (by bill q.valid [g])))
      (ws_cd bx (by bill q.valid [g])) bx).of_const_box
  obtain ⟨C, _, hc⟩ := hop.fit_mem
  exact ⟨C, fun _ _ hv => hc hv⟩

end Tune

/-!
### Mixed Taylor estimate

Supplies `TaylorAPI`. We don't differentiate the paradifferential operator
itself: differentiate its value on a displacement, around the zero
displacement. Consequently, only continuity of its action on a direction
is needed at that step; and we recover quantitative estimates at high
mixed regularity by the two-step Taylor method.

Writing L for the full paradifferential machine operator including damping,
Q for the bare message, fix a base field u0. We use
  H = Q - L(u0) = L(u-u0) - (clipped residual).
Taylor-expand in the field along straight lines with fixed settings.
Changing settings is a separate perturbative term. We use `PulseBoard`
(report hypothesis) to control the resetting (portrait) correction,
not needed in the H estimate itself.

Together with `Tune` this handles correctness, continuity and the expansion
in rendering (Hg).
-/

section Strike

open SmoothBranching.Ultra.Cross Filter
open scoped Topology AlmanacFast

variable {θ : Turf}

def strike (p : Props) (τ σ : Take θ) : Field :=
  bare p σ - (σ.mach p).op τ.u

def bend (τ : Take θ) (v : Field) (t : ℝ) : Take θ :=
  { τ with u := τ.u + t • v }

variable {τ : Take θ} {p : Props}

theorem bend_zero (τ : Take θ) (v : Field) :
    bend τ v 0 = τ := by
  simp only [bend, zero_smul, add_zero]

theorem strike_eq (p : Props) (τ σ : Take θ) :
    strike p τ σ = (σ.mach p).op (σ.u - τ.u) - σ.cF p := by
  rw [strike, bare, map_sub, sub_right_comm]

theorem strike_self (p : Props) (τ : Take θ) :
    strike p τ τ = -τ.cF p := by
  rw [strike_eq, sub_self, map_zero, zero_sub]

/-! #### Identifying the pointwise derivative -/

theorem weak_one {u : Field} (h : u.Class 2 univ) : u.Class 1 univ :=
  h.of_le (by decide)

theorem weak_cd {u : Field} (h : u.Class 2 univ) (z) :
    ContDiffAt ℝ 1 u.uncurry z := by
  simpa using weak_one h (z 0) trivial (sp z)

theorem damp_add {u v : Field} (hu : u.Class 1 univ) (hv : v.Class 1 univ)
    (d : He.Damp) (k r : ℝ) :
    d.op k (u + r • v) = d.op k u + r • d.op k v := by
  have dt : (u + r • v).dt = u.dt + r • v.dt := by
    rw [show r • v.dt = (r • v).dt from (funext fun _ => hv.dt_smul r trivial).symm]
    exact funext fun _ => hu.dt_add (hv.smul r) trivial
  rw [d.op_eq, dt, d.op_eq, d.op_eq, ← map_smul, ← map_add]
  rfl

theorem residual_deriv [ClipAPI] (p : Props)
    (hs : Shape 1 τ.scene) (hu : τ.u.Class 2 univ)
    {v : Field} (hv : v.Class 2 univ) (y : ℝ) (x : V 3) :
    HasDerivAt (fun t => (bend τ v t).cF p y x) (τ.clinF p true v y x) 0 := by
  have listen : (clip p.γ).ListenOK τ.scene τ.u (τ.scene.region univ) :=
    ⟨fun z _ => weak_cd hu z, fun _ _ =>
      ((ClipAPI.C_cd _).of_le (by norm_num)).contDiffAt⟩

  have first := listen.evalξ hs .univ (fun z _ => weak_cd hv z) 0 (mem_univ y)
    (hu _ trivial x) (hv _ trivial x)
    ⟨(ClipAPI.a_cd _).contDiffAt, fun _ => (ClipAPI.rhs_cd _).contDiffAt⟩
  simp only [smul_zero, add_zero] at first
  have second : HasDerivAt (fun t : ℝ => τ.damp.op τ.k (τ.u + t • v) y x)
      (τ.damp.op τ.k v y x) 0 := by
    simp only [damp_add (weak_one hu) (weak_one hv), Pi.add_apply, Pi.smul_apply]
    apply HasDerivAt.const_add
    simpa only [one_smul] using! (hasDerivAt_id' (0 : ℝ)).smul_const (τ.damp.op τ.k v y x)
  exact first.add second

theorem strike_deriv [ClipAPI] [RunAPI] [CabinetAPI]
    (hs : Shape 1 τ.scene) (hu : τ.u.Class 2 univ)
    (hr : (τ.real p).Ready shopI 200000 univ)
    {v : Field} (hv : v.Class 2 univ)
    (ht : Tendsto (fun t => ((bend τ v t).mach p).op v)
      (𝓝[>] 0) (𝓝 ((τ.mach p).op v))) :
    Tendsto (fun t => t⁻¹ • (strike p τ (bend τ v t) - strike p τ (bend τ v 0)))
      (𝓝[>] 0) (𝓝 (listen p τ v)) := by
  have cf : Tendsto (fun t => t⁻¹ • ((bend τ v t).cF p - τ.cF p))
      (𝓝[>] 0) (𝓝 ((τ.real p).op v)) := by
    rw [real_op _ _ hr hv]
    refine tendsto_pi_nhds.mpr fun y => tendsto_pi_nhds.mpr fun x => ?_
    simpa only [zero_add, bend_zero] using!
      (residual_deriv p hs hu hv y x).tendsto_slope_zero_right
  refine (ht.sub cf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  rw [bend_zero, strike_self, strike_eq,
    show (bend τ v t).u - τ.u = t • v from add_sub_cancel_left ..,
    map_smul, sub_neg_eq_add, smul_add, smul_sub, smul_sub,
    inv_smul_smul₀ (ne_of_gt h)]

  abel

local notation "X" => Low θ θ.xlo univ
local notation "Y" => Good θ θ.xhi univ

variable {δ : Hy ℝ}

theorem to_derivative {f : Hy (ℝ → Field)} (hp : Ev (0 < δ))
    (h : ∀ t : Hy ℝ, Ev (t ∈ Ioc (0 : ℝ) δ) → f t - f 0 ≲g[Iso 0 univ] t) :
    Ev (Tendsto f (𝓝[>] 0) (𝓝 (f 0))) := by
  obtain ⟨C, _, _, hc⟩ := Iso_evValid.uniform (fun t => t ∈ Ioc (0 : ℝ) δ)
    (fun t => f t - f 0) (fun t => t) h
  filter_upwards [hp, hc] with _ hp hc
  refine tendsto_pi_nhds.mpr fun y => tendsto_pi_nhds.mpr fun x =>
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have top : Tendsto (fun t => C * |t|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ))
      ((show Tendsto (fun t => t) (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).abs.const_mul C)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ top
  filter_upwards [Ioc_mem_nhdsGT hp] with t ht using Iso_eval (hc t ht) trivial x

variable [Cusp.Engine] [RegAPI]

theorem smooth (h : Original p τ) :
    τ.u.Class 2 univ :=
  low_class h.live.valid (trial h).low

omit [RegAPI] in
theorem shape (h : Original p τ) : Shape 1 τ.scene :=
  let l := h.live.of_le (show (1 : ℕ∞) ≤ _ by
    exact_mod_cast (show 1 ≤ θ.pct 90 by turf_pay h.live.valid))
  ⟨⟨l.studio.setup.smooth, l.studio.paint⟩, l.studio.timed, l.studio.periodic.setup.span_pos⟩

variable [ThermostatAPI]
variable {v : Hy Field}

theorem bend_snip (h : Original p τ) (hv : v ≲g[X] 1) {r : Hy ℝ} (hr : r ≺₀ 1) :
    Ev (Snip p τ (θ.pct 90) (bend τ v r)) := by
  have quick : v ≲g[Iso 0 univ] 1 := hv.fit_iso (by turf_pay h.live.valid)
  have felt : Feeling τ.u (τ.u + r • v) ki := by
    intro y x _
    simp only [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    have ar : |r| ≺₀ 1 := fun _ e => (hr e).mono fun g => by rwa [abs_abs]
    simpa only [mul_one] using ar.mul_bound (quick.al_value y x)
  have cont := continuous_iff_continuousAt.mpr fun z => (weak_cd (smooth h) z).continuousAt
  have ready := ThermostatAPI.ready isCompact_ki cont h.live.pos h.live.period
    h.check.choose_spec.ready felt

  have st := h.live.studio.persistI cont h.live.period felt
    (.of_forall h.live.studio.setup) (.of_forall h.live.studio.freq)
  filter_upwards [ready, st] with _ ready st
  refine ⟨rfl, rfl, rfl, h.live.shrink, .refl _, ?_, ready⟩
  exact h.live.shrink.symm ▸ st

omit [ThermostatAPI] in
theorem bundle {t : Hy ℝ} {z : HC (Take θ)} (h : Original p τ)
    (snip : Ev ((two t t).At (Snip p τ (θ.pct 90) z)))
    (freq : Ev ((two t t).At (z.k = τ.k)))
    (hw : z.setup.wires ≲g[(Setup.iso (θ.pct 90)).box (two t t)] 1)
    (hu : z.u ≲g[(X).box (two t t)] 1) :
    Cloth .base (two t t) p (θ.pct 90) z :=
  compress h.live (by turf_pay h.live.valid)
    (.of_forall (show 2 ≤ θ.B by turf_pay h.live.valid)) snip
    (freq.mono fun g => ⟨_, τ.k, fun _ hx => .inl (g hx)⟩)
    ((norm_box τ.k⁻¹).box_congr (freq.mono fun g _ hx => congrArg _ (g hx).symm)) hw hu

theorem bend_cloth (h : Original p τ)
    (hv : v ≲g[X] 1) {t : Hy ℝ} (ht : Step t) (tiny : t ≺₀ 1) :
    Cloth .base (two t t) p (θ.pct 90) (bend τ v (quad 0 t t (t + t))) := by
  refine bundle h (ev_all (bend_snip h hv .zero) (bend_snip h hv tiny)
    (bend_snip h hv tiny) (bend_snip h hv (tiny.add tiny)))
    (.of_forall fun _ => rfl) ?_ ?_
  · change τ.setup.wires ≲g[(Setup.iso (θ.pct 90)).box (two t t)] 1
    exact unif_box Setup.iso_valid (wires h.live)
  exact (WS_evValid.double_step ht (WS_valid.bound_const (trial h).low) hv).box_congr
    (ev_all (.of_forall (show τ.u = (bend τ v 0).u by rw [bend_zero]))
      (.of_forall rfl) (.of_forall rfl) (.of_forall rfl))

omit [Cusp.Engine] [RegAPI] [ThermostatAPI] in
theorem across {E : Type} [AddCommGroup E] [Module ℝ E] {g : Gauge E}
    (hg : EvValid g) {t : Hy ℝ} (ht : Step t) {x : HC E} {v w : Hy E}
    (hv : v ≲g[g] 1) (hw : w - v ≲g[g] t)
    (e : Ev (v = c00 x)) (f : Ev (w = c10 x)) (e' : Ev (v = c01 x)) (f' : Ev (w = c11 x)) :
    x ≲g[g.box (two t t)] 1 := by
  refine (hg.from_quad ht ht hv ((hg.unscale ht.ne).mpr (by simpa only [mul_one] using hw))
    ?_ ?_).of_quad e f e' f'
  all_goals simp only [sub_self, smul_zero]; exact hg.zero

omit [Cusp.Engine] [RegAPI] [ThermostatAPI] in
theorem across_out {E : Type} [AddCommGroup E] [Module ℝ E] {g : Gauge E}
    (hg : EvValid g) {t : Hy ℝ} (ht : Step t) {x : HC E} (hx : x ≲g[g.box (two t t)] 1) :
    c10 x - c00 x ≲g[g] t := by
  simpa only [mul_one] using (hg.unscale ht.ne).mp (hx.horizontal ht)

variable {σ : Hy (Take θ)}

theorem bridge (h : Original p τ) (e : Variant p τ σ)
    (hv : v ≲g[X] 1) (tiny : δ ≺₀ 1) (eq : Ev (δ • v = σ.u - τ.u))
    {t : Hy ℝ} (ht : Step t)
    (hd : σ.setup.wires - τ.setup.wires ≲g[Setup.iso (θ.pct 90)] t) :
    Cloth .base (two t t) p (θ.pct 90) (quad (bend τ v δ) σ (bend τ v δ) σ) := by
  have l := bend_snip h hv tiny
  have r := (variantSlip h.live.valid e).snip e.check.choose_spec
  have fq := e.fixed.mono fun g => g.2.2.2
  refine bundle h (ev_all l r l r) (ev_all (.of_forall rfl) fq (.of_forall rfl) fq) ?_ ?_
  · exact across wiresOK ht (Setup.iso_valid.bound_const (wires h.live)) hd
      (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)
  · have a := variantSlip h.live.valid e
    have z : σ.u ≲g[X] 1 := by
      simpa only [sub_add_cancel] using WS_evValid.add a.low.bound
        (WS_valid.bound_const (trial h).low)
    have g : Ev (σ.u = (bend τ v δ).u) := by
      filter_upwards [eq] with _ q
      rw [bend]
      dsimp
      rw [q, add_sub_cancel]
    exact (z.const_box WS_evValid _).box_congr (ev_all g (.of_forall rfl) g (.of_forall rfl))

omit [Cusp.Engine] [RegAPI] [ThermostatAPI] in
theorem down_step (hs : Step δ) (tiny : δ ≺₀ 1) {t : Hy ℝ}
    (ht : Ev (t ∈ Ioc (0 : ℝ) δ)) :
    Step t ∧ t ≺₀ 1 :=
  ⟨filter_all _i => ⟨(¡ht).1, (¡ht).2.trans (¡hs).2⟩,
    (Bound.of_le (ht.mono fun g => g.1.le) (ht.mono fun g => g.2)).trans_little tiny⟩

variable [CabinetAPI] [ClipAPI] [WaveRegAPI] [He.DampAPI]

theorem op_derivative (h : Original p τ) (hv : v ≲g[X] 1)
    (hs : Step δ) (tiny : δ ≺₀ 1) :
    Ev (Tendsto (fun t => ((bend τ v t).mach p).op v)
      (𝓝[>] 0) (𝓝 ((τ.mach p).op v))) := by
  let f : Hy (ℝ → Field) := fun t => ((bend τ v t).mach p).op v
  suffices Ev (Tendsto f (𝓝[>] 0) (𝓝 (f 0))) by simpa only [f, bend_zero]
  refine to_derivative (hs.mono fun g => g.1) ?_
  intro t ht
  obtain ⟨st, tt⟩ := down_step hs tiny ht
  have c := bend_cloth h hv st tt
  have w := hv.const_box WS_evValid (two t t)
  have q := mach_ws (s := 5) (j := 0) c le_rfl .univ (tint c (Nat.zero_le _)).six
    (ws_cd w (by turf_pay c.valid))
    (w.box_ws_of_le (by turf_pay c.valid) (by turf_pay c.valid))
  exact across_out (x := f (quad 0 t t (t + t))) Iso_evValid st (q.fit_box_iso (by norm_num))

variable [ParaPhysAPI] [MoserAPI] [ParaNonlinearAPI]

omit [ThermostatAPI] in
theorem strike_ws (h : Original p τ)
    {B : Hy Ultra.Box} {z : HC (Take θ)} (c : Cloth .base B p (θ.pct 90) z) :
    strike p τ z ≲g[(Y).box B] 1 :=
  (WS_evValid.box B).sub (bare_good c)
    (mach_ws c (by turf_pay c.valid) .univ (tint c le_rfl).six
      (.of_forall fun _ => smooth h)
      (unif_box WS_valid (iso_ws h.iso h.live.per (by turf_pay c.valid))))

theorem strike_change (h : Original p τ) (e : Variant p τ σ)
    (hv : v ≲g[X] 1) (hs : Step δ) (tiny : δ ≺₀ 1) (eq : Ev (δ • v = σ.u - τ.u))
    (hd : σ.setup.wires - τ.setup.wires ≺₀g[Setup.iso (θ.pct 90)] δ) :
    strike p τ σ - strike p τ (bend τ v δ) ≺₀g[Y] δ := by
  apply g_little_iff_shrink.mpr
  filter_upwards [shrink_ty _, g_little_iff_shrink.mp hd] with t ht g
  have st := ht.1.mul hs
  have c := bridge h e hv tiny eq st g
  have q := across_out WS_evValid st (strike_ws h c)
  exact q

variable [RunAPI] [FamiliarAPI]

/-- Bare Taylor, fixed settings. -/
theorem strike_line (h : Original p τ) (hv : v ≲g[X] 1)
    (hs : Step δ) (tiny : δ ≺₀ 1) :
    strike p τ (bend τ v δ) - strike p τ τ - δ • listen p τ v ≺₀g[Y] δ := by
  let f : Hy (ℝ → Field) := fun t => strike p τ (bend τ v t)
  have q : f δ - f 0 - δ • listen p τ v ≲g[Y] δ ^ 2 * 1 := by
    refine WS_evValid.taylor_box (.of_forall (WS_closed (by turf_pay h.live.valid) _ _)) ?_ hs ?_
    · have ready := (pulse (trial h)).cabinet.real.ready
      filter_upwards [hv.mem, ev_at.mp ready ∅ (.of_forall fun hx => hx),
        op_derivative h hv hs tiny] with _ hv hr ht
      exact strike_deriv (shape h) (smooth h) hr (low_class h.live.valid hv) ht
    · intro t ht
      obtain ⟨st, tt⟩ := down_step hs tiny ht
      exact strike_ws h (bend_cloth h hv st tt)
  simp only [f, bend_zero, sq, mul_one] at q
  exact q.trans_rel (Budget.little_base.mpr (by
    simpa only [one_mul] using tiny.mul_bound (show δ ≲ δ from .rfl)))

theorem bare_taylor (h : Original p τ) (e : Variant p τ σ)
    (hp : Ev (0 < δ)) (tiny : δ ≺₀ 1)
    (hd : σ.setup.wires - τ.setup.wires ≺₀g[Setup.iso (θ.pct 90)] δ)
    (hu : σ.u - τ.u ≲g[X] δ) :
    strike p τ σ - strike p τ τ - listen p τ (σ.u - τ.u) ≺₀g[Y] δ := by
  let z : Hy Field := δ⁻¹ • (σ.u - τ.u)
  have hs := Step.of_tiny hp (tiny.strict (.of_forall one_ne_zero))
  have eq : Ev (δ • z = σ.u - τ.u) :=
    hs.ne.mono fun g => smul_inv_smul₀ g _
  have hz : z ≲g[X] 1 := (WS_evValid.unscale hs.ne).mpr (by simpa)
  refine (WS_evValid.add (strike_change h e hz hs tiny eq hd)
    (strike_line h hz hs tiny)).congr ?_
  filter_upwards [eq] with _ q
  rw [← map_smul, q, ← add_sub_assoc, ← add_sub_assoc, sub_add_cancel]

variable [ResponseAPI]

omit [ThermostatAPI] [ParaPhysAPI] [MoserAPI] [ParaNonlinearAPI]
  [WaveRegAPI] [ClipAPI] [He.DampAPI] in
theorem reset_error (h : Original p τ) (e : Variant p τ σ)
    (hv : v ≲g[X] δ) :
    snapshot p σ v - snapshot p τ v ≺₀g[Y] δ := by
  obtain ⟨B, b, q⟩ := ((eventually_bud _).and (vine h e)).exists
  have w := hv.const_box WS_evValid B

  have s : snapshot p (daisy τ σ) v ≲g[(Y).box B] δ :=
    snap_ws q (tint q.toCloth le_rfl) all_lit
      (w.fit_box_wave (lower_cd (ws_cd w (by turf_pay q.valid)))
        (.of_forall .univ) (by turf_pay q.valid))
  exact s.sub_bud WS_evValid b

variable [PanelAPI]

theorem taylor (h : Original p τ) (e : Variant p τ σ)
    (ref : ∀ t, EqOn (τ.F t) 0 ki)
    (hp : Ev (0 < δ)) (tiny : δ ≺₀ 1)
    (hd : σ.setup.wires - τ.setup.wires ≺₀g[Setup.iso (θ.pct 90)] δ)
    (hu : σ.u - τ.u ≲g[Low θ θ.xhi univ] δ) :
    σ.message p - σ.send p τ.u - τ.echo p (σ.u - τ.u) ≺₀g[Y] δ := by
  have d : σ.u - τ.u ≲g[X] δ := hu.ws_of_le (by turf_pay h.live.valid) le_rfl
  have r := WS_evValid.sub (bare_taylor h e hp tiny hd d) (reset_error h e d)
  refine ((cut_ws (r.const_box WS_evValid (Box.unit ∅))
    (by turf_pay h.live.valid)).of_const_box).congr (.of_forall ?_)
  intro _
  change _ = canon (leaf p σ) - canon (σ.push p τ.u) - canon (reply p τ _)
  rw [strike_self, strike, leaf_eq, push_eq, reply_eq, map_sub (snapshot p σ)]
  simp only [map_sub, map_neg, blank (trial h) ref]
  abel

theorem makeTaylorAPI [TorBoxAPI] : TaylorAPI where
  correct := correct
  send_good := send_trial
  echo_good := echo_bound
  echo_iso := echo_original
  near_send := near_send
  near_echo := near_echo
  taylor := taylor

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Room.makeTaylorAPI

end Strike

end RelaySection

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Room
