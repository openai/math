module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareThermal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareSafety
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Scene
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ground
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway.EntryProof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWindLabel
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build.Glue
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build.Proof
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Stations in vacuum

Data for a station. The spectral/frame facts we use (including
powering), conversions with classical spaces, and initial consequences
of vacuum and gauge at a station.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => V 4

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.East

variable {d : ℕ} {P β : ℝ}

/-!
## Using the spectral criterion

The compact past hypothesis together with a gap is enough to use the seam
spectral splitting theory. Conversely, to instantiate our result in the
main constructions, East gives us compact past (and low estimates) at the
original and all repeated periods.
-/

section

variable {I : Type} [Fintype I] {x : Return I} {r : ℝ}

private theorem Cut.split [Green.Dichotomy] [LabelAPI] [RunAPI] [StateAPI]
    (h : Cut x r) (b : x.Base r) : x.Split r := by
  refine Return.Build.split_of_clean b h.gap ?_ h.low
  intro s lo hi
  obtain ⟨μ, hμ, comp⟩ := h.compact lo hi
  have l : 20 ≤ s := le_trans (by norm_num) lo
  have bound := b.A_bound l hi
  exact ⟨μ, hμ, Shop.state_valid, Shop.state_valid, Shop.state_sep,
    StateAPI.state_complete b.fit.shop l, ⟨1, zero_le_one, fun _ _ h => by rwa [one_mul]⟩,
    bound, bound, comp⟩

variable [Return.API]

private theorem cut [DecidableEq I] (f : x.Frozen r) (g : x.gap) : Cut x r where
  compact lo hi :=
    have ⟨μ,hμ,c⟩ := f.spectral.clean lo hi
    ⟨μ,hμ,c.cp⟩
  gap := g
  low := (f.spectral.atGap g).low

end

private theorem budget {k : ℕ} (h : 600000 ≤ k) : Machine.threshold ≤ (k : ℝ) - 20 :=
  le_sub_iff_add_le.mpr
    (le_trans (by norm_num [Machine.threshold]) (Nat.cast_le (α := ℝ) |>.mpr h))

theorem spectral_of_frame [BaseAPI] [Return.API]
    {θ γ k s u} {R : Reader d} (h : Frame θ γ P k s u β R) :
    Spectral γ P k s u (-4) β R where
  low := h.low
  one := h.one
  no_alloc := h.no_alloc
  setup := h.hall.studio.setup
  rim z hz := h.hall.studio.rim z (by rw [mem_singleton_iff.mp hz]; constructor <;> norm_num)
  profile := h.hall.profile
  periodic := h.hall.periodic
  ready := h.ready
  rate := (show (-4 : ℝ) ≤ -0.1 by norm_num).trans h.rate
  neg := by norm_num
  reads := h.reads
  powers := by
    rintro _ ⟨m, hm, rfl⟩
    have f := h.repeat hm
    exact ⟨cut (f.toBase.frozen h.rate (budget h.low) (sub_add_cancel ..).le) f.gap,
      fun a => ⟨cut (f.toBase.auxFrozen a (budget h.low) (sub_add_cancel ..).le) (f.auxGap a),
        f.auxPast a⟩⟩

/-!
## Wave equipment at the station

Even before assuming the spectral hypotheses. So in particular
the operators used for those hypotheses are legitimate return
operators (`Return.Base.solve`, etc.).
-/

abbrev outside := shop.inner 0

theorem torus : shop.Torus := ⟨rfl, fun _ => rfl⟩

namespace Geometry

private theorem radius_ok : Archway.Rim 0.130 := ⟨by norm_num, le_rfl⟩

private theorem stencil [PanelAPI] : ∃ st, shop.Accepts st :=
  ⟨_, Archway.Radius.accept 0.196 radius_ok⟩

variable {γ n s u} (p : Geometry γ P n s u)

include p

theorem lo {j} (h : j ≤ 600000 := by decide) : j ≤ n := h.trans p.low

theorem pos : 0 < P := zero_lt_one.trans_le p.one

theorem regular {k} (hk : k ≤ n) : u.Class k univ :=
  p.profile.class.of_le hk

theorem per : u.Per univ := fun _ _ => p.profile.per _

theorem shape {k : ℕ} (hk : k ≤ n) : Shape k (s.expand 0) :=
  (p.setup.shape _).of_le (by exact_mod_cast hk)

private theorem arena : Archway.Arena 0.196 (s.expand 0) :=
  Archway.arena p.setup ⟨by norm_num, by norm_num⟩

variable [ClipAPI] [PanelAPI]

theorem firm : Firm γ P (cell s u) n := by
  have c : Archway.Core γ 0.196 (s.expand 0) u :=
    ⟨p.arena, fun t x _ => p.ready t x trivial⟩
  have inlet : Shop.Past (optic γ u) univ shop.inner :=
    PanelAPI.past_ballE (by norm_num) (by norm_num) (Archway.optic_periodic p.per _)
      (PanelAPI.efflux_panelE (fun _ _ _ => p.ready _ _ trivial)
        (c.efflux (singleton_subset_iff.mpr ⟨by norm_num, by norm_num⟩) p.rim))
  have hub : Hub γ P (cell s u) n := {
    one := p.one
    period := ⟨fun _ => rfl, p.setup.periodic.expand Setup.valid_zero, p.periodic⟩
    shape := p.shape le_rfl
    iso := p.profile.iso p.periodic p.pos
    per := p.per
    equipped := ⟨Archway.Radius.good 0.196 radius_ok, inlet, c.quiet radius_ok⟩
    robust := ⟨1, one_pos, fun _ _ _ => Shop.past_univ⟩
  }
  exact ⟨p.lo, hub, torus, p.ready⟩

private theorem harbor : PB.Harbor (s.expand 0) γ u core shop where
  toStatic := PB.staticE ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  sensors z hz := p.arena.sensors z (.inl hz)
  senders _ hz := p.firm.hub.equipped.quiet _ (.inl hz)
  ready _ _ _ := p.ready _ _ trivial
  out := Shop.past_univ
  inlet := p.firm.hub.equipped.inner

theorem label : Label (s.expand 0) P n u :=
  p.firm.hub.label p.lo

variable [LabelAPI]

theorem base : (ret γ P β s u).Base ((n : ℝ) - 20) :=
  ⟨p.label.established γ (budget p.low) (sub_add_cancel ..).le,
    p.firm.hub.fit p.lo, p.firm.hub.period.shop, stencil⟩

theorem aux_base [RegAPI] (a) : (auxiliary γ P β s u a).Base ((n : ℝ) - 20) := by
  have lo : 2 ≤ n := p.lo
  have shifted : Label (s.expand 0) P (n - 2 + 2) u := Nat.sub_add_cancel lo ▸ p.label
  have hi : ((n : ℝ) - 20) + 1 ≤ ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub lo, Nat.cast_ofNat]
    linarith
  have e := shifted.wind γ a (budget p.low) hi
  exact ⟨e, p.harbor.fit a e.sender_per, p.firm.hub.period.shop, stencil⟩

end Geometry

/-!
## Notation for a vacuum spectral station

As in East, packaging the data and its properties, including vacuum on
the core. Direct consequences for returns including stability under
powering.
-/

section

structure Station (d : ℕ) (P β : ℝ) where
  α : ℝ
  γ : ℕ
  k : ℕ
  s : Setup
  u : Ground G
  R : Reader d
  frame : Spectral γ P k s u α β R
  vac : ∀ z, sp z ∈ core → weft .e u z = 0
  constraint : (s.expand 0).C u = 0

variable (p : Station d P β)

abbrev Station.x := ret p.γ P β p.s p.u
abbrev Station.y (a) := auxiliary p.γ P p.α p.s p.u a
abbrev Station.r : ℝ := p.k - 20

abbrev Station.H := p.x.mode p.R
abbrev Station.S := p.x.auto p.R
abbrev Station.action := p.x.action p.R
abbrev Station.scene := p.s.expand 0

namespace Station

def ofFrame [BaseAPI] [Return.API]
    {θ γ k s u} {R : Reader d} (h : Frame θ γ P k s u β R)
    (hv : ∀ z, sp z ∈ core → weft .e u z = 0)
    (hc : (s.expand 0).C u = 0) :
    Station d P β :=
  ⟨_, _, _, _, _, _, spectral_of_frame h, hv, hc⟩

theorem lo {j} (h : j ≤ 600000 := by decide) : j ≤ p.k := p.frame.lo h

theorem le_r {s : ℝ} (h : s ≤ 599980 := by norm_num) : s ≤ p.r := by
  apply le_trans h
  apply le_sub_iff_add_le.mpr
  norm_num
  exact_mod_cast p.frame.low

theorem le_r1 {s : ℝ} (h : s ≤ 599980 := by norm_num) : s ≤ p.r+1 :=
  (p.le_r h).trans (le_add_of_nonneg_right zero_le_one)

include p in
theorem pos : 0 < P := p.frame.pos

theorem rate_le (a) : (p.y a).rate ≤ β * P :=
  mul_le_mul_of_nonneg_right p.frame.rate p.pos.le

theorem no_alloc : p.scene.setup.na = 0 := p.frame.no_alloc

theorem shape {k : ℕ} (hk : k ≤ p.k) : Shape k p.scene :=
  p.frame.shape hk

private theorem cuts :
    Cut p.x p.r ∧ ∀ a, Cut (p.y a) p.r ∧ (p.y a).past = ⊥ :=
  p.frame.powers P ⟨1,Nat.one_pos,by rw [Nat.cast_one, one_mul]⟩

theorem empty (a) : (p.y a).past = ⊥ := (p.cuts.2 a).2

variable [ClipAPI] [PanelAPI] [LabelAPI]

theorem base : p.x.Base p.r := p.frame.base

theorem aux_base [RegAPI] (a) : (p.y a).Base p.r := p.frame.aux_base a

variable [RunAPI] [Green.Dichotomy] [StateAPI]

theorem split : p.x.Split p.r := p.cuts.1.split p.base

theorem aux_split [RegAPI] (a) : (p.y a).Split p.r :=
  (p.cuts.2 a).1.split (p.aux_base a)

theorem facts : p.x.FrameFacts p.r p.R :=
  Return.Build.frame p.base p.split p.frame.reads

theorem auto (v) : p.S v = p.action v :=
  p.facts.auto v

theorem grows : Return.Grows p.S (β * P) :=
  p.facts.grows

theorem shifts (v) : advance P (p.H v) = p.H (p.S v) := by
  rw [p.auto]
  exact funext (p.facts.mode_twists v)

theorem read (v) : p.R ((p.H v).pair 0) = v := by
  rw [p.facts.mode_pair, p.facts.read_emb]

theorem injective : Function.Injective p.H :=
  Function.LeftInverse.injective (g := fun (h : Ground G) => p.R (h.pair 0)) p.read

variable {m : ℕ} (hm : 0 < m)

include hm

theorem reprise : p.x.Reprise p.r m :=
  Return.Build.reprise p.base p.split hm

theorem spectral_rep : Spectral p.γ (m * P) p.k p.s p.u p.α β p.R :=
  { p.frame with
    one := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) p.frame.one
    setup := p.frame.setup.repeat hm
    periodic := p.frame.periodic.nat_mul m
    reads := ((p.reprise hm).frame p.frame.reads).1
    powers := by
      rintro L ⟨n, hn, rfl⟩
      exact p.frame.powers _ ⟨n*m, mul_pos hn hm, by rw [Nat.cast_mul, mul_assoc]⟩ }

def rep (hm : 0 < m) : Station d (m * P) β :=
  { p with frame := p.spectral_rep hm }

theorem rep_action : (p.rep hm).action = p.action ^ m :=
  ((p.reprise hm).frame p.frame.reads).2.2.1

theorem rep_mode : (p.rep hm).H = p.H :=
  ((p.reprise hm).frame p.frame.reads).2.2.2

end Station

end

/-!
## Smooth-field / spectral history bridge

For high regular solutions there is little difference between the wave
framework and classical regularity. Here we package qualitative conversions,
including time bootstrapping on individual compact slabs for whole-line
solutions, not necessarily bounded.
-/

section

variable {k j : ℕ} {a b s : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}

theorem Supported.safe (h : Supported outside k u) (t) : shop.Safe t (u t) :=
  fun _ hx => h.vanish t hx

theorem Supported.slab (h : Supported outside k u) (hab : a < b) :
    (Iso k (Icc a b)).mem u :=
  (h.regular.mono (subset_univ _)).mem_iso_compact
    (fun _ _ => h.per _ trivial) (.Icc hab) isCompact_Icc

variable [FiniteDimensional ℝ E] [RegAPI]

theorem Supported.wave (h : Supported outside k u) (hk : 2 ≤ k) (hs : s + 1 ≤ k) (hab : a < b) :
    (Wave s (Icc a b)).mem u :=
  Iso_wave_mem (h.slab hab) (.Icc hab) (fun _ _ => h.per _ trivial)
    ((h.regular.of_le (by omega)).mono (subset_univ _)) hk hs

end

variable {I : Type} [Fintype I] {x : Return I} {f u : Ground (I → ℝ)}

theorem Supported.force [RegAPI] (h : Supported outside k f) (hx : x.c = shop)
    (hk : 2 ≤ k) (hs : s ≤ k) :
    x.Force s f := by
  intro a b hab
  rw [hx]
  obtain ⟨_, hw⟩ := h.wave hk ((sub_add_cancel s 1).le.trans hs) hab
  exact ⟨_, Wave_force hw (fun t _ => h.safe t) le_rfl⟩

theorem Supported.toGlobal [RegAPI] [Micro.ParaPhysAPI]
    (h : Supported outside k u) (hx : x.c = shop)
    (hk : 21 ≤ k) (hs : s + 1 ≤ k) (e : x.m.op u = f) :
    x.Global s f u := by
  intro a b hab
  rw [hx]
  have hlo : 2 ≤ k := by omega
  refine ⟨h.wave hlo hs hab, torus.fits (.Icc hab) (h.wave hlo ?_ hab) (fun t _ => h.safe t),
    (h.regular.of_le hlo).mono (subset_univ _), fun t _ z _ => congrFun (congrFun e t) z⟩
  norm_num; exact_mod_cast hk

theorem op_of_global (hx : x.c = shop) (hu : x.Global s f u) : x.m.op u = f := by
  funext t z
  obtain ⟨b,hb⟩ := exists_gt t
  exact (hu _ _ hb).eqn t (left_mem_Icc.mpr hb.le) (by rw [hx]; trivial)

theorem supported_of_global [Machine.ThermalAPI] (hx : x.c = shop)
    (shiny : x.m.Shiny x.P k) (hot : Machine.Hot k) (fit : x.m.Fit x.c)
    (hi : j + 21 ≤ k) (hs : j + 21 ≤ s)
    (hf : Supported outside (j+21) f) (hu : x.Global s f u) :
    Supported outside j u := by
  have at_t (t) : (∀ z, ContDiffAt ℝ j u.uncurry (tx t z)) ∧
      Micro.TPer (u t) ∧ shop.Safe t (u t) := by
    obtain ⟨b,hb⟩ := exists_gt t
    obtain ⟨n,hn⟩ := exists_int_lt (t / x.P)
    let a := n * x.P
    have ha : a < t := (lt_div_iff₀ (zero_lt_one.trans_le shiny.one)).mp hn
    have hab := ha.trans hb
    have ht : t ∈ Ioo a b := ⟨ha,hb⟩
    have w := hu _ _ hab
    refine ⟨?_, ?_, ?_⟩
    · have win : x.m.Window (Icc a b) := Delay.window_Icc (shiny.period.int_mul n).aligned
      obtain ⟨_, wi⟩ := shiny.iso hot fit (.Icc hab) win (j := j+1) hi
        (w.of_le (by push_cast; linear_combination hs))
        (fun _ _ => hf.per _ trivial) (hf.slab hab)
      exact Iso_class (Iso_mono wi Ioo_subset_Icc_self) isOpen_Ioo t ht
    · obtain ⟨_, ww : WaveBall ..⟩ := w.wave
      exact (ww.pair t (Ioo_subset_Icc_self ht)).1.per
    · rw [← hx]
      exact (w.fits t (Ioo_subset_Icc_self ht)).1.2
  exact ⟨fun t _ => (at_t t).1, fun t _ => (at_t t).2.1, fun t z => (at_t t).2.2 z⟩

end

/-!
## Vacuum throughout the expanding chamber

From the local vacuum hypothesis on a central chart to vacuum on a
neighborhood of the variation support in all torus copies. The reduced
residual there is also zero. We also record the residual identity for
perturbations with support.
-/

section

theorem open_outside : IsOpen outside := (tor_ballE _).isOpen

theorem outside_nonempty : outside.Nonempty := by
  let x := (1/2 : ℝ) • dir (1 : V 3)
  have hx : rad x = 1/2 := by
    rw [rad_smul, rad_dir one_ne_zero]
    norm_num
  refine ⟨x, show torRadF x < 0.130 from ?_⟩
  rw [torRadF_eq (mem_cube_of_rad hx.le), radF_lt_iff (by norm_num) (by norm_num), hx]
  norm_num [rflip]

theorem Supported.blank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Ground E} {k} (h : Supported outside k v)
    {z} (hz : sp z ∈ outside) :
    v.uncurry =ᶠ[𝓝 z] 0 :=
  h.eqZero.eventuallyEq_of_mem ((open_outside.preimage continuous_sp).mem_nhds hz)

section

open SmoothBranching.Micro Stabilization.Branching.Micro

theorem periodic_j2 {F : X → G} {a} (h : Function.Periodic F a) :
    Function.Periodic (WJ.j2 F) a := by
  intro z
  refine Prod.ext (periodic_j1 h z) (funext fun i => funext fun j => ?_)
  have hj : Function.Periodic (pd j F) a := by
    intro z
    unfold pd
    rw [periodic_fderiv h z]
  exact DFunLike.congr_fun (periodic_fderiv hj z) _

variable {u h : Ground G}

theorem period_gland (hu : u.Per univ) (n : Λ 3) :
    Function.Periodic (gland .e u) (tx 0 (grid n)) := by
  intro z
  unfold gland seam Cyl.scaleLog
  rw [per_iff.mp hu n z, Pi.add_apply, tx_zero, add_zero]

theorem period_weft (hu : u.Per univ) (n : Λ 3) :
    Function.Periodic (weft .e u) (tx 0 (grid n)) := by
  intro z
  unfold weft
  rw [periodic_j2 (period_gland hu n) z]

theorem period_dWeft (hu : u.Per univ) (hh : h.Per univ) (n : Λ 3) :
    Function.Periodic (dWeft .e u h) (tx 0 (grid n)) := by
  have hg : Function.Periodic (dGland .e u h) (tx 0 (grid n)) := by
    intro z
    unfold dGland seam Cyl.scaleLog
    rw [per_iff.mp hu n z, per_iff.mp hh n z, Pi.add_apply, tx_zero, add_zero]
  intro z
  unfold dWeft
  rw [periodic_j2 (period_gland hu n) z, periodic_j2 hg z]

end

theorem NE_sub (u f g) : NE u (f - g) = NE u f - NE u g :=
  funext fun t => funext fun x => Matrix.mulVec_sub (Reduced.normE (u t x)) (f t x) (g t x)

open SmoothBranching.Micro Stabilization.Branching.Micro in
theorem vac_near {u : Ground G} (hu : u.Per univ)
    (hv : ∀ z, sp z ∈ core → weft .e u z = 0) {z} (hz : sp z ∉ outside) :
    weft .e u =ᶠ[𝓝 z] 0 := by
  have hz' : 0.123 < torRadF (sp z) :=
    (show (0.123 : ℝ) < 0.130 by norm_num).trans_le (not_lt.mp hz)
  filter_upwards [((continuous_torRadF.comp continuous_sp).continuousAt (x := z)).eventually
    (lt_mem_nhds hz')] with y hy
  change 0.123 < torRadF (sp y) at hy
  obtain ⟨n, _, hn⟩ := torRadF_cube (sp y)
  rw [← period_weft hu n y]
  apply hv
  rw [sp_add, sp_tx]
  exact ⟨hn ▸ hy.le, (radF_lt _).le.trans (by norm_num)⟩

theorem background [ClipAPI] {θ γ k s u} (h : Base θ γ P k s u)
    (hv : ∀ z, sp z ∈ core → weft .e u z = 0) :
    Background P outside k u :=
  have hu : u.Per univ := fun _ _ => h.hall.profile.per _
  ⟨open_outside, h.hall.profile.class, hu, h.hall.periodic,
   fun _ => ClipAPI.safe_good (h.ready _ _ trivial),
   fun hz => (vac_near hu hv hz).eq_of_nhds⟩

namespace Station

variable (p : Station d P β)

theorem vacuum_rim {z} (hz : sp z ∉ outside) :
    weft .e p.u =ᶠ[𝓝 z] 0 :=
  vac_near p.frame.per p.vac hz

theorem vacuum {z} (hz : sp z ∉ outside) : weft .e p.u z = 0 :=
  (p.vacuum_rim hz).eq_of_nhds

variable [ClipAPI]

theorem good (z) : Reduced.Good (p.u.uncurry z) :=
  ClipAPI.safe_good (p.frame.ready _ _ trivial)

theorem background : Background P outside p.k p.u :=
  ⟨open_outside, p.frame.profile.class, p.frame.per, p.frame.periodic, p.good, p.vacuum⟩

theorem desk (z) : p.scene.Desk .e p.u z :=
  ⟨p.shape (k := 4) p.lo, rfl, (p.frame.regular (k := 3) p.lo).at trivial, p.good z⟩

variable [WardAPI]

omit [ClipAPI] in
theorem ward {v z} (hv : p.scene.Desk .e v z) :
    (NE v (p.scene.F v)).uncurry z = weft .e v z +
      (p.scene.B v (p.scene.C v)).uncurry z := by
  rw [hv.ward, Scene.alloc_eq_zero p.no_alloc]
  exact sub_zero _

theorem residual (z) :
    (NE p.u (p.scene.F p.u)).uncurry z = weft .e p.u z := by
  rw [p.ward (p.desk z), p.constraint, Scene.B_zero]
  exact add_zero _

theorem residual_zero {z} (hz : sp z ∉ outside) :
    (p.scene.F p.u).uncurry z = 0 :=
  (NE_eq_zero (p.good z)).mp ((p.residual z).trans (p.vacuum hz))

theorem ward_diff {v z} (hv : p.scene.Desk .e v z)
    (hvz : sp z ∈ outside → v.uncurry z = p.u.uncurry z) :
    (NE v (p.scene.F v - p.scene.F p.u)).uncurry z =
      weft .e v z - weft .e p.u z + (p.scene.B v (p.scene.C v)).uncurry z := by
  have e : (NE v (p.scene.F p.u)).uncurry z = weft .e p.u z := by
    by_cases hz : sp z ∈ outside
    · rw [← p.residual]
      exact congrArg (fun g => Matrix.mulVec (Reduced.normE g) _) (hvz hz)
    · rw [p.vacuum hz]
      exact (NE_eq_zero hv.good).mpr (p.residual_zero hz)
  rw [sub_add_eq_add_sub, ← p.ward hv, ← e, NE_sub]
  rfl

end Station

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction
