module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Archer.Weights
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GlideTrips
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.EEngineVoucherChest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI

/-!
# Tonal linear stress

On the linear scales (axial era; ADS dann). The operator before
re-solving for oscillations (`libra`) respects channels, choke support, axial tones and packs.
In particular tone preservation uses that a resonant axial fee
can be frozen locally on occupied modes. Also, cabin spectra have
no modes with E absent and G present, by slot analysis.

Then we analyze the WKB feedback operators (levers) in two particular
settings and prove `Target.scales`. See also “Reply at nominal retention”
below.

At end: assembly provider for `Archery`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Archer

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc
open Place Aurora Cal Filter Ext.Raw Aurora.Raw
open scoped ArrayFast Classical

-- Instance shortcut for Cartesian spaces.

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom]
variable {b : Book} {o : Office b} {e : Age}

local notation "cabin" => Cabin o e
local notation "raw" => libra o.rig
local notation "V" => o.oracle.venue
local notation "Λ" => o.oracle.Λ
local notation "w" => o.oracle.w

namespace Balance
variable (h : Balance o e) {f g : Packet b.page}
include h

/-! ## No stranded G modes -/

omit h [Size] [Socket] in
theorem core (u : Code b.page K) : channel u ∈ Kin.core ↔ u = 0 := by
  change channel _ = .base ↔ _
  unfold channel
  split_ifs <;> simp_all

omit h in
theorem silent {d : PixelSite}
    (eq : ∀ e g, f d.1 (enc e g d.2.1, d.2.2) = 0) (l) :
    f.seats d l = 0 := by
  unfold Packet.seats seat
  simp_rw [eq]
  exact fourierCoeffZ_zero l

/-- A label with no E part can have no G part.
This uses the calendar transition and support behind it. -/
theorem absent (hf : cabin f) {d l} (hl : CartInt l) (hne : f.seats d l ≠ 0)
    (he : l.1 = 0) : l.2 = 0 := by
  have v : Vault o d.2.2 := by
    by_contra hn
    exact hne (silent (fun _ _ => by_contra fun n => hn (hf.vault n)) l)
  have t : ¬(e.showing o.toJar).Open d.2.2 := fun nv => nv.elim (· h.latch.late) v.2
  by_contra ng
  refine hne (Matrix.ext fun i j => ?_)
  rw [Packet.seats, seat_entry]
  by_contra ne
  have adm : (e.showing o.toJar).Admits d l :=
    (hf.has i j).1.carries hl ne
  exact ng (adm.zero t he)

theorem absent_core (hf : cabin f) (eq : keep .core f = f) {d l} (hl : CartInt l)
    (hne : f.seats d l ≠ 0) : l = 0 :=
  have he := (core _).mp ((h.latch.keep_eq hf _).mp eq d l hl hne)
  Prod.ext he (h.absent hf hl hne he)

section Full
variable [IntegrationTheory] [FourierTheory]

/-- Analysis in two steps. -/
private theorem decompose (hf : cabin f) (a l θ x) :
    Clock.mode (f a) (Engine.pack (l,θ)) x =
      fourierCoeffZ (fun t => f.seats (a,t,x) l) θ := by
  have lifts : Lifts _ := (LiftsOn.id.pair (.const x)).post (h.uni hf a).lifts
  refine Eq.trans ?_ (fourierCoeffZ_prod'
    ((lifts_pack.post lifts).mono (Set.subset_univ _)) (l,θ))
  rw [Clock.mode_apply, fourierCoeffZ_apply, fourierCoeffZ_apply, ← unitZ_reindex pack_reindex]
  · simp only [waveZ, pairZ_neg_left, pairZ_pack]
  exact (((LiftsOn.const _).pairZ LiftsOn.id).wave.smul lifts).mono (Set.subset_univ _)

/-- No G-only coefficients. -/
theorem no_stray (hf : cabin f) (a) {k} (hk : CartInt k)
    (he : eh k = 0) (hg : gh k ≠ 0) :
    Clock.mode (f a) k = 0 := by
  have hl := (cartInt_prod.mp (unpack_reindex.cartInt_iff.mpr hk)).1
  funext x
  rw [← enc_decode k, ← pack_apply ((eh k, gh k), chi k), h.decompose hf]
  have ne (t) : f.seats (a,t,x) (eh k, gh k) = 0 := by_contra fun n => hg (h.absent hf hl n he)
  simp_rw [ne]
  exact fourierCoeffZ_zero _

end Full

/-! ## Channels and snow -/

theorem keep_mode (hf : cabin f) (c a) {k} (hk : CartInt k) :
    Clock.mode (keep c f a) k =
      if channel (eh k) ∈ c then Clock.mode (f a) k else 0 := by
  funext x
  rw [h.latch.clock_keep hf c a hk]
  split <;> rfl

theorem away_E (hf : cabin f) (eq : keep .core f = f) (a) {k}
    (hk : CartInt k) (he : eh k ≠ 0) : Clock.mode (f a) k = 0 := by
  rw [← eq, h.keep_mode hf .core a hk, ite_eq_right ((core _).not.mpr he)]

theorem core_tt (hf : cabin f) (eq : keep .core f = f) : tt o f = f := by
  rw [← eq, h.latch.tt_keep hf, h.latch.keep_core_tt hf]

theorem mute (hf : cabin f) {a t x}
    (hs : ∀ l, CartInt l → f.seats (a,t,x) l = 0) (u v) :
    f a (enc u v t, x) = 0 := by
  rw [← h.latch.keep_univ hf, keep, publish, printFilm_enc]
  simp only [Set.mem_univ, ↓reduceIte]
  exact (congrFun (synthZ_congr (g := 0) hs) _).trans (synthZ_zero _)

variable [ClockTheory]

theorem mode_ext (hf : cabin f) (hg : cabin g)
    (eq : ∀ a k, CartInt k → Clock.mode (f a) k = Clock.mode (g a) k) :
    f = g := funext fun a =>
  Clock.ext_mode (h.uni hf a).lifts (h.per hf a) (h.uni hg a).lifts (h.per hg a) (eq a)

theorem raw_mode (hf : cabin f) (a k) :
    Clock.mode (raw f a) k = L Λ (V a) (Clock.mode (f a) k) :=
  Clock.mode_lin (h.uni hf a) ..

variable [RawTheory] [ZoomTheory]
variable [GenericTheory] [IntegrationTheory] [VentTheory] [AfterTheory]

theorem raw_keep (hf : cabin f) (c) : raw (keep c f) = keep c (raw f) := by
  have s := (h.latch.keep_law c).closed hf
  refine h.mode_ext (h.raw_safe s)
    ((h.latch.keep_law c).closed (h.raw_safe hf)) (fun a k hk => ?_)
  rw [h.raw_mode s, h.keep_mode hf c a hk, h.keep_mode (h.raw_safe hf) c a hk]
  split
  · exact (h.raw_mode hf _ _).symm
  · exact L_zero ..

theorem raw_core (hf : cabin f) (eq : keep .core f = f) :
    keep .core (raw f) = raw f := by rw [← h.raw_keep hf, eq]

end Balance

/-- Slightly more local geometry at a wage.
`steel`: can freeze the coin on nearby occupied modes. -/
structure Gauge (o : Office b) (j : ℕ) : Prop extends Balance o (.wage j true) where
  choke (x) : b.Lit x → ∀ᶠ y in hood x, Age.Choke o.a j y ↔ Age.Choke o.a j x
  steel (x) : ∀ᶠ y in hood x, ∀ k, CartInt k →
    coin o y (eh k) = coin o x (eh k) ∨
      (∀ f, Igloo o j f → ∀ a, Clock.mode (f a) k y = 0)

namespace Gauge
variable {j : ℕ} (h : Gauge o j) {f : Packet b.page}
local notation "ig" => Igloo o j
include h

theorem snow [RawTheory] [ZoomTheory] (hf : ig f) (hs : Snowline o j f) :
    Snowline o j (raw f) := by
  intro a z ne
  by_contra nc
  refine ne (h.raw_local (θ := z.1) (x := z.2) hf ?_)
  filter_upwards [h.choke z.2 (h.raw_vault hf ne).1] with y eq
  exact by_contra fun ne => nc (eq.mp (@hs a (z.1,y) ne))

/-! ## Axial tones -/

abbrev northward (b : Book) (a : Air) (t : K) : Air :=
  a + Pi.single 1 (2*K.pi/b.mz*t)

omit h [Size] [Socket] in
theorem lifts_northward (a) : Lifts (northward b a) :=
  (LiftsOn.const a).add (((LiftsOn.const (2*K.pi/b.mz)).mul LiftsOn.id).linear
    (LinearMap.single K (fun _ : Fin 3 => K) 1))

theorem tone_germ (hf : ig f) {ζ} (hz : IntK ζ)
    {k} (hk : CartInt k) (hc : channel (eh k) ∈ Kin.ret) (a x) :
    Clock.mode (tone o ζ f a) k =ᶠ[hood x]
      fun y => fourierCoeffZ (fun t => Clock.mode (f (northward b a t)) k y)
        (coin o x (eh k) / b.mz + ζ) := by
  filter_upwards [h.steel x] with y e
  rw [h.latch.clock_tone hf hz a hk, ite_eq_left hc]
  rcases e k hk with eq | ne
  · rw [eq]
  simp_rw [ne f hf]
  exact (fourierCoeffZ_zero _).trans (fourierCoeffZ_zero _).symm

variable [ClockTheory]

theorem trail (hf : ig f) (k a ξ) :
    Trail w (fun t => waveZ ξ t • Clock.mode (f (northward b a t)) k) where
  lift := by
    refine ((((LiftsOn.const ξ).pairZ LiftsOn.id.fst).wave).smul
      (Clock.lifts_mode (f := fun p : Spool b.page × K × K4 =>
        f (northward b a p.2.1) (p.1,p.2.2)) ?_ k))
    exact ((LiftsOn.id.snd.fst.post (lifts_northward a)).pair
      (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)).post
      (Hearth.Has.lifts_uncurry h.room.full.stable hf.has)
  hol t x := ((Clock.uniform_mode (h.uni hf _) k).hol x).linear
    (waveZ ξ t • LinearMap.id)

variable [RawTheory] [ZoomTheory]

theorem raw_here (hf : ig f) (k a a') (x) :
    Clock.mode (raw f a') k x = L Λ (V a) (Clock.mode (f a') k) x := by
  rw [h.raw_mode hf]
  by_cases hv : Vault o x
  · exact L_g _ _ (h.metric _ _).nice (h.fixed hv _ _)
  have hz : Clock.mode (f a') k =ᶠ[hood x] 0 := by
    filter_upwards [h.wide x] with y e
    rw [Clock.mode_apply]
    have n (θ) : f a' (θ,y) = 0 := by_contra fun ne => hv (e.mp (hf.vault ne))
    simp_rw [n]
    exact fourierCoeffZ_zero k
  have eq (G) := L_local Λ G (nice (Clock.uniform_mode (h.uni hf a') k) x) hz
  rw [eq (V a'), eq (V a), L_zero, L_zero]

variable [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem through (hf : ig f) (a k ξ x) :
    L Λ (V a)
      (fun y => fourierCoeffZ (fun t => Clock.mode (f (northward b a t)) k y) ξ) x =
    fourierCoeffZ (fun t => Clock.mode (raw f (northward b a t)) k x) ξ := by
  simp_rw [fourierCoeffZ_apply]
  refine (Trail.integral_L unitZ (h.trail hf k a (-ξ)) Λ (V a) x).trans ?_
  congr 1
  funext t
  rw [L_smul (Clock.uniform_mode (h.uni hf _) k), h.raw_here hf k a]
  rfl

variable [GenericTheory] [VentTheory] [AfterTheory]

theorem raw_tone (hf : ig f) {ζ} (hz : IntK ζ) :
    raw (tone o ζ f) = tone o ζ (raw f) := by
  have r := h.raw_safe hf
  have t := (h.latch.tone_law hz).closed hf
  refine h.mode_ext (h.raw_safe t) ((h.latch.tone_law hz).closed r) ?_
  intro a k hk
  rw [h.raw_mode t]
  funext x
  rw [h.latch.clock_tone r hz a hk]
  split
  · rename_i hc
    rw [L_local _ _ (nice (Clock.uniform_mode (h.uni t a) k) x)
      (h.tone_germ hf hz hk hc a x)]
    exact h.through hf ..
  · rename_i hc
    have q : Clock.mode (tone o ζ f a) k = 0 :=
      funext fun y => (h.latch.clock_tone hf hz a hk y).trans (ite_eq_right hc)
    rw [q, L_zero]; rfl

theorem off_raw (hf : ig f) : off o (raw f) = raw (off o f) := by
  rw [off, ← h.raw_keep hf, ← h.raw_tone hf .zero,
    ← h.raw_sub ((h.latch.keep_law _).closed hf) ((h.latch.tone_law .zero).closed hf)]
  rfl

theorem raw_off (hf : ig f) (eq : off o f = f) : off o (raw f) = raw f := by
  rw [h.off_raw hf, eq]

theorem raw_pure (hf : ig f) {ζ} (hz : IntK ζ) (hf' : PureTone o f ζ) :
    PureTone o (raw f) ζ := by
  rw [h.latch.pure_iff (h.raw_safe hf) hz, ← h.raw_tone hf hz, ← h.raw_keep hf,
    (h.latch.pure_iff hf hz).mp hf']

omit h in
/-- At base, reachable support survives the differentiation at fixed clocks. -/
theorem raw_packs {p : Pod o.toJar} (h : Gauge o p.n.date.val)
    (reach : ∀ x, ∀ᶠ y in hood x, ∀ a t, p.Reaches (a,t,y) ↔ p.Reaches (a,t,x))
    (hp : p.Right) (hf : Packs o p 0 f) :
    Packs o p 0 (raw f) := by
  have eq : keep .core f = f := (h.latch.keep_eq hf.cabin _).mpr fun _ _ hl ne =>
    (Balance.core _).mpr (congrArg Prod.fst (hf.supp hl ne).1)
  have s := h.raw_safe hf.cabin
  have core := h.raw_core hf.cabin eq
  refine {
    «cabin» := s
    tt := h.core_tt s core
    tone := h.raw_pure hf.cabin hp.int hf.tone
    supp := ?_
  }
  rintro ⟨a,t,x⟩ l hl ne
  exact ⟨h.absent_core s core hl ne, by
    by_contra nr
    refine ne (Balance.silent (fun u v => h.raw_local hf.cabin ?_) _)
    filter_upwards [reach x] with y hyn
    exact h.mute hf.cabin
      (fun _ hl => by_contra fun ne => nr ((hyn a t).mp (hf.supp hl ne).2)) u v⟩

end Gauge

/-! ## Levers

Two settings: mac on all inputs; wall on core inputs.
In these subproblems, the trimmed levers (C and T) are local on modes:
at a given oscillator mode and spatial point they act by a complex linear
map (uniform across input and sky). We deduce commutation through tones,
channels, and closure for support and symmetry.
-/

open Rotate

inductive Door | mac | wall

def Door.ret : Door → Ret
| .mac => .mac none
| .wall => .wall

omit [Request] [Design] [Forecast] [Size] [Socket] [Zoom] in
theorem Door.small (d : Door) : d.ret ≠ .full := by cases d <;> nofun

inductive Key | c | t

def Key.pick (i : Key) {X : Type} (c t : X) : X :=
  match i with | .c => c | .t => t

/-- One trimmed feedback operator, always precomposed with oscillating
projection (which will be automatic on the wave input). -/
def lever (o : Office b) (d : Door) (i : Key) (f : Packet b.page) : Packet b.page :=
  let o := o.rig.dock.ops d.ret
  fun a => i.pick o.C o.T (Clock.osc (f a))

/-- The last geometric/sector checks. -/
structure Span (o : Office b) (j : ℕ) : Prop extends Gauge o j where
  sleet : o.Sleet
  ray (i k x) : CartInt k → eh k ≠ 0 → ∃ C : KM →ₗ[KC] KM,
    ∀ f, Igloo o j f → ∀ a,
      Clock.mode (lever o .mac i f a) k x = C (Clock.mode (f a) k x)

abbrev Core {m : Menu} (f : Packet m) := keep .core f = f

/-- Inputs for local-mode analysis. -/
def Keys (o : Office b) (j : ℕ) (d : Door) (f : Packet b.page) : Prop :=
  Igloo o j f ∧ (d = .wall → Core f)

namespace Span

variable {j : ℕ}
local notation "Ig" => Igloo o j
local notation "Hall" => o.hearth (Age.wage j true)
local notation "rack" => o.rig.dock

variable (h : Span o j) {f g : Packet b.page} {d : Door}
include h

theorem keys_keep (hf : Keys o j d f) (c) : Keys o j d (keep c f) :=
  ⟨(h.latch.keep_law c).closed hf.1, fun hw => by
    unfold Core
    rw [h.latch.keep_comm hf.1, hf.2 hw]⟩

theorem keys_tone (hf : Keys o j d f) : Keys o j d (tone o 0 f) :=
  ⟨(h.latch.tone_law .zero).closed hf.1, fun hw => by
    unfold Core
    rw [← h.latch.tone_keep hf.1 _ .zero, hf.2 hw]⟩

theorem split (hf : Ig f) : Ig f.split.2 :=
  h.latch.sub hf (h.latch.center_law.closed hf)

theorem safe : (rack).Safe := h.hot.sound.safe

variable [VentTheory]

theorem door (d : Door) :
    Rotation o ((Age.wage j true).showing o.toJar) .warm d.ret :=
  h.rotation (Forge.showing h.latch.valid) Season.warm_valid d.small

theorem lever_sub (d i f g) :
    lever o d i (f-g) = lever o d i f - lever o d i g := by
  funext a
  rw [Pi.sub_apply]
  dsimp only [lever]
  rw [Pi.sub_apply, Clock.osc_sub]
  cases i
  · exact ((h.door d).lit.linearC a).map_sub ..
  · exact ((h.door d).lit.linearT a).map_sub ..

theorem lever_has (hf : Ig f) (d i) : (Hall).Has (lever o d i f) := by
  cases i
  · exact (h.door d).place.C (f := fun z => f z.1 z.2) hf.has
  · exact (h.door d).place.T (f := fun z => f z.1 z.2) hf.has

variable [Axis.Theory]

theorem basic (hf : Ig f) (a) : o.plan.Basic (Clock.osc (f a)) :=
  ((h.door .mac).lit.fine hf.has a).fineM_basic

theorem response (hf : Ig f) (d i a) :
    o.plan.Basic (lever o d i f a) ∧ o.plan.Sliced (lever o d i f a) := by
  cases i
  · exact (h.door d).lit.C a (h.basic hf a)
  · exact (h.door d).lit.T a (h.basic hf a)

theorem lever_wave (hf : Ig f) (d i) : (Hall).Wave (lever o d i f) where
  has := h.lever_has hf d i
  sliced a := (h.response hf d i a).2
  mean a := by rw [← Clock.mode_DC]; exact (h.response hf d i a).1.spectrum 0 .zero h.safe.dc

theorem lever_match (hf : Ig f) {φ : Map} {a a'} (dance : Dance b a a' φ.iso)
    (pm : ProfileMatch φ Set.univ Eq (f.split.2 a) (f.split.2 a')) (d i) :
    ProfileMatch φ Set.univ (Shift 0) (lever o d i f a) (lever o d i f a') := by
  have eq : ProfileMatch φ Set.univ (Shift 0) (Clock.osc (f a)) (Clock.osc (f a')) :=
    fun _ _ he => pm (by simpa [Shift] using he.symm)
  have t := h.tour.turns dance.axial (φ := φ)
  cases i
  · exact t.C d.ret (h.basic hf a) (h.basic hf a') eq
  · exact t.T d.ret (h.basic hf a) (h.basic hf a') eq

theorem lever_moving (hf : Ig f) (d i) : b.Moving (lever o d i f) := by
  intro a a' φ dance θ θ' eq
  exact h.lever_match (φ := ⟨φ,false⟩) hf dance ((h.split hf).move dance) d i (by simpa [Shift] using eq.symm)

theorem lever_real (hf : Ig f) (r : companion f = f) (d i) :
    companion (lever o d i f) = lever o d i f := by
  have eq : companion f.split.2 = f.split.2 := by
    change companion (f - center f) = f - center f
    rw [linear_companion.map_sub, ← center_companion, r]
  exact companion_of_match fun a => h.lever_match (φ := .real) hf .refl (companion_match eq a) d i

/-! ### Lever symbols -/

omit h [Axis.Theory] [VentTheory] [Socket] [Request] [Design] [Forecast] [Size] in
/-- Mode on a nonzero clock. -/
theorem osc_mode {ι : Type} [Finite ι] [FourierTheory] (y : MP ι) {k}
    (hk : CartInt k) (hn : k ≠ 0) :
    Clock.mode (Clock.osc y) k = Clock.mode y k := by
  rw [Clock.osc, Clock.mode_sub, Pi.sub_apply]
  refine sub_eq_self.mpr (funext fun x => ?_)
  exact (fourierCoeffZ_const (Clock.mean y x) hk).trans (ite_eq_right hn)

variable (o) in
abbrev bell (i : Key) :=
  i.pick (rack).horn.ops.C (rack).horn.ops.T

variable (o) in
abbrev symbol (i : Key) :=
  i.pick (rack).horn.C (rack).horn.T

omit [VentTheory] [Axis.Theory] in
theorem symbol_linear (i) {k} (hk : CartInt k) :
    IsLinearMap KC (symbol o i k) := by
  cases i
  · exact h.safe.C.linear k hk
  · exact h.safe.T.linear k hk

omit [VentTheory] in
theorem bell_signal (i) {y} (hy : o.plan.Basic y) {k} (hk : CartInt k) :
    o.plan.Basic (bell o i y) ∧ Clock.mode (bell o i y) k = symbol o i k (Clock.mode y k) := by
  have s := h.safe.calibrated
  cases i
  · exact ⟨(s.C_response hy).1, s.mode_C hy hk⟩
  · exact ⟨(s.T_response hy).1, s.mode_T hy hk⟩

omit h [Axis.Theory] [VentTheory] [Socket] in
theorem lever_def (d i f a) :
    lever o d i f a = (rack).trim d.ret (bell o i (Clock.osc (f a))) := by cases i <;> rfl

variable [GraftTheory] [FourierTheory]

theorem lever_mode (hf : Ig f) (d i a) {k} (hk : o.plan.Has k) :
    Clock.mode (lever o d i f a) k =
      symbol o i k (Clock.mode (f a) k) -
        (rack).buzz d.ret k (symbol o i k (Clock.mode (f a) k)) := by
  obtain ⟨b,e⟩ := h.bell_signal i (h.basic hf a) hk.int
  have ne : k ≠ 0 := fun e => h.safe.dc (e ▸ hk.2)
  rw [lever_def, Dock.trim, Clock.mode_sub, Pi.sub_apply,
    h.safe.mode_buzz d.ret b hk.int, e, osc_mode _ hk.int ne]

theorem lever_vanish (hf : Ig f) (d i a) {k} (hk : CartInt k)
    (eq : Clock.mode (f a) k = 0) : Clock.mode (lever o d i f a) k = 0 := by
  by_cases hk' : k ∈ o.plan.range
  · rw [h.lever_mode hf d i a ⟨hk,hk'⟩, eq, (h.symbol_linear i hk).map_zero,
      ((h.safe.buzz d.ret).linear k hk).map_zero, sub_self]
  · exact (h.response hf d i a).1.spectrum k hk hk'

theorem pure_lever (hf : Ig f) (i a) {k} (hk : o.plan.Has k) (hp : pureMode k) :
    Clock.mode (lever o .wall i f a) k = symbol o i k (Clock.mode (f a) k) := by
  rw [h.lever_mode hf _ i a hk, Door.ret, h.sleet.wall hk hp, Pi.zero_apply, sub_zero]

/-- In wall, pure-mode outputs equal the untrimmed ones. -/
theorem pure_bell (hf : Ig f) (i a) {k} (hk : o.plan.Has k) (hp : pureMode k) :
    Clock.mode (lever o .wall i f a) k = Clock.mode (bell o i (Clock.osc (f a))) k := by
  rw [h.pure_lever hf i a hk hp, (h.bell_signal i (h.basic hf a) hk.int).2, osc_mode _ hk.int hp.2.2]

/-- Pointwise symbol in the pure case. -/
theorem pure_matrix (i) {k} (hk : o.plan.Has k) (hp : pureMode k) (x) :
    ∃ L : KM →ₗ[KC] KM, ∀ f, Ig f → ∀ a, Clock.mode (lever o .wall i f a) k x =
      L (Clock.mode (f a) k x) := by
  refine ⟨{
    toFun := fun A => symbol o i k (fun _ => A) x
    map_add' A B := congrFun ((h.symbol_linear i hk.int).map_add (fun _ => A) (fun _ => B)) x
    map_smul' z A := congrFun ((h.symbol_linear i hk.int).map_smul z (fun _ => A)) x
  }, fun f hf a => ?_⟩
  rw [h.pure_lever hf i a hk hp]
  have e := h.sleet.point hk hp x (Clock.mode (f a) k) (fun _ => Clock.mode (f a) k x) rfl
  cases i
  · exact e.1
  · exact e.2

variable [IntegrationTheory]

theorem mac_none (hf : Ig f) (i a) {k} (hk : CartInt k) (he : eh k = 0) :
    Clock.mode (lever o .mac i f a) k = 0 := by
  by_cases r : k ∈ o.plan.range
  · have hp : o.plan.Has k := ⟨hk,r⟩
    by_cases hg : gh k = 0
    · rw [h.lever_mode hf _ i a hp, Door.ret, h.sleet.mac hp
        ⟨he,hg, fun e => h.safe.dc (e ▸ r)⟩, id_eq, sub_self]
    exact h.lever_vanish hf _ i a hk (h.no_stray hf a hk he hg)
  exact (h.response hf _ i a).1.spectrum k hk r

/-- Common pointwise matrix (including frequency zero). -/
theorem matrix (d i) {k} (hk : CartInt k) (x) :
    ∃ L : KM →ₗ[KC] KM, ∀ f, Keys o j d f → ∀ a,
      Clock.mode (lever o d i f a) k x = L (Clock.mode (f a) k x) := by
  cases d with
  | mac =>
    by_cases he : eh k = 0
    · exact ⟨0, fun f hf a => congrFun (h.mac_none hf.1 i a hk he) x⟩
    obtain ⟨L,e⟩ := h.ray i k x hk he
    exact ⟨L, fun f hf => e f hf.1⟩
  | wall =>
    by_cases hp : o.plan.Has k ∧ pureMode k
    · obtain ⟨L,e⟩ := h.pure_matrix i hp.1 hp.2 x
      exact ⟨L, fun f hf => e f hf.1⟩
    refine ⟨0, fun f hf a => ?_⟩
    suffices Clock.mode (lever o .wall i f a) k = 0 from congrFun this x
    by_cases r : k ∈ o.plan.range
    · refine h.lever_vanish hf.1 _ i a hk ?_
      by_cases he : eh k = 0
      · exact h.no_stray hf.1 a hk he fun hg => hp ⟨⟨hk,r⟩,
          he,hg, fun e => h.safe.dc (e ▸ r)⟩
      exact h.away_E hf.1 (hf.2 rfl) a hk he
    exact (h.response hf.1 _ i a).1.spectrum k hk r

theorem lever_here (hf : Keys o j d f) (i) {a z} (hne : lever o d i f a z ≠ 0) :
    ∃ θ, f a (θ,z.2) ≠ 0 := by
  by_contra! n
  have y := (h.response hf.1 d i a).1
  refine hne (congrFun (fourierCoeffZ_inj ((LiftsOn.id.pair (.const z.2)).post y.lifts)
    (y.periodic z.2) (.const 0) (fun _ _ _ => rfl) ?_) z.1)
  intro k hk
  obtain ⟨L,e⟩ := h.matrix d i hk z.2
  have eq : Clock.mode (f a) k z.2 = 0 := by
    simp_rw [Clock.mode_apply, n]
    exact fourierCoeffZ_zero k
  refine (e f hf a).trans ?_
  rw [eq, map_zero]
  exact (fourierCoeffZ_zero k).symm

theorem lever_snow (hf : Keys o j d f) (hs : Snowline o j f) (i) :
    Snowline o j (lever o d i f) := by
  intro a z hz
  obtain ⟨θ, hn⟩ := h.lever_here hf i hz
  exact @hs a (θ,z.2) hn

theorem lever_safe (hf : Keys o j d f) (i) :
    Ig (lever o d i f) where
  has := h.lever_has hf.1 d i
  symm := (h.door d).lit.wave_symm (h.lever_wave hf.1 d i)
  move := h.lever_moving hf.1 d i
  vault {_ z} hz :=
    let ⟨θ, hn⟩ := h.lever_here hf i hz
    hf.1.vault (z := (θ,z.2)) hn

variable [ClockTheory]

theorem lever_keep (hf : Keys o j d f) (i c) :
    lever o d i (keep c f) = keep c (lever o d i f) := by
  have y := h.lever_safe hf i
  have z := h.keys_keep hf c
  refine h.mode_ext (h.lever_safe z i) ((h.latch.keep_law c).closed y) ?_
  intro a k hk
  funext x
  obtain ⟨L,e⟩ := h.matrix d i hk x
  rw [e _ z, h.latch.clock_keep hf.1 _ _ hk, h.latch.clock_keep y _ _ hk, e _ hf]
  split
  · rfl
  · exact L.map_zero

theorem lever_core (hf : Keys o j d f) (hc : Core f) (i) :
    Core (lever o d i f) := by unfold Core; rw [← h.lever_keep hf, hc]

theorem lever_tone (hf : Keys o j d f) (i) :
    lever o d i (tone o 0 f) = tone o 0 (lever o d i f) := by
  have y := h.lever_safe hf i
  have z := h.keys_tone hf
  refine h.mode_ext (h.lever_safe z i) ((h.latch.tone_law .zero).closed y) ?_
  intro a k hk
  funext x
  obtain ⟨L,e⟩ := h.matrix d i hk x
  rw [e _ z, h.latch.clock_tone hf.1 .zero _ hk, h.latch.clock_tone y .zero _ hk]
  split
  · simp_rw [e _ hf]
    exact map_fourierCoeffZ L ..
  · exact L.map_zero

theorem lever_off (hf : Keys o j d f) (i) :
    lever o d i (off o f) = off o (lever o d i f) := by
  rw [off, h.lever_sub, h.lever_keep hf, h.lever_tone hf]; rfl

theorem mac_core (hf : Ig f) (i) :
    keep .core (lever o .mac i f) = 0 := by
  have hf' : Keys o j .mac f := ⟨hf, by nofun⟩
  have y := h.lever_safe hf' i
  refine h.mode_ext ((h.latch.keep_law _).closed y) h.latch.zero ?_
  intro a k hk
  rw [Pi.zero_apply, Clock.mode_zero, h.keep_mode y _ _ hk]
  split
  · rename_i e
    exact h.mac_none hf i a hk ((Balance.core _).mp e)
  · rfl

theorem mac_zero (hf : Ig f) (hc : Core f) (i) :
    lever o .mac i f = 0 := by
  have hf' : Keys o j .mac f := ⟨hf, by nofun⟩
  rw [← h.lever_core hf' hc i, h.mac_core hf]

omit [IntegrationTheory] [ClockTheory] in
/-- Trimmed wall feedback with no seed implies no readings in pure-pulse tests.
Indeed these modes see the full operators; they admit calibration with an
effective seed vanishing at that mode. -/
theorem free (hf : Ig f) {y} (hy : Ig y) (wy : (Hall).Wave y)
    (eq : y = lever o .wall .c y - lever o .wall .t f) : o.Free f := by
  intro a k hk hp r hr z hz
  let C := bell o .c (y a)
  let T := bell o .t (Clock.osc (f a))
  let s := (y a + T) - C
  have zero : Clock.mode s k = 0 := by
    dsimp only [s, C, T]
    have m : Clock.mode (y a) k = Clock.mode C k - Clock.mode T k := by
      conv_lhs =>
        rw [eq, Pi.sub_apply, Clock.mode_sub, Pi.sub_apply, h.pure_bell hy _ _ hk hp,
          h.pure_bell hf _ _ hk hp, wy.osc a]
    rw [Clock.mode_sub, Clock.mode_add, Pi.sub_apply, Pi.add_apply, m, sub_add_cancel, sub_self]
  have byy := h.basic hy a
  rw [wy.osc] at byy
  rw [← osc_mode (f a) hk.int hp.2.2]
  refine h.safe.calibrated.tested_zero byy (h.basic hf a) (wy.sliced a)
    (seed := s) ?_ hk hr hz ?_
  · change _ = (_ - C) + C - T
    rw [sub_add_cancel, add_sub_cancel_right]
  · rw [zero]
    obtain ⟨nr,tr⟩ := h.sleet.virtual hk hp r hr
    exact {
      taper := tr z
      rest := congrFun r.lin_rest.map_zero z
      socket := by rw [nr]; nofun
      along := by rw [nr]; nofun
    }

end Span

end

/-!
# Reply at nominal retention

Finishing the linear scales.

* Core data through a re-solve: no oscillator change (trimmed
  mac levers annihilate pure pulses).
* More generally the core part of the stress is still computed by
  the raw operator, even on mixed data and after re-solving (given
  cabin conditions).
  And the re-solve respects the off-tone cut on the retained channels.
  We use commutation of the raw and feedback operators with this cut,
  then uniqueness.
* The pure linear correction: run the **wall** feedback instead,
  propagating extra conditions through the iterates and then
  getting zero test readings on the residual.
-/

section
open ZoomCalc
open Place Aurora Filter Cal

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom]
variable {b : Book} {o : Office b} {j : ℕ}

/-- Environment including solve properties. -/
structure Target (o : Office b) (j : ℕ) : Prop extends Span o j where
  heat : Thermal o ((Age.wage j true).showing o.toJar) .warm (.mac none)

local notation "Ig" => Igloo o j
local notation "Hall" => o.hearth (Age.wage j true)
local notation "raw" => libra o.rig
namespace Target

local notation "stress" => force o.rig 0

variable (h : Target o j) {f g y F : Packet b.page}
include h

/-! ## Mac lever equations -/

structure LeverLaw (o : Office b) (f y F : Packet b.page) : Prop where
  lin : F = libra o.rig (center f + y)
  fix : y = f.split.2 + lever o .mac .c y - lever o .mac .t F

omit h in
theorem center_wave (hy : (Hall).Wave y) : center y = 0 := by
  funext a
  change inert (Clock.mean (y a)) = _
  rw [hy.mean]; rfl

omit h [Socket] in
theorem split_def (f : Packet b.page) : f.split.2 = f - center f := rfl

variable [IntegrationTheory] [GenericTheory]

theorem wave_seed (hf : Ig f) (hm : Iceberg o j f) : (Hall).Wave f.split.2 :=
  (h.heat.wild ⟨hm, h.bounded hf⟩).wave

theorem law (hf : Ig f) (hm : Iceberg o j f) :
    (Hall).Wave (shake o f) ∧ LeverLaw o f (shake o f) (stress f) := by
  have z : Frozen o _ _ _ 0 f (shake o f) (stress f) :=
    h.heat.frozen h.heat.zero ⟨hm,h.bounded hf⟩
  refine ⟨z.feedback.wave, h.heat.frozen_zero z, ?_⟩
  funext a
  simp only [Pi.sub_apply, Pi.add_apply, lever, z.feedback.wave.osc]
  exact z.feedback.fixed a

theorem stress_center [RawTheory] (hf : Ig f) (hm : Iceberg o j f)
    (hy : Ig (shake o f)) : center (stress f) = raw (center f) := by
  obtain ⟨w,l⟩ := h.law hf hm
  rw [l.lin, h.center_raw (h.latch.add (h.latch.center_law.closed hf) hy),
    linear_center.map_add, h.latch.center_center hf, center_wave w, add_zero]

variable [VentTheory] [Axis.Theory]

theorem stress_eq (hf : Ig f) (hm : Iceberg o j f) (hy : Ig y) (hF : Ig F)
    (l : LeverLaw o f y F) : F = stress f := by
  have wy : (Hall).Wave y := by
    rw [l.fix]
    exact ((h.wave_seed hf hm).add h.heat.stable
      (h.lever_wave hy _ _)).sub h.heat.stable (h.lever_wave hF _ _)
  refine (h.heat.frozen_unique h.heat.zero ⟨hm,h.bounded hf⟩ {
    feedback := {
      seed := h.wave_seed hf hm
      wave := wy
      has := hF.has
      fixed a := ?_
    }
    bd := h.bounded hy
    lin a θ := by rw [l.lin,h.heat.ice_zero]; rfl
  }).2
  have eq := congrFun l.fix a
  simp only [Pi.sub_apply, Pi.add_apply, lever, wy.osc] at eq
  exact eq

variable [RawTheory] [ZoomTheory] [AfterTheory] [ClockTheory] [FourierTheory] [GraftTheory]

theorem stress_pure (hf : Ig f) (hm : Iceberg o j f) (hc : Core f) :
    stress f = raw f := by
  have cp : Core f.split.2 := by
    unfold Core
    rw [split_def, (linear_keep _).map_sub, h.latch.keep_core_center hf, hc]
  have p := h.split hf
  have q := h.raw_safe hf
  refine (h.stress_eq hf hm p q ⟨?_,?_⟩).symm
  · rw [split_def, add_sub_cancel]
  · rw [h.mac_zero p cp, h.mac_zero q (h.raw_core hf hc), add_zero, sub_zero]

theorem stress_core (hf : Ig f) (hm : Iceberg o j f)
    (hy : Ig (shake o f)) (hF : Ig (stress f)) :
    keep .core (stress f) = raw (keep .core f) := by
  obtain ⟨-,l⟩ := h.law hf hm
  rw [l.lin, ← h.raw_keep (h.latch.add (h.latch.center_law.closed hf) hy), l.fix,
    ← add_sub_assoc, ← add_assoc, split_def, add_sub_cancel, (linear_keep _).map_sub,
    (linear_keep _).map_add, h.mac_core hy, h.mac_core hF, add_zero, sub_zero]

theorem stress_off [ArcTheory] [TransferTheory] [FilterTheory]
    (hf : Ig f) (hm : Iceberg o j f) (eq : off o f = f)
    (hy : Ig (shake o f)) (hF : Ig (stress f)) :
    off o (pay o (stress f)) = pay o (stress f) := by
  have cy : Keys o j .mac (shake o f) := ⟨hy, by nofun⟩
  have cF : Keys o j .mac (stress f) := ⟨hF, by nofun⟩
  have c := h.latch.off_law
  obtain ⟨-,l⟩ := h.law hf hm
  rw [← h.latch.pay_off hF]
  refine congrArg (pay o) (h.stress_eq hf hm (c.closed hy) (c.closed hF) ⟨?_,?_⟩)
  · rw [l.lin, h.off_raw (h.latch.add (h.latch.center_law.closed hf) hy),
      (linear_off o).map_add, ← h.latch.center_off hf, eq]
  · conv_lhs => rw [l.fix]
    rw [(linear_off o).map_sub, (linear_off o).map_add, h.lever_off cy, h.lever_off cF,
      split_def, (linear_off o).map_sub, ← h.latch.center_off hf, eq]

end Target

/-! ## Pure correction -/

/-- Subspace used as source for the pure solve, and preserved
by its iteration. -/
structure Flurry (o : Office b) (j : ℕ) (f : Packet b.page) : Prop where
  cabin : Igloo o j f
  core : Core f
  side : off o f = f
  snow : Snowline o j f
  real : companion f = f
  dc : center f = 0

variable {f g : Packet b.page}

theorem Flurry.keys (hf : Flurry o j f) : Keys o j .wall f :=
  ⟨hf.cabin, fun _ => hf.core⟩

theorem Flurry.mean (hf : Flurry o j f) (a) : Clock.mean (f a) = 0 :=
  funext fun x => congrFun (congrFun hf.dc a) (0,x)

theorem Flurry.osc (hf : Flurry o j f) (a) : Clock.osc (f a) = f a :=
  congrFun (show f - center f = f by rw [hf.dc, sub_zero]) a

namespace Target

variable (h : Target o j)
include h

theorem sub (hf : Flurry o j f) (hg : Flurry o j g) : Flurry o j (f - g) where
  cabin := h.latch.sub hf.cabin hg.cabin
  core := by unfold Core; rw [(linear_keep _).map_sub, hf.core, hg.core]
  side := by rw [(linear_off _).map_sub, hf.side, hg.side]
  real := by rw [linear_companion.map_sub, hf.real, hg.real]
  dc := by rw [linear_center.map_sub, hf.dc, hg.dc, sub_self]
  snow := by
    intro a z ne
    by_cases ef : f a z = 0
    · by_cases eg : g a z = 0
      · simp [ef, eg] at ne
      exact hg.snow eg
    exact hf.snow ef

theorem closed {u : ℕ → Packet b.page} (hu : ∀ n, Flurry o j (u n)) (hc : Convs u f) :
    Flurry o j f := by
  have y := h.latch.closed (fun n => (hu n).cabin) hc
  have lift {L} (hl : Stop o (.wage j true) L)
      (sub : ∀ a b, L (a-b) = L a - L b) : Convs (fun n => L (u n)) (L f) := by
    intro p
    filter_upwards [hc (p + handle o)] with n hn
    simpa only [sub, add_sub_cancel_right] using hl.price (h.latch.sub (hu n).cabin y) hn
  have fix {L} (hl : Stop o (.wage j true) L)
      (sub : ∀ a b, L (a-b) = L a - L b) (e : ∀ n, L (u n) = u n) : L f = f :=
    (lift hl sub).uniq (by simpa only [e])
  exact {
    cabin := y
    core := fix (h.latch.keep_law _) (linear_keep _).map_sub fun n => (hu n).core
    side := fix h.latch.off_law (linear_off _).map_sub fun n => (hu n).side
    real := fix h.latch.companion_law linear_companion.map_sub fun n => (hu n).real
    dc := (lift h.latch.center_law linear_center.map_sub).uniq (by
      simp_rw [fun n => (hu n).dc]
      exact .const _)
    snow := by
      intro a z hz
      by_contra ne
      have e (n) : u n a z = 0 := by_contra fun v => ne ((hu n).snow v)
      have c : Convs (fun n => u n a z) (f a z) := fun p => (hc p).mono fun _ hn => hn a z
      simp_rw [e] at c
      exact hz (c.uniq (.const _))
  }

variable [IntegrationTheory] [VentTheory] [ClockTheory]

theorem snow_lever [Axis.Theory] [GraftTheory] [FourierTheory]
    (hf : Flurry o j f) (i) : Flurry o j (lever o .wall i f) where
  cabin := h.lever_safe hf.keys i
  core := h.lever_core hf.keys hf.core i
  side := by rw [← h.lever_off hf.keys, hf.side]
  snow := h.lever_snow hf.keys hf.snow i
  real := h.lever_real hf.cabin hf.real _ i
  dc := center_wave (h.lever_wave hf.cabin _ i)

variable [AfterTheory] [RawTheory] [ZoomTheory]
variable [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory]

theorem snow_raw (hf : Flurry o j f) : Flurry o j (raw f) where
  cabin := h.raw_safe hf.cabin
  core := h.raw_core hf.cabin hf.core
  side := h.raw_off hf.cabin hf.side
  snow := h.snow hf.cabin hf.snow
  real := by rw [← h.raw_companion hf.cabin, hf.real]
  dc := by rw [h.center_raw hf.cabin, hf.dc, Balance.raw_zero]

variable [Axis.Theory] [GraftTheory] [FourierTheory]

theorem solve (hf : Flurry o j f) {q} (hp : Price q f) :
    ∃ y, Flurry o j y ∧ Iceberg o j y ∧ Price (q - b.tiny) y ∧ o.Free (raw y - f) := by
  let s := h.door .wall
  let next := (o.rig.furnace .wall).linearStep o.oracle.venue f
  have next_eq {g} (hg : Flurry o j g) :
      next g = lever o .wall .c g - lever o .wall .t (raw g - f) := by
    funext a
    rw [Pi.sub_apply]
    simp only [lever, hg.osc, (h.sub (h.snow_raw hg) hf).osc]
    rfl
  have iter (n) : Flurry o j (next^[n] 0) := by
    induction n with
    | zero => simpa using h.sub hf hf
    | succ n ih =>
      rw [Function.iterate_succ_apply', next_eq ih]
      exact h.sub (h.snow_lever ih _) (h.snow_lever (h.sub (h.snow_raw ih) hf) _)
  obtain ⟨y,w,eq,py,cy,-⟩ := s.lit.linear_solve s.venue hf.cabin.has hf.mean hp
  have hy := h.closed iter cy
  have py' : Price (q - o.oracle.w) y := py
  exact ⟨y, hy, h.heat.wave_met w,
    py'.mono (by linarith only [h.cost,h.valid.pos]),
    h.free (h.sub (h.snow_raw hy) hf).cabin hy.cabin w (eq.trans (next_eq hy))⟩

theorem scales [EE.Theory] [ElemTheory] : Scales o j where
  zero := Balance.raw_zero
  add := h.raw_add
  sub := h.raw_sub
  smul c _ hf := h.raw_smul hf c
  price hf := h.raw_price hf
  lifts := h.raw_lifts
  packetSum hf hl := h.raw_sum hf hl
  div_zero := Balance.div_zero
  div_add := h.div_add
  div_sub := h.div_sub
  div_smul c _ hf := h.div_smul hf c
  bianchi := h.bianchi
  core := h.raw_core
  snow := h.snow
  solve hf hc hs hn r d hp :=
    let ⟨y,z,m,p,e⟩ := h.solve ⟨hf,hc,hs,hn,r,d⟩ hp
    ⟨y,z.cabin,z.core,z.side,z.snow,z.real,z.dc,m,p,e⟩
  lin hf hm := (h.law hf hm).2.lin
  lzero_center := h.stress_center
  lzero_core := h.stress_core
  lzero_off := h.stress_off
  force hf hc hm := h.stress_pure hf hm hc
  off hf _ := h.raw_off hf
  center hf := (h.center_raw hf).symm
  companion := h.raw_companion
  libra := h.raw_safe

end Target
end

/-!
# Issuing the archery licence

Assembly provider. See `Archer.API`.
-/

section
open ZoomCalc Place Aurora Elastic.Symbol

variable [Request] [Design] [Forecast] [Size] [Socket] [Charter]
variable [Touch.Battery] [FrameTheory] [G.Head.Flute] [Boards] [Quill] [Wicket]
variable [Elastic.Ingot] [Binder] [World] [TourTheory]
variable [Geo.StaffTheory] [Ark.RootTheorem] [ButterflyTheory]
variable [BoilerTheory] [AfterTheory] [VentTheory] [GraftTheory]
variable [RawTheory] [Axis.Theory] [EE.Theory] [ClockTheory] [Cal.ZoomTheory]
variable [ArcTheory] [ElemTheory] [GenericTheory] [TransferTheory] [FilterTheory]
variable [IntegrationTheory] [FourierTheory]
variable [ClaspTheory] [Geo.Camera] [G.Bank] [Chest] [G.Quay]

section

variable [Zoom] {i : G.Issue} {z : Slip} {o : Office (.openSet i.y i.h)}

theorem grant (H : Office.Honest i z o) : Licence o := by
  have a := H.awning
  have c := H.clasp
  have W := H.insured
  have f := install H.guide H.hot H.tour
  have w {s : Show o.toJar} {τ : Season} (hs : s.Valid) (ht : τ.Valid) :
      Wax o s τ := {
    cover := by
      erw [← W.cold s τ]
      exact (W.valid_wharf hs ht).scene.covers
    lift := fun h => (W.outlook hs ht h).lifts.mono (fun _ hz => ⟨trivial,hz⟩)
    arc := by
      intro t J h sc hc _ p probe walk _ ar slant
      apply (W.outlook hs ht h).probe hc probe ar
      intro u hu
      exact W.scan_slant (f.band (walk u hu)) (Frame.fuzzy (walk u hu).2) (slant u hu)
  }
  have boiler : ∀ {s : Show o.toJar} {τ : Season} {t}, s.Valid → τ.Valid →
      t ≠ .full → Thermal o s τ t :=
    fun hs ht => f.thermal hs ht (w hs ht)
  have target {j} (hj : 0 < j) (hJ : j ≤ Rung.steps (Book.openSet i.y i.h).page) :
      Target o j := by
    have he := Age.wage_valid hj hJ true
    have show_ok := Forge.showing (o := o) he
    refine {
      toForge := f
      latch := c.latch he rfl
      wide := a.vault
      choke := fun x l => a.choke x l hJ
      steel := a.steel he rfl
      sleet := H.sleet
      heat := boiler show_ok trivial (by nofun)
      ray := ?_
    }
    intro p k x hk ne
    obtain ⟨C,T,h⟩ := (H.shunt (τ := .warm) show_ok trivial).mode k x hk
      (by rintro rfl; exact ne eh_zero)
    cases p
    · exact ⟨C, fun _ v sky => (h _ v.has sky).1⟩
    · exact ⟨T, fun _ v sky => (h _ v.has sky).2⟩
  exact {
    quiver := f.quiver
    thermal := boiler
    bd := fun he _ hf => f.bd he hf
    bdTab := fun he _ _ _ _ _ hf hl => f.bdTab he hf hl
    scales := fun hj hJ => (target hj hJ).scales
    libra_packs {p} hp _ hf :=
      (target hp.pos (Nat.le_of_lt_succ p.n.date.isLt)).raw_packs (a.reaches hp) hp hf
  }

end

theorem provider : Archery where
  licence := grant

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Archer.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Archer
