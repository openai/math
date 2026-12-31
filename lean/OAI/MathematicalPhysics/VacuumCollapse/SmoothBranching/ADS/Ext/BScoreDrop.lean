module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory

/-!
# Dropping packets

Delete silent packets from a score to get an exact comparison to a
smaller one, through a degree set. An elementary naturality of the
algorithms. Used for identifying payment terms as pure transactions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set ZoomCalc

variable {s b : Tune}

namespace Tune

structure Crop (s b : Tune) where
  id : s.Packet → ℤ
  mem (p) : (p.voice, id p) ∈ b
  clean : StrictMono id

namespace Crop

variable (c : Crop s b)

abbrev packet (p : s.Packet) : b.Packet := ⟨p.voice, c.id p, c.mem p⟩

abbrev seat {v : Voice} (p : s.Seat v) : b.Seat v := (c.packet p.packet).seat

abbrev note (a : s.Note) : b.Note := ⟨c.packet a.packet, a.idx⟩

theorem packet_mono : StrictMono c.packet := fun _ _ lt => c.clean lt

theorem note_mono : StrictMono c.note := by
  intro a d lt
  rcases Item.lt_iff.mp lt with h | ⟨h, k⟩
  · exact Item.lt_of_packet (c.packet_mono h)
  · exact Item.lt_iff.mpr (.inr ⟨congrArg c.packet h, k⟩)

theorem note_Iic (a) : c.note ⁻¹' Iic (c.note a) = Iic a :=
  Set.ext fun _ => c.note_mono.le_iff_le

theorem note_Iio (a) : c.note ⁻¹' Iio (c.note a) = Iio a :=
  Set.ext fun _ => c.note_mono.lt_iff_lt

theorem skipped {d} (hd : d ∉ range c.note) :
    c.note ⁻¹' Iic d = c.note ⁻¹' Iio d :=
  Set.ext fun a => ⟨fun le => lt_of_le_of_ne le (fun h => hd ⟨a, h⟩),
    fun h => (show c.note a < d from h).le⟩

variable [Zoom]

def clocks (θ : Clocks b.key) : Clocks s.key := fun a => θ (c.note a)

theorem update (θ : Clocks b.key) (a : s.Note) (k) :
    c.clocks (Function.update θ (c.note a) k) = Function.update (c.clocks θ) a k := by
  funext d
  unfold clocks
  by_cases h : d = a
  · subst d; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne (c.note_mono.injective.ne h)]

theorem update_skipped (θ : Clocks b.key) {d} (hd : d ∉ range c.note) (k) :
    c.clocks (Function.update θ d k) = c.clocks θ :=
  funext fun a => Function.update_of_ne (fun h => hd ⟨a, h⟩) _ _

theorem clocks_surjective : Function.Surjective c.clocks := by
  intro θ
  have this (d) : ∃ k : Clock (b.key d),
      ∀ a (h : c.note a = d), h ▸ (θ a : Clock (b.key (c.note a))) = k := by
    by_cases h : d ∈ range c.note
    · obtain ⟨a, rfl⟩ := h
      exact ⟨θ a, fun a' h => by cases c.note_mono.injective h; rfl⟩
    · exact ⟨0, fun a e => False.elim (h ⟨a, e⟩)⟩
  exact ⟨fun d => (this d).choose, funext fun a => ((this _).choose_spec a rfl).symm⟩

end Crop
end Tune

namespace Tune.Crop

variable [Zoom] {c : s.Crop b} {X A : Type} {f : Clocks s.key × X → A} {F : Clocks b.key × X → A}

def Pairs (c : s.Crop b) (f : Clocks s.key × X → A) (F : Clocks b.key × X → A) : Prop :=
  ∀ θ x, F (θ, x) = f (c.clocks θ, x)

namespace Pairs

theorem focus (h : c.Pairs f F) (a θ) :
    Clocks.focus (c.note a) F θ = Clocks.focus a f (c.clocks θ) := by
  funext p
  unfold Clocks.focus
  rw [h, c.update]

theorem focus_skipped (h : c.Pairs f F) {d} (hd : d ∉ range c.note) (θ) :
    Clocks.focus d F θ = inert (freeze f (c.clocks θ)) := by
  funext p
  unfold Clocks.focus
  rw [h, c.update_skipped θ hd]
  rfl

theorem add [Add A] {g G} (h : c.Pairs f F) (k : c.Pairs g G) :
    c.Pairs (f + g) (F + G) :=
  fun θ x => congrArg₂ (· + ·) (h θ x) (k θ x)

theorem sub [Sub A] {g G} (h : c.Pairs f F) (k : c.Pairs g G) :
    c.Pairs (f - g) (F - G) :=
  fun θ x => congrArg₂ (· - ·) (h θ x) (k θ x)

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem mean (h : c.Pairs f F) (a) :
    c.Pairs (Clocks.mean a f) (Clocks.mean (c.note a) F) :=
  fun θ x => congrArg (Clock.mean · x) (h.focus a θ)

theorem mean_skipped (h : c.Pairs f F) {d} (hd : d ∉ range c.note) :
    Clocks.mean d F = F := by
  funext p
  unfold Clocks.mean
  rw [h.focus_skipped hd, Clock.mean_inert]
  exact (h p.1 p.2).symm

theorem before (h : c.Pairs f F) {u} (hu : IsLowerSet u) :
    c.Pairs (Clocks.before (c.note ⁻¹' u) f) (Clocks.before u F) := by
  induction u, hu using Clocks.cutInduction with
  | empty => rw [preimage_empty, Clocks.before_empty, Clocks.before_empty]; exact h
  | step d ih =>
    rw [Clocks.before_Iic]
    by_cases hd : d ∈ range c.note
    · obtain ⟨a, rfl⟩ := hd
      rw [c.note_Iic, Clocks.before_Iic]
      rw [c.note_Iio] at ih
      exact ih.mean a
    rw [c.skipped hd, ih.mean_skipped hd]
    exact ih

theorem proj (h : c.Pairs f F) (a) :
    c.Pairs (Clocks.proj a f) (Clocks.proj (c.note a) F) := by
  have k := h.before (isLowerSet_Iio (c.note a))
  rw [c.note_Iio] at k
  exact k.sub (k.mean _)

theorem proj_skipped (h : c.Pairs f F) {d} (hd : d ∉ range c.note) :
    Clocks.proj d F = 0 := by
  simp only [Clocks.proj, (h.before (isLowerSet_Iio d)).mean_skipped hd, sub_self]

end Pairs
end Tune.Crop

namespace Score

variable [Zoom] {σ : Type} [Finite σ]

def Converges (p : Score s) (k : Ink s σ) (D : Set (MI σ)) : Prop :=
  ∀ ⦃n⦄, n ∈ D → ∀ a,
    Convs (fun i => p.loom.trial k.meter k.seed i a n) (p.wave k a n)

theorem Hall.Correct.converges {β ρ : Type} {H : Hall σ β ρ} {L : Lines s σ β ρ}
    {G : Cuts s σ β ρ} {k} (h : H.Correct L G k)
    {D} (sub : D ⊆ H.D) (e) : (H.score L e).Converges (k e) D := by
  intro n hn a r
  exact (h.logic.limit (sub hn) a r).mono fun _ hi => hi e

/-- Hypotheses for dropping packets. -/
structure Drop (c : s.Crop b) (p : Score s) (P : Score b)
    (k : Ink s σ) (l : Ink b σ) (D : Set (MI σ)) : Prop where
  down : MI.Down D
  converges : P.Converges l D
  lambda : P.Λ = p.Λ
  pipe (a θ) : P.pipe (c.note a) θ = p.pipe a (c.clocks θ)
  silent {d} : d ∉ range c.note → ∀ θ,
    (P.pipe d θ).ops.C 0 = 0 ∧ (P.pipe d θ).ops.T 0 = 0
  bed {n : MI σ} : n ∈ D → l.bed n = k.bed n
  seed {n : MI σ} : n ∈ D → ∀ a, c.Pairs (k.seed a n) (l.seed (c.note a) n)
  skipped {n : MI σ} : n ∈ D → ∀ d ∉ range c.note, l.seed d n = 0

namespace Drop

variable {c : s.Crop b} {p : Score s} {P : Score b} {k : Ink s σ} {l : Ink b σ}
  {D : Set (MI σ)} (d : Drop c p P k l D) {n : MI σ}
include d

theorem inertBed (hn : n ∈ D) : c.Pairs (k.meter n) (l.meter n) :=
  fun _ x => congrFun (d.bed hn) x

theorem lead : l.lead = k.lead := d.bed d.down.zero

theorem opC {y Y} (h : c.Pairs y Y) (a : s.Note) :
    c.Pairs ((p.loom.ops a).C y) ((P.loom.ops (c.note a)).C Y) := by
  intro θ x
  change (P.pipe (c.note a) θ).ops.C (Clocks.focus _ Y θ) (θ (c.note a), x) = _
  rw [d.pipe, h.focus]
  rfl

theorem opT {f F} (h : c.Pairs f F) (a : s.Note) :
    c.Pairs ((p.loom.ops a).T f) ((P.loom.ops (c.note a)).T F) := by
  intro θ x
  change (P.pipe (c.note a) θ).ops.T (Clocks.focus _ F θ) (θ (c.note a), x) = _
  rw [d.pipe, h.focus]
  rfl

theorem ops_skipped {a} (ha : a ∉ range c.note) :
    (P.loom.ops a).C 0 = 0 ∧ (P.loom.ops a).T 0 = 0 :=
  ⟨funext fun x => congrFun (d.silent ha x.1).1 _, funext fun x => congrFun (d.silent ha x.1).2 _⟩

theorem lin {y Y} (h : c.Pairs y Y) :
    c.Pairs (Raw.lin p.loom.Λ k.lead y) (Raw.lin P.loom.Λ l.lead Y) := by
  intro θ x
  unfold Raw.lin
  have e : freeze Y θ = freeze y (c.clocks θ) := funext (h θ)
  rw [e, d.lead, show P.loom.Λ = p.loom.Λ from d.lambda]

theorem quad (hn : n ∈ D) {g : Logic.Meter σ s.key} {G : Logic.Meter σ b.key}
    (h : ∀ m ∈ D, c.Pairs (g m) (G m)) :
    c.Pairs (Logic.quad p.loom.Λ g n) (Logic.quad P.loom.Λ G n) := by
  rw [show P.loom.Λ = p.loom.Λ from d.lambda]
  exact fun θ => Logic.quad_frozen _ fun _ hm => h _ (d.down.mem hn hm.le) θ

structure Pairs (c : s.Crop b) (D : Set (MI σ))
    (y : Logic.Threads σ s.key) (Y : Logic.Threads σ b.key) : Prop where
  played {n : MI σ} : n ∈ D → ∀ a, c.Pairs (y a n) (Y (c.note a) n)
  skipped {n : MI σ} : n ∈ D → ∀ a ∉ range c.note, Y a n = 0

theorem stitch {y Y} (h : Pairs c D y Y) (hn : n ∈ D) :
    c.Pairs (Logic.stitch k.meter y n) (Logic.stitch l.meter Y n) := by
  rw [Logic.stitch_apply, Logic.stitch_apply]
  apply (d.inertBed hn).add
  intro θ x
  rw [Finset.sum_apply, Finset.sum_apply]
  exact (Fintype.sum_of_injective c.note c.note_mono.injective _ _
    (fun a ha => congrFun (h.skipped hn a ha) _) (fun a => (h.played hn a θ x).symm)).symm

variable [RawTheory]

theorem turn {y Y} (h : Pairs c D y Y) :
    Pairs c D (p.loom.turn k.meter k.seed y) (P.loom.turn l.meter l.seed Y) where
  played {n} hn a := by
    by_cases hz : n = 0
    · rw [hz, Logic.Loom.turn_zero, Logic.Loom.turn_zero]
      exact fun _ _ => rfl
    rw [Logic.Loom.turn_of_ne _ _ _ _ _ hz, Logic.Loom.turn_of_ne _ _ _ _ _ hz]
    have hy := h.played hn a
    have hq := d.quad hn fun _ => d.stitch h
    exact ((d.seed hn a).add (d.opC hy a)).sub (d.opT ((hq.proj a).add (d.lin hy)) a)
  skipped {n} hn a ha := by
    by_cases hz : n = 0
    · rw [hz, Logic.Loom.turn_zero]
    have hq := d.quad hn fun _ => d.stitch h
    rw [Logic.Loom.turn_of_ne _ _ _ _ _ hz, d.skipped hn a ha, h.skipped hn a ha,
      hq.proj_skipped ha, Raw.lin_zero, (d.ops_skipped ha).1, add_zero,
      (d.ops_skipped ha).2, sub_self]

theorem trial (i) :
    Pairs c D (p.loom.trial k.meter k.seed i) (P.loom.trial l.meter l.seed i) := by
  induction i with
  | zero =>
    rw [Logic.Loom.trial_zero, Logic.Loom.trial_zero]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ i ih =>
    rw [Logic.Loom.trial_succ, Logic.Loom.trial_succ]
    exact d.turn ih

theorem converges_small : p.Converges k D := by
  intro n hn a
  unfold Score.wave
  rw [Logic.Loom.solve_apply]
  apply Logic.Loom.convs_profileLimit
  choose e he using c.clocks_surjective
  refine ⟨fun z => P.wave l (c.note a) n (e z.1, z.2), fun r => ?_⟩
  apply (d.converges hn (c.note a) r).mono
  rintro i hi ⟨θ, x⟩
  have hy := (d.trial i).played hn a (e θ) x
  rw [he] at hy
  simp only [Pi.sub_apply]
  rw [← hy]
  exact hi _

theorem wave (hn : n ∈ D) (a) :
    c.Pairs (p.wave k a n) (P.wave l (c.note a) n) := by
  suffices e : P.wave l (c.note a) n = (fun z => p.wave k a n (c.clocks z.1, z.2)) from
    fun _ _ => congrFun e _
  apply (d.converges hn _).uniq
  intro r
  apply (d.converges_small hn a r).mono
  rintro i hi ⟨θ, x⟩
  simp only [Pi.sub_apply]
  rw [(d.trial i).played hn a θ x]
  exact hi _

theorem wave_skipped (hn : n ∈ D) {a} (ha : a ∉ range c.note) :
    P.wave l a n = 0 := by
  apply (d.converges hn _).uniq
  have h : (fun i => P.loom.trial l.meter l.seed i a n) = fun _ => 0 :=
    funext fun i => (d.trial i).skipped hn _ ha
  rw [h]
  exact Convs.const 0

theorem fabric (hn : n ∈ D) : c.Pairs (p.fabric k n) (P.fabric l n) :=
  d.stitch ⟨d.wave, fun hm _ => d.wave_skipped hm⟩ hn

theorem dens (hn : n ∈ D) : c.Pairs (p.dens k n) (P.dens l n) := by
  unfold Score.dens
  rw [d.lambda]
  exact fun θ => Logic.dens_frozen _ fun _ hm => d.fabric (d.down.mem hn hm) θ

theorem h {u} (hu : IsLowerSet u) (hn : n ∈ D) :
    c.Pairs (p.h k (c.note ⁻¹' u) n) (P.h l u n) :=
  (d.fabric hn).before hu

theorem e {u} (hu : IsLowerSet u) (hn : n ∈ D) :
    c.Pairs (p.e k (c.note ⁻¹' u) n) (P.e l u n) :=
  (d.dens hn).before hu

theorem corr (hn : n ∈ D) : c.Pairs (p.corr k n) (P.corr l n) := by
  unfold Score.corr
  rw [Logic.Loom.corr_apply, Logic.Loom.corr_apply]
  exact ((d.quad hn fun _ => d.fabric).before isLowerSet_univ).sub
    ((d.quad hn fun _ => d.inertBed).before isLowerSet_univ)

theorem symbol (hn : n ∈ D) :
    c.Pairs (principal (p.fabric k) n) (principal (P.fabric l) n) :=
  fun θ z => congrArg (form · z.2) (Logic.upper_local fun _ hm =>
    d.fabric (d.down.mem hn hm) θ z.1)

end Drop
end Score

namespace Score

open Avg
variable [Zoom] {σ i : Type} [Finite i] [Finite σ]

/-- Eliminating an axis absent from a Hamiltonian. -/
theorem turn_inert (D : Device i) (f : Series σ OH) :
    D.turn (f.map inert) = f := by
  have bz (g : OP i) : br 0 g = 0 := by
    funext z
    change OpticK.brC (fun _ => 0) (freeze g z.1) z.2 = 0
    simp only [OpticK.brC, OpticK.dp, OpticK.dx, difZ_const,
      zero_mul, sub_self, Finset.sum_const_zero]
  have tz : trace D.M 0 = 0 := by
    have dz (x v) : difZ (0 : OH) x v = 0 := difZ_const _ _ _
    funext z
    simp only [trace, OpticK.dp, dz, difZ_const, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
  have b (g) : brS (oscS (f.map inert)) (g : Series σ (OP i)) = 0 := by
    refine Series.ext fun n => Finset.sum_eq_zero fun e _ => ?_
    change br (Clock.osc (inert (f e.1))) (g e.2) = 0
    rw [Clock.osc_inert, bz]
  have fl (g : ℕ → Series σ (OP i)) (j) : flux (f.map inert) g j = 0 := by
    unfold flux
    rw [b, show meanS (0 : Series σ (OP i)) = 0 from Series.ext fun _ => Clock.mean_zero,
      smul_zero]
  have ga (g : ℕ → Series σ (OP i)) : gain (f.map inert) g = 0 := by
    refine Series.ext fun n => ?_
    change (∑ j ∈ Finset.range n.size, flux (f.map inert) g j n) = 0
    exact Finset.sum_eq_zero fun j _ => by rw [fl, Series.zero_apply]
  rw [Device.turn_eq, Device.result, ga, add_zero,
    show (0 : Series σ OH).map (trace D.M) = 0 from Series.ext fun _ => tz,
    sub_zero, one_mul]
  exact Series.ext fun _ => Clock.mean_inert _

namespace Drop

variable {c : s.Crop b} {p : Score s} {P : Score b} {k : Ink s σ} {l : Ink b σ}
  {D : Set (MI σ)} (d : Drop c p P k l D) {n : MI σ}
  {f : Series σ (GO s.key)} {F : Series σ (GO b.key)}

include d

theorem step (h : ∀ m ∈ D, c.Pairs (f m) (F m)) (hn : n ∈ D) (a) :
    c.Pairs (p.rig.step a f n) (P.rig.step (c.note a) F n) := by
  intro θ z
  have agree : Series.Agree D (focusS (c.note a) F θ) (focusS a f (c.clocks θ)) :=
    fun _ hm => (h _ hm).focus _ _
  change (P.pipe (c.note a) θ).device.turn (focusS (c.note a) F θ) n z = _
  rw [d.pipe]
  exact congrFun (Device.agree_turn d.down agree hn) _

theorem step_skipped (h : ∀ m ∈ D, c.Pairs (f m) (F m)) (hn : n ∈ D)
    {a} (ha : a ∉ range c.note) :
    c.Pairs (f n) (P.rig.step a F n) := by
  intro θ z
  let g : Series σ OH := ⟨fun m => freeze (f m) (c.clocks θ)⟩
  have agree : Series.Agree D (focusS a F θ) (g.map inert) :=
    fun _ hm => (h _ hm).focus_skipped ha θ
  change (P.pipe a θ).device.turn (focusS a F θ) n z = _
  rw [Device.agree_turn d.down agree hn, turn_inert]
  rfl

theorem cut (h : ∀ m ∈ D, c.Pairs (f m) (F m))
    {u} (hu : IsLowerSet u) (hn : n ∈ D) :
    c.Pairs (p.rig.cut f (c.note ⁻¹' u) n) (P.rig.cut F u n) := by
  induction u, hu using Clocks.cutInduction generalizing n with
  | empty =>
    rw [preimage_empty, Rig.cut_empty, Rig.cut_empty]
    exact h _ hn
  | step a ih =>
    rw [Rig.cut_Iic]
    by_cases ha : a ∈ range c.note
    · obtain ⟨a, rfl⟩ := ha
      rw [c.note_Iic, Rig.cut_Iic]
      rw [c.note_Iio] at ih
      exact d.step (fun _ => ih) hn a
    rw [c.skipped ha]
    exact d.step_skipped (fun _ => ih) hn ha

theorem ham [RawTheory] {u} (hu : IsLowerSet u) (hn : n ∈ D) :
    c.Pairs (p.ham k (c.note ⁻¹' u) n) (P.ham l u n) :=
  d.cut (fun _ => d.symbol) hu hn

end Drop
end Score

/-! ## Dropping everything -/

namespace Tune

def Crop.ofSubset (h : s.slots ⊆ b.slots) : s.Crop b where
  id p := p.id
  mem p := h p.mem
  clean _ _ l := l

def hush : Tune where
  slots := ∅
  uniq h := (Finset.notMem_empty _ h).elim

theorem hush_note (a : hush.Note) : False := Finset.notMem_empty _ a.packet.mem

def Crop.hush (b) : Tune.hush.Crop b := Crop.ofSubset (Finset.empty_subset b.slots)

end Tune

namespace Score

variable [Zoom] {σ β ρ : Type}

def Silent (p : Score b) : Prop :=
  ∀ a θ, (p.pipe a θ).ops.C 0 = 0 ∧ (p.pipe a θ).ops.T 0 = 0

theorem Hall.Chain.silent {H : Hall σ β ρ} {L : Lines b σ β ρ} {G}
    (c : H.Chain L G) (e) : (H.score L e).Silent := by
  intro a θ
  have t := ((c.fit a.packet a.idx).ok e θ).contracts.linear
  exact ⟨t.C_zero, t.T_zero⟩

variable [Finite σ]

structure Quiet (p : Score b) (k : Ink b σ) (D : Set (MI σ)) : Prop where
  down : MI.Down D
  converges : p.Converges k D
  silent : p.Silent
  seed {n} : n ∈ D → ∀ a, k.seed a n = 0

def hush (p : Score b) : Score Tune.hush :=
  ⟨p.Λ, fun a => (Tune.hush_note a).elim⟩

def Ink.hush (k : Ink b σ) : Ink Tune.hush σ :=
  ⟨k.bed, fun a => (Tune.hush_note a).elim⟩

namespace Quiet

variable {p : Score b} {k : Ink b σ} {D : Set (MI σ)}
  (q : p.Quiet k D) {n : MI σ}
include q

theorem drop : Drop (Tune.Crop.hush b) p.hush p k.hush k D where
  down := q.down
  converges := q.converges
  lambda := rfl
  pipe a := (Tune.hush_note a).elim
  silent _ := q.silent _
  bed _ := rfl
  seed _ a := (Tune.hush_note a).elim
  skipped hn a _ := q.seed hn a

variable [RawTheory]

theorem wave (hn : n ∈ D) (a) : p.wave k a n = 0 :=
  q.drop.wave_skipped hn fun ⟨a', _⟩ => Tune.hush_note a'

theorem fabric (hn : n ∈ D) : p.fabric k n = k.meter n := by
  rw [fabric_eq, Finset.sum_eq_zero (fun a _ => q.wave hn a), add_zero]
  rfl

theorem h (hn : n ∈ D) (u) : p.h k u n = k.meter n := by
  change Clocks.before u (p.fabric k n) = _
  rw [q.fabric hn]
  exact Clocks.before_inert _ _

theorem e (hn : n ∈ D) {u} (hu : IsLowerSet u) :
    p.e k u n = Logic.dens p.Λ k.meter n := by
  trans p.e k ∅ n
  · funext z
    cases z
    rw [q.drop.e hu hn, q.drop.e isLowerSet_empty hn]
    rw [show (Tune.Crop.hush b).note ⁻¹' u = (Tune.Crop.hush b).note ⁻¹' ∅
      from Set.ext fun a => (Tune.hush_note a).elim]
  · rw [e_empty]
    exact Logic.dens_causal _ fun _ hm => q.fabric (q.down.mem hn hm)

theorem ham (hn : n ∈ D) {u} (hu : IsLowerSet u) :
    p.ham k u n = principal k.meter n := by
  trans p.ham k ∅ n
  · funext z
    cases z
    rw [q.drop.ham hu hn, q.drop.ham isLowerSet_empty hn]
    rw [show (Tune.Crop.hush b).note ⁻¹' u = (Tune.Crop.hush b).note ⁻¹' ∅
      from Set.ext fun a => (Tune.hush_note a).elim]
  · rw [ham_empty]
    exact funext fun z => congrArg (form · z.2.2) (Logic.upper_local fun _ hm =>
      congrFun (q.fabric (q.down.mem hn hm)) _)

theorem corr (hn : n ∈ D) : p.corr k n = 0 := by
  unfold Score.corr
  rw [Logic.Loom.corr_apply]
  exact sub_eq_zero.mpr (congrArg _ (Logic.quad_causal _ fun _ hm =>
    q.fabric (q.down.mem hn hm.le)))

end Quiet
end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
