module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# The three parts of the hard axial solve at the final fan

We are between the fan flashes of ADS `demit`, in the Era homological
equation. The *nonempty axial* waves (after Fourier decomposition in
the passive axial angle) require an actual linear solve, and a careful
choice of slice. We classify the clauses once here. There are:

* old resonant waves (including the soft return of F.F1)
* pure new resonant waves
* sidebands of a pure new wave – in particular co-atoms
* hard off-shell waves.

That is, three secular cases, besides the transversally virtual interactions.
Keep the oscillation in a sideband *as modulation*, **not** in the
eikonal carrier. In every case we normalize the momentum on dU coefficient
one; gauge with ∂U (Penrose U); and include the **sign** in the (angular)
carrier frequency. Note the extra old oscillation scale for the sideband.

This file collects the carrier prices and plane directions; later on these
will pay for applying the calibrated window estimates to the TT equations.
It also handles joint liftability through the clause classification.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place
open scoped Matrix

open scoped DPrice XPay
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-- Classification of a nonempty axial clause. -/
inductive VoiceAct
  | old
  | leg (t : p.S.Tx) (i : Leg) (n : ℤ)
  | side (t : p.S.Tx) (i : Leg) (n : ℤ)
  | mix

def plays (c : p.S.Clause) : p.VoiceAct → Prop
  | .old => p.S.atTx c = none
  | .leg t i n => p.S.Pure c t i n
  | .side t i n => p.S.Along c t i n ∧ ¬p.S.Pure c t i n
  | .mix => p.S.Mixed c

@[simp] theorem plays_old (c) : p.plays c .old ↔ p.S.atTx c = none := Iff.rfl

theorem find_role (c) : ∃ s, p.plays c s := by
  by_cases z : p.S.atTx c = none
  · exact ⟨.old, z⟩
  by_cases a : ∃ t i n, p.S.Along c t i n
  · obtain ⟨t,i,n,h⟩ := a
    by_cases e : p.S.Pure c t i n
    · exact ⟨.leg t i n,e⟩
    · exact ⟨.side t i n,h,e⟩
  push Not at a
  exact ⟨.mix,z,a⟩

def role (c : p.S.Clause) : p.VoiceAct := (p.find_role c).choose

theorem plays_role (c) : p.plays c (p.role c) :=
  (p.find_role c).choose_spec

variable {p} {c : p.S.Clause} {t : p.S.Tx} {i : Leg} {n : ℤ}

theorem play {s} (e : p.role c = s) : p.plays c s := e ▸ p.plays_role _

theorem played_old (e : p.role c = .old) : p.S.atTx c = none := play e

theorem played_leg (e : p.role c = .leg t i n) : p.S.Pure c t i n := play e

theorem played_side (e : p.role c = .side t i n) :
    p.S.Along c t i n ∧ ¬ p.S.Pure c t i n := play e

theorem played_mix (e : p.role c = .mix) : p.S.Mixed c := play e

theorem play_old (e : p.S.atTx c = none) : p.role c = .old := by
  cases s : p.role c
  · rfl
  · have := (played_leg s).1.1; rw [e] at this; contradiction
  · have := (played_side s).1.1; rw [e] at this; contradiction
  · cases (played_mix s).1 e

theorem play_mix (e : p.S.Mixed c) : p.role c = .mix := by
  cases s : p.role c
  · cases e.1 (played_old s)
  · cases e.2 _ _ _ (played_leg s).1
  · cases e.2 _ _ _ (played_side s).1
  · rfl

private theorem OK.play_along (h : p.OK) (e : p.S.Along c t i n) :
    p.role c = .leg t i n ∨ p.role c = .side t i n := by
  cases s : p.role c
  · have := played_old s; rw [e.1] at this; contradiction
  · obtain ⟨rfl,rfl,rfl⟩ := h.book.along_unique e (played_leg s).1
    exact .inl rfl
  · obtain ⟨rfl,rfl,rfl⟩ := h.book.along_unique e (played_side s).1
    exact .inr rfl
  · cases (played_mix s).2 _ _ _ e

theorem OK.play_leg (h : p.OK) (e : p.S.Pure c t i n) : p.role c = .leg t i n :=
  (h.play_along e.1).resolve_right fun s => (played_side s).2 e

theorem OK.play_side (h : p.OK) (e : p.S.Along c t i n) (f : ¬p.S.Pure c t i n) :
    p.role c = .side t i n :=
  (h.play_along e).resolve_left fun s => f (played_leg s)

/-! ## Changing sign -/

def VoiceAct.flip : p.VoiceAct → p.VoiceAct
  | .leg t i n => .leg t i (-n)
  | .side t i n => .side t i (-n)
  | .mix => .mix
  | .old => .old

namespace OK
variable (h : p.OK)
include h

private theorem flip_along :
    p.S.Along (p.S.flip c) t i n ↔ p.S.Along c t i (-n) := by
  simp [Stage.Along, h.book.roster.flip_atTx, h.book.roster.flip_key, neg_eq_iff_eq_neg]

private theorem flip_pure :
    p.S.Pure (p.S.flip c) t i (-n) ↔ p.S.Pure c t i n := by
  simp [Stage.Pure, h.book.roster.flip_ax, h.flip_along]

theorem role_flip (c) :
    p.role (p.S.flip c) = (p.role c).flip := by
  cases s : p.role c with
  | old =>
    exact play_old ((h.book.roster.flip_atTx c).trans (played_old s))
  | leg =>
    exact h.play_leg (h.flip_pure.mpr (played_leg s))
  | side t i n =>
    unfold VoiceAct.flip
    apply h.play_side
    · rw [h.flip_along, neg_neg]
      exact (played_side s).1
    · exact mt h.flip_pure.mp (played_side s).2
  | mix =>
    apply play_mix
    constructor
    · rw [h.book.roster.flip_atTx]; exact (played_mix s).1
    · exact fun _ _ _ a => (played_mix s).2 _ _ _ (h.flip_along.mp a)

end OK

/-! ## Lifting through the classification -/

/-- Carrier frequency in radians. -/
def dial (φ : Phase) : K := 2*K.pi*φ.energy

private theorem OK.test_leg (h : p.OK) (e : p.S.Along c t i n) :
    let r := dial (p.S.phase c - n • p.S.wave t i)
    (High 0 r ↔ p.S.Pure c t i n) ∧ (r ≠ 0 → ¬ p.S.Pure c t i n) := by
  by_cases v : p.S.Pure c t i n
  · rw [h.book.pure_phase v, sub_self]
    have : dial 0 = 0 := mul_zero _
    rw [this]
    exact ⟨iff_of_true .zero v, fun ne => absurd rfl ne⟩
  · intro r
    have hz : Low 0 r := (h.ready.sound.new e v).low.mono (by xpay p.t.y.pos [])
    exact ⟨iff_of_false hz v, fun _ => v⟩

section
variable {A B R S : Type} [Reps A R] [Reps B S] {U : Set A}

omit [Request] [Design] [Forecast] [Zoom] in
private theorem extract {f : A → Option B} (hf : LiftsOn f U) (ne : U.Nonempty)
    (some' : ∀ x ∈ U, f x ≠ none) :
    ∃ g : A → B, LiftsOn g U ∧ ∀ x ∈ U, f x = some (g x) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨b,_⟩ := Option.ne_none_iff_exists'.mp (some' x hx)
  let g (a) := (f a).getD b
  have e (a) (ha : a ∈ U) : f a = some (g a) := by
    unfold g
    obtain ⟨d,h⟩ := Option.ne_none_iff_exists'.mp (some' a ha)
    rw [h]
    rfl
  refine ⟨g,?_,e⟩
  obtain ⟨f',hf⟩ := hf
  obtain ⟨b',_⟩ := Reps.exists_reads b
  refine ⟨fun [_] x => (f' x).getD b', fun a ha x hr => ?_⟩
  have h := hf ha hr
  rw [e _ ha] at h
  obtain ⟨d,hd,e'⟩ := reads_some_iff.mp h
  exact hd.congr (e'.mono fun h => congrArg (·.getD b') h.symm)

/-- Glue lifts by cases of the clause classification. The finite-leg and
integer indices may be considered fixed in each branch; the transaction
index is presented as a lifting parameter. -/
theorem OK.glue_role (h : p.OK) {c : A → p.S.Clause} (hc : LiftsOn c U)
    {f : A → B}
    (old : ∀ {V}, V ⊆ U → (∀ x ∈ V, p.role (c x) = .old) → LiftsOn f V)
    (leg : ∀ {V}, V ⊆ U → ∀ (t : A → p.S.Tx), LiftsOn t V →
      ∀ i n, (∀ x ∈ V, p.role (c x) = .leg (t x) i n) → LiftsOn f V)
    (side : ∀ {V}, V ⊆ U → ∀ (t : A → p.S.Tx), LiftsOn t V →
      ∀ i n, (∀ x ∈ V, p.role (c x) = .side (t x) i n) → LiftsOn f V)
    (mix : ∀ {V}, V ⊆ U → (∀ x ∈ V, p.role (c x) = .mix) → LiftsOn f V) :
    LiftsOn f U := by
  refine LiftsOn.glue (fun k x => p.S.key (c x) = k) (fun k => ?_) (fun x _ => ⟨_,rfl⟩) (fun k => ?_)
  · exact ((hc.post h.ready.stage.public_.key).eq (.const k)).detect
  let V := {x ∈ U | p.S.key (c x) = k}
  change LiftsOn f V
  have sub : V ⊆ U := fun _ => And.left
  have test {x} (hx : x ∈ V) : p.S.atTx (c x) = none ↔ k = 0 := by
    rw [h.book.roster.bare, hx.2]
  by_cases z : k = 0
  · exact old sub fun _ hx => play_old ((test hx).mpr z)
  have tx (x) (hx : x ∈ V) := mt (test hx).mp z
  by_cases ex : ∃ (i : Leg) (n : ℤ), k = n • note i
  swap
  · exact mix sub fun x hx => play_mix
      ⟨tx x hx, fun _ i n g => ex ⟨i,n,hx.2.symm.trans g.2⟩⟩
  by_cases nv : V.Nonempty
  swap
  · exact old sub fun x hx => (nv ⟨x,hx⟩).elim
  obtain ⟨i,n,g⟩ := ex
  have hc' := hc.mono sub
  obtain ⟨t,ht,eq⟩ := extract (hc'.post h.ready.stage.public_.atTx) nv tx
  have along (x) (hx : x ∈ V) : p.S.Along (c x) (t x) i n := ⟨eq x hx,hx.2.trans g⟩
  let r x := dial (p.S.phase (c x) - n • p.S.wave (t x) i)
  have lr : LiftsOn r V := by
    change LiftsOn (fun x => 2*K.pi * Phase.energyHom (p.S.phase (c x) - n • p.S.wave (t x) i)) V
    simp only [map_sub, map_zsmul, zsmul_eq_mul]
    exact (LiftsOn.const _).mul ((hc'.post h.ready.stage.public_.phase.energy).sub
      ((LiftsOn.const _).mul (ht.post (h.ready.stage.public_.wave i).energy)))
  refine LiftsOn.glue₂ (.highK lr 0) (.neK lr (.const 0)) ?_ ?_ ?_
  · intro x _
    by_cases z : r x = 0
    · left; rw [z]; exact .zero
    · exact .inr z
  · exact leg (fun _ hx => sub hx.1) t (ht.mono fun _ => And.left) i n fun x hx =>
      h.play_leg ((h.test_leg (along x hx.1)).1.mp hx.2)
  · exact side (fun _ hx => sub hx.1) t (ht.mono fun _ => And.left) i n fun x hx =>
      h.play_side (along x hx.1) ((h.test_leg (along x hx.1)).2 hx.2)

end

/-! ## Carrier of the window

Only for a sideband is this different from the full phase of the
clause. The difference is then an *old* wave.
-/

/-- The secular (resonant) cases. -/
def VoiceAct.sec : p.VoiceAct → Bool
  | .mix => false
  | _ => true

variable (p)

def leadPhase (c : p.S.Clause) : Phase :=
  match p.role c with
  | .side t i n => n • p.S.wave t i
  | _ => p.S.phase c

def over (c : p.S.Clause) : Phase :=
  p.S.phase c - p.leadPhase c

def sec (c : p.S.Clause) : Bool :=
  (p.role c).sec

/-- Angular frequency of the lead. -/
def tuning (c : p.S.Clause) : K := dial (p.leadPhase c)

/-- Aperture in the homological estimates. -/
def rate (c : p.S.Clause) : ℝ :=
  match p.role c with
  | .side .. => 2 * old p.t.y
  | _ => 0.02 * p.t.db

/-- Approximate log-frequency of clause. -/
def registerVoice (c : p.S.Clause) : ℝ :=
  match p.role c with
  | .old => old p.t.y
  | _ => fast p.t.y

variable {p}

theorem leadPhase_old (e : p.role c = .old) : p.leadPhase c = p.S.phase c := by
  rw [leadPhase,e]

theorem leadPhase_leg (e : p.role c = .leg t i n) : p.leadPhase c = p.S.phase c := by
  rw [leadPhase,e]

theorem leadPhase_side (e : p.role c = .side t i n) :
    p.leadPhase c = n • p.S.wave t i := by rw [leadPhase,e]

theorem leadPhase_mix (e : p.role c = .mix) : p.leadPhase c = p.S.phase c := by
  rw [leadPhase,e]

theorem sec_mix (e : p.role c = .mix) : p.sec c = false := by rw [sec,e]; rfl

theorem sec_false (e : p.sec c = false) : p.S.Mixed c := by
  cases s : p.role c
  all_goals rw [sec,s] at e
  all_goals first | contradiction | exact played_mix s

namespace OK
variable (h : p.OK)
include h

theorem leadPhase_along (g : p.S.Along c t i n) :
    p.leadPhase c = n • p.S.wave t i := by
  rcases h.play_along g with e|e
  · exact (leadPhase_leg e).trans (h.book.pure_phase (played_leg e))
  · exact leadPhase_side e

theorem leadPhase_flip (c) : p.leadPhase (p.S.flip c) = -p.leadPhase c := by
  unfold leadPhase
  rw [h.role_flip]
  cases p.role c with
  | side => exact neg_smul (R := ℤ) _ _
  | _ => exact h.book.roster.flip_phase _

theorem over_flip (c) : p.over (p.S.flip c) = -p.over c := by
  rw [over,over,h.leadPhase_flip,h.book.roster.flip_phase]
  abel

theorem sec_flip (c) : p.sec (p.S.flip c) = p.sec c := by
  rw [sec,h.role_flip,sec]; cases p.role c <;> rfl

theorem rate_flip (c) : p.rate (p.S.flip c) = p.rate c := by
  rw [rate,h.role_flip,rate]; cases p.role c <;> rfl

theorem speed_flip (c) : p.tuning (p.S.flip c) = -p.tuning c := by
  rw [tuning,tuning,h.leadPhase_flip,dial,dial]
  exact mul_neg ..

end OK

/-! ## Prices of the two carriers -/

def logPitch (x : K) : ℝ := -(valZ x).toReal

omit [Request] [Design] [Forecast] in
theorem exact_pitch {x : K} (hx : x ≠ 0) : ExactPrice (-logPitch x) x := by
  obtain ⟨p,hp⟩ := exists_exact hx
  simpa only [logPitch,neg_neg,exactPrice_iff_valZ.mp hp,EReal.toReal_coe] using hp

/-- Log-frequency for the window. -/
def speedLog (p : SetUp) (c : p.S.Clause) : ℝ := logPitch (p.tuning c)

/-- Frequency at a leg, in units of the common scale. -/
def kilo (p : SetUp) (t : p.S.Tx) (i : Leg) : K :=
  dial (p.S.wave t i) / p.S.scale (p.S.onRay t)

omit [Request] [Design] [Forecast] in
private theorem exact_int {n : ℤ} (hne : n ≠ 0) : ExactPrice 0 (n : K) := by
  simpa using ExactPrice.real (c := (n:ℝ)) (by exact_mod_cast hne)

/-- Bounds around nominal band. -/
def Nearby (b : ℝ) (x : K) : Prop :=
  Price (-1.01*b) x ∧ Low (-0.99*b) x

omit [Request] [Design] [Forecast] in
theorem Nearby.ne {b} {x : K} (h : Nearby b x) : x ≠ 0 := h.2.ne_zero

omit [Request] [Design] [Forecast] in
theorem Nearby.pitch {b} {x : K} (h : Nearby b x) :
    0.99*b ≤ logPitch x ∧ logPitch x ≤ 1.01*b := by
  have m := exact_pitch h.ne
  exact ⟨by simpa using m.low_iff.mp h.2, by simpa using m.price_iff.mp h.1⟩

omit [Request] [Design] [Forecast] in
private theorem Nearby.mul {b} {x y : K} (h : Nearby b y) (e : ExactPrice 0 x) :
    Nearby b (x*y) :=
  ⟨by simpa using e.1.mul h.1, by simpa using e.2.mul h.2⟩

omit [Request] [Design] [Forecast] in
private theorem dial_zsmul (φ : Phase) (n : ℤ) : dial (n • φ) = n * dial φ := by
  unfold dial
  rw [show (n • φ).energy = n • φ.energy from map_zsmul Phase.energyHom n φ, zsmul_eq_mul]
  ring

namespace OK
variable (h : p.OK)
include h

theorem kilo_close (t i) : Price (Stage.newFee p.t.y) (p.kilo t i - p.S.weight i) :=
  h.ready.stage.bank.energy t i

theorem kilo_exact (t i) : ExactPrice 0 (p.kilo t i) := by
  have a := (h.ready.stage.bank.weight i).add
    ((h.kilo_close t i).high (by unfold Stage.newFee; xpay p.t.y.pos []))
  simpa using a

theorem scale (r) : Nearby (fast p.t.y) (p.S.scale r) :=
  ⟨h.ready.stage.bank.scale r, h.ready.stage.bank.low r⟩

theorem wave_dial (t i) : Nearby (fast p.t.y) (dial (p.S.wave t i)) := by
  have := (h.scale (p.S.onRay t)).mul (h.kilo_exact t i)
  rw [kilo,div_mul_cancel₀ _ (h.scale (p.S.onRay t)).ne] at this
  exact this

theorem side_over (e : p.role c = .side t i n) : p.t.Overtone (p.S.ray c) (p.over c) := by
  rw [over,leadPhase_side e]
  exact h.ready.sound.new (played_side e).1 (played_side e).2

theorem old_over (e : p.role c = .old) : p.t.Overtone (p.S.ray c) (p.leadPhase c) := by
  rw [leadPhase_old e]
  exact h.ready.sound.old (played_old e)

private theorem leg_speed (e : p.S.Along c t i n) : Nearby (fast p.t.y) (p.tuning c) := by
  rw [tuning,h.leadPhase_along e,dial_zsmul]
  exact (h.wave_dial t i).mul (exact_int (h.book.along_ne e))

theorem tuning_nearby (c) : Nearby (p.registerVoice c) (p.tuning c) := by
  unfold registerVoice
  cases e : p.role c with
  | old => exact ⟨(h.old_over e).price, (h.old_over e).low⟩
  | leg => exact h.leg_speed (played_leg e).1
  | side => exact h.leg_speed (played_side e).1
  | mix =>
    rw [tuning,leadPhase_mix e]
    have m := h.ready.sound.carrier c
    have q : Nearby (p.t.slow c) _ := ⟨m.energy_price, m.energy_low⟩
    have : p.t.slow c = fast p.t.y :=
      ite_eq_left (Option.isSome_iff_ne_none.mpr (played_mix e).1)
    rw [this] at q
    exact q

theorem tuning_exact (c) : ExactPrice (-p.speedLog c) (p.tuning c) :=
  exact_pitch (h.tuning_nearby c).ne

theorem speed (c) :
    0.99*p.registerVoice c ≤ p.speedLog c ∧ p.speedLog c ≤ 1.01*p.registerVoice c :=
  (h.tuning_nearby c).pitch

theorem exact_side (e : p.role c = .side t i n) :
    ExactPrice (-p.speedLog c) (p.S.scale (p.S.ray c)) := by
  have a := (played_side e).1
  have q := h.tuning_exact c
  rw [tuning,leadPhase_side e,dial_zsmul] at q
  have n0 := exact_int (h.book.along_ne a)
  have q' := (q.div n0).div (h.kilo_exact t i)
  rw [mul_div_cancel_left₀ _ n0.ne_zero,kilo,div_div_cancel₀ (h.wave_dial _ _).ne,
    sub_zero,sub_zero] at q'
  rw [(h.book.roster.new a.1).1]
  exact q'

theorem speed_rate (c) :
    100*p.rate c ≤ p.speedLog c :=
  le_trans (by
    unfold rate registerVoice
    cases p.role c <;> dsimp only <;> xpay p.t.y.pos []) (h.speed c).1

theorem speed_range (c) :
    0.99*old p.t.y ≤ p.speedLog c ∧ p.speedLog c ≤ 1.01*fast p.t.y := by
  have r : old p.t.y ≤ p.registerVoice c ∧ p.registerVoice c ≤ fast p.t.y := by
    unfold registerVoice
    cases p.role c <;> dsimp only <;> xpay p.t.y.pos []
  exact ⟨(mul_le_mul_of_nonneg_left r.1 (by norm_num)).trans (h.speed c).1,
    (h.speed c).2.trans (mul_le_mul_of_nonneg_left r.2 (by norm_num))⟩

end OK

theorem rate_range (p : SetUp) (c) :
    0.02*p.t.db ≤ p.rate c ∧ p.rate c ≤ 2*old p.t.y := by
  unfold rate
  cases p.role c <;> dsimp only <;> xpay p.t.y.pos []

namespace OK
variable (h : p.OK)
include h

theorem chord_energy_exact (e : p.S.atTx c = some t) :
    ExactPrice 0 (p.S.chord t (p.S.key c) 0) := by
  have r := h.book.roster
  have q : trim (p.S.key c) ≠ 0 := by
    have u : trim (p.S.key c) = p.S.key c := by ext; simp [trim,r.zero]
    rw [u,Ne,← r.bare,e]; simp
  have m := h.ready.stage.gaps.energy (p.S.key c)
    ((r.small c).mono (by eprice [])) q
  have : p.S.chord t (p.S.key c) 0 = p.S.lineEnergy (p.S.key c) := by
    simp [Stage.chord,Stage.lineEnergy,Stage.mom,Gen.momenta,SW.Rosen.mom,SW.Rosen.vec]
  exact this ▸ m

theorem mix_frequency (e : p.role c = .mix) :
    ExactPrice 0 (p.tuning c / p.S.scale (p.S.ray c)) := by
  obtain ⟨t,g⟩ := Option.ne_none_iff_exists'.mp (played_mix e).1
  rw [tuning,leadPhase_mix e,dial,mul_div_right_comm]
  have a := h.ready.sound.chord g 0 ⟨.zero,.zero⟩
  have m : Price (Stage.newFee p.t.y)
      (2*K.pi / p.S.scale (p.S.ray c) * (p.S.phase c).energy - p.S.chord t (p.S.key c) 0) :=
    a 0
  have := (h.chord_energy_exact g).add (m.high (by unfold Stage.newFee; xpay p.t.y.pos []))
  simpa using this

theorem exact_mix (e : p.role c = .mix) :
    ExactPrice (-p.speedLog c) (p.S.scale (p.S.ray c)) := by
  have q := h.tuning_exact c
  simpa [div_div_cancel₀ q.ne_zero] using q.div (h.mix_frequency e)

end OK

/-! ## Momentum pinning -/

omit [Request] [Design] [Forecast] in
private theorem normalized_zsmul (φ : Phase) {n : ℤ} (hne : n ≠ 0) :
    (n • φ).normalized = φ.normalized := by
  funext z
  change (Phase.energyHom (n • φ))⁻¹ • Phase.covHom z (n • φ) =
    (Phase.energyHom φ)⁻¹ • Phase.covHom z φ
  rw [map_zsmul,map_zsmul,zsmul_eq_mul,
      mul_inv_rev, ← Int.cast_smul_eq_zsmul K, smul_smul,
      mul_assoc, inv_mul_cancel₀ (exact_int hne).ne_zero, mul_one]

omit [Request] [Design] [Forecast] in
private theorem scale_plane {φ : Phase} {b l g q v w}
    (h : φ.Plane b l g q v w) {n : ℤ} (ne : n ≠ 0) :
    (n • φ).Plane b l g q v w where
  close := by rw [normalized_zsmul φ ne]; exact h.close
  defect z hz := by
    rw [normalized_zsmul φ ne, show (n • φ).energy = n • φ.energy from map_zsmul Phase.energyHom n φ,
      zsmul_eq_mul,mul_assoc]
    simpa using (exact_int ne).1.mul (h.defect z hz)

/-- Flat model momentum of a secular clause. -/
def rayMom (z x : K) : KV 4 := ![1, -z, -x, (z^2+x^2)/2]

omit [Request] [Design] [Forecast] in
theorem rayMom_eq (z x : K) : rayMom z x = Stage.beam z x := by
  simp [rayMom, Stage.beam, SW.Rosen.mom,SW.Rosen.omega,SW.Rosen.vec]
  rw [EE.half,map_inv₀,map_ofNat]
  ring

omit [Request] [Design] [Forecast] in
theorem price_rayMom {z x} (pz : Price 0 z) (px : Price 0 x) :
    Price 0 (rayMom z x) := by
  intro i
  fin_cases i <;> simp [rayMom] <;> dprice [pz,px]

/-- Window covector. -/
def pointer (p : SetUp) (c : p.S.Clause) := (p.leadPhase c).normalized

def glassAt (p : SetUp) (c : p.S.Clause) := p.C.pane (p.S.ray c)

structure FlatLead (p : SetUp) (c : p.S.Clause) (q : ℝ) (v w : K) : Prop where
  vz : Price 0 v
  vx : Price 0 w
  plane : (p.leadPhase c).Plane p.t.b p.t.l (p.glassAt c) q v w

theorem FlatLead.close {q v w}
    (h : p.FlatLead c q v w) {z} (hz : z ∈ Glass.patch) :
    Price q (p.pointer c z - rayMom v w) := h.plane.close z hz

private theorem FlatLead.mono {q q' v w} (h : p.FlatLead c q v w) (le : q' ≤ q) :
    p.FlatLead c q' v w :=
  ⟨h.vz,h.vx,fun _ hz => (h.close hz).mono le, fun z hz => (h.plane.defect z hz).mono le⟩

namespace OK
variable (h : p.OK)
include h

theorem pointer_flip (c) : p.pointer (p.S.flip c) = p.pointer c := by
  rw [pointer,h.leadPhase_flip]
  simpa [pointer] using normalized_zsmul (p.leadPhase c) (n := -1) (by decide)

theorem pointer_first (c z) : p.pointer c z 0 = 1 :=
  inv_mul_cancel₀ (right_ne_zero_of_mul (h.tuning_nearby c).ne)

theorem old_vz (r) : Price 0 (p.C.vz r) :=
  (h.ready.cast.vz _).mono (by xpay p.t.y.pos [])

theorem new_vz (r) : ExactPrice (tilt p.t.y) (p.S.vz r) :=
  (h.ready.ray r).exact_speed

theorem old_lead (e : p.role c = .old) :
    p.FlatLead c (0.001*p.t.db) (p.C.vz (p.S.ray c)) (p.C.vx (p.S.ray c)) :=
  ⟨h.old_vz _, h.ready.cast.vx _, (h.old_over e).plane⟩

theorem along_lead (e : p.S.Along c t i n) :
    p.FlatLead c (Stage.newFee p.t.y) (p.S.vz (p.S.onRay t)) (p.S.vx t i) where
  vz := (h.new_vz _).1.mono (by xpay p.t.y.pos [])
  vx := h.ready.ruling.travel ..
  plane := by
    rw [h.leadPhase_along e,glassAt,(h.book.roster.new e.1).1]
    exact scale_plane (h.ready.stage.bank.plane ..) (h.book.along_ne e)

theorem flat_lead (s : p.sec c = true) :
    ∃ v w, p.FlatLead c (0.001*p.t.db) v w := by
  have le : 0.001*p.t.db ≤ Stage.newFee p.t.y := by
    unfold Stage.newFee; xpay p.t.y.pos []
  cases e : p.role c
  · exact ⟨_,_,h.old_lead e⟩
  · exact ⟨_,_,(h.along_lead (played_leg e).1).mono le⟩
  · exact ⟨_,_,(h.along_lead (played_side e).1).mono le⟩
  · rw [sec_mix e] at s; contradiction

theorem price_pointer (c) {z} (hz : z ∈ Glass.patch) :
    Price 0 (p.pointer c z) := by
  cases e : p.sec c with
  | true =>
    obtain ⟨_,_,a⟩ := h.flat_lead e
    simpa using ((a.close hz).mono (by xpay p.t.y.pos [])).add (price_rayMom a.vz a.vx)
  | false =>
    rw [pointer,leadPhase_mix (play_mix (sec_false e))]
    exact (h.ready.sound.carrier c).bounded hz

end OK

/-! ## Lifting carrier data -/

private def glimpse (φ : Phase) (z : KV 4) : K × K × KV 4 :=
  (φ.energy, φ.base z, φ.cov z)

omit [Request] [Design] [Forecast] in
private theorem glimpse_zsmul (φ : Phase) (z : KV 4) (n : ℤ) :
    glimpse (n • φ) z = (n:K) • glimpse φ z := by
  change (Phase.energyHom (n • φ), Phase.baseHom z (n • φ), Phase.covHom z (n • φ)) = _
  rw [map_zsmul,map_zsmul,map_zsmul,Int.cast_smul_eq_zsmul]
  rfl

omit [Request] [Design] [Forecast] in
private theorem glimpse_lifts {A R : Type} [Reps A R] {φ : A → Phase}
    (h : Phase.Public φ) {d} (b : ∀ a, (φ a).trans.totalDegree ≤ d) :
    Lifts (fun a : A × KV 4 => glimpse (φ a.1) a.2) :=
  (LiftsOn.id.fst.post h.energy).pair ((h.base b).pair (h.cov b))

namespace OK

variable (h : p.OK)
include h

private theorem glimpse_carrier :
    Lifts (fun a : p.S.Clause × KV 4 => glimpse (p.leadPhase a.1) a.2) := by
  have g := glimpse_lifts h.ready.stage.public_.phase
    (fun c => (h.ready.sound.carrier c).degree)
  apply h.glue_role LiftsOn.id.fst
  · exact fun sub e => (g.mono sub).congr fun x hx => by rw [leadPhase_old (e x hx)]
  · exact fun sub _ _ _ _ e => (g.mono sub).congr fun x hx => by rw [leadPhase_leg (e x hx)]
  · intro V _ t ht i n e
    have g := glimpse_lifts (h.ready.stage.public_.wave i) (fun t => h.ready.stage.bank.degree t i)
    apply ((LiftsOn.const (n:K)).smul ((ht.pair LiftsOn.id.snd).post g)).congr
    intro a ha
    dsimp only
    rw [leadPhase_side (e a ha),glimpse_zsmul]
  · exact fun sub e => (g.mono sub).congr fun x hx => by rw [leadPhase_mix (e x hx)]

theorem lift_sec : Lifts p.sec := by
  apply h.glue_role LiftsOn.id
  all_goals
    intros
    rename_i e
  · exact (LiftsOn.const true).congr fun a ha => by rw [sec,e a ha]; rfl
  · exact (LiftsOn.const true).congr fun a ha => by rw [sec,e a ha]; rfl
  · exact (LiftsOn.const true).congr fun a ha => by rw [sec,e a ha]; rfl
  · exact (LiftsOn.const false).congr fun a ha => by rw [sec,e a ha]; rfl

theorem energy_ne (c) : (p.leadPhase c).energy ≠ 0 :=
  right_ne_zero_of_mul (h.tuning_nearby c).ne

theorem lift_energy : Lifts (fun c => (p.leadPhase c).energy) :=
  (LiftsOn.id.pair (.const 0)).post h.glimpse_carrier.fst

theorem lift_tuning : Lifts p.tuning :=
  (LiftsOn.const _).mul h.lift_energy

theorem lift_over : Lifts (fun c => dial (p.over c)) := by
  change Lifts (fun c => 2*K.pi * Phase.energyHom (_ - _))
  simp only [map_sub]
  exact (LiftsOn.const _).mul (h.ready.stage.public_.phase.energy.sub h.lift_energy)

theorem lift_pointer : Lifts (Function.uncurry p.pointer) :=
  (h.glimpse_carrier.fst.inv fun _ _ => h.energy_ne _).smul h.glimpse_carrier.snd.snd

end OK

/-! ## Ready for any patch site -/

variable (p)

/-- Ghost plate; explicit here so as not to require choosing a
pocket-point representative of a clause. -/
def carrierPlate (c : p.S.Clause) : Pane.Plate :=
  ⟨p.t.b,p.t.l,p.glassAt c,p.t.db,p.t.w⟩

/-- Uniform window fee. -/
abbrev pulseFee := 1e-18*p.t.db

def carrierScene (c : p.S.Clause) (D : Set (KV 4)) : Pane.Scene where
  sec := p.sec c
  φ z := 2*K.pi * (p.leadPhase c).base z
  n := p.tuning c
  k := p.pointer c
  gauge _ := Pi.single 0 1
  fee := p.pulseFee
  rate := p.rate c
  speed := p.speedLog c
  S := D
  rail _ := none
  socket _ := 1
  taper _ := 1

def carrierSq (c : p.S.Clause) (z : KV 4) : K :=
  SW.sq ((p.carrierPlate c).M z)⁻¹ (p.pointer c z)

theorem pulseFee_pos : 0 < p.pulseFee := by xpay p.t.y.pos []

theorem rate_pos (c) : 0 < p.rate c := by
  xpay p.t.y.pos [p.rate_range c]

namespace OK
variable {p} (h : p.OK)
include h

theorem mixed_sq (e : p.sec c = false) {z} (hz : z ∈ Glass.patch) :
    ExactPrice 0 (p.carrierSq c z) := by
  rw [carrierSq,pointer,leadPhase_mix (play_mix (sec_false e))]
  exact h.ready.sound.mixed (sec_false e) z hz

theorem sec_sq (e : p.sec c = true) {z} (hz : z ∈ Glass.patch) :
    Price (p.speedLog c + 0.001*p.t.db) (p.carrierSq c z) := by
  obtain ⟨_,_,a⟩ := h.flat_lead e
  have j : Price 0 (2*K.pi) := by dprice []
  have q : Price (0.001*p.t.db) ((p.leadPhase c).energy * p.carrierSq c z) :=
    a.plane.defect z hz
  have q' : Price (0.001*p.t.db) (p.tuning c * p.carrierSq c z) := by
    rw [tuning,dial,mul_assoc]
    simpa using j.mul q
  have n := h.tuning_exact c
  simpa [← mul_assoc,n.ne_zero] using n.low.inv.mul q'

omit h in
theorem pointer_hol (c) : Hol (p.pointer c) Set.univ :=
  (Hol.const _).smul (p.leadPhase c).hol_cov

theorem leadPhase_ready {D : Set (KV 4)} (sub : D ⊆ Glass.patch)
    (wide : ∀ z ∈ D, disc (p.rate c) z ⊆ D) :
    (p.carrierPlate c).Ready (p.carrierScene c D) where
  fee := p.pulseFee_pos
  rate := (p.rate_pos c).le
  speed := by
    change (if p.sec c then 2*p.rate c else p.rate c) + 10^9*p.pulseFee ≤ p.speedLog c
    refine le_trans ?_ (h.speed_rate c)
    have q : 10^9*p.pulseFee ≤ p.rate c := by xpay p.t.y.pos [p.rate_range c]
    split <;> linarith [p.rate_pos c]
  sub := sub
  wide := wide
  taper := fun _ _ => Price.one.mono (neg_nonpos.mpr p.pulseFee_pos.le)
  rail := fun _ _ _ _ e => by contradiction
  socket := fun _ _ _ _ => ⟨one_ne_zero, Price.one.mono (neg_nonpos.mpr p.pulseFee_pos.le)⟩
  n := h.tuning_exact _
  φ := {
    lifts := (LiftsOn.const _).mul (((LiftsOn.const c).pair .id).post h.glimpse_carrier.snd.fst)
    hol := fun _ _ => (Hol.const _).mul ((p.leadPhase c).hol_base.mono (Set.subset_univ _))
  }
  k := {
    lifts := ((LiftsOn.const c).pair .id).post h.lift_pointer
    hol := fun _ _ => (pointer_hol c).mono (Set.subset_univ _)
  }
  grad := by
    intro z _ i
    dsimp only [carrierScene]
    rw [((HasDifZ.const (2*K.pi)).mul ((p.leadPhase c).diff_base z (Pi.single i 1))).difZ]
    simp [tuning,dial,pointer,Phase.normalized, mul_assoc,h.energy_ne]
  virtual := by
    intro e z hz
    refine ⟨(h.price_pointer _ (sub hz)).mono (neg_nonpos.mpr p.pulseFee_pos.le),
      Price.mono ?_ (neg_nonpos.mpr p.pulseFee_pos.le), ?_,
      (h.mixed_sq e (sub hz)).2.mono p.pulseFee_pos.le⟩
    · intro i
      simp [carrierScene, Pi.single_apply]
      split <;> first | exact .one | exact .zero
    · simp [carrierScene,h.pointer_first]
  secular := by
    intro e z hz
    refine ⟨h.price_pointer _ hz,h.pointer_first .., (h.sec_sq e hz).mono ?_⟩
    change (if p.sec c then p.speedLog c + 10^9*p.pulseFee else 10^9*p.pulseFee) ≤ _
    change p.sec c = true at e
    rw [ite_eq_left e]
    apply add_le_add_right
    xpay p.t.y.pos []

end OK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
