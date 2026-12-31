module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalOrdinary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.StagecraftBridge

/-!
# Rope access

Ordinary tents are standard camps. A lamp gives a scene; see also the
two-canvas estimate (`dual`). We keep the precise logarithmic-ledger
bounds, including the relative modulation estimates and their longitude
Lipschitz regularity. Nothing here needs full sphere data for the
stationary solve: canvases suffice.

In fact the construction of the camp works regardless of the satellite
flag (the troupe lives in the type). We vary this flag for convenience in
joint and arc estimates.

We also check the geometric and algebraic parts of stationarity here
(`Rig.layout`, `Rig.speed`, `Rig.beat`, `Rig.still`, `Rig.level`, etc.).

Reflecting proof (ADS §hcell).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft.Ringmaster

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Use a common theory context throughout the implementation.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Pack Hart Classical
open scoped ComplexConjugate FastAdd

variable
  [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory] [Tied]
  [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [ModeTheory] [LinChangeTheory] [FourierTheory] [RibbonTheory]
open Reel (col tentAs ensemble tent)
open scoped ZoomCalc.KGrow

section
open Filter

theorem sum_live (b) (f : Clr → K) :
    ∑ c ∈ (ensemble b).live, f c = ∑ i ∈ active false, f (col i) := by
  symm
  refine Finset.sum_bij (fun i _ => col i)
    (fun _ hi => ((ensemble b).mem_live _).mpr ((ensemble b).live_cast () hi))
    (fun _ _ _ _ e => Reel.col_injective e) (fun c hc => ?_) (fun _ _ => rfl)
  have e := ((ensemble b).mem_live _).mp hc
  exact ⟨_, e.role, e.play.cast⟩

theorem role {b} {i} (hi : activeOrd i) : (ensemble b).role (col i) = i :=
  (ensemble b).role_cast () ((ensemble b).lo hi)

theorem gap (p : Reel) (V b c) : (p.tentAs V b).gap c = p.k := by
  change 1 / p.k⁻¹ = p.k; rw [one_div, inv_inv]

theorem σ_main (i : Species) : (Species.main i.side).σ = i.σ := by
  unfold Species.σ; cases i.side <;> rfl

variable {P R : Type} [Reps P R] {s : Spot P}

theorem pairMass {p : P → Reel} {V} (h : Lamp s p V) (i) :
    Gem s 1 (fun x => (pair0 (p x) (V x)).m i) :=
  (h.z.frac i).mulL (Gem.one.add (h.fieldRoll.shimmering i).fst)

section
variable {p : Reel} {V : K → K} {D : K}

theorem M (r : p.Reach) (g : Canvas V) (b c) :
    (p.tentAs V b).M c = p.mass ((ensemble b).role c) / 2 := mean_m r g _

theorem F (r : p.Reach) (g : Canvas V) (b c) :
    (p.tentAs V b).F c = p.freq ((ensemble b).role c) := mean_f r g _

theorem total (r : p.Reach) (g : Canvas V) (b) : (p.tentAs V b).total = p.σ := by
  rw [Camp.total, sum_live]
  refine Eq.trans (Finset.sum_congr rfl ?_) (mass_sum p)
  intro i hi; rw [M r g, role hi]; ring

theorem rest (r : p.Reach) (g : Canvas V) (a b c ψ) :
    (p.tentAs (fun t => V (t + a)) b).rest c ψ = (p.tentAs V b).rest c (ψ + a) := by
  dsimp only [Reel.tentAs, minorRate]
  rw [(roll r g).shift, shift_offset r g (roll r g).valid,
    (rates r (roll r g).valid).finite_shift]

/-- Put a longitude speed bound on the canvas to track longitude
dependence in the resulting tent. For actual cloth data the
speed parameter can be 1. -/
structure Rope (p : Reel) (V : K → K) (D : K) : Prop where
  r : p.Reach
  g : Canvas V
  lo : 1 ≲ₖ[haze] D
  slide : sliding_haze D 1 V

namespace Rope
variable (h : Rope p V D)
include h

theorem lamp (t) (ht : Slide.Pays t D) :
    Lamp (Slide.test t le_rfl) (fun _ => p) (fun _ => V) :=
  lamp_const h.r rfl (fun _ => h.g) (h.slide t ht)

variable (b : Bool)
local notation "T" => ensemble b
local notation "q" => p.tentAs V b

theorem dm (c) : sliding_haze D ((q).eps * (T).mat c) (fun ψ => (q).m c ψ - (q).M c) := by
  rw [M h.r h.g, show (T).mat c = 1 from rfl, mul_one]
  exact fun t ht => (h.lamp t ht).change_m _

theorem df (c) : sliding_haze D ((q).eps * (q).F c) (fun ψ => (q).f c ψ - (q).F c) := by
  rw [F h.r h.g, mul_comm]
  exact fun t ht => (h.lamp t ht).change_f _

theorem rest_slide (c) : sliding_haze D ((T).pit c) ((q).rest c) :=
  fun t ht => (h.lamp t ht).σ.mulR ((h.lamp t ht).fieldRoll.mr _)

theorem standard : (q).Standard where
  allowed _ := (rates h.r (roll h.r h.g).valid).allowed
  radius _ := rfl
  share_pos _ := share_pos h.r _
  share _ := (share_unit h.r _).mono (Budget.base_le _)
  match_m {c} hc ψ := by
    let i := (T).role c
    change p.mass i / 2 * (1 + _) =
      p.share (.main i.side) / 2 * (Selection.frac p.z i * (1 + _))
    rw [Reel.mass, ite_eq_right ((activeOrd_iff _).mp hc.role), Reel.share, Reel.share, σ_main]
    ring
  eps := by change p.k⁻¹ ≺ₖ[haze] _; kgrow [h.r.k_large]
  eps_ne := inv_ne_zero h.r.k_ne
  mass {c} _ := by
    rw [M h.r h.g, show (T).mat c = 1 from rfl]
    kgrow [mass_good h.r ((T).role c)]
  mass_pos _ := by rw [M h.r h.g]; exact half_pos (mass_good h.r _).1
  m_dev _ := (h.dm b _).val
  f_dev _ := (h.df b _).val
  m_slow {c} _ := by
    have z : sliding_haze D 1 ((q).m c) := fun t ht => ((h.lamp t ht).m _).toGem
    refine z.slow fun ψ => ?_
    change m0 p V _ _ = m0 p V _ _
    rw [← shift_m h.r h.g, funext h.g.half]
  total := by rw [total h.r h.g]; exact (mass_unit h.r).mono (Budget.base_le _)
  star {c} _ := by
    rw [gap]; dsimp only [Reel.tentAs]
    kgrow [mass_unit h.r, σ_sum ((T).role c)]
  bonus {c} _ := by
    dsimp only [Reel.tentAs]
    kgrow [mass_unit h.r, σ_sum ((T).role c), h.r.j_small, h.r.Λ_same]
  key _ _ := by dsimp only [Reel.tentAs]; split <;> kgrow [h.r.Λ_same]
  rest _ := (h.rest_slide b _).val
  eps_low := by change p.k⁻¹ ≲ₖ[haze] 1; kgrow [h.r.k_large]
  rest_slow _ := (h.rest_slide b _).slow (fun _ => by
    rw [← rest h.r h.g, funext h.g.half])
  static := by intro e; cases e

theorem near (a) : (pair0 p V).Near ((pair0 p V).shift a) false (D * a) where
  radius := by change 1 - (1 : K) ≲ₖ[haze] _; rw [sub_self]; exact .zero
  freq i _ ψ := by
    have z : sliding_haze D (p.freq i) (f0 p V i) := fun t ht => ((h.lamp t ht).f _).toGem
    have e : (pair0 p V).f i ψ ≐ₖ[haze] p.freq i := by
      dsimp only [pair0, Reel.pair]; kgrow [valid_f (roll h.r h.g).valid i ψ]
    refine (z.change ψ (ψ + a)).trans ?_
    rw [sub_add_cancel_left]; kgrow [e]
  mass i _ ψ := by
    have z : sliding_haze D 1 ((pair0 p V).m i) := fun t ht => pairMass (h.lamp t ht) i
    refine (z.change ψ (ψ + a)).trans ?_
    rw [sub_add_cancel_left]; kgrow []

theorem pace : (q).Pace D where
  toStandard := h.standard b
  lower := h.lo
  shift _ := h.near
  m_step {c} _ ψ a := by
    have z := (h.dm b c).change (ψ + a) ψ
    rwa [sub_sub_sub_cancel_right, add_sub_cancel_left] at z
  f_step {c} _ ψ a := by
    have z := (h.df b c).change (ψ + a) ψ
    rwa [sub_sub_sub_cancel_right, add_sub_cancel_left] at z
  rest_step {c} _ ψ a := by
    have z := (h.rest_slide b c).change (ψ + a) ψ
    rwa [add_sub_cancel_left] at z

end Rope

theorem rope (r : p.Reach) (g : Canvas V) : ∃ D, Rope p V D := by
  obtain ⟨D, h, e⟩ := ((canvas_slides g).and (eventually_ge_atTop 1)).exists
  exact ⟨_, r, g, .of_le zero_le_one e, h⟩

theorem standard (r : p.Reach) (g : Canvas V) (b) : (p.tentAs V b).Standard :=
  (rope r g).choose_spec.standard b

theorem pace (r : p.Reach) {W} (g : p.Cloth W) : (p.tent (p.light W)).Pace 1 := by
  apply Rope.pace
  refine ⟨r, g.light, .rfl, fun t ht => cloth_slides g t ?_⟩
  unfold Slide.Pays at *
  kgrow [size_one r, ht]

theorem tent_ok (r : p.Reach) (g : Canvas V) : p.TentOK V where
  std := standard r g _
  pace := ⟨_, (rope r g).choose_spec.pace _⟩
  total := total r g _
  F hi := by rw [Camp.F, Reel.tent_f V hi, mean_f r g]
  M hi := by rw [Camp.M, Reel.tent_m V hi, mean_m r g]
  pair_flat e := congrArg p.pair ((roll r g).flat e)
  m a _ := shift_m r g a _
  f a _ := shift_f r g a _
  u a _ := shift_u r g a _
  h _ _ _ := congrArg (_ + ·) (rest r g ..)
  rel _ _ _ := congrArg (_ + ·) (rest r g ..)

end

/-! ## Scenes -/

structure Trig (s : Spot P) : Prop where
  sin : Gem s 1 (fun _ => K.sin)
  cos : Gem s 1 (fun _ => K.cos)

theorem no_tilt (z : ∀ i t, s.tilt i t = 0) : Trig s where
  sin := ⟨fun _ => .sin, LiftsOn.id.snd.sin, fun ψ => by
    unfold Spot.view; simp_rw [z, add_zero]
    exact Streak.constK (by kgrow [K.abs_sin_le_one ψ])⟩
  cos := ⟨fun _ => .cos, LiftsOn.id.snd.cos, fun ψ => by
    unfold Spot.view; simp_rw [z, add_zero]
    exact Streak.constK (by kgrow [K.abs_cos_le_one ψ])⟩

section
variable {p : P → Reel} {V : P → K → K} (b : Bool)
local notation "T" => ensemble b
local notation "q(" x ")" => Reel.tentAs (p x) (V x) b

theorem shade (t : Trig s)
    (g : ∀ x, Canvas (V x))
    (h : Frame s p (fun x => (p x).roll (V x)))
    (m : ∀ i, Token s 1 (fun x => (p x).mass i)) : Shade s (fun x => q(x)) where
  std x := standard (h.reach x) (g x) b
  sin := t.sin
  cos := t.cos
  mean_eq _ _ _ _ := by rw [F (h.reach _) (g _), F (h.reach _) (g _), h.same]
  m_gem _ := (m _).half.mulR (Gem.one.add (h.shimmering _).fst)
  f_gem _ := by rw [F (h.reach _) (g _)]; exact (h.f _).toGem
  u _ := h.U _

variable (h : Lamp s p V)
include h

theorem logToken : Token s K.logSize (fun x => (p x).Λ) :=
  h.logCoin.toGem.mono (h.reach _).Λ_same.1.up

theorem scene (t : Trig s) : Scene s (fun x => q(x)) where
  toShade := shade b t h.canvas h.fieldRoll.toFrame (fun _ => (h.mass _).toGem)
  pair _ := {
    radius := .const _
    freq := fun i _ => (h.f i).lifts.restrict _
    mass := fun i _ => (pairMass h i).lifts.restrict _ }
  share_gem _ := (h.share _).toGem
  key l r := by
    dsimp only [Reel.tentAs]; split
    · exact Gem.constK (by kgrow [])
    exact (logToken h).sub (Gem.constK (by kgrow []))
  same a := by
    have k := h.k.val' a zero_mem_delta 0
    dsimp only [Reel.tentAs]
    kgrow [k]
  star_gem {c} _ := by
    rw [gap]
    exact h.σ.mulL ((gem_σ ((T).role c)).neg.mulL h.k.toGem)
  rest _ := h.σ.mulR (h.fieldRoll.mr _)
  bonus {c} _ :=
    let asym := (gem_σ ((T).role c)).neg.mulL h.j
    h.σ.mulL ((asym.mulL (logToken h)).half)
  m_dev {c} _ := by
    rw [show (T).mat c = 1 from rfl, mul_one]
    exact (h.change_m ((T).role c)).congr (fun _ _ => by rw [M (h.reach _) (h.canvas _)]; rfl)
  f_dev {c} _ := by
    rw [F (h.reach _) (h.canvas _), mul_comm]
    exact (h.change_f ((T).role c)).congr (fun _ _ => by rw [F (h.reach _) (h.canvas _)]; rfl)

end

theorem empty_lift [IsEmpty P] {S : Set P} {f : P → K} : LiftsOn f S :=
  (LiftsOn.const 0).congr (fun {x} => isEmptyElim x)

theorem joint {p : P → Reel} {V} (h : Canister p V) (b) :
    Camp.Joint (fun x => (p x).tentAs (V x) b) := by
  cases isEmpty_or_nonempty P
  · exact ⟨fun x => isEmptyElim x, fun _ => ⟨empty_lift, fun _ _ => empty_lift,
      fun _ _ => empty_lift⟩, fun _ => empty_lift, fun _ => empty_lift,
      fun _ _ => empty_lift, fun _ => empty_lift, fun _ => empty_lift, fun _ => empty_lift⟩
  · exact (scene b (h.lamp Classical.ofNonempty)
      (no_tilt (by rintro (_ | _) <;> intros <;> rfl))).joint

theorem zero_canvas : Canvas 0 := ⟨.zero, fun _ => rfl, fun _ => .zero⟩

variable {n : ℕ}

theorem sweep_const {p : Reel} (r : p.Reach) : Reel.Sweep n (fun _ => p) where
  reach _ _ := r
  ell _ _ := rfl
  ts _ _ := rfl
  j := Fog.constK (by kgrow [r.imbal, r.root_large])
  w := Fog.constK r.tube
  s := Fog.constK (sine_bound _).up
  c := Fog.constK (cosine_one r).up
  σ := Fog.constK (mass_unit r).1.up
  z := Fog.constK (low_z r)

theorem dual {p : Reel} {V : K → K → K} (r : p.Reach) (g : ∀ t ∈ delta, Canvas (V t))
    (f : ∀ ψ, Fog haze n 1 (fun t => V t ψ)) :
    Scene (arcSpot n KBound.rfl) (fun d => p.tent (V d.time)) ∧
      ∀ {e}, p.k⁻¹ ≲ₖ[haze] e → ∀ he : e ≲ₖ[haze] 1,
        Shade (arcSpot n he) (fun d => p.tent (if d.bit then V d.time else 0)) := by
  have h : Walk n (fun _ => p) V := ⟨sweep_const r, g, f⟩
  refine ⟨scene _ (h.lamp _) (no_tilt fun _ _ => rfl), fun {e} le he => ?_⟩
  let v (d : Dial) := if d.bit then V d.time else 0
  have cv d : Canvas (v d) := by
    unfold v; split
    · exact g _ d.mem
    · exact zero_canvas
  have eq d : p.roll (v d) = duoX (fun _ => p) V d.bit d.time := by
    unfold v
    cases d.bit
    · exact (roll r zero_canvas).flat (fun _ _ => rfl)
    · rfl
  have a := h.lamp he
  refine shade _ (no_tilt fun _ _ => rfl) cv
    ⟨a.toFilm, fun _ => (roll r (cv _)).valid, ?_⟩ (fun _ => (a.mass _).toGem)
  rw [funext eq]
  refine fun i => ?_
  have z := h.duo.shimmering i
  exact ⟨z.per, z.lifts, fun ψ => ⟨(z.streak ψ).fog, (z.streak ψ).diff.mono (le.mul .rfl)⟩⟩

/-! ## Pictures

Two types. An angular picture zooms in by an angular tilt, a parameter
picture tracks data along a path (at a slowed speed). In each case we
first get a haze scene; then just relax to the weaker thin-budget
estimates required by the cell inversion.
-/

def shutter (m : Meter) (θ : K → K) : Spot Dial where
  b := haze
  hb := le_rfl
  n := 0
  cost := mon (m.H / 2)
  small := by kgrow [half_pos (m.H_pos)]
  see i t := ⟨(i, t)⟩
  tilt i t := if i then θ t else 0

section
variable {m : Meter} {θ : K → K} {e : K} (lo : mon (m.H / 2) ≲ₖ[thin] e)
    (hi : e ≲ₖ[thin] 1)
local notation "S" => shutter m θ
local notation "Q" => Camp.screen θ hi

theorem view {A : Type} (m' : Meter) (θ' : K → K) (f : Dial → K → A) :
    (Camp.screen θ' hi).view f = (shutter m' θ').view f :=
  let raw ψ i t := f ⟨(i, t)⟩ (ψ + (if i = true then θ' t else 0))
  Eq.trans (b := raw) rfl rfl

theorem weaken_gem {M} {f : Dial → K → K} (h : Gem S M f)
    (l : mon (m.H / 2) ≲ₖ[thin] e) : Gem Q M f :=
  ⟨h.per, h.lifts, fun ψ => by
    rw [view hi m]
    exact ⟨fun _ => (h.fog ψ _).up haze_le_thin,
      ((h.streak ψ).diff.up haze_le_thin).mono (l.mul .rfl)⟩⟩

theorem weaken_tr {k M u} (h : Track S 0 k M u) : Track Q 0 k M u where
  band := h.band
  bound ht := (h.bound ht).mono haze_le_thin
  arc := h.arc
  fine r := (r rfl).elim

-- Factor through the raw function to avoid trying definitional equality
-- of the two budgets (similarly above for `view`).

theorem see (m' : Meter) (θ' : K → K) :
    (Camp.screen θ' hi).see = (shutter m' θ').see :=
  Eq.trans (b := fun i t => ⟨(i, t)⟩) rfl rfl

theorem eye (m' : Meter) (θ' : K → K) :
    (Camp.screen θ' hi).eye = (shutter m' θ').eye := by
  unfold Spot.eye; rw [see hi m']

include lo

theorem weaken_orb {M u} (h : Orb S 0 M u) : Orb Q 0 M u :=
  ⟨h.per, h.clear, fun ψ => by
    rw [view hi m]
    exact ⟨fun _ => weaken_tr hi ((h.curl ψ).tr _),
      (weaken_tr hi (h.curl ψ).diff).mono (lo.mul .rfl)⟩⟩

theorem weaken {T : Troupe} {p : Dial → Camp T} (h : Scene S p) : Scene Q p where
  std := h.std
  sin := weaken_gem hi h.sin lo
  cos := weaken_gem hi h.cos lo
  mean_eq a := by rw [eye hi m, see hi m]; exact h.mean_eq a
  m_gem a := weaken_gem hi (h.m_gem a) lo
  f_gem a := by rw [eye hi m]; exact weaken_gem hi (h.f_gem a) lo
  u a := weaken_orb lo hi (h.u a)
  pair := h.pair
  share_gem l := weaken_gem hi (h.share_gem l) lo
  key l r := weaken_gem hi (h.key l r) lo
  same b := by rw [eye hi m, see hi m]; exact (h.same b).mono haze_le_thin
  star_gem a := by rw [eye hi m]; exact weaken_gem hi (h.star_gem a) lo
  rest a := weaken_gem hi (h.rest a) lo
  bonus a := weaken_gem hi (h.bonus a) lo
  m_dev a := by rw [eye hi m]; exact weaken_gem hi (h.m_dev a) lo
  f_dev a := by rw [eye hi m]; exact weaken_gem hi (h.f_dev a) lo

end

structure Angular (p : Reel) (θ : K → K) : Prop where
  arc : Arc θ
  tilt (t) : t ∈ delta → High Reel.mar (θ t)

namespace Angular
variable {p : Reel} {θ : K → K} (a : Angular p θ)
include a

theorem cheap {t} (ht : t ∈ delta) : θ t ≲ₖ[haze] mon (p.meter.H / 2) := by
  have e : p.meter.H / 2 ≤ Reel.mar := by
    unfold Meter.H Meter.a Reel.mar; split <;> price []
  kgrow [(a.tilt _ ht).mono e]

theorem free (ψ) (t) (ht : t ∈ delta) : Price 0 (ψ + θ t - (ψ + θ 0)) := by
  rw [add_sub_add_left_eq_sub]
  exact ((a.tilt _ ht).sub (a.tilt _ zero_mem_delta)).price.mono (by unfold Reel.mar; price [])

local notation "S" => shutter (Reel.meter p) θ

theorem gem {f : K → K} (P : PeriodicAngle f) (l : Lifts f)
    (b : ∀ x, f x ≲ₖ[haze] 1) (d : ∀ x y, f x - f y ≲ₖ[haze] x - y)
    (h : ∀ ψ, Arc (fun t => f (ψ + θ t))) : Gem S 1 (fun _ => f) where
  per _ := P
  lifts := LiftsOn.id.snd.post l
  streak ψ := by
    constructor
    · rintro (_ | _)
      · exact Fog.constK (b (ψ + 0))
      exact fog0 (h ψ) (fun _ _ => by rw [Cart.size_k]; exact (b _).abs)
    · rw [mul_one]
      refine fog0 ((h ψ).sub (.const (f (ψ + 0)))) (fun t ht => ?_)
      change Cart.size (f (ψ + θ t) - f (ψ + 0)) ≲ₖ[haze] _
      rw [add_zero, Cart.size_k]
      exact ((d _ _).trans (by rw [add_sub_cancel_left]; exact a.cheap ht)).abs

theorem trig : Trig S where
  sin := a.gem .sin (.sin .id)
    (fun x => by kgrow [K.abs_sin_le_one x])
    (fun x y => .of_abs_le (K.abs_sin_sub_sin_le x y))
    (fun ψ => ((Arc.const ψ).add a.arc).sin (a.free ψ))
  cos := a.gem .cos (.cos .id)
    (fun x => by kgrow [K.abs_cos_le_one x])
    (fun x y => .of_abs_le (K.abs_cos_sub_cos_le x y))
    (fun ψ => ((Arc.const ψ).add a.arc).cos (a.free ψ))

theorem picture (r : p.Reach) {W} (g : p.Cloth W) :
    Camp.Picture (fun _ => p.tent (p.light W)) p.meter θ := by
  intro _ lo hi
  refine weaken lo hi (scene _ (lamp_const r rfl (fun _ => g.light) ?_) a.trig)
  refine a.gem g.light.ribbon.periodic g.light.ribbon.lifts g.light.size
    (fun x y => by kgrow [g.lip x y, size_one r]) (fun ψ => ?_)
  exact (g.light.ribbon.hol ψ).arc ((Arc.const ψ).add a.arc)
    (fun t ht => by
      rw [mem_disc, add_sub_cancel_left]
      exact (a.tilt _ ht).mono (by unfold Reel.mar; price []))

end Angular

/-- Linear scaling to the parameter. We allow arbitrary pre-scaling
at price zero due to the derivative tests for the continuing solution. -/
structure Ramp (m : Meter) where
  fn : K → K
  zero : fn 0 = 0
  cheap : Fog haze 0 (mon (m.H / 2)) fn

def scale (m : Meter) {c : K} (hc : Price 0 c) : Ramp m where
  fn t := mon m.H * (c * t)
  zero := by rw [mul_zero, mul_zero]
  cheap := by
    simp only [← mul_assoc]
    exact (Fog.constK (by kgrow [hc, m.H_pos])).mul_right Fog.id

namespace Ramp
variable {m : Meter} (a : Ramp m)

theorem unit : Fog haze 0 1 a.fn := a.cheap.mono (by kgrow [m.H_pos])
theorem small {t} (ht : t ∈ delta) : a.fn t ∈ delta := by
  rw [mem_delta]; kgrow [a.cheap.val ht, m.H_pos]

local notation "S" => shutter m 0
abbrev read (d) := a.fn (Camp.screenTime d)

theorem eye : a.read (S).eye = 0 := a.zero

theorem mem (d) : a.read d ∈ delta := by
  unfold read Camp.screenTime
  apply small
  split
  · exact d.mem
  · exact zero_mem_delta

theorem see (i) {t} (ht : t ∈ delta) :
    a.read ((S).see i t) = if i then a.fn t else 0 := by
  cases i
  · exact a.zero
  · exact congrArg a.fn (ite_eq_left ht)

variable {M : K} {f : K → K}

theorem streak (h : Fog haze 0 M f) :
    Streak S M (fun i t => f (a.read ((S).see i t))) := by
  have y : Fog thin 0 ((S).cost * M) (fun t => f (a.fn t) - f 0) := by
    have d := ((h.thin_all 1).dd zero_mem_delta).comp (a.unit.thin_all 0) (fun _ => a.small)
    exact ((a.cheap.thin_all 0).mul d).congr (fun t _ => by
      simpa only [smul_eq_mul, sub_zero] using smul_ddZ f 0 (a.fn t))
  have z : Streak S M (fun i t => f (if i then a.fn t else 0)) := by
    constructor
    · rintro (_ | _)
      · exact .constK h.zero_val
      exact h.comp a.unit (fun _ => a.small)
    · exact y.of_zero zero_mem_delta (by rw [a.zero, sub_self])
  exact z.congr (fun _ _ ht => by rw [a.see _ ht])

theorem token (h : Fog haze 0 M f) : Token S M (fun d => f (a.read d)) :=
  Gem.token (ice _) (a.streak h)

variable {p : K → Reel} {V : K → K → K} (h : Walk 0 p V)
include h

theorem lamp : Lamp S (fun d => p (a.read d)) (fun d => V (a.read d)) := by
  have r := h.reach 0 zero_mem_delta
  exact {
    hazy := rfl
    reach := fun d => h.reach _ (a.mem d)
    freq := fun _ => ice _
    same := fun _ _ => by
      rw [a.eye]; funext i; simp only [Reel.freq, Reel.ghost, h.ts _ (a.mem _)]
    z := a.token h.z
    j := a.token (h.j.mono (by kgrow [r.root_large]))
    canvas := fun d => h.canvas _ (a.mem d)
    field := ⟨fun d => (h.canvas _ (a.mem d)).ribbon.periodic,
      over_ice (fun d => (h.canvas _ (a.mem d)).ribbon.lifts),
      fun ψ => (a.streak (h.field (ψ + 0))).congr (by rintro (_ | _) _ _ <;> rfl)⟩
    k := by
      rw [a.eye]
      refine ⟨a.token (sweep_k h.toSweep), fun d _ => (h.reach _ (a.mem d)).k_ne, ?_⟩
      intro i _
      dsimp only; rw [a.see _ zero_mem_delta, a.zero, ite_self]
    corr := a.token (((h.j.pow 2).mul (sweep_Λ h.toSweep)).mono
      (by kgrow [K.sq_sqrt r.Λ_pos.le]))
    lifts := ice _
    ell := fun _ _ => by rw [a.eye]; exact h.ell _ (a.mem _)
    σ := a.token h.σ
    sine := by rw [a.eye]; exact a.token h.s
    c := a.token h.c
    w := by rw [a.eye]; exact a.token h.w }

theorem picture (b) :
    Camp.Picture (fun t => (p (a.fn t)).tentAs (V (a.fn t)) b) m 0 :=
  fun lo hi => weaken lo hi (scene b (a.lamp h) (no_tilt (by rintro (_ | _) <;> intros <;> rfl)))

end Ramp

end

/-! ## Ordinary geometry -/

theorem abs_σ (i : Species) : |i.σ| = 1 := by
  unfold Species.σ; split <;> simp

theorem σ_eq (i j : Species) : i.σ = j.σ ↔ i.side = j.side := by
  unfold Species.σ; cases i.side <;> cases j.side <;> norm_num

theorem σ_opp (i j : Species) : i.σ = -j.σ ↔ j.side ≠ i.side := by
  unfold Species.σ; cases i.side <;> cases j.side <;> norm_num

/-- Canvas induced by light from a given field. We also have the
seat data here; eventually we will assume cloth hypotheses. -/
structure Rig where
  p : Reel
  W : KS2 → K
  frm : KS3
  χ : Word
  r : p.Reach
  g : Canvas (p.light W)

namespace Rig
variable (d : Rig)
abbrev V := d.p.light d.W
abbrev s := d.p.seat d.W d.frm d.χ
abbrev T := d.p.troupe
abbrev q := d.p.tent d.V
abbrev bowl := Camp.front d.s
abbrev x := d.p.roll d.V
abbrev strip := d.p.strip d.x

variable {i j : Species} {c k : Clr}

theorem ok : d.p.TentOK d.V := tent_ok d.r d.g

theorem std : d.q.Standard := d.ok.std

theorem flag_col (hi : d.p.used i) : d.s.flag (col i) = i.σ := Reel.wire_col hi _ _

theorem β_col (hi : d.p.used i) : d.s.β (col i) = i.σ := Reel.wire_col hi _ _

theorem active_iff (c) : d.s.Active c ↔ d.p.Active c := by
  change d.s.flag c ≠ 0 ↔ _
  constructor
  · exact fun h => by_contra fun e => h (wire_off e _ _)
  · rintro ⟨i, hi, rfl⟩; rw [d.flag_col hi]; kgrow [σ_sum i]

theorem play (c) : d.s.Active c ↔ d.T.Play c :=
  (d.active_iff c).trans (d.p.play_active c).symm

theorem used (h : d.T.Play c) : ∃ i, d.p.used i ∧ col i = c := (d.p.play_active c).mp h

theorem flag (h : d.T.Play c) : d.s.flag c = (d.T.role c).σ := by
  obtain ⟨_, e, rfl⟩ := d.used h; rw [d.flag_col e, Reel.role_col e]

theorem abs_flag (h : d.T.Play c) : |d.s.flag c| = 1 := by rw [d.flag h, abs_σ]

theorem β (h : d.T.Play c) : d.s.β c = (d.T.role c).σ := by
  obtain ⟨_, e, rfl⟩ := d.used h; rw [d.β_col e, Reel.role_col e]

theorem pin (c) : d.s.Pin c ↔ d.T.Pin c := by
  have v : (d.T.pin ()).val = 1 :=
    Nat.mod_eq_of_lt (show 1 < Loom.nclr from lt_of_lt_of_le (by decide) Loom.nclr_ge)
  constructor
  · rintro ⟨h, e⟩
    rw [d.abs_flag ((d.play _).mp h)] at e
    exact ⟨(), Fin.ext (v.trans (by exact_mod_cast e))⟩
  · rintro ⟨⟨⟩, rfl⟩
    have g := (d.T.pinned ()).live.play
    exact ⟨(d.play _).mpr g, by rw [v, d.abs_flag g, Nat.cast_one]⟩

theorem opp (h : d.T.Play c) (g : d.T.Play k) :
    (d.bowl c).Opp (d.bowl k) ↔ (d.T.role k).side ≠ (d.T.role c).side := by
  change (_ ∧ d.s.β c = -d.s.β k) ↔ _
  rw [d.β h, d.β g, σ_opp]; exact and_iff_right rfl

section
variable (h : d.T.Play c) (g : d.T.Play k)
include h g

theorem same (e : ¬(d.bowl c).Opp (d.bowl k)) :
    (d.T.role k).σ = (d.T.role c).σ := by
  rw [σ_eq]; exact not_not.mp ((d.opp h g).not.mp e)

theorem span (e : ¬(d.bowl c).Opp (d.bowl k)) :
    (d.bowl c).span (d.bowl k) = 2 := by
  change K.sqrt ((d.s.β c + d.s.β k) ^ 2 + ((0 : K) - 0) ^ 2) = 2
  rw [d.β h, d.β g, d.same h g e, ← two_mul, mul_pow, σ_sum, mul_one,
      sub_self, zero_pow (by decide), add_zero]
  exact K.sqrt_sq (by norm_num)

theorem phase (e : ¬(d.bowl c).Opp (d.bowl k)) :
    KC.phase 0 = KC.phase ((d.bowl c).root (d.bowl k)) := by
  let t := (d.bowl c).root (d.bowl k)
  obtain ⟨_, a, b⟩ := CLogTheory.root_spec (d.bowl c) (d.bowl k)
  change _ = d.s.β c + d.s.β k at a
  change _ = (0 : K) - 0 at b
  rw [d.span h g e] at a b
  rw [d.β h, d.β g, d.same h g e] at a
  have hc : K.cos (t / 2) = (d.T.role c).σ := by unfold t; linear_combination a / 2
  have hs : K.sin (t / 2) = 0 := by unfold t; linear_combination b / 2
  change _ = KC.phase t
  rw [← add_halves t]
  apply KC.ext
  · simp [-add_halves, K.cos_add, hc, hs, ← sq, σ_sum]
  · simp [-add_halves, K.sin_add, hs]

theorem key : d.q.key (d.T.line c) (d.T.line k) =
    flatMean d.p.ell (d.bowl c) (d.bowl k) - 1 / 2 := by
  change (if (d.T.role c).side = (d.T.role k).side then -(3 / 2) else d.p.Λ - 1) = _
  by_cases e : (d.bowl c).Opp (d.bowl k)
  · rw [flatMean, ite_eq_left e, ite_eq_right (Ne.symm ((d.opp h g).mp e)), Reel.Λ]; ring
  · rw [flatMean, ite_eq_right e, ite_eq_left ((σ_eq _ _).mp (d.same h g e).symm),
      d.span h g e, show (d.bowl k).τ = (d.bowl c).τ from rfl]; ring

end

theorem layout : d.q.Layout d.s where
  std := d.std
  play := d.play
  pin := d.pin
  chamber h g := by rw [d.abs_flag h, d.abs_flag g]; exact iff_of_true rfl rfl
  line h g := by
    rw [d.flag h, d.flag g, σ_eq]
    exact ⟨fun e => Prod.ext rfl e, congrArg Prod.snd⟩
  time _ _ _ := rfl
  beta h := by rw [d.β h, d.T.σ_role]; exact (mul_one _).symm
  sign h := by
    obtain ⟨_, e, rfl⟩ := d.used h; rw [Reel.role_col e]
    exact Reel.wire_col e _ _
  m h j := by obtain ⟨_, e, rfl⟩ := d.used h; rw [Reel.tent_m _ e]; exact base_m e j
  f h j := by obtain ⟨_, e, rfl⟩ := d.used h; rw [Reel.tent_f _ e]; exact base_f e j
  u h j := by obtain ⟨_, e, rfl⟩ := d.used h; rw [Reel.tent_u _ e]; exact base_u e j
  opp {c k} h g := by
    rw [d.opp h g, Troupe.opp]
    simp only [Troupe.line, Prod.mk.injEq, and_iff_right (show d.T.room k = d.T.room c from rfl)]
    cases (d.T.role k).side <;> cases (d.T.role c).side <;> simp
  key := d.key
  phase h g _ := d.phase h g

/-! ## Rates

Among the classical terms, the large logarithm only multiplies
the mass on the opposite ruling (the `1−cos` convolution sees
only the mean). The trap invoice takes one opposite-ruling sum with
the two helicities, matching the definition of `Reel.core`.
-/

theorem valid : d.x.Valid := (roll d.r d.g).valid

theorem mean_strip (j) : integralZ circleZ (d.strip j) = d.p.piece j := by
  have z : (integralZ circleZ (fun ψ => (d.x j ψ).1),
      integralZ circleZ (fun ψ => (d.x j ψ).2)) = (0, 0) := by
    rw [← integralZ_pair]; exact d.valid.mean _
  unfold strip Reel.strip
  rw [integralZ_const_mul, integralZ_add, (Prod.mk.inj z).1, mean_const, add_zero, mul_one]

theorem twice (hj : activeOrd j) (ψ) :
    2 * d.q.m (col j) ψ = d.p.σ * d.strip j ψ := by
  rw [Reel.tent_m _ (used_active hj), m0, mass_piece hj, strip, Reel.strip, x]
  ring

theorem classic (hi : d.p.used i) (hj : activeOrd j) (ψ) :
    ∑ l, d.q.classic (d.T.line (col i)) (d.T.line (col j)) (d.q.mm (col j) l) ψ =
    d.p.σ *
      (((if j.side ≠ i.side then hitLog 0 (d.strip j) ψ else 0)
        + d.p.Λ * (if j.side ≠ i.side then d.p.piece j else 0)) -
        d.p.piece j - thruDelay (d.strip j) ψ) := by
  have g := Reel.play_col hi
  have uj : d.p.used j := used_active hj
  have h := Reel.play_col uj
  have s := d.valid.mass j
  have p : PeriodicAngle (d.strip j) := (.mul (.const _) (.add (.const _) s.periodic))
  have l : Lifts (d.strip j) := (.mul (.const _) (.add (.const _) s.lifts))
  have e x : d.strip j (x + K.pi) = d.strip j x := by
    unfold strip Reel.strip
    rw [show (d.x j (x + K.pi)).1 = _ from s.half x]
  have z : d.q.mm (col j) 0 + d.q.mm (col j) 1 = d.p.σ • d.strip j :=
    funext (fun t => (two_mul _).symm.trans (d.twice hj t))
  rw [Fin.sum_univ_two, ← Pi.add_apply, ← Camp.classic_add, z, Camp.classic_smul,
    Pi.smul_apply, smul_eq_mul,
    ← d.q.classic_eq _ _ (d.layout.opp g h) (d.layout.key g h)
      (d.layout.phase g h) p l e (by intro f; cases f)]
  apply congrArg (d.p.σ * ·)
  have o := d.opp g h
  rw [Reel.role_col hi, Reel.role_col uj] at o
  rw [classicalPart, flatDelay, hit_even p l e, d.mean_strip]
  by_cases k : (d.bowl (col i)).Opp (d.bowl (col j))
  · rw [ite_eq_left k, ite_eq_left (o.mp k), ite_eq_left (o.mp k), Reel.Λ,
      smul_eq_mul, show d.s.ell = d.p.ell from rfl]; ring
  · rw [ite_eq_right k, ite_eq_right (o.not.mp k), ite_eq_right (o.not.mp k),
      hitLog_congr (d.phase g h k) p, d.span g h k, div_self two_ne_zero, K.log_one, zero_smul]
    ring

def other (i : Species) := (1 - i.σ * d.p.j) / 2

theorem opposite (i : Species) :
    (∑ j ∈ active false, if j.side ≠ i.side then d.p.piece j else 0) = d.other i := by
  calc
    _ = ∑ j ∈ active false, (d.p.piece j - i.σ * (j.σ * d.p.piece j)) / 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold Species.σ
      cases i.side <;> cases j.side <;> simp
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, piece, piece_signed]
      rfl

theorem chorus (hi : d.p.used i) (ψ) :
    d.q.chorus d.T.live d.q.mm (d.T.line (col i)) ψ =
      d.p.σ * (((∑ j ∈ Reel.acrossFrom i, hitLog 0 (d.strip j) ψ)
        + d.p.Λ * d.other i) - 1 - ∑ j ∈ active false, thruDelay (d.strip j) ψ) := by
  rw [Camp.chorus, sum_live, Finset.sum_congr rfl (fun _ hj => d.classic hi hj ψ),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, d.opposite, piece, Reel.acrossFrom, Finset.sum_filter]

theorem width (hi : d.p.used i) :
    d.q.width (col i) = (d.p.pair d.x).width i :=
  d.std.width_cast () ((d.p.player _).mpr hi)

theorem u (hi : d.p.used i) :
    d.q.u (col i) = d.p.U d.x i := Reel.tent_u _ hi

theorem expect (hi : d.p.used i) (D ψ) :
    d.q.expect D (col i) ψ = d.p.σ * d.p.core d.x i ψ (d.p.U d.x) (d.p.U d.x) D := by
  have line : d.p.troupe.line (col i) = (d.p.troupe.any, i.side) := Reel.line_col hi
  rw [Camp.expect, Camp.wall, Camp.onSlot, Troupe.massOp, line, d.T.sum_opp,
    kip2_sum_right, KC.re_sum, Reel.core, Finset.mul_sum, d.T.sign_eq]
  refine Finset.sum_congr rfl fun j e => ?_
  have hj := (Finset.mem_filter.mp e).1
  have uj : d.p.used j := used_active hj
  have a := Reel.play_col hi
  have b := d.p.live_col hj
  have w := d.std.band a ψ
  have v := d.std.clear b.play
  rw [kip2_sum_right, KC.re_sum, Fin.sum_univ_two]
  let entry := hear D i.σ (d.q.width (col i) ψ) (d.q.width (col j))
    (d.q.m (col j)) (d.q.u (col j)) (d.q.u (col j)) ψ (d.q.u (col i) ψ) (d.q.u (col i) ψ)
  change entry + entry = _
  unfold entry
  rw [← two_mul, (d.std.pairing le_rfl a b ψ).hear_mean
      (d.std.m_slow b.play).lifts v v w w.lifts, d.width hi, d.width uj, d.u hi, d.u uj,
    ← integralZ_const_mul, ← integralZ_const_mul]
  congr 1; funext t
  rw [← mul_assoc, mul_left_comm 2, d.twice hj, mul_left_comm _ d.p.σ, mul_assoc d.p.σ]

abbrev fine (i : Species) (ψ) := d.V ψ + d.p.finite d.x i ψ

theorem light (ψ) : d.s.rimLight ψ = d.p.σ * d.V ψ :=
  (mul_div_cancel₀ _ (mass_pos d.r).ne').symm

theorem income (hi : d.p.used i) (l ψ) : d.q.income d.s (col i) l ψ =
    d.p.σ * (d.fine i ψ + d.p.Λ * d.other i) := by
  rw [Camp.income, d.light, d.chorus hi, Camp.cost, d.expect hi, fine, Reel.finite]
  unfold strip; ring

theorem bump (hi : d.p.used i) (ψ) :
    d.q.bump (col i) ψ = d.p.σ * d.p.d d.x i ψ := by
  rw [Camp.bump, d.expect hi, Reel.d, mul_div_assoc]

theorem level_eq : d.s.base.b = d.p.σ * (d.p.Λ / 2 + d.p.offset d.V d.x) := rfl

theorem w : d.s.w 2 = d.p.σ * d.p.w * d.p.c := rfl

theorem gain (hi : d.p.used i) (ψ) :
    d.q.gain d.s (col i) ψ = d.p.σ * h0 d.p d.V i ψ := by
  rw [Camp.gain, d.income hi, d.level_eq, d.β_col hi, d.w,
      fine, other, h0, Reel.h, Reel.k, x]
  ring

theorem speed (h : d.T.Play c) (ψ) : d.q.gain d.s c ψ = d.q.h c ψ := by
  obtain ⟨i, hi, rfl⟩ := d.used h
  rw [d.gain hi, h0, Reel.h, mul_add, Camp.h]
  dsimp only [q, Reel.tent, Reel.tentAs]
  rw [Reel.role_col hi]; rfl

theorem relative (h : d.T.Play c) (ψ) :
    d.q.income d.s c 0 ψ - d.s.base.b = d.q.relative c ψ := by
  obtain ⟨i, hi, rfl⟩ := d.used h
  rw [d.income hi, d.level_eq, Camp.relative, fine, other]
  dsimp only [q, Reel.tent, Reel.tentAs, minorRate, x]
  rw [Reel.role_col hi]; ring

theorem nu (h : d.T.Play c) (ψ) :
    d.s.base.nu c = d.q.f c ψ * d.q.gain d.s c ψ := by
  obtain ⟨i, hi, rfl⟩ := d.used h
  rw [d.gain hi, Reel.tent_f _ hi, mul_comm, (Principal.stationary d.r d.g i).1]
  exact base_nu hi

theorem beat (h : d.T.Play c) (ψ) : d.q.beat d.s c ψ = d.q.beat d.s c 0 := by
  obtain ⟨i, hi, rfl⟩ := d.used h
  obtain ⟨b, e⟩ := (Principal.stationary d.r d.g i).2
  have eq t : d.q.beat d.s (col i) t = d.p.σ * b := by
    rw [Camp.beat, d.gain hi, d.bump hi, Reel.tent_m _ hi, Reel.tent_f _ hi,
      ← mul_add, mul_left_comm _ d.p.σ]
    exact congrArg _ (e _)
  rw [eq, eq]

theorem still : d.s.jCore false 0 d.s.base = 0 ∧
    ∀ {i}, d.s.Active i → ∀ j ψ, d.s.transverseForce 0 d.s.base i j ψ = 0 :=
  Stagecraft.stationary d.layout (by intro e; cases e) rfl rfl d.nu d.beat

/-- Total normalized fine income. -/
abbrev cover (i : Species) := ∫ᶻ ψ, d.strip i ψ * d.fine i ψ ∂circleZ

theorem voices (hi : activeOrd i) :
    (∑ l, ∫ᶻ ψ, d.q.mm (col i) l ψ * d.q.income d.s (col i) l ψ ∂circleZ) =
      d.p.σ ^ 2 * (d.cover i + d.p.Λ * ((d.p.piece i - d.p.j * (i.σ * d.p.piece i)) / 2)) := by
  simp_rw [d.income (used_active hi)]
  unfold Camp.mm
  rw [Fin.sum_univ_two, ← two_mul, ← integralZ_const_mul]
  have e ψ :
      2 * (d.q.m (col i) ψ * (d.p.σ * (d.fine i ψ + d.p.Λ * d.other i))) =
      d.p.σ ^ 2 * (d.strip i ψ * d.fine i ψ + d.p.Λ * d.other i * d.strip i ψ) := by
    rw [← mul_assoc, d.twice hi]; ring
  simp_rw [e]
  rw [integralZ_const_mul, integralZ_add, integralZ_const_mul (c := d.p.Λ * _),
      d.mean_strip, cover, other]
  ring

theorem voices_sum :
    audience d.T.live d.q.mm (d.q.income d.s) =
      d.p.σ ^ 2 * (d.p.Λ / 2 + d.p.offset d.V d.x - 1 / 2) := by
  rw [audience, crowd, sum_live, Finset.sum_congr rfl (fun _ h => d.voices h),
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_sub_distrib, ← Finset.mul_sum, piece, piece_signed, Reel.offset]
  unfold cover strip fine
  ring

theorem level : d.s.base.b = d.q.total / 2 +
    audience d.T.live d.q.mm (d.q.income d.s) / d.q.total := by
  rw [d.level_eq, d.voices_sum, d.ok.total, sq, mul_assoc,
      mul_div_cancel_left₀ _ (mass_pos d.r).ne']
  ring

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft.Ringmaster
