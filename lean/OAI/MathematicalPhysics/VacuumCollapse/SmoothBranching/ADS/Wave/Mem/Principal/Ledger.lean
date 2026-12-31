module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Symmetry

/-!
# Ledger for carrier estimates

We will be eliminating the transverse and pin equations at fixed
mass and frequency. Here we give estimates, including the ones for
the resonant-looking terms in the primary problem.

We work at spots. For pristine bands we can use the finer budgets
and don't lose any fees; e.g. with the logarithmic-loss budget the
bounds in the ledger really distinguish powers of the logarithm.
Even for rough bands we retain this ledger in the formulas (though
in the thin-budget comparisons the logarithmic bounds have no
effect). The fee unit is specified in `Fare`. In particular we'll
keep even the rough estimates for the *live* solver free of fees:
this will use scalar bounds on the rough source through the trap,
not a bound for the whole wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open scoped ZoomCalc.KGrow
open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [Tied] [ModeTheory] [LinChangeTheory] [FourierTheory]

variable {T : Troupe} {U : Tray T}
variable {P R : Type} [Reps P R] {s : Spot P} {p : P → Camp T}
variable {q : Timbre} {A B E : K}

/-- Admissible transverse bands. -/
structure RangeOK (s : Spot P) (q : Timbre) : Prop where
  band (i) : Bandwidth (q i)
  fine (i) : s.b ≠ thin → q i = 0

namespace RangeOK

theorem zero : RangeOK s 0 := ⟨fun _ => ⟨le_rfl,zero_le_one⟩,fun _ _ => rfl⟩

theorem one (e : s.b = thin) : RangeOK s 1 :=
  ⟨fun _ => ⟨zero_le_one,le_rfl⟩,fun _ h => (h e).elim⟩

theorem lo (r : RangeOK s q) (i) : 0 ≤ q i := (r.band i).1
theorem hi (r : RangeOK s q) : q ≤ 1 := fun i => (r.band i).2

end RangeOK

abbrev Access (s : Spot P) (p : P → Camp T) (q : Timbre) (E : K) (i : Clr) :=
  ∀ j, T.Live j →
    Gate s (q false) (q (tag i)) E (fun x => (p x).width i) (fun x => (p x).width j)

/-- The gate condition is needed only for passing to the satellite. -/
structure Fare (U : Tray T) (s : Spot P) (p : P → Camp T)
    (q : Timbre) (E : K) : Prop extends RangeOK s q where
  unit : 1 ≲ₖ[s.b] E
  sat : U.has 0 → Access s p q E 0

/-- Some coarser bounds use more slack in weights; we also state
forward estimates under this condition. -/
structure Market (U : Tray T) (s : Spot P) (p : P → Camp T)
    (q : Timbre) (E : K) : Prop extends Fare U s p q E where
  low : 1 ≲ₖ[s.b] T.low
  get {i} : U.has i → Access s p q E i
  freq {i} : U.has i → (p s.eye).F i ≲ₖ[s.b] E^4

theorem Fare.zero (a : Shade s p) : Fare U s p 0 1 :=
  ⟨.zero,.rfl,fun h _ => a.gate (U.play h)⟩

theorem RangeOK.castOnly (h : RangeOK s q) : Fare T.castOnly s p q 1 :=
  ⟨h,.rfl,fun (z : T.Live 0) => (z.ne rfl).elim⟩

section
variable {i : Clr}

theorem Troupe.mat_both (T : Troupe) (i) :
    T.low ≲ₖ T.mat i ∧ T.low ≲ₖ T.pit i := by kgrow [T.ledger i]

theorem Market.live (a : Shade s p) (ord : T.primary = false) :
    Market T.castOnly s p 0 1 :=
  ⟨.zero a,by rw [(T.ord ord 0).2.2],fun hi _ => a.gate hi.play,fun hi => by
    rw [one_pow]; exact (a.eye.F_live hi).1.mono s.hb⟩

theorem Market.mat (g : Market U s p q E) (i) : 1 ≲ₖ[s.b] T.mat i :=
  g.low.trans (T.mat_both i).1.up

theorem Market.pit (g : Market U s p q E) (i) : 1 ≲ₖ[s.b] T.pit i :=
  g.low.trans (T.mat_both i).2.up

end

/-- Simple common currency for estimates with a distinct rate on
mass and frequency and a third on detuning/energy. This includes
`Flash` if the rates coincide and the bands are uniform.
Like `Flash`, we measure just the slots in the tray. -/
structure Money (U : Tray T) (s : Spot P) (q : Timbre) (A B C : K)
    (z : P → Vars) : Prop where
  m {i} : U.has i → ∀ j, Gem s B (fun x => (z x).m i j)
  f {i} : U.has i → ∀ j, Gem s B (fun x => (z x).f i j)
  u {i} : U.has i → ∀ j, Orb s (q (tag i)) A (fun x => (z x).u i j)
  nu {i} : U.has i → Token s C (fun x => (z x).nu i)
  geo {i} : T.Pin i → ∀ k, Token s A (fun x => (z x).geo i k)
  b : Token s A (fun x => (z x).b)

/-- Basic currency in the forcing slot for the linear inversion. -/
abbrev Apron (U : Tray T) (s : Spot P) (q : Timbre) (A : K) :=
  Money U s q (A*T.low) (A*T.low) (tax A)

/-! ### Finer ledger -/

/-- Critical resonant term from the classical delay. -/
def Troupe.critical (T : Troupe) (X : Chorus) (i : Clr) (ψ : K) :=
  if T.Major i then
    ∑ k ∈ T.major, ∑ j, T.buzz (T.line i) (T.line k) (X k j) ψ
  else 0

/-- Scale of mass and frequency trial increments in the Schur
reduction. These measurements are relatively coarse: solutions are
at least one more factor of ε smaller if energy is fixed. -/
structure Staff (U : Tray T) (s : Spot P) (p : P → Camp T)
    (A : K) (X Y : P → Chorus) : Prop where
  m {i} : U.has i → ∀ j, Gem s (A*T.mat i*(p s.eye).F i^2) (fun x => X x i j)
  f {i} : U.has i → ∀ j, Gem s (A*(p s.eye).F i) (fun x => Y x i j)
  levy {i} : U.has i → ∀ j, Token s (tax A) (fun x => integralZ circleZ (X x i j))

structure Scorecard (U : Tray T) (s : Spot P) (p : P → Camp T)
    (q : Timbre) (A : K) (X Y : P → Chorus) (w : P → Swarm)
    (g : P → GeoVec) : Prop extends Staff U s p A X Y where
  u {i} : U.has i → ∀ j, Orb s (q (tag i)) (A*(p s.eye).F i^2) (fun x => w x i j)
  geo {i} : U.has i → ∀ k, Token s (A*T.pit i) (fun x => g x i k)

/-- Estimates paid through computation of the wave reactions. This
includes resolving out the critical term from the pitch change. -/
structure Ticket (U : Tray T) (s : Spot P) (p : P → Camp T)
    (q : Timbre) (A : K) (X Y : P → Chorus) (w : P → Swarm)
    (g : P → GeoVec) : Prop extends Scorecard U s p q A X Y w g where
  split {i} : U.has i → Gem s (A*T.pit i) (fun x ψ =>
    (p x).pitchfork (X x) (Y x) ((p x).tangent (w x)) i ψ - T.critical (X x) i ψ)
  echo {i} : U.has i → ∀ j, Gem s (A*T.pit i*(p s.eye).F i^2)
    (fun x => (p x).echoWidth (X x) (Y x) ((p x).tangent (w x)) i j)

structure Script (U : Tray T) (s : Spot P) (p : P → Camp T)
    (q : Timbre) (A : K) (z : P → Vars) : Prop extends Ticket U s p q A
      (fun x => (z x).m) (fun x => (z x).f) (fun x => (z x).u) (fun x => (z x).geo) where
  b : Token s (A*T.low) (fun x => (z x).b)
  nu {i} : U.has i → Token s (A*T.pit i*(p s.eye).F i) (fun x => (z x).nu i)

variable {X Y : P → Chorus} {w : P → Swarm} {g : P → GeoVec} {y z : P → Vars} {i k : Clr}
local notation "F" => Camp.F (p s.eye)

theorem Gem.round {f : P → K → K} (h : Gem s A f) (x) : RoundTrip (f x) :=
  ⟨h.per x,(LiftsOn.pair (.const x) .id).post h.lifts⟩

theorem Orb.laced {q : ℝ} {v} (h : Orb s q A v) (x) : Laced q (v x) where
  periodic := h.per x
  lifts := (LiftsOn.pair (.pair (.const x) (.fst .id)) (.snd .id)).post
    (h.clear.lifts.mono fun _ _ => ⟨trivial,trivial⟩)
  band := h.band x

namespace Money
variable {C : K}

theorem zero : Money U s q A B C (fun _ => 0) where
  m _ _ := .zero
  f _ _ := .zero
  u _ _ := .zero
  nu _ := .zero
  geo _ _ := .zero
  b := .zero

theorem mono (h : Money U s q A B C z) {A' B' C'}
    (a : A ≲ₖ[s.b] A') (b : B ≲ₖ[s.b] B') (c : C ≲ₖ[s.b] C') :
    Money U s q A' B' C' z where
  m hi j := (h.m hi j).mono b
  f hi j := (h.f hi j).mono b
  u hi j := (h.u hi j).mono a
  nu hi := (h.nu hi).mono c
  geo hi k := (h.geo hi k).mono a
  b := h.b.mono a

theorem widen (h : Money U s q A B C z) {r} (le : q ≤ r) :
    Money U s r A B C z :=
  { h with u := fun hi j => (h.u hi j).widen (le _) }

variable (h : Money U s q A B C z) (r : ∀ x, U.Holds (z x))
include h r

theorem m_all (i j) : Gem s B (fun x => (z x).m i j) := by
  by_cases a : U.has i
  · exact h.m a j
  · simp only [((r _).off a).1]
    exact .zero

theorem f_all (i j) : Gem s B (fun x => (z x).f i j) := by
  by_cases a : U.has i
  · exact h.f a j
  · simp only [((r _).off a).2.1]
    exact .zero

theorem u_all (i j) : Orb s (q (tag i)) A (fun x => (z x).u i j) := by
  by_cases a : U.has i
  · exact h.u a j
  · simp only [((r _).off a).2.2.1]
    exact .zero

theorem nu_all (i) : Token s C (fun x => (z x).nu i) := by
  by_cases a : U.has i
  · exact h.nu a
  · simp only [((r _).off a).2.2.2]
    exact .zero

theorem geo_all (i j) : Token s A (fun x => (z x).geo i j) := by
  by_cases a : T.Pin i
  · exact h.geo a j
  · simp only [(r _).geo_off a]
    exact .zero

theorem joint : Vars.Joint z Set.univ where
  m i j := (h.m_all r i j).lifts
  f i j := (h.f_all r i j).lifts
  u i j := (h.u_all r i j).clear.lifts.comp
    (.pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id))) (fun _ _ => ⟨trivial,trivial⟩)
  nu := .pi fun i => (h.nu_all r i).tl
  b := h.b.tl
  geo := .pi fun i => .pi fun k => (h.geo_all r i k).tl
  harm _ := by simp only [(r _).harm]; exact .const _

omit r in
theorem room (t : ∀ x, U.Twist (z x)) (x) : U.Room q (z x) :=
  let r := fun x => (t x).toHolds
  { toTwist := t x
    pm := fun i j => (h.m_all r i j).per x
    pf := fun i j => (h.f_all r i j).per x
    lm := fun i j => ((h.m_all r i j).round x).2
    lf := fun i j => ((h.f_all r i j).round x).2
    lace := fun i j => (h.u_all r i j).laced x }

end Money

theorem tax_mono {b} (h : A ≲ₖ[b] B) : tax A ≲ₖ[b] tax B := by
  simp only [tax,div_eq_mul_inv]
  exact h.mul .rfl

theorem Apron.raise (h : Apron U s q A y) (le : A ≲ₖ[s.b] B) : Apron U s q B y :=
  h.mono (le.mul .rfl) (le.mul .rfl) (tax_mono le)

theorem Staff.mono (h : Staff U s p A X Y) (le : A ≲ₖ[s.b] B) :
    Staff U s p B X Y where
  m hi j := (h.m hi j).mono ((le.mul .rfl).mul .rfl)
  f hi j := (h.f hi j).mono (le.mul .rfl)
  levy hi j := (h.levy hi j).mono (tax_mono le)

theorem Scorecard.mono (h : Scorecard U s p q A X Y w g) (le : A ≲ₖ[s.b] B) :
    Scorecard U s p q B X Y w g where
  toStaff := h.toStaff.mono le
  u hi j := (h.u hi j).mono (le.mul .rfl)
  geo hi k := (h.geo hi k).mono (le.mul .rfl)

namespace Shade
variable (a : Shade s p)
include a

theorem flo (hi : T.Play i) : 1 ≲ₖ[s.b] F i := (a.eye.F_lo hi).mono s.hb
theorem flo2 (hi : T.Play i) : 1 ≲ₖ[s.b] F i ^ 2 := by kgrow [a.flo hi]
theorem fhi2 (hi : T.Live i) : F i ^ 2 ≲ₖ[s.b] 1 := by kgrow [a.eye.F_live hi,s.hb]

end Shade

/-! ### Mass and frequency forcing -/

namespace Staff
variable (h : Staff U s p A X Y) (a : Shade s p)
include h a

theorem mlive (hi : T.Live i) (j) :
    Gem s (A*T.mat i) (fun x => X x i j) :=
  (h.m (U.earn hi) j).mono (by kgrow [a.fhi2 hi])

theorem msmall (hi : T.Live i) (j) :
    Gem s A (fun x => X x i j) :=
  (h.mlive a hi j).mono (by kgrow [T.mat_small i])

theorem ratio (hi : U.has i) (j) :
    Gem s A (fun x => (p x).ratio (Y x) i j) :=
  ((h.f hi j).div (a.f (U.play hi))).mono (by kgrow [a.flo (U.play hi)])

theorem shrink (hi : U.has i) (j) :
    Gem s A (fun x => (p x).shrink (Y x) i j) :=
  (h.ratio a hi j).neg.half

end Staff

def Tap (d : List TrapD) := d = [] ∨ d = [.s]

theorem Tap.nil : Tap [] := .inl rfl
theorem Tap.s1 : Tap [.s] := .inr rfl

variable {d : List TrapD}

theorem Tap.short (hd : Tap d) : Short d := by
  rcases hd with rfl|rfl <;> constructor <;> simp

theorem Tap.head (hd : Tap d) : Short (.s :: d) := by
  rcases hd with rfl|rfl <;> constructor <;> simp

theorem Tap.tail (hd : Tap d) : Short (.t :: d) := by
  rcases hd with rfl|rfl <;> constructor <;> simp

theorem Troupe.facing (e : T.line k = T.opp (T.line i)) : T.mat k = T.pit i := by
  rw [Troupe.mat,e]; rfl

namespace Staff
variable (h : Staff U s p A X Y) (a : Shade s p)
include h a

omit h in
private theorem feed (hi : T.Play i) (hd : Short d) {m : P → Chorus}
    (g : ∀ k, T.Live k → ∀ j, Gem s (A*T.mat k) (fun x => m x k j)) :
    Orb s 0 (A*T.pit i) (fun x ψ =>
      (p x).onSlot d (m x) (p x).uu (p x).uu i ψ ((p x).u i ψ)) := by
  refine ((a.u hi).mass (t := 0) (E := 1) (W := 1) (A := 1)
    (M := A*T.pit i) hd ?_).mono (by simp; exact .rfl)
  intro k hk e j
  have b := (T.mem_live k).mp hk
  exact ⟨a.gate hi b,(Troupe.facing e) ▸ g _ b j,a.u b.play,a.u b.play⟩

theorem knock (hi : T.Play i) (hd : Tap d) :
    Orb s 0 (A*T.pit i) (fun x => (p x).knock (X x) (Y x) d i) :=
  (feed a hi hd.short (fun _ => h.mlive a)).add
    (feed a hi hd.tail (fun k b j =>
      ((a.m_gem b.play).mul (h.shrink a (U.earn b) j)).mono (by rw [mul_comm])))

theorem target (hi : U.has i) (hd : Tap d) (j) :
    Orb s 0 (A*T.pit i) (fun x => (p x).target (Y x) d i j) :=
  (a.placed (U.play hi) hd.head).smul (h.shrink a hi j)

end Staff

/-! ### The trade operator

It will cost to estimate the full wave in the rough band; for
the live solver we will instead use the scalar response. -/

namespace Shade
variable (a : Shade s p) {r : ℝ} {v : P → Swarm}
include a

theorem trace_trade (hi : T.Live i) (hr : 0 ≤ r)
    (hv : ∀ k, T.Live k → ∀ j, Orb s r A (fun x => v x k j)) (hd : Short d) :
    Gem s (A*T.pit i) (fun x ψ => (kip2 ((p x).u i ψ) ((p x).trade (v x) d i ψ)).re) := by
  simp only [Camp.trade,Camp.onSlot,Troupe.massOp,kip2_add_right,kip2_sum_right,
    KC.add_re,KC.re_sum]
  apply Gem.add
  · refine .sum fun k hk => .sum fun j _ => ?_
    obtain ⟨hk,e⟩ := Finset.mem_filter.mp hk
    have b := (T.mem_live _).mp hk
    exact ((a.freeway hi b).ket hr (a.m_gem b.play) (hv _ b j) (a.u b.play)
      (a.u hi.play) (a.u hi.play) hd _).mono (by kgrow [Troupe.facing e])
  · refine .sum fun k hk => .sum fun j _ => ?_
    obtain ⟨hk,e⟩ := Finset.mem_filter.mp hk
    have b := (T.mem_live _).mp hk
    exact ((a.freeway hi b).bra hr (a.m_gem b.play) (a.u b.play) (hv _ b j)
      (a.u hi.play) (a.u hi.play) hd _).mono (by kgrow [Troupe.facing e])

theorem wide (r : RangeOK s q) (hi : T.Play i) :
    Orb s (q (tag i)) 1 (fun x => (p x).u i) :=
  (a.u hi).widen (r.lo _)

theorem trade (r : RangeOK s q) (hi : T.Play i) (g : Access s p q E i)
    (hv : ∀ k, T.Live k → ∀ j, Orb s (q false) A (fun x => v x k j)) (hd : Short d) :
    Orb s (q (tag i)) (A*E^12*T.pit i) (fun x => (p x).trade (v x) d i) := by
  unfold Camp.trade
  apply Orb.add
  · refine ((a.wide r hi).mass (t := q false) (E := E) (M := T.pit i)
      (W := A) (A := 1) hd ?_).mono (by kgrow [])
    intro k hk e j
    have b := (T.mem_live k).mp hk
    exact ⟨g _ b,(Troupe.facing e) ▸ a.m_gem b.play, hv _ b j,(a.u b.play).widen (r.lo _)⟩
  · refine ((a.wide r hi).mass (t := q false) (E := E) (M := T.pit i)
      (W := 1) (A := A) hd ?_).mono (by kgrow [])
    intro k hk e j
    have b := (T.mem_live k).mp hk
    exact ⟨g _ b,(Troupe.facing e) ▸ a.m_gem b.play,(a.u b.play).widen (r.lo _),hv _ b j⟩

end Shade

theorem Fare.pass (h : Fare U s p q E) (hi : U.has i) :
    T.Live i ∨ Access s p q E i := by
  by_cases b : i = 0
  · subst i; exact .inr (h.sat hi)
  · exact .inl ⟨U.play hi,b⟩

local notation:max "v" x:max => Camp.tangent (p x) (w x)

namespace Scorecard
variable (h : Scorecard U s p q A X Y w g) (a : Shade s p) (b : Fare U s p q E)
include h a b

theorem tangent (hi : U.has i) (j) :
    Orb s (q (tag i)) (A*F i^2) (fun x => v x i j) :=
  (a.wide b.toRangeOK (U.play hi)).across (h.u hi j)

theorem tangent_live (hi : T.Live i) (j) :
    Orb s (q false) A (fun x => v x i j) := by
  rw [←hi.tag]
  exact (h.tangent a b (U.earn hi) j).mono (by kgrow [a.fhi2 hi])

theorem source (hi : T.Play i) (k : Access s p q E i) (hd : Tap d) :
    Orb s (q (tag i)) (A*E^12*T.pit i)
      (fun x => (p x).source (X x) (Y x) (v x) d i) :=
  (((h.knock a hi hd).widen (b.lo _)).mono (by kgrow [b.unit])).add
    (a.trade b.toRangeOK hi k (fun _ => h.tangent_live a b) hd.short)

theorem voice (hi : T.Play i) (k : T.Live i ∨ Access s p q E i) (hd : Tap d) :
    Gem s (A*E^12*T.pit i) (fun x => (p x).voice (X x) (Y x) (v x) d i) := by
  rcases k with l | k
  · unfold Camp.voice Camp.source
    simp only [kip2_add_right,KC.add_re]
    refine ((((a.u hi).ip (h.knock a hi hd)).re.mono (by rw [one_mul])).add
      (a.trace_trade l (b.lo _) (fun _ => h.tangent_live a b) hd.short)).mono (by kgrow [b.unit])
  · exact ((a.wide b.toRangeOK hi).ip (h.source a b hi k hd)).re.mono (by rw [one_mul])

theorem echo (hi : U.has i) (j) :
    Gem s (A*E^12*T.pit i*F i^2)
      (fun x => (p x).echoWidth (X x) (Y x) (v x) i j) := by
  have l := U.play hi
  have k := (h.shrink a hi j).mul (a.expect l Tap.s1.head)
  have t := (h.tangent a b hi j).ip (a.placed l Tap.s1.short)
  exact (((h.voice a b l (b.pass hi) .s1).add (k.mono (by kgrow [b.unit]))).half.mono
    (by kgrow [a.flo2 l])).add (t.re.mono (by kgrow [b.unit]))

end Scorecard

/-! ### Critical term -/

@[simp] theorem Troupe.mem_major : i ∈ T.major ↔ T.Live i ∧ T.Major i := by
  simp [Troupe.major]

theorem Troupe.Major.live (hi : T.Major i) (s : T.Play i) : T.Live i :=
  ⟨s,by rintro rfl; exact Bool.noConfusion (hi.1.symm.trans s.ord)⟩

theorem Troupe.critical_zero (hi : ¬T.Major i) (m : Chorus) :
    T.critical m i = 0 :=
  funext fun _ => ite_eq_right hi

theorem Troupe.critical_sum (T : Troupe) (m : Chorus) (i ψ) :
    T.critical m i ψ =
      ∑ k ∈ T.live, ∑ j, if T.Major i ∧ T.Major k then
        T.buzz (T.line i) (T.line k) (m k j) ψ else 0 := by
  by_cases h : T.Major i
  · simp only [Troupe.critical,Troupe.major,h,ite_true,true_and,Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by by_cases e : T.Major k <;> simp [e]
  · simp [Troupe.critical,h]

theorem Troupe.critical_mean (T : Troupe) {m}
    (hm : ∀ k, T.Live k → ∀ j, RoundTrip (m k j)) (i) :
    integralZ circleZ (T.critical m i) = 0 := by
  unfold critical
  split
  · rw [integralZ_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [integralZ_sum]
    exact Finset.sum_eq_zero fun j _ =>
      let r := hm k (Troupe.mem_major.mp hk).1 j
      T.buzz_mean _ _ r.1 r.2
  · exact integralZ_zero _

theorem log_tax (T : Troupe) (A : K) :
    K.logSize * tax A ≲ₖ A*T.low := by
  unfold tax; kgrow [T.ledger 0]

namespace Staff
variable (h : Staff U s p A X Y) (a : Shade s p)
include h a

theorem critical (i) : Gem s A (fun x => T.critical (X x) i) := by
  unfold Troupe.critical
  split
  · exact .sum fun k hk => .sum fun j _ =>
      (h.msmall a (Troupe.mem_major.mp hk).1 j).buzz _ _
  · exact .zero

variable (e : Scene s p ∨ X = 0)
include e

theorem key (i) (hk : T.Live k) (j) :
    Token s (A*T.pit i) (fun x =>
      (p x).key (T.line i) (T.line k) * integralZ circleZ (X x k j)) := by
  rcases e with e|rfl
  · exact ((e.key _ _).mul (h.levy (U.earn hk) j)).mono
      (by kgrow [log_tax T A,T.mat_both i])
  · simp only [Pi.zero_apply,show integralZ circleZ 0 = (0:K) from integralZ_zero _,mul_zero]
    exact .zero

theorem split (i) : Gem s (A*T.pit i) (fun x ψ =>
    (p x).chorus T.live (X x) (T.line i) ψ - T.critical (X x) i ψ) := by
  simp only [Camp.chorus,Troupe.critical_sum,←Finset.sum_sub_distrib]
  refine .sum fun k hk => .sum fun j _ => ?_
  have l := (T.mem_live k).mp hk
  unfold Camp.classic
  split
  · simp only [add_sub_cancel_right]
    exact h.key a e i l j
  · next b =>
      simp only [sub_zero]
      refine (h.key a e i l j).add (((h.mlive a l j).buzz _ _).mono ?_)
      by_cases m : T.Major i
      · rw [T.away m (fun n => b ⟨m,n⟩)]
      · rw [T.pit_eq,ite_eq_right m]
        exact KBound.mul .rfl (T.mat_small k).up

end Staff

local notation:max "pitch" => fun x => Camp.pitchfork (p x) (X x) (Y x) (v x)

namespace Scorecard
variable (h : Scorecard U s p q A X Y w g) (a : Shade s p) (b : Fare U s p q E)
variable (e : Scene s p ∨ X = 0)
include h a b e

theorem split (hi : T.Play i) (k : T.Live i ∨ Access s p q E i) :
    Gem s (A*E^12*T.pit i) (fun x ψ => pitch x i ψ - T.critical (X x) i ψ) := by
  have t := (h.toStaff.mono (B := A*E^12) (by kgrow [b.unit])).split a e i
  exact (t.sub (h.voice a b hi k .nil)).congr fun x ψ => sub_right_comm ..

theorem ticket : Ticket U s p q (A*E^12) X Y w g where
  toScorecard := h.mono (by kgrow [b.unit])
  split hi := h.split a b e (U.play hi) (b.pass hi)
  echo := h.echo a b

end Scorecard

namespace Ticket
variable (h : Ticket U s p q A X Y w g) (a : Shade s p)
include h a

theorem fork (hi : U.has i) : Gem s A (fun x => pitch x i) :=
  (((h.split hi).mono (by kgrow [T.pit_small i])).add (h.critical a i)).congr
    fun _ _ => sub_add_cancel ..

theorem arrival (hi : U.has i) (j) :
    Gem s A (fun x => (p x).arrival (X x) (Y x) (v x) i j) :=
  (h.fork a hi).add (((h.ratio a hi j).mul (a.bump (U.play hi))).mono
    (by kgrow [T.pit_small i]))

variable (e : Scene s p ∨ X = 0)
include e

theorem audience_high (hi : T.Live i) (j) :
    Token s A (fun x => ∫ᶻ ψ, X x i j ψ * (p x).centered i j ψ ∂circleZ) := by
  rcases e with e|rfl
  · simp only [Camp.centered,Camp.relative,mul_add,integralZ_add,integralZ_mul_const]
    refine Gem.add (Gem.add ?_ ?_) ?_
    · exact ((h.levy (U.earn hi) j).mul (e.bonus hi.play)).mono (by unfold tax;kgrow [])
    · exact ((h.msmall a hi j).mul (e.rest hi.play)).mean.mono (by kgrow [T.pit_small i])
    · exact ((h.levy (U.earn hi) j).mul a.total.toGem.half).mono (by unfold tax;kgrow [])
  · simp only [Pi.zero_apply,zero_mul,integralZ_zero]
    exact .zero

theorem readout : Token s A (fun x => (p x).readout (X x) (Y x) (v x)) := by
  unfold Camp.readout audience crowd
  refine Gem.add (.half (.sum fun i hi => .sum fun j _ =>
      (h.msmall a ((T.mem_live i).mp hi) j).mean))
    (((Gem.add (.sum fun i hi => .sum fun j _ => h.audience_high a e
      ((T.mem_live i).mp hi) j) (.sum fun i hi => .sum fun j _ => ?_)).div a.total).mono
      (by rw [div_one]))
  have l := (T.mem_live i).mp hi
  exact ((a.m_gem l.play).mul (h.arrival a (U.earn l) j)).mean.mono (by kgrow [T.mat_small i])

theorem read {l : Bool} (hl : l ≤ !T.primary) :
    Token s (A*T.low) (fun x => if l then (p x).readout (X x) (Y x) (v x) else 0) := by
  cases l
  · exact .zero
  have o : T.primary = false := by cases hx : T.primary; rfl; rw [hx] at hl; contradiction
  rw [(T.ord o 0).2.2,mul_one]
  exact h.readout a e

end Ticket

/-! ### Forward estimates -/

/-- Input for forward estimation. We allow just a subset of
the scene estimates when the input mass and frequency vanish. For
use with reference solutions we don't require clipping. -/
structure Spend (U : Tray T) (s : Spot P) (p : P → Camp T)
    (q : Timbre) (A : K) (z : P → Vars) : Prop
    extends Money U s q A (A*(p s.eye).eps) A z where
  levy {i : Clr} : U.has i → ∀ j, Token s (tax A) (fun x => integralZ circleZ ((z x).m i j))
  off {i : Clr} : ¬T.Pin i → ∀ x, (z x).geo i = 0
  scene : Scene s p ∨ (∀ x, (z x).m = 0 ∧ (z x).f = 0)

theorem Money.spend (h : Money U s q A (A*(p s.eye).eps) A z)
    (a : Scene s p) (t : s.b = thin) (r : ∀ x, U.Holds (z x)) :
    Spend U s p q A z where
  toMoney := h
  levy hi j := (h.m hi j).mean.mono (by unfold tax;rw [t];kgrow [a.eye.eps])
  off hi x := (r x).geo_off hi
  scene := .inl a

namespace Spend
variable (h : Spend U s p q A z) (a : Shade s p) (b : Market U s p q E)
include h

local notation:max "zm" => fun x => Vars.m (z x)
local notation:max "zf" => fun x => Vars.f (z x)
local notation:max "zu" => fun x => Vars.u (z x)
local notation:max "zg" => fun x => Vars.geo (z x)
local notation:max "zv" => fun x => Camp.tangent (p x) (zu x)
local notation:max "ε" => Camp.eps (p s.eye)

theorem geo_any (i k) : Token s A (fun x => (z x).geo i k) := by
  by_cases hi : T.Pin i
  · exact h.geo hi k
  simp only [h.off hi]; exact .zero

theorem leg : Scene s p ∨ zm = 0 := h.scene.imp_right fun e => funext fun x => (e x).1

include a b

theorem card : Scorecard U s p q A zm zf zu zg where
  m {i} hi j := (h.m hi j).mono
    (by kgrow [a.eye.eps,s.hb,b.mat i,a.flo2 (U.play hi)])
  f hi j := (h.f hi j).mono (by kgrow [a.eye.eps,s.hb,a.flo (U.play hi)])
  levy := h.levy
  u hi j := (h.u hi j).mono (by kgrow [a.flo2 (U.play hi)])
  geo {i} _ k := (h.geo_any i k).mono (by kgrow [b.pit i])

theorem ticket : Ticket U s p q (A*E^12) zm zf zu zg :=
  (h.card a b).ticket a b.toFare h.leg

omit b in
theorem strike (hi : U.has i) (j) :
    Gem s A (fun x ψ => (z x).f i j ψ * (p x).raised i ψ) := by
  rcases h.scene with e|e
  · exact ((h.f hi j).mul (e.raised_gem (U.play hi))).mono (by
      unfold Camp.gap; kgrow [T.pit_small i])
  · simp only [(e _).2,Pi.zero_apply,zero_mul]; exact .zero

theorem mass (hi : U.has i) (j) :
    Gem s (A*E^12)
      (fun x => (p x).massRow (zm x) (zf x) (zv x) (z x).nu (z x).b i j) := by
  have l := U.play hi
  exact (((h.ticket a b).fork a hi).sub (h.b.mono (by kgrow [b.unit]))).add
    ((((h.strike a hi j).sub (h.nu hi)).div (a.f l)).mono (by kgrow [b.unit,a.flo l]))

omit b in
theorem clock_high (hi : U.has i) (j) :
    Gem s A (fun x ψ => (z x).m i j ψ / (p x).f i ψ * (p x).raised i ψ) ∧
    Gem s A (fun x ψ =>
      (p x).ratio (zf x) i j ψ * ((p x).h i ψ + (p x).raised i ψ)) := by
  have l := U.play hi
  rcases h.scene with e|e
  · have fee : (A*ε / F i)*((p s.eye).gap i) ≲ₖ[s.b] A := by
      unfold Camp.gap; kgrow [T.pit_small i,a.flo l]
    have d := a.f l
    have t := e.raised_gem l
    exact ⟨(((h.m hi j).div d).mul t).mono fee,
      (((h.f hi j).div d).mul ((e.h l).toGem.add t)).mono fee⟩
  · simp only [Camp.ratio,(e _).1,(e _).2,Pi.zero_apply,zero_div,zero_mul]
    exact ⟨.zero,.zero⟩

theorem clock (hi : U.has i) (j) :
    Gem s (A*E^20)
      (fun x => (p x).clockRow (zm x) (zf x) (zv x) (z x).nu i j) := by
  have l := U.play hi
  obtain ⟨m,f⟩ := h.clock_high a hi j
  have d := a.f l
  have pay : A ≲ₖ[s.b] A*E^20 := by kgrow [b.unit]
  have he := ((h.ticket a b).echo hi j).mono
    (show _ ≲ₖ[s.b] A*E^20 by kgrow [T.pit_small i,b.freq hi])
  have hr := (he.add (((h.nu hi).div d).mono
    ((show _ ≲ₖ[s.b] A by kgrow [a.flo l]).trans pay))).sub (f.mono pay)
  exact (m.mono pay).add ((((a.m_gem l).div d).mul hr).mono (by kgrow [a.flo l,T.mat_small i]))

theorem wave (hi : U.has i) (j) :
    Orb s (q (tag i)) A (fun x => zv x i j) :=
  (a.wide b.toRangeOK (U.play hi)).across (h.u hi j)

theorem wink (hi : U.has i) (j k) :
    Gem s A (fun x => (p x).wink (zv x) i j k) :=
  ((a.pinned (U.play hi) k).ip (h.wave a b hi j)).re.mono (by rw [one_mul])

theorem glance (hi : U.has i) (k) :
    Token s A (fun x => (p x).glance (zv x) i k) :=
  .sum fun _ _ => ((a.m_gem (U.play hi)).mul (Gem.two.mul (h.wink a b hi _ k))).mean.mono
    (by kgrow [T.mat_small i])

theorem click (hi : U.has i) :
    Orb s (q (tag i)) A (fun x => (p x).click (zg x) i) :=
  by
    unfold Camp.click Troupe.press
    exact Orb.sum fun k _ => ((((a.pinned (U.play hi) k).widen (b.lo (tag i))).smul
      (h.geo_any i k)).mono (by rw [mul_one]))

theorem diagonal (hi : U.has i) (j) :
    Orb s (q (tag i)) (A*E^12)
      (fun x ψ => (p x).diagonal i ψ (zv x i j ψ)) := by
  have t := h.wave a b hi j
  have d := b.toRangeOK
  unfold Camp.diagonal Camp.wall Camp.onSlot
  refine Orb.sub ((t.mass (t := q false) (E := E) (M := 1) (W := 1) (A := 1)
      .nil ?_).mono (by rw [one_mul,one_mul,one_mul]))
    ((t.smul (a.cost (U.play hi))).mono (by kgrow [b.unit,T.pit_small i]))
  intro k hk _ _
  have r := (T.mem_live _).mp hk
  have u := (a.u r.play).widen (d.lo false)
  exact ⟨b.get hi k r,(a.m_gem r.play).mono (T.mat_small k).up,u,u⟩

theorem state (hi : U.has i) (j) :
    Orb s (q (tag i)) (A*E^12)
      (fun x => (p x).stateRow (zm x) (zf x) (zv x) (zg x) i j) := by
  have l := U.play hi
  have c := h.card a b
  have src := c.source a b.toFare l (b.get hi) .nil
  have trg := (c.target a hi .nil j).widen (b.lo (tag i))
  exact ((a.wide b.toRangeOK l).across
    ((((h.click a b hi).mono (by kgrow [b.unit])).sub
      (src.mono (by kgrow [T.pit_small i]))).sub
      (trg.mono (by kgrow [b.unit,T.pit_small i])))).sub (h.diagonal a b hi j)

omit a b in
theorem energy (hi : U.has i) :
    Token s (A*ε) (fun x => (z x).energy i) :=
  .sum fun _ _ => (h.m hi _).mean

open Principal.Tray

theorem mark (l) : Money U s q (A*E^20) (A*E^20) (A*ε)
    (fun x => U.mark (p x) l (z x)) := by
  have r : A*E^12 ≲ₖ[s.b] A*E^20 := by kgrow [b.unit]
  have t : A ≲ₖ[s.b] A*E^12 := by kgrow [b.unit]
  constructor
  · intro i hi j
    simp only [mark_m _ _ _ _ hi]
    exact (h.mass a b hi j).mono r
  · intro i hi j
    simp only [mark_f _ _ _ _ hi]
    exact (h.clock a b hi j).nc
  · intro i hi j
    simp only [mark_u _ _ _ _ hi]
    exact ((h.state a b hi j).add (((a.wide b.toRangeOK (U.play hi)).alongside
      (h.u hi j)).mono t)).mono r
  · intro i hi
    simp only [mark_nu _ _ _ _ hi]
    exact h.energy hi
  · intro i hi k
    simp only [mark_geo _ _ _ _ hi]
    exact (h.glance a b (U.pinned hi) k).mono (t.trans r)
  · simp only [mark_b]
    refine ((h.b.mono t).sub ?_).mono r
    split
    · exact (h.ticket a b).readout a h.leg
    · exact .zero

omit a in
theorem circle (k : Scene s p) (r : ∀ x, U.Room 1 (z x)) (x) :
    (p x).Circle U (z x) where
  toRoom := r x
  base hi := (k.m_gem hi).round x
  clock hi j := (h.clock k.toShade b hi j).round x
  center hi _ :=
    let c := (k.relative hi.play).round x
    ⟨c.1.add (.const _),c.2.add (.const _)⟩
  arrive hi j := ((h.ticket k.toShade b).arrival k.toShade (U.earn hi) j).round x
  wink hi j m := (h.wink k.toShade b (U.pinned hi) j m).round x

end Spend

/-! ## Qualitative consequence -/

open Filter

theorem eventually_bound (b : Budget) (u : K) {d} (h : d ≠ 0) :
    ∀ᶠ A in atTop, u ≲ₖ[b] A*d := by
  filter_upwards [eventually_ge_atTop |u/d|] with A a
  kgrow [h,a]

theorem RoundTrip.eventually {f} (k : RoundTrip f) {d} (h : d ≠ 0) :
    ∀ᶠ A in atTop, ∀ ψ, f ψ ≲ₖ[thin] A*d := by
  obtain ⟨r,p⟩ := some_price k.2 k.1
  filter_upwards [eventually_bound thin (mon r) h] with A h ψ
  kgrow [p.apply ψ,h]

def dry : Skid K := ⟨thin,by kgrow [],0,⟨0,0,.zero⟩⟩

theorem dry_gem {M} {f} (k : RoundTrip f) (h : ∀ ψ, f ψ ≲ₖ[thin] M) :
    Gem dry.spot M (fun _ => f) :=
  skid_gem _ (LiftsOn.id.snd.post k.2) (fun _ => k.1) h
    (fun _ => by rw [show dry.run.a = 0 from rfl,add_zero,sub_self]; exact .zero)

theorem dry_token (u : K) : ∀ᶠ A in atTop, Token dry.spot A (fun _ => u) := by
  filter_upwards [eventually_bound thin u one_ne_zero] with A h
  rw [mul_one] at h
  exact skid_token _ (.const _) h

theorem dry_orb {q : ℝ} {f} (k : Laced q f) :
    ∀ᶠ A in atTop, Orb dry.spot q A (fun _ => f) := by
  have r : RoundTrip (fun ψ => sob 5 (f ψ)) :=
    ⟨k.periodic.post _,(clearL k).lifts_sob _⟩
  filter_upwards [r.eventually one_ne_zero] with A h
  rw [mul_one] at h
  refine skid_orb _ (fun e => (e rfl).elim)
    ((clearL k).comp (.snd .id) (fun _ _ => trivial)) (fun _ => k.periodic)
    (fun ψ _ p => (KBound.of_le (sob_nonneg ..) (sob_mono (k.band ψ).softZ (p rfl))).trans
      (h ψ)) (fun ψ j _ => ?_)
  rw [show dry.run.a = 0 from rfl,add_zero,sub_self,sob_null]
  exact .zero

theorem Tray.Room.dry_money {z} (h : U.Room q z) {d} (k : d ≠ 0) :
    ∀ᶠ A in atTop, Money U dry.spot q A (A*d) A (fun _ => z) := by
  have rm (i j) : RoundTrip (z.m i j) := ⟨h.pm i j,h.lm i j⟩
  have rf (i j) : RoundTrip (z.f i j) := ⟨h.pf i j,h.lf i j⟩
  filter_upwards
    [eventually_all.mpr fun i => eventually_all.mpr fun j => (rm i j).eventually k,
     eventually_all.mpr fun i => eventually_all.mpr fun j => (rf i j).eventually k,
     eventually_all.mpr fun i => eventually_all.mpr fun j => dry_orb (h.lace i j),
     eventually_all.mpr fun i => dry_token (z.nu i),
     eventually_all.mpr fun i => eventually_all.mpr fun a => dry_token (z.geo i a),
     dry_token z.b] with A m f u n g b
  exact ⟨fun _ _ => dry_gem (rm ..) (m _ _),fun _ _ => dry_gem (rf ..) (f _ _),
    fun _ => u _,fun _ => n _,fun _ => g _,b⟩

namespace Camp.Standard

theorem dry_scene {p : Camp T} (a : p.Standard) :
    Scene dry.spot (fun _ => p) where
  std _ := a
  sin := dry_gem ⟨.sin,LiftsOn.id.sin⟩ (fun ψ => by kgrow [K.abs_sin_le_one ψ])
  cos := dry_gem ⟨.cos,LiftsOn.id.cos⟩ (fun ψ => by kgrow [K.abs_cos_le_one ψ])
  mean_eq _ _ _ _ := rfl
  m_gem hi := dry_gem ((a.shade.m_gem hi).round 0) fun _ => ((a.mass_local hi _).1).mono dry.hb
  f_gem hi := dry_gem ((a.shade.f_gem hi).round 0) fun _ => ((a.freq hi _).1).mono dry.hb
  u hi := skid_orb _ (fun _ => rfl) ((joint_const _ _ a).clear hi)
    (fun _ => (a.shade.u hi).per 0)
    (fun _ _ _ => ((schwartzCap_iff_sob.mp ((a.branch _).tame _ hi.pres _)).2 _).up)
    (fun _ _ _ => by rw [show dry.run.a = 0 from rfl,add_zero,sub_self,sob_null]; exact .zero)
  pair := (joint_const _ _ a).pair
  share_gem l := skid_token _ (.const _) ((a.share l).1.mono dry.hb)
  key l r := skid_token _ (.const _) ((a.key l r).mono dry.hb)
  same _ := .rfl
  star_gem hi := skid_token _ (.const _) ((a.star hi).1.mono dry.hb)
  bonus hi := skid_token _ (.const _) ((a.bonus hi).mono dry.hb)
  rest hi := dry_gem ⟨(a.rest_slow hi).periodic,(a.rest_slow hi).lifts⟩
    fun _ => (a.rest hi _).mono dry.hb
  m_dev hi := dry_gem
    ⟨(a.m_slow hi).periodic.sub (.const _),(a.m_slow hi).lifts.sub (.const _)⟩
    fun _ => (a.m_dev hi _).mono dry.hb
  f_dev hi := dry_gem
    ⟨(a.f_slow hi).periodic.sub (.const _),(a.f_slow hi).lifts.sub (.const _)⟩
    fun _ => (a.f_dev hi _).mono dry.hb

end Camp.Standard

theorem Belt.skid {k : Skid P} {a} (h : Belt k.spot 0 A a) {r : ℝ} (hr : 0 ≤ r) :
    Belt k.spot r A a :=
  { h with
    slow := fun ψ b => by
      cases b
      · exact Steady.const (by positivity) (h.pos k.x (ψ+0))
      · exact Steady.const (by positivity) (h.pos k.x (ψ+k.run.a)) }

theorem Gate.skid_one {k : Skid P} {a b}
    (h : Gate k.spot 0 0 1 a b) (le : tix 1 ≲ₖ[k.b] E) :
    Gate k.spot 1 1 E a b := by
  obtain ⟨_,_,a,b,r,_,_,w⟩ := h
  exact ⟨_,_,a.skid zero_le_one,b.skid zero_le_one,by simpa using r,
    zero_le_one,by rw [max_self]; exact le,w⟩

theorem Fare.one {k : Skid P} (a : Shade k.spot p)
    (r : k.b = thin) (le : tix 1 ≲ₖ[k.b] E) : Fare U k.spot p 1 E where
  toRangeOK := .one r
  unit := by
    change 1 ≲ₖ[k.b] E
    unfold tix at le; kgrow [le]
  sat hi _ hj := (a.gate (U.play hi) hj).skid_one le

theorem Market.skid_one {k : Skid P} (a : Shade k.spot p)
    (r : k.b = thin) : ∃ E, Market U k.spot p 1 E := by
  refine Filter.Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_bound k.b (tix 1) one_ne_zero,
    eventually_all.mpr fun i => eventually_bound k.b ((p k.x).F i) one_ne_zero] with E le fq
  rw [mul_one] at le
  have h : Fare U k.spot p 1 E := .one a r le
  exact
    { toFare := h
      low := by change 1 ≲ₖ[k.b] _; rw [r]; kgrow [T.ledger 0]
      get := fun hi _ hj => (a.gate (U.play hi) hj).skid_one le
      freq := fun _ => (fq _).trans (by change _ ≲ₖ[k.spot.b] _; kgrow [h.unit]) }

namespace Tray.Room

theorem regular {z : Vars} {p : Camp T} (h : U.Room 1 z) (a : p.Standard) :
    p.Circle U z ∧ ∀ l, U.Room 1 (U.mark p l z) := by
  have c := a.dry_scene
  obtain ⟨A,m⟩ := (h.dry_money a.eps_ne).exists
  have s := m.spend c rfl (fun _ => h.toTwist.toHolds)
  obtain ⟨_,b⟩ := Market.skid_one (U := U) c.toShade rfl
  have r := s.circle b c (fun _ => h) 0
  exact ⟨r,fun l => (s.mark c.toShade b l).room
    (fun _ => h.mark_twist a l (fun _ hi => r.clock hi)) 0⟩

theorem circle {z : Vars} {p : Camp T} (h : U.Room 1 z) (a : p.Standard) : p.Circle U z :=
  (h.regular a).1

theorem marked {z : Vars} {p : Camp T} (h : U.Room 1 z) (a : p.Standard) :
    ∀ l, U.Room 1 (U.mark p l z) := (h.regular a).2

end Tray.Room

theorem Tray.Answer.shift {p p' : Camp T} {δ l y z}
    (a : p.Standard) (_ : p'.Standard) (w : p.Shifted δ p')
    (h : U.Answer p l y z) : U.Answer p' l (y.turn (-δ)) (z.turn (-δ)) :=
  w.answer (h.room.circle a) h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
