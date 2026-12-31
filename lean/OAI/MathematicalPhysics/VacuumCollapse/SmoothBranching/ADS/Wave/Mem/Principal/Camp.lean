module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Sweep

/-!
# Chambers of the leading system

Abstract common data for the axial and ordinary solves. We factor a
little more than one needs for the final approximate equations. For
example in describing the longitude Jacobian, we isolate a *speed*
`Camp.star` dominating the diagonal; in fact we can study the responses
in an abstract leading system with the speed prescribed as data.

* `Troupe`: fixed casting of chambers and colors, geometry,
  classical phase offsets.
* `Camp`: data for a leading system, `Camp.Standard`: conditions.
* `Scene`: estimates at spots.

In the preliminary (rest-only) primary solve there is no speed gap
requirement and no need to use higher classical modes. It is convenient
to *assign* a speed and omit those modes; this doesn't affect the rest
equations.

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

variable [Request] [Design] [Block] [Loom]

/-- Fixed chamber roles. -/
structure Troupe where
  primary : Bool
  C : Type
  any : C
  cast : C → Species → Clr
  players : Finset Species
  lo : active primary ⊆ players
  hi : players ⊆ present primary
  inj {c d x y} : x ∈ players → y ∈ players → cast c x = cast d y → c = d ∧ x = y
  zero (c) {x} : x ∈ players → (cast c x = 0 ↔ x = .sat)
  R : C → K
  /-- Include nonconstant classical modes. -/
  noise : Bool
  /-- Phase offsets for non-opposite rulings. -/
  angle : (C × Bool) → (C × Bool) → K

namespace Troupe
variable (T : Troupe)
instance : Nonempty T.C := ⟨T.any⟩

abbrev Line := T.C × Bool
def opp (l : T.Line) : T.Line := (l.1,!l.2)
def sign (l : T.Line) : K := (Species.main l.2).σ
def Play (i : Clr) : Prop := ∃ c x, x ∈ T.players ∧ T.cast c x = i
def pick (i : Clr) : T.C × Species :=
  @epsilon _ ⟨(T.any, .narrow)⟩ fun v => v.2 ∈ T.players ∧ T.cast v.1 v.2 = i
def room (i : Clr) : T.C := (T.pick i).1
def role (i : Clr) : Species := (T.pick i).2
def line (i : Clr) : T.Line := (T.room i, (T.role i).side)
def σ (i : Clr) : K := T.sign (T.line i)
def pin (c) := T.cast c .narrow
def Pin (i : Clr) : Prop := ∃ c, T.pin c = i
structure Live (i : Clr) : Prop where
  play : T.Play i
  ne : i ≠ 0

def plays := Finset.univ.filter T.Play
def live := Finset.univ.filter T.Live

def Major (i : Clr) : Prop := T.primary = true ∧ (T.line i).2 = false

@[simp] theorem opp_opp (l) : T.opp (T.opp l) = l := by simp [opp]
theorem sign_eq (c) (x : Species) : T.sign (c,x.side) = x.σ := by
  simp [sign, Species.σ]; cases x.side <;> rfl

@[simp] theorem mem_plays (i) : i ∈ T.plays ↔ T.Play i := by simp [plays]
@[simp] theorem mem_live (i) : i ∈ T.live ↔ T.Live i := by simp [live]

variable {T} {x : Species} {i : Clr}

theorem play_cast (T : Troupe) (c) (hx : x ∈ T.players) : T.Play (T.cast c x) :=
  ⟨c,x,hx,rfl⟩

theorem live_cast (T : Troupe) (c) (hx : x ∈ active T.primary) : T.Live (T.cast c x) :=
  ⟨T.play_cast c (T.lo hx),fun e => sat_inactive _ (((T.zero c (T.lo hx)).mp e) ▸ hx)⟩

theorem Play.spec (h : T.Play i) :
    T.role i ∈ T.players ∧ T.cast (T.room i) (T.role i) = i := by
  obtain ⟨c,x,h⟩ := h
  exact @epsilon_spec (T.C × Species) (fun v => v.2 ∈ T.players ∧ T.cast v.1 v.2 = i) ⟨(c,x),h⟩

theorem Play.player (h : T.Play i) : T.role i ∈ T.players := h.spec.1
theorem Play.pres (h : T.Play i) : T.role i ∈ present T.primary := T.hi h.player
theorem Play.cast (h : T.Play i) : T.cast (T.room i) (T.role i) = i := h.spec.2

theorem Play.sat (h : T.Play i) : T.role i = .sat ↔ i = 0 :=
  (T.zero _ h.player).symm.trans (by rw [h.cast])

theorem Live.role (h : T.Live i) : T.role i ∈ active T.primary :=
  (present_cases h.play.pres).resolve_right fun e => h.ne (h.play.sat.mp e.2)

theorem Play.ord (h : T.Play 0) : T.primary = false := by
  have hp := h.pres
  rw [h.sat.mpr rfl] at hp
  exact ((present_cases hp).resolve_left (sat_inactive _)).1

theorem Live.elim {P : Clr → Prop} (h : T.Live i)
    (g : ∀ c x, x ∈ active T.primary → P (T.cast c x)) : P i :=
  h.play.cast ▸ g _ _ h.role

variable (T)
theorem room_cast (c) (hx : x ∈ T.players) : T.room (T.cast c x) = c :=
  (T.inj (T.play_cast c hx).player hx (T.play_cast c hx).cast).1

theorem role_cast (c) (hx : x ∈ T.players) : T.role (T.cast c x) = x :=
  (T.inj (T.play_cast c hx).player hx (T.play_cast c hx).cast).2

theorem line_cast (c) (hx : x ∈ T.players) : T.line (T.cast c x) = (c,x.side) := by
  simp [line,T.room_cast c hx,T.role_cast c hx]

theorem σ_role (i) : T.σ i = (T.role i).σ := T.sign_eq _ _

theorem σ_sq (i) : (T.σ i)^2 = 1 := by rw [σ_role,Species.σ]; split <;> norm_num

theorem σ_cast (c) (hx : x ∈ T.players) : T.σ (T.cast c x) = x.σ := by
  rw [σ_role, T.role_cast c hx]

theorem narrow : Species.narrow ∈ T.players := T.lo (narrow_active _)

theorem pinned (c) : T.Pin (T.pin c) := ⟨c, rfl⟩

@[simp] theorem room_pin (c) : T.room (T.pin c) = c := T.room_cast _ T.narrow
@[simp] theorem role_pin (c) : T.role (T.pin c) = .narrow := T.role_cast _ T.narrow
@[simp] theorem line_pin (c) : T.line (T.pin c) = (c,false) := T.line_cast _ T.narrow

theorem exists_line (l : T.Line) : ∃ i, T.Live i ∧ T.line i = l := by
  refine ⟨_,T.live_cast l.1 (main_active _ l.2), ?_⟩
  rw [T.line_cast _ (T.lo (main_active ..))]
  exact Prod.ext rfl (by cases l with | mk c b => cases b <;> rfl)

variable {T}

theorem Pin.live (h : T.Pin i) : T.Live i := by
  obtain ⟨c,rfl⟩ := h
  exact T.live_cast c (narrow_active _)

theorem Pin.role (h : T.Pin i) : T.role i = .narrow := by
  obtain ⟨c,rfl⟩ := h
  exact T.role_pin _

theorem Play.pin (h : T.Play i) : T.Pin i ↔ T.role i = .narrow :=
  ⟨fun g => g.role, fun e => ⟨_, by rw [Troupe.pin,←e,h.cast]⟩⟩

/-- Reindex a ruling. -/
theorem sum_line (T : Troupe) {A : Type*} [AddCommMonoid A]
    (l : T.Line) (f : Clr → A) :
    ∑ i ∈ T.live with T.line i = l, f i =
      ∑ x ∈ active T.primary with x.side = l.2, f (T.cast l.1 x) := by
  symm
  refine Finset.sum_bij (fun x _ => T.cast l.1 x) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [Finset.mem_filter, mem_live]
    rintro x ⟨hx,r⟩
    exact ⟨T.live_cast _ hx, by rw [T.line_cast _ (T.lo hx),r]⟩
  · simp only [Finset.mem_filter]
    exact fun x h y g e => (T.inj (T.lo h.1) (T.lo g.1) e).2
  · simp only [Finset.mem_filter, mem_live]
    rintro i ⟨hi,rfl⟩
    exact ⟨_,⟨hi.role,rfl⟩,hi.play.cast⟩

variable (T)

/-- Ruling scale on the logarithmic ledger. -/
def scale (l : T.Line) := if T.primary && l.2 then K.logSize⁻¹ else 1
def mat (i) := T.scale (T.line i)
def pit (i) := T.scale (T.opp (T.line i))
def low := if T.primary then K.logSize⁻¹ else 1

set_option backward.isDefEq.respectTransparency.types false in
theorem pit_eq (i) : T.pit i = if T.Major i then K.logSize⁻¹ else 1 := by
  simp [pit,scale,opp,Major]

theorem mat_pit (i) : T.mat i * T.pit i = T.low := by
  cases h : T.primary <;> cases e : (T.line i).2 <;> simp [mat,pit,opp,scale,low,h,e]

theorem scale_pos (l) : 0 < T.scale l := by
  unfold scale; split
  · exact inv_pos.mpr K.logSize_pos
  · exact zero_lt_one

theorem mat_pos (i) : 0 < T.mat i := T.scale_pos _
theorem pit_pos (i) : 0 < T.pit i := T.scale_pos _
theorem low_pos : 0 < T.low := (T.mat_pit 0) ▸ mul_pos (T.mat_pos 0) (T.pit_pos 0)

theorem scale_small (l) : T.scale l ≲ₖ 1 := by unfold scale; split <;> kgrow []

theorem mat_small (i) : T.mat i ≲ₖ 1 := T.scale_small _
theorem pit_small (i) : T.pit i ≲ₖ 1 := T.scale_small _
theorem low_small : T.low ≲ₖ 1 := by unfold low; split <;> kgrow []

theorem ledger (i) :
    T.mat i ≲ₖ 1 ∧ T.pit i ≲ₖ 1 ∧ T.mat i * T.pit i = T.low ∧
      K.logSize⁻¹ ≲ₖ T.low :=
  ⟨T.mat_small _,T.pit_small _,T.mat_pit i,by unfold low; split <;> kgrow []⟩

theorem ord (h : T.primary = false) (i) :
    T.mat i = 1 ∧ T.pit i = 1 ∧ T.low = 1 := by simp [mat,pit,scale,low,h]

theorem away {i} (hi : T.Major i) {j} (hj : ¬T.Major j) : T.mat j = T.pit i := by
  have b : (T.line j).2 = true := Bool.eq_true_of_not_eq_false (fun e => hj ⟨hi.1,e⟩)
  simp [mat,scale,pit_eq,hi,hi.1,b]

end Troupe

/-- Data of a leading problem. The two helicities agree, `m` is
one helicity's mass. Speed is stored as leading part and a remainder.
For level-locked problems, `bonus` accounts for the difference
between the speed and the bare offer netto of the level. -/
structure Camp (T : Troupe) where
  pair : T.C → Pairing
  m : Clr → K → K
  share : T.Line → K
  /-- Classical delay on a unit constant. -/
  key : T.Line → T.Line → K
  eps : K
  star : Clr → K
  rest : Clr → K → K
  bonus : Clr → K

variable {T : Troupe}

def Troupe.scaleF (T : Troupe) (l : T.Line) (f : K) := K.sqrt (T.R l.1 * f)
def Troupe.width (T : Troupe) (l : T.Line) (f : K) := T.R l.1 / T.scaleF l f

namespace Camp
variable (p : Camp T)

def f (i) := (p.pair (T.room i)).f (T.role i)
def h (i) (ψ) := p.star i + p.rest i ψ
def relative (i) (ψ) := p.bonus i + p.rest i ψ

def D (i) (ψ) := T.scaleF (T.line i) (p.f i ψ)
def width (i) (ψ) := T.width (T.line i) (p.f i ψ)

def M (i) := integralZ circleZ (p.m i)
def F (i) := integralZ circleZ (p.f i)
def total := ∑ i ∈ T.live, 2 * p.M i
def shareOf (i) := p.share (T.line i)
def hop (i) := p.share (T.opp (T.line i))
def gap (i) := T.pit i / p.eps

variable [Selection] [Limit] [Hart.Theory]

/-- Conditions on a camp. Including sharp bounds so we can do the
longitude reduction directly. -/
structure Standard : Prop where
  allowed (c) : Allowed Selection.params T.primary (p.pair c)
  radius (c) : (p.pair c).R = T.R c
  share_pos (l) : 0 < p.share l
  share (l) : p.share l ≐ₖ[haze] T.scale l
  match_m {i : Clr} : T.Live i → ∀ ψ, p.m i ψ =
    p.shareOf i / 2 * (p.pair (T.room i)).m (T.role i) ψ
  eps : p.eps ≺ₖ[haze] 1
  eps_ne : p.eps ≠ 0
  mass {i : Clr} : T.Play i → p.M i ≐ₖ[haze] T.mat i
  mass_pos {i : Clr} : T.Play i → 0 < p.M i
  m_dev {i : Clr} : T.Play i → ∀ ψ, p.m i ψ - p.M i ≲ₖ[haze] p.eps * T.mat i
  f_dev {i : Clr} : T.Play i → ∀ ψ, p.f i ψ - p.F i ≲ₖ[haze] p.eps * p.F i
  m_slow {i : Clr} : T.Play i → Slow (p.m i)
  total : p.total ≐ₖ[haze] 1
  star {i : Clr} : T.Play i → p.star i ≐ₖ[haze] p.gap i
  bonus {i : Clr} : T.Play i → p.bonus i ≲ₖ[haze] K.logSize
  key (l r) : p.key l r ≲ₖ[haze] K.logSize
  rest {i : Clr} : T.Play i → ∀ ψ, p.rest i ψ ≲ₖ[haze] T.pit i
  eps_low : p.eps ≲ₖ[haze] T.low
  rest_slow {i : Clr} : T.Play i → Slow (p.rest i)
  static : T.primary = true → ∀ {i}, T.Play i → ∀ ψ, p.rest i ψ = p.rest i 0

abbrev states (c) := Hart.Theory.branch T.primary (p.pair c)

def u (i) := p.states (T.room i) (T.role i)

theorem u_cast (c) {x} (hx : x ∈ T.players) :
    p.u (T.cast c x) = p.states c x := by
  rw [u,T.room_cast c hx,T.role_cast c hx]

theorem f_cast (c) {x} (hx : x ∈ T.players) :
    p.f (T.cast c x) = (p.pair c).f x := by
  rw [f,T.room_cast c hx,T.role_cast c hx]

namespace Standard
variable {p} (a : p.Standard)
include a

theorem snd (c) : (p.pair c).Sound T.primary :=
  (a.allowed c).sound ⟨Selection.plain,Selection.small⟩

theorem regular (c) : Regular Hart.Theory.service.toCrew T.primary (p.pair c) :=
  Hart.Theory.laws.regular (a.allowed c)

theorem branch (c) : BranchOK T.primary (p.pair c) (p.states c) := (a.regular c).branch

theorem R (c) : T.R c ≐ₖ[haze] 1 := by
  rw [←a.radius]; exact (a.snd c).r.mono mist_le_haze

theorem Rpos (c) : 0 < T.R c := (a.radius c) ▸ (a.snd c).r_pos

theorem shareOf (i) : p.shareOf i ≐ₖ[haze] T.mat i := a.share _
theorem hop (i) : p.hop i ≐ₖ[haze] T.pit i := a.share _
theorem hop_pos (i) : 0 < p.hop i := a.share_pos _

theorem gap (i) : 1 ≲ₖ[haze] p.gap i := by
  unfold Camp.gap; kgrow [T.ledger i,a.eps_low,a.eps_ne]

variable {i : Clr}

theorem toll (hi : T.Play i) (ψ) : p.h i ψ ≐ₖ[haze] p.gap i := by
  have h : p.h i ψ - p.star i = p.rest i ψ := add_sub_cancel_left ..
  have sm : T.pit i ≺ₖ[haze] p.gap i := by
    unfold Camp.gap; kgrow [a.eps,a.eps_ne,T.pit_pos i]
  kgrow [h,a.rest hi ψ,a.star hi,sm]

theorem mass_local (hi : T.Play i) (ψ) : p.m i ψ ≐ₖ[haze] T.mat i := by
  kgrow [a.mass hi,a.m_dev hi ψ,a.eps]

theorem m_pos (hi : T.Play i) (ψ) : 0 < p.m i ψ := by
  kgrow [a.mass hi,a.m_dev hi ψ,a.eps,a.mass_pos hi]

theorem f_pos (hi : T.Play i) (ψ) : 0 < p.f i ψ := (a.snd _).freq_pos hi.pres _

theorem freq (hi : T.Play i) (ψ) : p.f i ψ ≐ₖ[haze] p.F i := by
  kgrow [a.f_dev hi ψ,a.eps]

theorem Fpos (hi : T.Play i) : 0 < p.F i := by
  kgrow [a.f_dev hi 0,a.eps,a.f_pos hi 0]

theorem f_live (hi : T.Live i) (ψ) : p.f i ψ ≐ₖ[haze] 1 :=
  (a.snd _).f hi.role ψ

theorem F_live (hi : T.Live i) : p.F i ≐ₖ[haze] 1 :=
  (a.freq hi.play 0).symm.trans (a.f_live hi 0)

theorem F_sat (hi : T.Play 0) : 1 ≺ₖ[haze] p.F 0 := by
  have e : K.logSize^100 ≤ p.f 0 0 := by
    rw [Camp.f,hi.sat.mpr rfl]; exact (a.snd _).sat_lo hi.ord _
  kgrow [e,a.freq hi 0]

theorem F_lo (hi : T.Play i) : 1 ≲ₖ[haze] p.F i := by
  by_cases z : i = 0
  · subst i; exact (a.F_sat hi).bound
  · exact (a.F_live ⟨hi,z⟩).2

theorem f_slow (hi : T.Play i) : Slow (p.f i) := (a.snd _).freq hi.pres

theorem unit (hi : T.Play i) (ψ) : kip2 (p.u i ψ) (p.u i ψ) = 1 :=
  ((a.branch _).station _ hi.pres ψ).1

theorem centered (hi : T.Play i) (ψ) : Centered (T.role i) (p.u i ψ) :=
  (a.branch _).centered _ hi.pres _

theorem u_half (hi : T.Play i) (ψ) : p.u i (ψ+K.pi) = p.u i ψ :=
  (a.branch _).half _ hi.pres _

theorem Dpos (hi : T.Play i) (ψ) : 0 < p.D i ψ :=
  K.sqrt_pos.mpr (mul_pos (a.Rpos _) (a.f_pos hi ψ))

theorem D (hi : T.Play i) (ψ) : p.D i ψ ≐ₖ[haze] K.sqrt (p.F i) := by
  unfold Camp.D Troupe.scaleF
  kgrow [a.R (T.line i).1,a.freq hi ψ,a.Rpos (T.line i).1,a.f_pos hi ψ,a.Fpos hi]

theorem width (hi : T.Play i) (ψ) : p.width i ψ ≐ₖ[haze] (K.sqrt (p.F i))⁻¹ := by
  change T.R (T.line i).1 / p.D i ψ ≐ₖ[haze] _
  kgrow [a.R (T.line i).1,a.D hi ψ]

theorem width_pair (i) :
    p.width i = (p.pair (T.room i)).width (T.role i) := by
  funext ψ; simp [Camp.width,Troupe.width,Troupe.scaleF,Pairing.width,
    Pairing.D,a.radius,Camp.f,Troupe.line]

theorem width_cast (c) {x} (hx : x ∈ T.players) :
    p.width (T.cast c x) = (p.pair c).width x := by
  rw [a.width_pair,T.room_cast _ hx,T.role_cast _ hx]

theorem m_cast (c) {x} (hx : x ∈ active T.primary) (ψ) :
    p.m (T.cast c x) ψ = p.share (c,x.side) / 2 * (p.pair c).m x ψ := by
  rw [a.match_m (T.live_cast c hx),T.room_cast _ (T.lo hx),T.role_cast _ (T.lo hx),
    Camp.shareOf,T.line_cast _ (T.lo hx)]

theorem static_f (pr : T.primary = true) (hi : T.Play i) (ψ) : p.f i ψ = p.f i 0 :=
  ((a.snd _).unmod pr).freq _ hi.pres _

theorem static_m (pr : T.primary = true) (hi : T.Play i) (ψ) : p.m i ψ = p.m i 0 := by
  have g : T.Live i := ⟨hi,by rintro rfl; exact Bool.noConfusion (pr.symm.trans hi.ord)⟩
  rw [a.match_m g, a.match_m g 0, ((a.snd _).unmod pr).mass _ g.role]

theorem static_u (pr : T.primary = true) (hi : T.Play i) (ψ) : p.u i ψ = p.u i 0 := by
  have h := a.allowed (T.room i)
  have g := hi.pres
  unfold Camp.u states
  rw [pr] at h g ⊢
  obtain ⟨_,_,_,e,h⟩ := h
  rw [e]; exact (Hart.Theory.laws.doublet h).const _ g ψ

end Standard

end Camp

/-! ## Scenes -/

variable [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
variable {P R : Type} [Reps P R] {s : Spot P} {p : P → Camp T}

/-- Estimates needed for transverse probes, a subset of the full estimates.
Recall `s.eye` is a reference point. -/
structure Shade (s : Spot P) (p : P → Camp T) : Prop where
  std (x) : (p x).Standard
  sin : Gem s 1 (fun _ => K.sin)
  cos : Gem s 1 (fun _ => K.cos)
  mean_eq {i : Clr} : T.Play i → ∀ b, ∀ t ∈ delta, (p (s.see b t)).F i = (p s.eye).F i
  m_gem {i : Clr} : T.Play i → Gem s (T.mat i) (fun x => (p x).m i)
  f_gem {i : Clr} : T.Play i → Gem s ((p s.eye).F i) (fun x => (p x).f i)
  u {i : Clr} : T.Play i → Orb s 0 1 (fun x => (p x).u i)

/-- Sharp estimates for working on a leading system. -/
structure Scene (s : Spot P) (p : P → Camp T) : Prop extends Shade s p where
  pair (c) : Pairing.Joint (fun x => (p x).pair c) Set.univ T.primary
  share_gem (l) : Token s (T.scale l) (fun x => (p x).share l)
  key (l r) : Token s K.logSize (fun x => (p x).key l r)
  same (b) : (p (s.see b 0)).eps ≐ₖ[s.b] (p s.eye).eps
  star_gem {i : Clr} : T.Play i → Token s ((p s.eye).gap i) (fun x => (p x).star i)
  rest {i : Clr} : T.Play i → Gem s (T.pit i) (fun x => (p x).rest i)
  bonus {i : Clr} : T.Play i → Token s K.logSize (fun x => (p x).bonus i)
  m_dev {i : Clr} : T.Play i → Gem s ((p s.eye).eps * T.mat i)
    (fun x ψ => (p x).m i ψ - (p x).M i)
  f_dev {i : Clr} : T.Play i → Gem s ((p s.eye).eps * (p s.eye).F i)
    (fun x ψ => (p x).f i ψ - (p x).F i)

variable {i j : Clr}

namespace Shade
variable (a : Shade s p)
include a

theorem eye : (p s.eye).Standard := a.std s.eye

theorem m (hi : T.Play i) : Rich s (T.mat i) (fun x => (p x).m i) where
  toGem := a.m_gem hi
  nz x ψ := ((a.std x).m_pos hi ψ).ne'
  cover _ ψ := ((a.std _).mass_local hi ψ).2.mono s.hb

theorem M (hi : T.Play i) : Rich s (T.mat i) (fun x _ => (p x).M i) where
  toGem := (a.m_gem hi).mean
  nz x _ := ((a.std x).mass_pos hi).ne'
  cover _ _ := ((a.std _).mass hi).2.mono s.hb

theorem f (hi : T.Play i) : Rich s ((p s.eye).F i) (fun x => (p x).f i) where
  toGem := a.f_gem hi
  nz x ψ := ((a.std x).f_pos hi ψ).ne'
  cover b ψ := by
    rw [←a.mean_eq hi b _ zero_mem_delta]
    exact ((a.std _).freq hi ψ).2.mono s.hb

theorem F (hi : T.Play i) : Rich s ((p s.eye).F i) (fun x _ => (p x).F i) where
  toGem := (a.f_gem hi).mean
  nz x _ := ((a.std x).Fpos hi).ne'
  cover b _ := by rw [a.mean_eq hi b _ zero_mem_delta]

theorem radius (c) : Rich s 1 (fun _ _ => T.R c) :=
  (Rich.const (a.eye.Rpos c).ne').mono ((a.eye.R _).mono s.hb)

theorem scaleF (l : T.Line) {B f} (hf : Rich s B f) (pos : ∀ x ψ, 0 < f x ψ) (hb : 0 < B) :
    Rich s (K.sqrt B) (fun x ψ => T.scaleF l (f x ψ)) :=
  .root (((a.radius _).mul hf).mono (by rw [one_mul,K.sq_sqrt hb.le]))
    (fun _ _ => mul_pos (a.eye.Rpos _) (pos _ _))

theorem width_of (l : T.Line) {B f} (hf : Rich s B f) (pos : ∀ x ψ, 0 < f x ψ) (hb : 0 < B) :
    Rich s (K.sqrt B)⁻¹ (fun x ψ => T.width l (f x ψ)) := by
  rw [←one_div]; exact (a.radius _).div (a.scaleF l hf pos hb)

theorem D (hi : T.Play i) : Rich s (K.sqrt ((p s.eye).F i)) (fun x => (p x).D i) :=
  a.scaleF _ (a.f hi) (fun x => (a.std x).f_pos hi) (a.eye.Fpos hi)

theorem width (hi : T.Play i) :
    Rich s (K.sqrt ((p s.eye).F i))⁻¹ (fun x => (p x).width i) :=
  a.width_of _ (a.f hi) (fun x => (a.std x).f_pos hi) (a.eye.Fpos hi)

theorem gate (hi : T.Play i) (hj : T.Live j) :
    Gate s 0 0 1 (fun x => (p x).width i) (fun x => (p x).width j) := by
  have z (x) (k) (hk : T.Play k) (ψ) : 0 < (p x).width k ψ :=
    div_pos ((a.std x).Rpos _) ((a.std x).Dpos hk ψ)
  refine (a.width hi).gate (a.width hj.play) (fun x => z x i hi)
    (fun x => z x j hj.play) ?_ ?_ ?_
  · intro x ψ φ
    kgrow [(a.std x).width hi ψ,(a.std x).width hj.play φ,
      (a.std x).F_lo hi,(a.std x).F_live hj,(a.std x).Fpos hj.play]
  · kgrow [a.eye.F_lo hi,s.hb]
  · kgrow [a.eye.F_live hj,a.eye.Fpos hj.play,s.hb]

theorem freeway (hi : T.Live i) (hj : T.Live j) :
    Freeway s (fun x => (p x).width i) (fun x => (p x).width j) :=
  ⟨a.gate hi.play hj,a.gate hj.play hi⟩

theorem total : Rich s 1 (fun x _ => (p x).total) where
  toGem := by
    unfold Camp.total
    refine .sum fun k hk => ?_
    have hx := (T.mem_live k).mp hk
    exact (Gem.two.mul (a.M hx.play).toGem).mono (by rw [one_mul]; kgrow [T.mat_small k])
  nz x _ := by kgrow [(a.std x).total]
  cover _ _ := (a.std _).total.2.mono s.hb

end Shade
namespace Scene
variable (a : Scene s p)
include a

theorem share (l) : Rich s (T.scale l) (fun x _ => (p x).share l) where
  toGem := a.share_gem l
  nz x _ := ((a.std x).share_pos l).ne'
  cover _ _ := ((a.std _).share l).2.mono s.hb

theorem hop (i) : Rich s (T.pit i) (fun x _ => (p x).hop i) := a.share _

theorem gap (b) (i) : (p (s.see b 0)).gap i ≐ₖ[s.b] (p s.eye).gap i := by
  unfold Camp.gap; kgrow [a.same b]

theorem star (hi : T.Play i) :
    Rich s ((p s.eye).gap i) (fun x _ => (p x).star i) where
  toGem := a.star_gem hi
  nz x _ := by kgrow [(a.std x).star hi,(a.std x).gap i]
  cover b _ := (a.gap b i).2.trans (((a.std _).star hi).2.mono s.hb)

theorem relative (hi : T.Play i) : Gem s K.logSize (fun x => (p x).relative i) :=
  (a.bonus hi).add ((a.rest hi).mono (by kgrow [T.pit_small i]))

theorem h (hi : T.Play i) : Rich s ((p s.eye).gap i) (fun x => (p x).h i) where
  toGem := (a.star_gem hi).add ((a.rest hi).mono (by kgrow [T.pit_small i,a.eye.gap i,s.hb]))
  nz x ψ := by kgrow [(a.std x).toll hi ψ,(a.std x).gap i]
  cover b ψ := (a.gap b i).2.trans (((a.std _).toll hi ψ).2.mono s.hb)

end Scene

/-! ## Stationary spots -/

structure Skid (P : Type) where
  b : Budget
  hb : haze ≤ b
  [wispy : Wispy b]
  x : P
  run : Slide b
attribute [instance] Skid.wispy

abbrev Skid.spot (k : Skid P) : Spot P := edge k.hb k.run.small k.x k.x k.run.a

def Slide.skid {b} [Wispy b] (u : Slide b) (hb : haze ≤ b) : Skid K := ⟨b,hb,0,u⟩

section
variable {k : Skid P} {M : K}

def Permits (b : Budget) (n j : ℕ) := b = thin → j ≤ n

theorem Track.permits {q n j u} (h : Track s q n M u) (r : Permits s.b n j)
    {t} (ht : t ∈ delta) : sob j (u t) ≲ₖ[s.b] M := by
  by_cases e : s.b = thin
  · exact (h.lower (r e)).bound ht
  · exact (schwartzCap_iff_sob.mp ((h.fine e).cap ht)).2 j

theorem Track.const {q n w} (hq : s.b ≠ thin → q = 0)
    (hw : Band q w) (h : ∀ j, Permits s.b n j → sob j w ≲ₖ[s.b] M) :
    Track s q n M (fun _ => w) where
  band _ := hw
  bound _ := h _ (fun _ => le_rfl)
  arc _ := .const _
  fine e := FogCap.const (schwartzCap_iff_sob.mpr ⟨hq e ▸ hw,
    fun j => h j (fun a => (e a).elim)⟩)

variable {q : ℝ} {u : P → K → Orbital}

theorem skid_orb (k : Skid P) (hq : k.b ≠ thin → q = 0)
    (c : Clear q (Function.uncurry u)) (hp : ∀ x, PeriodicAngle (u x))
    (h : ∀ ψ j, Permits k.b 5 j → sob j (u k.x ψ) ≲ₖ[k.b] M)
    (d : ∀ ψ j, Permits k.b 3 j → sob j (u k.x (ψ+k.run.a) - u k.x ψ) ≲ₖ[k.b] k.run.e * M) :
    Orb k.spot q M u where
  per := hp
  clear := c
  curl ψ := by
    have b φ := c.band (k.x,φ) trivial
    constructor
    · rintro (_|_)
      · exact .const hq (b (ψ+0)) (h _) (s := k.spot)
      · exact .const hq (b (ψ+k.run.a)) (h _) (s := k.spot)
    · change Track k.spot q 3 _ (fun _ => u k.x (ψ+k.run.a) - u k.x (ψ+0))
      rw [add_zero]
      exact .const hq ((b _).sub (b _)) (d _)

theorem Orb.start (h : Orb k.spot q M u) (ψ) {j} (r : Permits k.b 5 j) :
    sob j (u k.x ψ) ≲ₖ[k.b] M := by
  rw [←add_zero ψ]; exact ((h.curl ψ).tr false).permits r zero_mem_delta

theorem Orb.change (h : Orb k.spot q M u) (ψ) {j} (r : Permits k.b 3 j) :
    sob j (u k.x (ψ+k.run.a) - u k.x ψ) ≲ₖ[k.b] k.run.e * M := by
  nth_rw 2 [←add_zero ψ]; exact (h.curl ψ).diff.permits r zero_mem_delta

theorem skid_gem (k : Skid P) {f : P → K → K}
    (l : Lifts (Function.uncurry f)) (hp : ∀ x, PeriodicAngle (f x))
    (h : ∀ ψ, f k.x ψ ≲ₖ[k.b] M)
    (d : ∀ ψ, f k.x (ψ+k.run.a) - f k.x ψ ≲ₖ[k.b] k.run.e * M) : Gem k.spot M f := by
  apply gem_edge _ _ l hp <;> intro ψ <;> rw [Cart.size_k] <;> kgrow [h ψ,d ψ]

theorem skid_token (k : Skid P) {f : P → K} (l : Lifts f) (h : f k.x ≲ₖ[k.b] M) :
    Token k.spot M f :=
  skid_gem k (LiftsOn.id.fst.post l) (fun _ => .const _) (fun _ => h)
    (fun _ => by rw [sub_self]; exact .zero)

end

namespace Camp

/-- Pace `D` for working on the longitude solve, can take large.
We include the pairing comparison so as to work directly with
the shifted estimates of the Hartree theory (thus including even
the ghost-slot frequencies). -/
structure Pace (p : Camp T) (D : K) : Prop extends p.Standard where
  lower : 1 ≲ₖ[haze] D
  shift (c a) : (p.pair c).Near ((p.pair c).shift a) T.primary (D*a)
  m_step {i : Clr} : T.Play i → ∀ ψ a, p.m i (ψ+a) - p.m i ψ ≲ₖ[haze] D*a * (p.eps * T.mat i)
  f_step {i : Clr} : T.Play i → ∀ ψ a, p.f i (ψ+a) - p.f i ψ ≲ₖ[haze] D*a * (p.eps * p.F i)
  rest_step {i : Clr} : T.Play i → ∀ ψ a, p.rest i (ψ+a) - p.rest i ψ ≲ₖ[haze] D*a * T.pit i

structure Joint (p : P → Camp T) : Prop where
  std (x) : (p x).Standard
  pair (c) : Pairing.Joint (fun x => (p x).pair c) Set.univ T.primary
  m {i : Clr} : T.Play i → Lifts (fun w : P × K => (p w.1).m i w.2)
  share (l) : Lifts (fun x => (p x).share l)
  key (l r) : Lifts (fun x => (p x).key l r)
  star {i : Clr} : T.Play i → Lifts (fun x => (p x).star i)
  bonus {i : Clr} : T.Play i → Lifts (fun x => (p x).bonus i)
  rest {i : Clr} : T.Play i → Lifts (fun w : P × K => (p w.1).rest i w.2)

theorem joint_const (P R : Type) [Reps P R] {q : Camp T} (h : q.Standard) :
    Joint (fun _ : P => q) where
  std _ := h
  pair c := {
    radius := .const _
    freq := fun _ hi => LiftsOn.id.snd.post ((h.snd c).freq hi).lifts
    mass := fun _ hi => LiftsOn.id.snd.post ((h.snd c).mass hi).lifts }
  m hi := LiftsOn.id.snd.post (h.m_slow hi).lifts
  rest hi := LiftsOn.id.snd.post (h.rest_slow hi).lifts
  share _ := .const _
  key _ _ := .const _
  star _ := .const _
  bonus _ := .const _

namespace Joint
variable (h : Joint p)
include h

theorem f (hi : T.Play i) : Lifts (fun w : P × K => (p w.1).f i w.2) :=
  ((h.pair _).freq _ hi.pres).mono (fun _ _ => ⟨trivial,trivial⟩)

theorem chamber (c) :
    JointOK Hart.Theory.service.toCrew T.primary (fun x => (p x).pair c) Set.univ :=
  Hart.Theory.laws.joint (h.pair c) fun x _ => (h.std x).allowed c

theorem clear (hi : T.Play i) :
    Clear 0 (fun w : P × K => (p w.1).u i w.2) where
  lifts := ((h.chamber _).branch _ hi.pres).comp
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
    (fun _ _ => ⟨trivial,trivial⟩)
  band x _ := ((h.std x.1).branch _ |>.tame _ hi.pres x.2).band

theorem skid (k : Skid P) {D} (a : (p k.x).Pace D) (hd : k.run.Pays D) :
    Scene k.spot p := by
  unfold Slide.Pays at hd
  have mg {j} (hj : T.Play j) : Gem k.spot (T.mat j) (fun x => (p x).m j) :=
    skid_gem k (h.m hj) (fun x => ((h.std x).m_slow hj).periodic)
      (fun _ => (a.mass_local hj _).1.mono k.hb)
      (fun ψ => by kgrow [a.m_step hj ψ k.run.a,a.eps,k.hb,hd])
  have fg {j} (hj : T.Play j) : Gem k.spot ((p k.x).F j) (fun x => (p x).f j) :=
    skid_gem k (h.f hj) (fun x => ((h.std x).f_slow hj).periodic)
      (fun _ => (a.freq hj _).1.mono k.hb)
      (fun ψ => by kgrow [a.f_step hj ψ k.run.a,a.eps,k.hb,hd])
  refine {
    std := h.std
    sin := ?_
    cos := ?_
    mean_eq := fun _ b _ _ => by cases b <;> rfl
    m_gem := mg
    f_gem := fg
    u := ?_
    pair := h.pair
    share_gem := fun l => skid_token k (h.share l) ((a.share _).1.mono k.hb)
    key := fun l r => skid_token k (h.key l r) ((a.key l r).mono k.hb)
    same := fun b => by cases b <;> exact .rfl
    star_gem := fun hi => skid_token k (h.star hi) ((a.star hi).1.mono k.hb)
    rest := ?_
    bonus := fun hi => skid_token k (h.bonus hi) ((a.bonus hi).mono k.hb)
    m_dev := ?_
    f_dev := ?_ }
  · refine skid_gem k LiftsOn.id.snd.sin (fun _ => .sin)
      (fun ψ => by kgrow [K.abs_sin_le_one ψ]) (fun ψ => ?_)
    have z := K.abs_sin_sub_sin_le (ψ+k.run.a) ψ
    rw [add_sub_cancel_left] at z
    kgrow [z,a.lower,hd,k.hb]
  · refine skid_gem k LiftsOn.id.snd.cos (fun _ => .cos)
      (fun ψ => by kgrow [K.abs_cos_le_one ψ]) (fun ψ => ?_)
    have z := K.abs_cos_sub_cos_le (ψ+k.run.a) ψ
    rw [add_sub_cancel_left] at z
    kgrow [z,a.lower,hd,k.hb]
  · intro i hi
    refine skid_orb k (fun _ => rfl) (h.clear hi)
      (fun x => ((h.std x).branch _).periodic _ hi.pres) ?_ ?_
    · exact fun ψ j _ =>
        ((schwartzCap_iff_sob.mp ((a.branch _).tame _ hi.pres ψ)).2 j).up
    intro ψ j _
    exact (((schwartzCap_iff_sob.mp ((a.branch _).bound_shift (a.shift _ _) _ hi.pres ψ)).2 j).mono
      k.hb).trans (by rw [mul_one]; exact hd)
  · intro i hi
    exact skid_gem k (h.rest hi) (fun x => ((h.std x).rest_slow hi).periodic)
      (fun _ => (a.rest hi _).mono k.hb) (fun ψ =>
        ((a.rest_step hi ψ _).mono k.hb).trans (.mul hd .rfl))
  · intro i hi
    have g := (mg hi).sub (mg hi).mean
    refine skid_gem k g.lifts g.per (fun ψ => (a.m_dev hi ψ).mono k.hb) (fun ψ => ?_)
    rw [sub_sub_sub_cancel_right]
    exact ((a.m_step hi ψ _).mono k.hb).trans (.mul hd .rfl)
  · intro i hi
    have g := (fg hi).sub (fg hi).mean
    refine skid_gem k g.lifts g.per (fun ψ => (a.f_dev hi ψ).mono k.hb) (fun ψ => ?_)
    rw [sub_sub_sub_cancel_right]
    exact ((a.f_step hi ψ _).mono k.hb).trans (.mul hd .rfl)

variable {X S : Type} [Reps X S]

theorem comp {e : X → P} (he : Lifts e) : Joint (fun x => p (e x)) where
  std _ := h.std _
  pair c := {
    radius := he.post (h.pair c).radius
    freq := fun i hi => ((h.pair c).freq i hi).comp
      ((LiftsOn.id.fst.post he).pair LiftsOn.id.snd) (fun _ _ => ⟨trivial,trivial⟩)
    mass := fun i hi => ((h.pair c).mass i hi).comp
      ((LiftsOn.id.fst.post he).pair LiftsOn.id.snd) (fun _ _ => ⟨trivial,trivial⟩) }
  m hi := ((LiftsOn.id.fst.post he).pair LiftsOn.id.snd).post (h.m hi)
  share l := he.post (h.share l)
  key l r := he.post (h.key l r)
  star hi := he.post (h.star hi)
  bonus hi := he.post (h.bonus hi)
  rest hi := ((LiftsOn.id.fst.post he).pair LiftsOn.id.snd).post (h.rest hi)

end Joint

end Camp

theorem Scene.joint (a : Scene s p) : Camp.Joint p where
  std := a.std
  pair := a.pair
  m hi := (a.m hi).lifts
  share l := (a.share_gem l).tl
  key l r := (a.key l r).tl
  star hi := (a.star_gem hi).tl
  bonus hi := (a.bonus hi).tl
  rest hi := (a.rest hi).lifts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
