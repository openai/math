module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ChartAdd

/-!
# Twin carriers and their transverse block

Reflecting proof; ADS §hcell. Each carrier has two helicity slots in
our principal problem. Base masses in a camp are per slot (same base
mass for both); leading interaction fields see both slots. Thus, in
particular, for transverse variations the linearized field sees
the *average* variation: only this average should go into the
pinned Hartree solver. Here we relate chamber notation to that
solver; we include also the passive color, which can be a target
but not a source of the interaction. For probe calculations we
specialize the reduction to some twin responses (see
`Tray.Answer.together`, `Tray.Answer.detuning`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [Tied] [ModeTheory] [LinChangeTheory] [FourierTheory]
variable {T : Troupe}

section
variable {A : Type} [AddCommGroup A] [Module K A]

theorem halfPair_const (x : A) : halfPair (fun _ => x) = x := by
  unfold halfPair
  rw [← two_smul K,inv_smul_smul₀ two_ne_zero]

theorem halfPair_add (x y : Fin 2 → A) :
    halfPair (fun j => x j + y j) = halfPair x + halfPair y := by
  unfold halfPair
  rw [add_add_add_comm,smul_add]

theorem halfPair_smul (c : K) (x : Fin 2 → A) :
    halfPair (fun j => c • x j) = c • halfPair x := by
  unfold halfPair
  rw [← smul_add,smul_comm]

theorem halfPair_sub (x y : Fin 2 → A) :
    halfPair (fun j => x j - y j) = halfPair x - halfPair y :=
  eq_sub_iff_add_eq.mpr (by simp only [← halfPair_add, sub_add_cancel])

theorem halfPair_rev (x : Fin 2 → A) : halfPair (fun j => x j.rev) = halfPair x := by
  unfold halfPair
  rw [add_comm]; rfl

end

namespace Troupe

def duo (T : Troupe) (c : T.C) (v : Swarm) : States := halfPair (T.actors c v)

def Lineup (T : Troupe) (c : T.C) (v : Swarm) (w : States) : Prop :=
  ∀ x ∈ active T.primary, T.duo c v x = w x

end Troupe

namespace Camp

def bolt (p : Camp T) (c : T.C) (geo : GeoVec) : Hart.Pin :=
  (- (p.hop (T.pin c))⁻¹) • geo (T.pin c)

def Fastens (T : Troupe) (geo : GeoVec) : Prop := ∀ i, ¬ T.Pin i → geo i = 0

namespace Standard
variable {p : Camp T} (a : p.Standard)
variable {c : T.C} {v : Swarm} {w : States} {x : Species}
variable (h : T.Lineup c v w)
include a

local notation "u★" => p.states c
local notation "ι" => T.cast c x

include h in
theorem trade_pair (hx : x ∈ T.players) (ψ) :
    p.trade v [] ι ψ = p.hop ι • (p.pair c).exchange T.primary u★ w x ψ := by
  have e (j) (x) (hx : x ∈ active T.primary) :
      T.actors c p.uu j x = u★ x := p.u_cast _ (T.lo hx)
  have rflA (w : States) (x) (_ : x ∈ active T.primary) : w x = w x := rfl
  unfold Camp.trade onSlot
  rw [a.mass_potential,a.mass_potential,a.width_cast _ hx,p.u_cast _ hx,Camp.hop,T.line_cast _ hx]
  dsimp only
  rw [Pairing.exchange,
    ←Pairing.potential_congr _ _ _ _ _ h (rflA _),←Pairing.potential_congr _ _ _ _ _ (rflA _) h]
  simp only [Pairing.potential_congr _ _ _ _ _ (e _) (rflA _),
    Pairing.potential_congr _ _ _ _ _ (rflA _) (e _)]
  rw [Troupe.duo,halfPair,Pairing.potential_smul_w,Pairing.potential_add_w,
    Pairing.potential_smul_v,Pairing.potential_add_v,← smul_add,← smul_add,
    smul_smul,← div_eq_mul_inv,Fin.sum_univ_two,Fin.sum_univ_two]

theorem bolt_pin (c geo) :
    p.hop (T.pin c) • p.bolt c geo = -geo (T.pin c) := by
  rw [bolt,smul_smul,mul_neg,mul_inv_cancel₀ (a.hop_pos _).ne',neg_one_smul]

theorem click_pair {geo} (g : Fastens T geo) (hx : x ∈ T.players) (ψ) :
    p.click geo ι ψ =
      -(p.hop ι • (p.pair c).pinOp x ψ (p.bolt c geo) (u★ x ψ)) := by
  rw [click,p.u_cast _ hx,Pairing.pinOp]
  split
  · next e =>
      subst x
      unfold Troupe.press
      change (∑ k, _ • p.pole (T.pin c) ψ k _) = _
      rw [a.pole_pair,Finset.smul_sum,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have z := congrFun (a.bolt_pin c geo) k
      rw [Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Troupe.pin] at z
      rw [smul_smul,z,neg_smul,neg_neg]
  · next ne =>
      rw [smul_zero,neg_zero,g,T.press_zero]
      rintro ⟨d,eq⟩
      exact ne (by rw [←T.role_cast c hx,←eq,T.role_pin])

theorem diagonal_pair (hx : x ∈ T.players) (ψ w) :
    p.diagonal ι ψ w =
      p.hop ι • (p.pair c).diagonal T.primary u★ x ψ w := by
  rw [a.diagonal,T.room_cast _ hx,T.role_cast _ hx]

include h in
theorem transverse_pair {geo} (g : Fastens T geo)
    (hx : x ∈ T.players) (ψ b r s)
    (f : perp (p.u ι ψ) r = p.hop ι • perp (p.u ι ψ) s) :
    p.diagonal ι ψ b = perp (p.u ι ψ) (p.click geo ι ψ - p.trade v [] ι ψ + r) ↔
    (p.pair c).diagonal T.primary u★ x ψ b =
      perp (u★ x ψ) (s - (p.pair c).exchange T.primary u★ w x ψ -
        (p.pair c).pinOp x ψ (p.bolt c geo) (u★ x ψ)) := by
  rw [a.diagonal_pair hx,a.trade_pair h hx,a.click_pair g hx,
    perp_add,f,p.u_cast _ hx,
    ← smul_neg,← smul_sub,perp_smul,← smul_add,← perp_add]
  rw [show ∀ a b : Orbital, -a-b+s = s-b-a from fun _ _ => by abel]
  exact (smul_right_injective _ (a.hop_pos _).ne').eq_iff

include h in
theorem glance_pair :
    p.glance v (T.pin c) = p.share (c,false) • (p.pair c).moment u★ w := by
  funext k
  rw [Camp.glance,Fin.sum_univ_two,← integralZ_add,
    Pi.smul_apply,Pairing.moment,← integralZ_smul]
  refine integralZ_congr fun ψ _ => ?_
  rw [a.pole_pair,Troupe.pin,p.u_cast _ T.narrow,a.m_cast _ (narrow_active _),
    ← h _ (narrow_active _), Troupe.duo,halfPair]
  simp only [Pi.smul_apply,Pi.add_apply,Troupe.actors,kip2_real_right,kip2_add_right,
    KC.smul_re,KC.add_re,smul_eq_mul]
  rw [show Species.narrow.side = false from rfl]
  ring

end Standard
variable (p : Camp T)

/-- Transverse forcing once mass and frequency channels are known. -/
def shove (X Y : Chorus) (g : Swarm) : Swarm :=
  fun i j ψ => -p.knock X Y [] i ψ - p.target Y [] i j ψ - g i j ψ

/-- Splitting the solution as wave variation plus known longitudinal
projection. -/
def spliced (v g : Swarm) := v + p.parallel g

end Camp

variable {p : Camp T} {U : Tray T} {y z : Vars} {l : Bool} {i : Clr}

namespace Camp.Standard
variable (a : p.Standard)
include a

theorem ortho (hi : T.Play i) (ψ u) : kip2 (p.u i ψ) (across (p.u i ψ) u) = 0 := by
  rw [across,alongside,kip2_sub_right,kip2_smul_right,a.unit hi,mul_one,sub_self]

theorem normal (hi : U.has i)
    {q} (hq : 0 ≤ q) {j ψ} (hu : Band q (z.u i j ψ)) :
    kip2 (p.u i ψ) ((U.mark p l z).u i j ψ) = kip2 (p.u i ψ) (z.u i j ψ) := by
  have hb := (a.band (U.play hi) ψ).mono hq hq
  have t : Band q ((p.tangent z.u) i j ψ) := hu.sub (hb.const_smul (kip2 (p.u i ψ) (z.u i j ψ)))
  rw [U.mark_u _ _ _ hi,Pi.add_apply,Pi.add_apply,kip2_add_right,
    parallel,alongside,kip2_smul_right,a.unit (U.play hi),mul_one,
    stateRow,kip2_sub_right,a.ortho (U.play hi),
    a.diagonal_orth hq (U.play hi) t,sub_self,zero_add]

theorem splice_normal (hi : T.Play i) (ψ v g) {j}
    (e : kip2 (p.u i ψ) (v i j ψ) = 0) :
    kip2 (p.u i ψ) (p.spliced v g i j ψ) = kip2 (p.u i ψ) (g i j ψ) := by
  simp [spliced,parallel,alongside,kip2_add_right,e,kip2_smul_right,a.unit hi]

end Camp.Standard

namespace Tray

/-- The transverse row once the normal component agrees. -/
theorem transverse (hi : U.has i) {j ψ}
    (e : kip2 (p.u i ψ) (z.u i j ψ) = kip2 (p.u i ψ) (y.u i j ψ)) :
    (U.mark p l z).u i j ψ = y.u i j ψ ↔
    let v := p.tangent z.u
    p.diagonal i ψ (v i j ψ) =
      perp (p.u i ψ) (p.click z.geo i ψ - p.trade v [] i ψ + p.shove z.m z.f y.u i j ψ) := by
  rw [mark_u _ _ _ _ hi,Pi.add_apply,Pi.add_apply,
    Camp.stateRow,Camp.source,Camp.parallel,alongside,e]
  dsimp only [Camp.shove]
  rw [show ∀ a b c d e : Orbital, a - c + (-b - d - e) = (a - (b + c) - d) - e from
    fun _ _ _ _ _ => by abel, perp_sub]
  rw [← eq_sub_iff_add_eq]
  change _ - _ = perp _ _ ↔ _
  rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm (perp _ _)]; exact eq_comm

namespace Answer
variable (h : U.Answer p l y z)
include h

theorem normal (a : p.Standard) (i j ψ) :
    kip2 (p.u i ψ) (z.u i j ψ) = kip2 (p.u i ψ) (y.u i j ψ) := by
  rw [← h.eq]
  by_cases g : U.has i
  · exact (a.normal g zero_le_one ((h.room.lace i j).band ψ)).symm
  · rw [(h.room.off g).2.2.1, ((U.marked _ _ _).off g).2.2.1]

theorem across (a : p.Standard) (b : p.Across y) : p.Across z :=
  fun i hi j ψ => (h.normal a _ _ _).trans (b i hi j ψ)

theorem tangent_eq (b : p.Across z) : p.tangent z.u = z.u := by
  funext i j ψ
  rw [Camp.tangent, Mem.across, alongside]
  by_cases g : U.has i
  · rw [b _ (U.play g),zero_smul,sub_zero]
  · simp [(h.room.off g).2.2.1]

theorem fastens : Camp.Fastens T z.geo := fun _ => h.room.geo_off

end Answer
end Tray

namespace Camp
variable (p)

theorem ratio_zero : p.ratio 0 = 0 := by funext i j ψ; simp [ratio]

theorem shrink_zero : p.shrink 0 = 0 := by funext i j ψ; simp [shrink,ratio_zero]

theorem knock_zero (d i ψ) : p.knock 0 0 d i ψ = 0 := by
  rw [knock,shrink_zero,mul_zero,onSlot,onSlot,T.mass_zero_m,T.mass_zero_m,zero_add]

theorem target_zero (d i j ψ) : p.target 0 d i j ψ = 0 := by simp [target,shrink_zero]

theorem chorus_zero (S l ψ) : p.chorus S 0 l ψ = 0 := by simp [chorus,classic_zero]

end Camp

/-! ## Twin data -/

/-- Equality under exchanging the helicities (carrier data only). -/
structure Twin (z : Vars) : Prop where
  m (i j k) : z.m i j = z.m i k
  f (i j k) : z.f i j = z.f i k
  u (i j k) : z.u i j = z.u i k

theorem Twin.lineup (h : Twin z) (T : Troupe) (c j) :
    T.Lineup c z.u (T.actors c z.u j) := by
  unfold Troupe.Lineup Troupe.duo
  have e : T.actors c z.u = fun _ => T.actors c z.u j :=
    funext fun _ => funext fun _ => h.u _ _ _
  rw [e,halfPair_const]
  intros; rfl

namespace Tray.Answer

variable (h : U.Answer p l y z)
include h

theorem holds : U.Holds y := by rw [← h.eq]; exact U.marked ..

theorem swap : U.Answer p l (exchange Fin.revPerm y) (exchange Fin.revPerm z) where
  room := h.room.swap
  eq := by rw [mark_exchange,h.eq]

theorem twin [LinearTheory] {D k} (a : p.Pace D) (g : p.RegularStatic k) (b : l ≤ !T.primary)
    (e : Twin y) : Twin z := by
  have u : exchange Fin.revPerm y = y :=
    Vars.ext (by funext i j; exact e.m ..) (by funext i j; exact e.f ..)
      (by funext i j; exact e.u ..) rfl rfl rfl (by simp [exchange,h.holds.harm]; rfl)
  have v : exchange Fin.revPerm z = z :=
    LinearTheory.unique a g b (by rw [← u]; exact h.swap) h
  constructor
  all_goals
    intro i j j'
    by_cases hj : j = j'
    · rw [hj]
    have ej : j = Fin.revPerm j' := by fin_cases j <;> fin_cases j' <;> first | rfl | contradiction
    rw [ej]
  · exact congrArg (fun z : Vars => z.m i j') v
  · exact congrArg (fun z : Vars => z.f i j') v
  · exact congrArg (fun z : Vars => z.u i j') v

theorem actors_wave (t : Twin z) (c j) :
    ActiveWave T.primary 1 (T.actors c z.u j) where
  lifts _ _ := (h.room.lace _ _).lifts
  periodic _ _ := (h.room.lace _ _).periodic
  band _ _ := (h.room.lace _ _).band
  half x hx ψ y := by
    have a := h.room.u (T.cast c x) j ψ
    rw [t.u _ j.rev j,T.role_cast _ (T.lo hx),Wing] at a
    rw [Troupe.actors,a,Pi.smul_apply,mirror_apply,axis1]

/-- Pure responses solve the Hartree transverse system each chamber. -/
theorem together (a : p.Standard) (t : Twin z) (b : p.Across z)
    (m : z.m = 0) (f : z.f = 0) (g : y.geo = 0) {c j} {r : States}
    (e : ∀ x ∈ active T.primary, ∀ ψ, let i := T.cast c x;
      -y.u i j ψ = p.hop i • perp (p.u i ψ) (r x ψ)) :
    (p.pair c).Solves T.primary (p.states c) r 0 (T.actors c z.u j) (p.bolt c z.geo) where
  tangent x hx ψ := by rw [←p.u_cast c (T.lo hx)]; exact b _ (T.live_cast c hx).play j ψ
  station x hx ψ := by
    have i := U.earn (T.live_cast c hx)
    have q := (transverse (l := l) i (h.normal a _ j ψ)).mp (by rw [h.eq])
    rw [h.tangent_eq b,m,f] at q
    refine (a.transverse_pair (t.lineup T c j) h.fastens (T.lo hx) _ _ _ _ ?_).mp q
    rw [Camp.shove,p.knock_zero,p.target_zero,neg_zero,sub_zero,zero_sub,e x hx ψ,perp_smul]
    rw [perp, show kip2 (p.u (T.cast c x) ψ) (perp _ _) = 0 from a.ortho (U.play i) _ _,
      zero_smul,sub_zero]
  pin := by
    have q := U.mark_geo p l z (T.pinned c)
    rw [h.eq, g, Pi.zero_apply, h.tangent_eq b, a.glance_pair (t.lineup T c j)] at q
    exact (smul_eq_zero.mp q.symm).resolve_left (a.share_pos _).ne'

/-- Detuning identity for pure transverse solutions. One may use the
same identity when `x` is the satellite. -/
theorem detuning (a : p.Standard) (b : p.Across z)
    (m : z.m = 0) (f : z.f = 0) {c w x}
    (t : T.Lineup c z.u w)
    (hx : x ∈ T.players) (hi : U.has (T.cast c x)) (j ψ) :
    let i := T.cast c x
    z.nu i / p.f i ψ =
      -y.m i j ψ - z.b -
        p.hop i * (kip2 (p.u i ψ) ((p.pair c).exchange T.primary (p.states c) w x ψ)).re := by
  rw [← h.eq]
  dsimp only
  rw [U.mark_m _ _ _ hi,h.tangent_eq b,m,f,Camp.massRow]
  rw [Camp.pitchfork,Camp.voice,Camp.source,p.chorus_zero,p.knock_zero,
    zero_add,a.trade_pair t hx,kip2_real_right,KC.smul_re,
    show (0 : Chorus) _ j ψ = 0 from rfl,zero_mul]
  ring

end Tray.Answer

/-! ## Axial symmetry -/

theorem rest_of_fixed (h : z.harm = 0) (e : ∀ a, z.turn a = z) : z.Rest where
  harm := h
  m i j ψ := by
    have q := congrArg (fun z : Vars => z.m i j ψ) (e ψ)
    simpa [Vars.turn] using q.symm
  f i j ψ := by
    have q := congrArg (fun z : Vars => z.f i j ψ) (e ψ)
    simpa [Vars.turn] using q.symm
  u i j ψ := by
    have q := congrArg (fun z : Vars => z.u i j ψ) (e ψ)
    simpa [Vars.turn] using q.symm
  geo i := by
    have q (k) := congrArg (fun z : Vars => z.geo i k) (e K.pi)
    have h := q 2
    have g := q 3
    simp [Vars.turn,GeoVec.turn] at h g
    constructor <;> linarith

namespace Tray

theorem Twist.freq_zero (h : U.Twist z) (r : z.Rest) : z.f = 0 := by
  funext i j ψ
  have e := h.mean i j
  rw [funext (r.f i j),circleZ_const] at e
  exact (r.f _ _ _).trans e

namespace Answer
variable (h : U.Answer p l y z)
include h

theorem energy (i j) : integralZ circleZ (z.m i j) = y.nu i / 2 := by
  by_cases g : U.has i
  · rw [← h.eq, mark_nu _ _ _ _ g,h.room.energy]
  · rw [(h.room.off g).1,(h.holds.off g).2.2.2]
    simp
    exact circleZ_const 0

theorem mass_zero (r : z.Rest) (g : y.nu = 0) : z.m = 0 := by
  funext i j ψ
  have e := h.energy i j
  rw [funext (r.m i j),circleZ_const,g,Pi.zero_apply,zero_div] at e
  exact (r.m _ _ _).trans e

theorem rest [LinearTheory] {D k} (a : p.Pace D)
    (s : ∀ t, p.Shifted t p)
    (g : p.RegularStatic k) (b : l ≤ !T.primary) (e : y.Rest) :
    z.Rest := by
  refine rest_of_fixed h.room.harm (fun t => ?_)
  have h' := LinearTheory.shift a.toStandard a.toStandard (s (-t)) h
  rw [neg_neg, e.turn t] at h'
  exact LinearTheory.unique a g b h' h

end Answer
end Tray

theorem Camp.Standard.shifted (a : p.Standard) (g : T.primary = true) (t) :
    p.Shifted t p where
  m hi ψ := (a.m_free (.inr g) hi ψ).symm
  f hi ψ := (a.f_free (.inr g) hi ψ).symm
  u hi ψ := (a.u_free (.inr g) hi ψ).symm
  h hi ψ := (a.h_free (.inr g) hi ψ).symm
  relative hi ψ := (a.relative_free (.inr g) hi ψ).symm
  key := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
