module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Ledger

/-!
# The transverse chord

Transverse part of the linear solver (reflecting proof, ADS §hcell).
Once increments of mass and frequency have been assigned, we have
to solve the transverse system. Average the equations of the two
helicities to obtain a system on each chamber with one wave per
active species; this is the pinned problem handled by the Hartree
theory. For the difference between helicities we need only the diagonal
block; for a passive species too, once we already know the change in
the field.

* Structural results, including how to assemble solutions
  and check uniqueness (`Tray.Locus.nil`).
* `Run`: parameters for a longitudinal estimate. Solver with
  estimates: see `SceneInput.stage`.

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

variable {T : Troupe}

namespace Camp
variable {p : Camp T}

/-- One diagonal equation on the transverse increment. -/
structure Stroke (p : Camp T) (i : Clr) (ψ : K) (r v : Orbital) : Prop where
  tangent : kip2 (p.u i ψ) v = 0
  station : p.diagonal i ψ v = perp (p.u i ψ) r

namespace Stroke
variable {i : Clr} {ψ : K} {r s v w : Orbital}

theorem combo (h : p.Stroke i ψ r v) (g : p.Stroke i ψ s w) (c : K) :
    p.Stroke i ψ (r + c • s) (v + c • w) where
  tangent := by rw [kip2_add_right,kip2_real_right,h.tangent,g.tangent,smul_zero,add_zero]
  station := by
    rw [show p.diagonal i ψ (v+c • w) = _ from (Combo.diagonal rfl p i ψ).eq,
      h.station,g.station,perp_add,perp_smul]

theorem zero : p.Stroke i ψ 0 0 where
  tangent := by simp
  station := by
    rw [perp_zero]
    have e := (Combo.diagonal (Combo.zero (c := 1)) p i ψ).eq
    rw [one_smul] at e
    exact add_eq_left.mp e.symm

theorem add (h : p.Stroke i ψ r v) (g : p.Stroke i ψ s w) :
    p.Stroke i ψ (r+s) (v+w) := by simpa using h.combo g 1

theorem sub (h : p.Stroke i ψ r v) (g : p.Stroke i ψ s w) :
    p.Stroke i ψ (r-s) (v-w) := by simpa [sub_eq_add_neg] using h.combo g (-1)

theorem smul (h : p.Stroke i ψ r v) (c : K) : p.Stroke i ψ (c • r) (c • v) := by
  simpa using zero.combo h c

theorem half {r v : Fin 2 → Orbital} (h : ∀ j, p.Stroke i ψ (r j) (v j)) :
    p.Stroke i ψ (halfPair r) (halfPair v) :=
  ((h 0).add (h 1)).smul _

end Stroke

theorem Stroke.kill {i ψ v} (h : p.Stroke i ψ 0 v)
    (a : p.Standard) (hi : T.Play i) (b : Band 1 v) : v = 0 := by
  have s := (a.regular (T.room i)).solo (ψ := ψ) (y := 0) ⟨zero_le_one, le_rfl⟩ hi.pres .zero
  have g {w} (k : p.Stroke i ψ 0 w) (d : Band 1 w) := s.unique d k.tangent (by
    rw [perp_zero]
    have e := k.station
    rw [a.diagonal,perp_zero] at e
    exact (smul_eq_zero.mp e).resolve_left (a.hop_pos _).ne')
  exact (g h b).trans (g Stroke.zero .zero).symm

theorem Stroke.unique {i ψ r v w} (h : p.Stroke i ψ r v) (g : p.Stroke i ψ r w)
    (a : p.Standard) (hi : T.Play i) (b : Band 1 v) (c : Band 1 w) : v = w := by
  have k := h.sub g
  rw [sub_self] at k
  exact sub_eq_zero.mp (k.kill a hi (b.sub c))

namespace Standard
variable (a : p.Standard) {i : Clr}
include a

theorem u_per (hi : T.Play i) : PeriodicAngle (p.u i) :=
  (a.branch _).periodic _ hi.pres

theorem width_per (hi : T.Play i) : PeriodicAngle (p.width i) :=
  fun ψ _ hk => congrArg (T.width (T.line i)) ((a.f_slow hi).periodic ψ hk)

theorem field_per (d l b v) :
    PeriodicAngle (fun ψ => p.field d l b ψ v) := by
  intro ψ k hk
  beta_reduce
  rw [Camp.field,←T.mass_shift]
  refine T.mass_congr _ _ _ _ _ _ fun k e _ => ?_
  have g := ((T.mem_live _).mp e).play
  exact ⟨funext fun _ => funext fun _ => a.width_per g _ hk,
    funext fun _ => funext fun _ => (a.m_slow g).periodic _ hk,
    funext fun _ => funext fun _ => a.u_per g _ hk,
    funext fun _ => funext fun _ => a.u_per g _ hk⟩

theorem wall_per (hi : T.Play i) (d) :
    PeriodicAngle (p.wall d i) := by
  intro ψ k hk
  funext v
  change p.field _ _ (p.width i _) _ v = _
  rw [a.width_per hi ψ hk]
  exact a.field_per _ _ _ _ ψ hk

theorem diagonal_per (hi : T.Play i) :
    PeriodicAngle (p.diagonal i) := by
  intro ψ k hk
  funext v
  unfold Camp.diagonal Camp.cost Camp.expect
  rw [a.wall_per hi _ ψ hk,a.u_per hi ψ hk]

theorem stroke_per (hi : T.Play i) {r v}
    (h : ∀ ψ, p.Stroke i ψ (r ψ) (v ψ)) (hr : PeriodicAngle r)
    (b : ∀ ψ, Band 1 (v ψ)) : PeriodicAngle v := by
  intro ψ k hk
  refine (h _).unique ?_ a hi (b _) (b _)
  constructor
  · rw [a.u_per hi ψ hk]; exact (h ψ).tangent
  · rw [a.diagonal_per hi ψ hk,a.u_per hi ψ hk,hr ψ hk]
    exact (h ψ).station

theorem stroke_wing (hi : T.Play i) {ψ r r' v v'}
    (h : p.Stroke i ψ r v) (h' : p.Stroke i (ψ+K.pi) r' v')
    (hr : Clasp (T.role i).parity r r') (b : Band 1 v) (b' : Band 1 v') :
    Wing 1 (T.role i).parity v v' := by
  have g : Clasp (T.role i).parity v _ := ⟨b,rfl⟩
  have e := a.clasp hi ψ
  have s := T.parity i
  exact h'.unique ⟨(e.kip g s).trans h.tangent,by
    rw [(a.diagonal_clasp hi ψ g).wing.eq,h.station]
    exact (e.across hr s).wing.eq.symm⟩
    a hi b' ((mirror_band 1 b).const_smul (T.role i).parity)

end Standard
end Camp

/-! ## Mean equations -/

def unison (v : Sheets) : K → Orbital := halfPair v

theorem unison_apply (v : Sheets) (ψ) :
    unison v ψ = halfPair (fun j => v j ψ) := rfl

theorem unison_const (v) : unison (fun _ => v) = v := halfPair_const _

theorem Wings.ato {s} {v : Sheets} (h : Wings s v) (ψ) :
    Wing 1 s (unison v ψ) (unison v (ψ+K.pi)) := by
  nth_rw 2 [unison_apply]
  rw [← halfPair_rev]
  exact ((h 0 ψ).add (h 1 ψ)).smul _

theorem Wings.mean {s} {v : Sheets} (h : Wings s v) :
    Wings s (fun _ => unison v) := fun _ ψ => h.ato ψ

theorem lace_mean {q} {v : Sheets} (h : ∀ j, Laced q (v j)) :
    Laced q (unison v) where
  periodic := .smul (.const ((2 : K)⁻¹)) ((h 0).periodic.add (h 1).periodic)
  lifts := .smul (.const ((2 : K)⁻¹)) ((h 0).lifts.add (h 1).lifts)
  band _ := (((h 0).band _).add ((h 1).band _)).const_smul ((2 : K)⁻¹)

namespace Troupe

theorem active_mean {v : Swarm} {q}
    (b : ∀ i, T.Live i → ∀ j, Laced q (v i j))
    (h : ∀ i, T.Live i → Wings (T.role i).parity (v i))
    (c) : ActiveWave T.primary q (T.duo c v) where
  lifts _ hx := (lace_mean (b _ (T.live_cast _ hx))).lifts
  periodic _ hx := (lace_mean (b _ (T.live_cast _ hx))).periodic
  band _ hx := (lace_mean (b _ (T.live_cast _ hx))).band
  half x hx ψ y := by
    change unison (v (T.cast c x)) _ y = _
    rw [((h _ (T.live_cast _ hx)).ato ψ).eq,T.role_cast _ (T.lo hx),
      Pi.smul_apply,mirror_apply,axis1]
    rfl

def Same (T : Troupe) (v w : Swarm) : Prop :=
  ∀ i, T.Live i → unison (v i) = unison (w i)

theorem Same.lineup {v w} (s : T.Same v w) (c) : T.Lineup c v (T.duo c w) :=
  fun _ hx => s _ (T.live_cast c hx)

theorem line_self (T : Troupe) (c v) : T.Lineup c v (T.duo c v) := fun _ _ => rfl

def route (T : Troupe) (w : T.C → States) : Swarm :=
  fun i _ => w (T.room i) (T.role i)

theorem line_route (T : Troupe) (c w) : T.Lineup c (T.route w) (w c) := by
  intro x hx
  change unison (T.route w (T.cast c x)) = _
  unfold route
  rw [unison_const,T.room_cast _ (T.lo hx),T.role_cast _ (T.lo hx)]

end Troupe

namespace Camp

variable {i : Clr}
variable (p : Camp T)

/-- Common input to the two helicities. -/
def chord (v : Swarm) (g : GeoVec) (i : Clr) (ψ : K) :=
  p.click g i ψ - p.trade v [] i ψ

/-- Changing normalization of forces. -/
def cueing (r : Swarm) : Swarm :=
  fun i => (p.hop i)⁻¹ • r i

def fixing (η : GeoVec) (c : T.C) :=
  (p.share (c,false))⁻¹ • η (T.pin c)

def brace (w : T.C → Hart.Pin) : GeoVec :=
  fun i => if T.Pin i then -(p.hop i • w (T.room i)) else 0

theorem fast_brace (w) : Fastens T (p.brace w) := fun _ hi => ite_eq_right hi

/-- Solving at the level of averages on live slots. -/
structure Theme (r : Swarm) (η : GeoVec) (v : Swarm) (g : GeoVec) : Prop where
  fastens : Fastens T g
  pin {i : Clr} : T.Pin i → p.glance v i = η i
  stroke {i : Clr} : T.Live i → ∀ ψ,
    p.Stroke i ψ (p.chord v g i ψ + unison (r i) ψ) (unison (v i) ψ)

namespace Standard

variable {p} (a : p.Standard) {v : Swarm} {g : GeoVec}
include a

theorem brace (c w) : p.bolt c (p.brace w) = w c := by
  rw [bolt,Camp.brace,ite_eq_left (T.pinned c),T.room_pin,
    neg_smul,smul_neg,neg_neg,inv_smul_smul₀ (a.hop_pos _).ne']

theorem chord {w} (s : T.Same v w) (hi : T.Play i) (g) (ψ) :
    p.chord v g i ψ = p.chord w g i ψ := by
  obtain ⟨c,x,hx,rfl⟩ := hi
  unfold Camp.chord
  rw [a.trade_pair (s.lineup _) hx,a.trade_pair (T.line_self _ _) hx]

theorem glance {w} (s : T.Same v w) (hi : T.Pin i) :
    p.glance v i = p.glance w i := by
  obtain ⟨c,rfl⟩ := hi
  rw [a.glance_pair (s.lineup _), a.glance_pair (T.line_self _ _)]

theorem pay (c) (r) (x) (ψ) :
    let i := T.cast c x
    unison (r i) ψ = p.hop i • T.duo c (p.cueing r) x ψ := by
  dsimp only
  change _ = _ • unison (_ • _) ψ
  have e (k : K) b : unison (k • b) = k • unison b := halfPair_smul ..
  rw [e,Pi.smul_apply,smul_inv_smul₀ (a.hop_pos _).ne']

variable {r : Swarm} {η : GeoVec} {w : T.C → States}

/-- The pinned transverse equations live exactly in the mean slot. -/
theorem theme (f : Fastens T g) (l : ∀ c, T.Lineup c v (w c)) :
    p.Theme r η v g ↔
      ∀ c, (p.pair c).Solves T.primary (p.states c)
        (T.duo c (p.cueing r)) (p.fixing η c) (w c) (p.bolt c g) := by
  have L c x hx : unison (v (T.cast c x)) = w c x := l c x hx
  have st c x (hx : x ∈ active T.primary) (ψ) := a.transverse_pair (l c) f
    (T.lo hx) ψ (w c x ψ) (unison (r (T.cast c x)) ψ) (T.duo c (p.cueing r) x ψ)
    (by rw [a.pay c r x ψ,perp_smul])
  have pin c : p.glance v (T.pin c) = η (T.pin c) ↔
      (p.pair c).moment (p.states c) (w c) = p.fixing η c := by
    rw [a.glance_pair (l c),fixing,eq_inv_smul_iff₀ (a.share_pos _).ne']
  constructor
  · intro h c
    refine ⟨?_,?_,(pin c).mp (h.pin (T.pinned c))⟩
    · intro x hx ψ
      rw [← L _ _ hx, ← p.u_cast _ (T.lo hx)]
      exact (h.stroke (T.live_cast c hx) ψ).tangent
    intro x hx ψ
    apply (st c x hx ψ).mp
    rw [←L _ _ hx]
    exact (h.stroke (T.live_cast c hx) ψ).station
  · intro h
    refine ⟨f, ?_, ?_⟩
    · rintro _ ⟨c,rfl⟩
      exact (pin c).mpr (h c).pin
    · suffices z : ∀ c x, x ∈ active T.primary → ∀ ψ,
          let i := T.cast c x
          p.Stroke i ψ (p.chord v g i ψ + unison (r i) ψ) (unison (v i) ψ) by
        intro i hi ψ
        rw [←hi.play.cast]
        exact z _ _ hi.role _
      intro c x hx ψ
      dsimp only
      rw [L _ _ hx]
      exact ⟨by rw [p.u_cast _ (T.lo hx)]; exact (h c).tangent _ hx ψ,
        (st _ _ hx _).mpr ((h c).station _ hx ψ)⟩

theorem composing {k : T.C → Hart.Pin}
    (h : ∀ c, (p.pair c).Solves T.primary (p.states c)
      (T.duo c (p.cueing r)) (p.fixing η c) (w c) (k c)) :
    p.Theme r η (T.route w) (p.brace k) :=
  (a.theme (p.fast_brace _) (fun c => T.line_route c w)).mpr
    (fun c => by rw [a.brace]; exact h c)

end Standard

theorem chord_nil (i ψ) : p.chord 0 0 i ψ = 0 := by
  unfold chord click trade onSlot
  rw [Pi.zero_apply, T.press_zero,T.mass_zero_v,T.mass_zero_w]
  simp

theorem theme_nil : p.Theme 0 0 0 0 where
  fastens _ _ := rfl
  pin _ := by
    funext k
    simp [glance]
  stroke _ ψ := by
    rw [p.chord_nil,zero_add]
    change p.Stroke _ _ (unison (fun _ => 0) _) (unison (fun _ => 0) _)
    rw [unison_const]
    exact .zero

theorem Theme.nil {p : Camp T} {v g} (h : p.Theme 0 0 v g) (a : p.Standard)
    (wave : ∀ c, ActiveWave T.primary 1 (T.duo c v)) :
    T.Same v 0 ∧ g = 0 := by
  have zero (c) : ActiveWave T.primary 1 (T.duo c 0) :=
    Troupe.active_mean (fun _ _ _ => ⟨.const _,.const _,fun _ => .zero⟩)
      (fun _ _ _ _ => .zero) c
  have q (c) : (∀ x ∈ active T.primary, T.duo c v x = T.duo c 0 x) ∧
      g (T.pin c) = 0 := by
    have s := (a.regular c).trans (p.fixing 0 c) (y := T.duo c (p.cueing 0)) ⟨zero_le_one, le_rfl⟩
      (by rw [show p.cueing 0 = 0 from funext fun i => by simp [cueing]]; exact zero c)
    have ⟨b,d⟩ := s.unique (wave c) ((a.theme h.fastens (fun c => T.line_self c v)).mp h c)
    have ⟨e,f⟩ := s.unique (zero c)
      ((a.theme p.theme_nil.fastens (fun c => T.line_self c 0)).mp p.theme_nil c)
    exact ⟨fun x hx => (b x hx).trans (e x hx).symm,
      smul_right_injective _ (neg_ne_zero.mpr (inv_ne_zero (a.hop_pos (T.pin c)).ne'))
        (d.trans f.symm)⟩
  constructor
  · intro i hi
    rw [←hi.play.cast]
    exact (q _).1 _ hi.role
  · funext i
    by_cases hi : T.Pin i
    · obtain ⟨c,rfl⟩ := hi; exact (q c).2
    exact h.fastens _ hi

/-- Both helicities. -/
structure Performance (U : Tray T) (r : Swarm) (η : GeoVec) (v : Swarm)
    (g : GeoVec) : Prop where
  fastens : Fastens T g
  pin {i : Clr} : T.Pin i → p.glance v i = η i
  stroke {i : Clr} : U.has i → ∀ j ψ,
    p.Stroke i ψ (p.chord v g i ψ + r i j ψ) (v i j ψ)

namespace Performance
variable {p} {U : Tray T} {r v : Swarm} {η g : GeoVec}

theorem theme (h : p.Performance U r η v g) : p.Theme r η v g where
  fastens := h.fastens
  pin := h.pin
  stroke hi ψ := by
    have e := Stroke.half (fun j => h.stroke (U.earn hi) j ψ)
    rw [halfPair_add,halfPair_const] at e
    exact e

theorem nil (h : p.Performance U 0 0 v g) (a : p.Standard)
    (l : ∀ i, U.has i → ∀ j, Laced 1 (v i j))
    (w : ∀ i, T.Live i → Wings (T.role i).parity (v i)) :
    (∀ i, U.has i → v i = 0) ∧ g = 0 := by
  obtain ⟨s,rfl⟩ := h.theme.nil a (Troupe.active_mean (fun _ hi => l _ (U.earn hi)) w)
  refine ⟨fun i hi => ?_,rfl⟩
  funext j ψ
  have e := h.stroke hi j ψ
  rw [a.chord s (U.play hi),p.chord_nil,zero_add] at e
  exact e.kill a (U.play hi) ((l _ hi j).band ψ)

end Performance

/-! ## Assembling -/

/-- Adjust each helicity around the already constructed mean wave,
using just diagonal solutions. -/
def interlude (base d : Sheets) : Sheets :=
  fun j => unison base + (d j - unison d)

theorem unison_interlude (base d) : unison (interlude base d) = unison base := by
  unfold interlude
  simp [unison,halfPair_add,halfPair_sub,halfPair_const]

/-- Extension condition, live or passive. For a live color we
supplement our mean by a centered correction. For a passive color
we must also send the live response to it. -/
def Coda (r w : Swarm) (g : GeoVec) (i : Clr) (v : Sheets) : Prop :=
  if T.Live i then
    ∃ d : Sheets, (∀ j ψ, p.Stroke i ψ (r i j ψ) (d j ψ)) ∧
      v = interlude (w i) d
  else ∀ j ψ, p.Stroke i ψ (p.chord w g i ψ + r i j ψ) (v j ψ)

theorem Theme.coda {p : Camp T} {U : Tray T} {r w v : Swarm} {η g}
    (h : p.Theme r η w g) (a : p.Standard)
    (f : ∀ i, U.has i → p.Coda r w g i (v i)) :
    p.Performance U r η v g := by
  have s : T.Same v w := by
    intro i hi
    obtain ⟨_,_,e⟩ := (ite_eq_left hi).mp (f i (U.earn hi))
    rw [e,unison_interlude]
  refine ⟨h.fastens,fun hi => (a.glance s hi).trans (h.pin hi),?_⟩
  intro i hi j ψ
  rw [a.chord s (U.play hi)]
  have t := f i hi
  rw [Coda] at t
  split at t
  · next hi =>
      obtain ⟨d,u,e⟩ := t
      rw [e]
      have m : p.Stroke i ψ (unison (r i) ψ) (unison d ψ) :=
        Stroke.half (fun j => u j ψ)
      have z := (h.stroke hi ψ).add ((u j ψ).sub m)
      rw [add_assoc,add_sub_cancel] at z
      exact z
  · exact t j ψ

end Camp

open Camp

namespace Tray

/-- Solved transverse and pinning rows. -/
structure Locus (U : Tray T) (p : Camp T) (l : Bool) (y z : Vars) : Prop where
  u : (U.mark p l z).u = y.u
  geo : (U.mark p l z).geo = y.geo

variable {U : Tray T} {p : Camp T} {l : Bool} {y z : Vars}

theorem performance (a : p.Standard)
    {v : Swarm} (off : ∀ i, ¬ U.has i → v i = 0)
    (h : p.Performance U (p.shove z.m z.f y.u) y.geo v z.geo)
    (e : z.u = p.spliced v y.u)
    (c : U.Holds y) :
    U.Locus p l y z := by
  have ok (i) (hi : U.has i) (j ψ) : kip2 (p.u i ψ) (z.u i j ψ) = kip2 (p.u i ψ) (y.u i j ψ) := by
    rw [e]
    exact a.splice_normal (U.play hi) _ _ _ (h.stroke hi j ψ).tangent
  have tangent : p.tangent z.u = v := by
    funext i j ψ
    rw [Camp.tangent,across,alongside]
    by_cases hi : U.has i
    · rw [ok i hi,e]
      exact add_sub_cancel_right ..
    · simp [e,spliced,parallel,alongside,off i hi,(c.off hi).2.2.1]
  constructor
  · funext i
    by_cases hi : U.has i
    · funext j ψ
      rw [transverse hi (ok i hi j ψ),tangent]
      exact (h.stroke hi j ψ).station
    · rw [((U.marked p l z).off hi).2.2.1,(c.off hi).2.2.1]
  · funext i
    by_cases hi : T.Pin i
    · rw [mark_geo _ _ _ _ hi,tangent]
      exact h.pin hi
    · rw [(U.marked p l z).geo_off hi,c.geo_off hi]

namespace Locus

theorem sub (h : U.Locus p l y z) {y' z'} (g : U.Locus p l y' z') :
    U.Locus p l (y-y') (z-z') where
  u := by rw [mark_sub,Vars.sub_u,Vars.sub_u,h.u,g.u]
  geo := by rw [mark_sub,Vars.sub_geo,Vars.sub_geo,h.geo,g.geo]

theorem nil (h : U.Locus p l 0 z)
    (a : p.Standard) (r : U.Room 1 z)
    (m : z.m = 0) (f : z.f = 0) :
    z.u = 0 ∧ z.geo = 0 := by
  have tangent (i) (hi : U.has i) (j ψ) : kip2 (p.u i ψ) (z.u i j ψ) = 0 := by
    rw [←a.normal (l := l) hi zero_le_one (r.band i j ψ),h.u]
    simp
  have e : p.tangent z.u = z.u := by
    funext i j ψ
    rw [Camp.tangent,across,alongside]
    by_cases hi : U.has i
    · rw [tangent i hi,zero_smul,sub_zero]
    · simp [(r.off hi).2.2.1]
  have k : p.Performance U 0 0 z.u z.geo := by
    refine ⟨fun _ => r.geo_off,?_,?_⟩
    · intro i hi
      rw [←e,← mark_geo U p l z hi,h.geo]
      rfl
    · intro i hi j ψ
      refine ⟨tangent i hi j ψ,?_⟩
      have w := (transverse (y := 0) (z := z) (p := p) (l := l) (j := j) (ψ := ψ) hi
        (by simp [tangent i hi])).mp (by rw [h.u])
      dsimp only at w
      rw [e,m,f,shove,p.knock_zero,p.target_zero,neg_zero,sub_zero,
        show Vars.u 0 i j ψ = 0 from rfl,sub_self] at w
      exact w
  have ⟨w,g⟩ := k.nil a (fun i _ => r.lace i) (fun i _ => r.u i)
  exact ⟨funext fun i => if hi : U.has i then w i hi else (r.off hi).2.2.1,g⟩

end Locus
end Tray

/-! ## Skid estimates -/

variable {P R : Type} [Reps P R]

/-- A skid with data for taking an angular step at its point. -/
structure Run (k : Skid P) (p : P → Camp T) : Prop where
  joint : Camp.Joint p
  step : ∃ D, (p k.x).Pace D ∧ k.run.Pays D

variable {k : Skid P} {p : P → Camp T}

theorem Run.scene (h : Run k p) : Scene k.spot p := by
  obtain ⟨_,a,e⟩ := h.step
  exact h.joint.skid k a e

/-- Pass from a bound using a slightly inflated input scale.
This lets us use uniform-family estimates stated with sharper budgets,
without having to take exact maxima over the family. -/
private theorem of_inflated {b : Budget} [Wispy b] {z L : K}
    (h : ∀ r, 1 ≺ₖ[b] r → z ≲ₖ[b] L*r) : z ≲ₖ[b] L := by
  by_cases e : L = 0
  · simpa [e] using h (mon (-1)) (by kgrow [Wispy.le_thin (b := b)])
  by_contra a
  let r := K.sqrt |z/L|
  have f : 1 ≺ₖ[b] r := by unfold r; kgrow [e,a]
  unfold r at *
  kgrow [a,e,h _ f]

private theorem inflate {b : Budget} {z L r : K}
    (hz : z ≲ₖ[b] L) (h : 1 ≺ₖ[b] r) : z ≲ₖ[haze] L*r := by kgrow [hz,h]

/-- The mean solver on one chamber inherits skid estimates. -/
theorem Run.trans (h : Run k p) {q A} {y : P → States} {f : P → Hart.Pin}
    (hq : Bandwidth q) (hb : k.b ≠ thin → q = 0)
    (hy : ∀ i ∈ active T.primary, Orb k.spot q A (fun x => y x i))
    (hw : ∀ x, ActiveWave T.primary q (y x))
    (hf : ∀ j, Token k.spot A (fun x => f x j)) (c) :
    ∃ (v : P → States) (g : P → Hart.Pin),
      (∀ x, ((p x).pair c).Solves T.primary ((p x).states c) (y x) (f x) (v x) (g x)) ∧
      (∀ x, ActiveWave T.primary q (v x)) ∧
      (∀ i ∈ active T.primary, Orb k.spot q A (fun x => v x i)) ∧
      (∀ j, Token k.spot A (fun x => g x j)) := by
  let s x := Hart.Theory.trans T.primary ((p x).pair c) (y x) (f x)
  have t x := ((h.joint.std x).regular c).trans (f x) hq (hw x)
  have j : Lifts f := .pi fun j => (hf j).tl
  have l := (h.joint.chamber c).trans (y := y)
    (fun i hi => (hy i hi).clear.lifts.comp
      ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd)
      (fun _ _ => ⟨trivial,trivial⟩)) j
    (fun x _ => { hw x with band := fun i hi ψ => ((hw x).band i hi ψ).mono hq.2 hq.2 })
  have low n (r : Permits k.b 5 n) {d} (hd : 1 ≺ₖ[k.b] d) (i hi ψ) :=
    inflate ((hy i hi).start ψ r) hd
  have bolt {d} (hd : 1 ≺ₖ[k.b] d) (j) : f k.x j ≲ₖ[haze] A*d := by
    have z := (hf j).start 0
    rw [Cart.size_k] at z
    kgrow [z,hd]
  refine ⟨fun x => (s x).1,fun x => (s x).2,fun x => (t x).solves,fun x => (t x).wave,?_,?_⟩
  · intro i hi
    refine skid_orb k hb ⟨(l.1 i hi).comp
      (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
      (fun _ _ => ⟨trivial,trivial⟩), fun _ _ => (t _).wave.band i hi _⟩
      (fun x => (t x).wave.periodic i hi)
      (fun ψ n r => of_inflated fun d hd =>
        (((t _).bound n (low n r hd) (bolt hd)).1 i hi ψ).mono k.hb) ?_
    intro ψ n r
    refine of_inflated fun d hd => ?_
    obtain ⟨_,a,pay⟩ := h.step
    unfold Slide.Pays at pay
    exact (((t _).bound_shift n (a.shift _ k.run.a)
      (low _ (fun e => Nat.add_le_add_right (r e) 2) hd) (bolt hd)
      (fun i hi ψ => inflate ((hy i hi).change ψ r) hd)
      i hi ψ).mono k.hb).trans (by kgrow [pay,k.hb,a.lower])
  · exact fun j => skid_token k (l.2.apply j)
      (of_inflated fun d hd => (((t _).bound 5 (low 5 (fun _ => le_rfl) hd)
        (bolt hd)).2 j).mono k.hb)

/-- The solo solver inherits skid estimates; the shifted estimate
costs both factors of the frequency at a passive color. -/
theorem Run.solo (h : Run k p) {q A} {r : P → K → Orbital}
    (hq : Bandwidth q) (hb : k.b ≠ thin → q = 0)
    {i} (hi : T.Play i) (hr : Orb k.spot q (A*T.pit i) r) :
    ∃ v, Orb k.spot q (A*(p k.x).F i^2) v ∧
      ∀ x ψ, (p x).Stroke i ψ (r x ψ) (v x ψ) := by
  let y x ψ := ((p x).hop i)⁻¹ • r x ψ
  have yy : Orb k.spot q A y :=
    (hr.smul (h.scene.hop i).inv.toGem).mono (by kgrow [])
  let v x ψ :=
    Hart.Theory.solo T.primary ((p x).pair (T.room i)) (T.role i) ψ (y x ψ)
  have t x ψ := ((h.joint.std x).regular (T.room i)).solo (ψ := ψ) hq hi.pres (yy.band x ψ)
  have st x ψ : (p x).Stroke i ψ (r x ψ) (v x ψ) := by
    refine ⟨(t x ψ).tangent,?_⟩
    rw [(h.joint.std x).diagonal]
    apply congrArg ((p x).hop i • ·) (t x ψ).solves |>.trans
    dsimp only [y]
    rw [perp_smul,smul_inv_smul₀ ((h.joint.std x).hop_pos i).ne']
    rfl
  obtain ⟨_,a,pay⟩ := h.step
  unfold Slide.Pays at pay
  have fee ψ :
      ((p k.x).pair (T.room i)).fee (T.role i) ψ ≲ₖ[haze] (p k.x).F i := by
    unfold Pairing.fee
    split
    · exact (a.freq hi ψ).1
    exact a.F_lo hi
  refine ⟨v,skid_orb k hb ?_ (fun x => (h.joint.std x).stroke_per hi (st x) (hr.per x)
    (fun ψ => (t x ψ).band.mono hq.2 hq.2)) ?_ ?_,st⟩
  · exact ⟨((h.joint.comp (LiftsOn.id (A := P × K)).fst).chamber (T.room i)).solo hi.pres
      (.snd .id) yy.clear.lifts (fun _ _ => (yy.band ..).mono hq.2 hq.2),
      fun w _ => (t w.1 w.2).band⟩
  · intro ψ n r
    exact (((t k.x ψ).bound n).mono k.hb).trans (by kgrow [fee ψ,k.hb,a.F_lo hi,yy.start ψ r])
  · intro ψ n r
    exact (((t k.x ψ).bound_shift n (a.shift _ k.run.a)
      (yy.band k.x (ψ+k.run.a))).mono k.hb).trans (by
        kgrow [k.hb,fee ψ,fee (ψ+k.run.a),pay,yy.change ψ r,
          yy.start ψ (fun e => Nat.add_le_add_right (r e) 2)])

variable {U : Tray T} {A E : K}

structure Part (k : Skid P) (q : ℝ) (A : K) (T : Troupe) (i : Clr)
    (v : P → Sheets) : Prop where
  wings (x) : Wings (T.role i).parity (v x)
  orb (j) : Orb k.spot q A (fun x => v x j)

namespace Part
variable {q : ℝ} {i : Clr} {v v' : P → Sheets}

theorem mono (h : Part k q A T i v) {B} (le : A ≲ₖ[k.b] B) :
    Part k q B T i v :=
  ⟨h.wings,fun j => (h.orb j).mono le⟩

theorem add (h : Part k q A T i v) (g : Part k q A T i v') :
    Part k q A T i (v+v') :=
  ⟨fun x => (h.wings x).add (g.wings x),fun j => (h.orb j).add (g.orb j)⟩

theorem sub (h : Part k q A T i v) (g : Part k q A T i v') :
    Part k q A T i (v-v') :=
  ⟨fun x => (h.wings x).sub (g.wings x),fun j => (h.orb j).sub (g.orb j)⟩

theorem mean (h : Part k q A T i v) : Part k q A T i (fun x _ => unison (v x)) :=
  ⟨fun x => (h.wings x).mean,fun _ => (((h.orb 0).add (h.orb 1)).smul
    (Gem.constK (show (2 : K)⁻¹ ≲ₖ[k.spot.b] 1 by kgrow []))).mono (by rw [one_mul])⟩

theorem plume (h : Part k q A T i v) (le : q ≤ 1) (x) :
    Plume (T.role i).parity (v x) :=
  plume_of (h.wings x) le (fun j => (h.orb j).laced x)

theorem solo (h : Part k q (A*T.pit i) T i v) (a : Run k p)
    (hq : Bandwidth q) (hb : k.b ≠ thin → q = 0) (hi : T.Play i) :
    ∃ w, Part k q (A*(p k.x).F i^2) T i w ∧
      ∀ x j ψ, (p x).Stroke i ψ (v x j ψ) (w x j ψ) := by
  choose w o t using fun j => a.solo hq hb hi (h.orb j)
  have bw x j ψ := ((o j).band x ψ).mono hq.2 hq.2
  refine ⟨fun x j => w j x,⟨?_,o⟩,fun x j => t j x⟩
  intro x j ψ
  exact (a.joint.std x).stroke_wing hi (t j x ψ) (t _ _ _) ((h.plume hq.2 x).clasp j ψ)
    (bw ..) (bw ..)

end Part

variable {q : Timbre}

/-- Acceptable transverse forcing and constraints. -/
structure PreludeData (U : Tray T) (k : Skid P) (q : Timbre) (A : K)
    (r : P → Swarm) (η : P → GeoVec) : Prop where
  wave {i} : U.has i → Part k (q (tag i)) (A*T.pit i) T i (fun x => r x i)
  pin {i} : T.Pin i → ∀ j, Token k.spot (A*T.mat i) (fun x => η x i j)

/-- The leading (mean) performance. -/
structure Lead (k : Skid P) (q : Timbre) (A : K) (p : P → Camp T)
    (r : P → Swarm) (η : P → GeoVec) (v : P → Swarm) (g : P → GeoVec) : Prop where
  theme (x) : (p x).Theme (r x) (η x) (v x) (g x)
  live {i} : T.Live i → Part k (q false) A T i (fun x => v x i)
  geo (i j) : Token k.spot (A*T.pit i) (fun x => g x i j)

variable {r : P → Swarm} {η : P → GeoVec}
variable {i : Clr}

namespace PreludeData
variable (h : PreludeData U k q A r η) (a : Run k p)
include h a

theorem cueing (hi : T.Live i) :
    Part k (q false) A T i (fun x => (p x).cueing (r x) i) := by
  have b := h.wave (U.earn hi)
  rw [hi.tag] at b
  exact ⟨fun x j ψ => (b.wings x j ψ).smul _,fun j =>
    ((b.orb j).smul (a.scene.hop i).inv.toGem).mono (by kgrow [])⟩

theorem fixing (c j) :
    Token k.spot A (fun x => (p x).fixing (η x) c j) := by
  have b := h.pin (T.pinned c) j
  rw [Troupe.mat,T.line_pin] at b
  exact ((a.scene.share (c,false)).inv.toGem.mul b).mono (by kgrow [])

theorem lead (b : RangeOK k.spot q) : ∃ v g, Lead k q A p r η v g := by
  let y (c : T.C) (x : P) := T.duo c ((p x).cueing (r x))
  have wave (c x) : ActiveWave T.primary (q false) (y c x) :=
    Troupe.active_mean (fun _ hi j => ((h.cueing a hi).orb j).laced x)
      (fun _ hi => (h.cueing a hi).wings x) _
  choose w l t ww wo lo using fun c => a.trans (b.band false) (b.fine false)
    (y := y c) (fun i hi => (h.cueing a (T.live_cast c hi)).mean.orb 0)
    (wave c) (h.fixing a c) c
  refine ⟨fun x => T.route (fun c => w c x),fun x => (p x).brace (fun c => l c x),
    fun x => (a.joint.std x).composing (fun c => t c x), ?_,?_⟩
  · intro i hi
    refine ⟨?_,fun _ => wo _ _ hi.role⟩
    intro x j ψ
    funext y
    rw [Pi.smul_apply,mirror_apply,axis1]
    exact (ww (T.room i) x).half _ hi.role ψ y
  · intro i j
    unfold brace
    split
    · exact (((a.scene.hop i).toGem.mul (lo (T.room i) j)).mono (by rw [mul_comm])).neg
    · exact .zero

end PreludeData

namespace Lead
variable {w : P → Swarm} {g : P → GeoVec}
variable (l : Lead k q A p r η w g) (a : Run k p)
variable (b : Fare U k.spot p q E)
include l a b

theorem chord (hi : U.has i) (n : ¬T.Live i) :
    Part k (q (tag i)) (A*E^12*T.pit i) T i (fun x _ => (p x).chord (w x) (g x) i) where
  wings x _ ψ :=
    let s := a.joint.std x
    let u := U.play hi
    ((s.click_clasp u _ ψ).sub (s.trade_clasp u
      (fun _ hj => (l.live hj).plume (b.hi _) x) _ _)).wing
  orb _ := by
    have z (x) (ψ) : (p x).click (g x) i ψ = 0 := by
      rw [click,(l.theme x).fastens _ (fun hp => n hp.live),T.press_zero]
    unfold Camp.chord
    have y := a.scene.trade b.toRangeOK (U.play hi) ((b.pass hi).resolve_left n)
      (fun _ hj => (l.live hj).orb) Tap.nil.short
    simp only [z, zero_sub]
    exact y.neg

theorem coda (hi : U.has i) (d : PreludeData U k q A r η) :
    ∃ v, Part k (q (tag i)) (A*E^12*(p k.x).F i^2) T i v ∧
      ∀ x, (p x).Coda (r x) (w x) (g x) i (v x) := by
  have h := (d.wave hi).mono (show _ ≲ₖ[k.b] A*E^12*T.pit i by
    change _ ≲ₖ[k.spot.b] _
    kgrow [b.unit])
  by_cases t : T.Live i
  · obtain ⟨y,f,st⟩ := h.solo a (b.band _) (b.fine _) t.play
    have m := l.live t
    rw [← t.tag] at m
    exact ⟨fun x => interlude (w x i) (y x),
      (m.mean.mono (by
        change _ ≲ₖ[k.spot.b] _ * (p k.spot.eye).F i^2
        kgrow [a.scene.flo2 t.play,b.unit])).add (f.sub f.mean),
      fun x => (ite_eq_left t).mpr ⟨_, st x,rfl⟩⟩
  obtain ⟨y,f,st⟩ := ((l.chord a b hi t).add h).solo a (b.band _) (b.fine _) (U.play hi)
  exact ⟨y,f,fun x => (ite_eq_right t).mpr (st x)⟩

end Lead

theorem PreludeData.play (d : PreludeData U k q A r η)
    (a : Run k p) (b : Fare U k.spot p q E) :
    ∃ (v : P → Swarm) (g : P → GeoVec),
      (∀ x, (p x).Performance U (r x) (η x) (v x) (g x)) ∧
      (∀ i, U.has i → Part k (q (tag i)) (A*E^12*(p k.x).F i^2) T i (fun x => v x i)) ∧
      (∀ x i, ¬ U.has i → v x i = 0) ∧
      (∀ i j, Token k.spot (A*T.pit i) (fun x => g x i j)) := by
  obtain ⟨_,_,l⟩ := d.lead a b.toRangeOK
  choose v f t using fun i hi => l.coda (i := i) a b hi d
  exact ⟨fun x i => if hi : U.has i then v i hi x else 0, _,
    fun x => (l.theme x).coda (a.joint.std x)
      (fun i hi => by simp only [dite_eq_left hi]; exact t i hi x),
    fun i hi => by simp only [dite_eq_left hi]; exact f i hi,
    fun _ _ hi => dite_eq_right hi,
    l.geo⟩

/-! ## Transverse stage of the linear solve -/

namespace Tray

/-- Scalar trial profiles. -/
structure Roles (U : Tray T) (X Y : Chorus) : Prop where
  m (i : Clr) : Returns (X i)
  f (i : Clr) : Returns (Y i)
  mean (i : Clr) (j) : integralZ circleZ (Y i j) = 0
  off (i : Clr) : ¬ U.has i → X i = 0 ∧ Y i = 0

/-- Build from mass, frequency, transverse, then level and detuning. -/
def stamp (U : Tray T) (X Y : Chorus) (w : Swarm) (g : GeoVec)
    (b : K) (nu : Word) : Vars where
  m := X
  f := Y
  u := w
  nu := U.onLane nu
  b := b
  geo := g
  harm := 0

end Tray

/-- A stage calculation through the scalar inputs. -/
structure SceneInput (U : Tray T) (k : Skid P) (p : P → Camp T)
    (q : Timbre) (A : K) (y : P → Vars) (X Y : P → Chorus) : Prop
    extends Staff U k.spot p A X Y where
  data (x) : U.Room 1 (y x)
  apron : Apron U k.spot q A y
  roles (x) : U.Roles (X x) (Y x)

namespace SceneInput

variable {X Y : P → Chorus} {y : P → Vars} (d : SceneInput U k p q A y X Y)
include d

theorem above (hi : U.has i) : Part k (q (tag i)) (A*T.low) T i
    (fun x => (y x).u i) :=
  ⟨fun x => (d.data x).u i,d.apron.u hi⟩

theorem roundX (x i j) : RoundTrip (X x i j) := by
  by_cases hi : U.has i
  · exact (d.m hi j).round x
  · rw [((d.roles x).off _ hi).1]; exact ⟨.const _,.const _⟩

theorem roundY (x i j) : RoundTrip (Y x i j) := by
  by_cases hi : U.has i
  · exact (d.f hi j).round x
  · rw [((d.roles x).off _ hi).2]; exact ⟨.const _,.const _⟩

variable (a : Run k p) (b : Fare U k.spot p q E)
include a

theorem calls (t : RangeOK k.spot q) :
    PreludeData U k q A (fun x => (p x).shove (X x) (Y x) (y x).u) (fun x => (y x).geo) where
  pin {i} hi j := (d.apron.geo hi j).mono (by kgrow [T.ledger i])
  wave {i} hi := by
    have l := U.play hi
    constructor
    · intro x j ψ
      have e i : Return (X x i) := ⟨(d.roles x).m i,fun j => (d.roundX x i j).2⟩
      have f i : Return (Y x i) := ⟨(d.roles x).f i,fun j => (d.roundY x i j).2⟩
      have s := a.joint.std x
      have g := (s.knock_clasp l (fun i _ => e i) (fun i _ => f i) [] ψ).wing.smul (-1)
      rw [neg_one_smul,neg_one_smul] at g
      exact (g.sub (s.target_clasp l (f _) [] j ψ).wing).sub ((d.data x).u i j ψ)
    · intro j
      have z := a.scene.toShade
      exact ((((d.knock z l .nil).neg.sub (d.target z hi .nil j)).widen (t.lo _)).sub
        ((d.apron.u hi j).mono (by kgrow [T.ledger i])))

theorem parallel (t : RangeOK k.spot q) (hi : U.has i) :
    Part k (q (tag i)) (A*T.low) T i (fun x => (p x).parallel (y x).u i) where
  wings x j ψ := (((a.joint.std x).clasp (U.play hi) ψ).alongside
    (((d.data x).plume i).clasp j ψ) (T.parity i)).wing
  orb j := (a.scene.wide t (U.play hi)).alongside (d.apron.u hi j)

include b

/-- Solve the transverse rows given scalar profile inputs. -/
theorem stage : ∃ w g, Scorecard U k.spot p q (A*E^12) X Y w g ∧
    ∀ x l b nu,
      let z := U.stamp (X x) (Y x) (w x) (g x) b nu
      U.Room q z ∧ U.Locus (p x) l (y x) z := by
  obtain ⟨v,g,h,o,u,r⟩ := (d.calls a b.toRangeOK).play a b
  let w x := (p x).spliced (v x) (y x).u
  have off x i (hi : ¬ U.has i) : w x i = 0 := by
    funext j ψ; simp [w,spliced,u x i hi,Camp.parallel,alongside,((d.data x).off hi).2.2.1]
  have part i : Part k (q (tag i)) (A*E^12*(p k.spot.eye).F i^2) T i (fun x => w x i) := by
    by_cases hi : U.has i
    · exact (o i hi).add ((d.parallel a b.toRangeOK hi).mono (by
        change _ ≲ₖ[k.spot.b] _ * (p k.spot.eye).F i^2
        kgrow [b.unit,a.scene.flo2 (U.play hi),T.ledger i]))
    · rw [show (fun x => w x i) = fun _ => 0 from funext fun x => off x i hi]
      exact ⟨fun _ _ _ => .zero,fun _ => .zero⟩
  refine ⟨w,g,⟨d.toStaff.mono (by kgrow [b.unit]),
    fun _ => (part _).orb,fun _ _ => (r ..).mono (by kgrow [b.unit])⟩,?_⟩
  intro x l bb nu
  exact ⟨{
    off := fun hi => ⟨((d.roles x).off _ hi).1,((d.roles x).off _ hi).2,off _ _ hi,ite_eq_right hi⟩
    harm := rfl
    geo_off := fun hi => (h x).fastens _ hi
    m := (d.roles x).m
    f := (d.roles x).f
    mean := (d.roles x).mean
    u := fun i => (part i).wings x
    pm := fun _ _ => (d.roundX ..).1
    pf := fun _ _ => (d.roundY ..).1
    lm := fun _ _ => (d.roundX ..).2
    lf := fun _ _ => (d.roundY ..).2
    lace := fun _ _ => ((part _).orb _).laced x },
    Tray.performance (a.joint.std x) (u x) (h x) rfl (d.data x).toHolds⟩

end SceneInput

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
