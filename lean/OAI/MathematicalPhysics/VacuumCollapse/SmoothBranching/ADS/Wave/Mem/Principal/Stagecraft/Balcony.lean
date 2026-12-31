module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.StagecraftBridge

/-!
# The Jacobian on venues

Leading inverse culminating in `VenueTheory` (last theorem).
Combine:

* Pure harmonic inverse (`Sound`, `Recital`) by Green laws already proved
  in the Hartree theory
* Carrier estimates (`Booth`) based on `ChamberTheory`
* Bridge to the venues and quantities involved in forward nonlinear
  estimates (`Reservation`).

In both sectors we work at the full longitudinal and oscillator apertures
on the venue in question.

Reflecting proof (ADS §hcell).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft.Balcony

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Use a common theory context throughout the implementation.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open ZoomCalc Ultra Pack Hart Classical
open scoped ComplexConjugate FastAdd

variable
  [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory] [Tied]
  [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [ModeTheory] [LinChangeTheory] [FourierTheory] [RibbonTheory]
variable {T : Troupe}

open scoped ZoomCalc.KGrow RealArith

section Harmonics

/-!
## Pure harmonics

Leading inverse on racks of pure harmonics (ADS §hcell). By the chamberwise
Green laws already proved in the Hartree theory: the label transfer uses
`Camp.Cue`, the overall mass factor is the share on the opposite ruling,
and we use exactly the harmonic operator including the subtracted scalar.

* `pluck`: one harmonic at one longitude.
* `Mount`: inversion along an arc, e.g., for longitudinal regularity.
* `Recital`: rack of harmonics. `readout`, `listen`: forward, inverse.

Joint liftability also in the labels, despite many zero lanes: cue detection
by the motif lemmas lets us work directly in liftable families.
-/

variable {d : Dress}

def gain (p : Camp T) (l : T.Line) := -p.share (T.opp l)

def pluckOn (p : Camp T) (l : T.Line) (w : Word) (ψ : K) (y : Orbital) :=
  Hart.Theory.dye T.primary (p.pair l.1) l.2 (T.wordLabel w l.1) ψ
    ((gain p l)⁻¹ • y)

def pluck (p : Camp T) (w : Word) (ψ : K) (y : Orbital) : Orbital :=
  if p.Cue w then pluckOn p (T.vox w) w ψ y else 0

structure Sound (d : Dress) (p : Camp T) (w : Word) : Prop where
  dressed : p.Dressed d
  cue : p.Cue w

section
variable {p : Camp T} {w : Word}
local notation "L" => T.vox w
local notation "C" => (Prod.fst (T.vox w))
local notation "N" => T.wordLabel w (Prod.fst (T.vox w))
local notation "q" => d.band (tagH w)

namespace Sound
variable (a : Sound d p w)
include a

theorem std : p.Standard := a.dressed.toStandard

theorem unit : gain p L ≐ₖ[thin] 1 := by
  have g := a.std.share (T.opp L)
  unfold gain
  unfold Troupe.scale at g; split at g <;> kgrow [g]

theorem nz : gain p L ≠ 0 := by kgrow [a.unit]

theorem harmonic (ψ v) :
    p.resonator w ψ v =
      gain p L • (p.pair C).harmonic T.primary (p.states C) (L).2 N ψ v := by
  have eg (k) (hk : N k ≠ 0) :
      let i := T.cast C k
      halfPair (fun _ => p.f i ψ * p.cost i ψ) =
        p.share (T.opp L) * ((p.pair C).f k ψ *
          (p.pair C).cost T.primary (p.states C) k ψ) := by
    obtain ⟨mem, e⟩ := a.cue.letter hk
    dsimp only
    rw [halfPair_k, a.std.cost, p.f_cast _ mem, Camp.hop, T.room_cast _ mem,
      T.role_cast _ mem, T.line_cast _ mem, e, Prod.mk.eta]
    ring
  have val :
      p.tollH w ψ = p.share (T.opp L) *
        ((∑ k, N k * (p.pair C).f k ψ * (p.pair C).cost T.primary (p.states C) k ψ) /
          (p.pair C).freq N ψ) := by
    rw [Camp.tollH, a.cue.blend, p.tone_pair a.cue.toString, ← mul_div_assoc]
    congr 1
    rw [a.cue.reindex _ _ eg, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  unfold Camp.resonator; dsimp only
  rw [val, a.std.field, Troupe.width, Troupe.scaleF, p.tone_pair a.cue.toString,
    ← a.std.radius, mul_smul, gain, Pairing.harmonic, neg_smul, smul_sub, neg_sub]

theorem fee (ψ) :
    (p.pair C).harmonicFee N ψ ≲ₖ[thin] d.coin ^ 4 := by
  unfold Pairing.harmonicFee
  split
  · kgrow [d.cheap]
  · next ne =>
      have mem := (a.cue.letter ne).1
      rw [← p.f_cast _ mem]
      kgrow [a.dressed.freq_exact (T.play_cast C mem) ψ, d.upper (tag (T.cast C .sat))]

variable {x y : Orbital} {ψ : K}

theorem dye (ψ) (hy : Band q y) :
    DyeOK Hart.Theory.service.toCrew Hart.Theory.dye T.primary (p.pair C)
      q (L).2 N ψ ((gain p L)⁻¹ • y) :=
  Hart.Theory.laws.dye (a.std.allowed _) (d.bandwidth _) (a.std.test a.cue ψ)
    (hy.const_smul (gain p L)⁻¹)

theorem band (ψ) (hy : Band q y) : Band q (pluck p w ψ y) := by
  rw [pluck, ite_eq_left a.cue]; exact (a.dye ψ hy).band

theorem solves (ψ) (hy : Band q y) : p.resonator w ψ (pluck p w ψ y) = y := by
  rw [a.harmonic, pluck, ite_eq_left a.cue]
  exact (congrArg (gain p L • ·) (a.dye ψ hy).solves).trans (smul_inv_smul₀ a.nz _)

theorem unique (hy : Band q y) (hx : Band q x) (sol : p.resonator w ψ x = y) :
    x = pluck p w ψ y := by
  rw [a.harmonic] at sol
  rw [pluck, ite_eq_left a.cue]
  exact (a.dye ψ hy).unique hx (sol ▸ (inv_smul_smul₀ a.nz _).symm)

theorem money (ψ) (hy : Band q y) {A}
    (b : ∀ i, Cart.size (y i) ≲ₖ[thin] A) (i) :
    Cart.size (pluck p w ψ y i) ≲ₖ[thin] A * d.coin ^ 7 := by
  have src : sob 2 ((gain p L)⁻¹ • y) ≲ₖ[thin] A * tix q ^ (2 + 1) := by
    refine sob_sup_money (hy.const_smul (gain p L)⁻¹) (d.nonneg _) (fun j => ?_) _
    rw [Cart.size_smul]
    kgrow [a.unit, b j]
  refine (complex_size _).1.trans ((abs_sob (a.band ψ hy).softZ i).up.trans ?_)
  rw [pluck, ite_eq_left a.cue]
  exact (((a.dye ψ hy).bound 2).mono haze_le_thin).trans
    (by kgrow [src, a.fee ψ, d.fee (tagH w)])

theorem price_loss (ψ) (hy : Band q y) {r} (b : Price r y) :
    Price (r - 14 * d.u) (pluck p w ψ y) := fun i => by
  rw [price_money]
  exact (a.money ψ hy (fun j => price_money.mp (b j)) i).trans
    (by unfold Dress.coin tix; kgrow [])

theorem wing_fwd {s} (ψ) (hx : SoftZ x) (h : Wing 1 s x y) :
    Wing 1 s (p.resonator w ψ x) (p.resonator w (ψ + K.pi) y) := by
  unfold Camp.resonator Camp.tollH
  rw [a.std.tone_half, Troupe.blend_half]
  · refine (h.smul _).sub (h.mass_half _ _ _ ?_ hx ?_)
    · exact div_ne_zero (a.std.Rpos _).ne'
        (K.sqrt_pos.mpr (mul_pos (a.std.Rpos _) (a.std.tone_pos a.cue ψ))).ne'
    · intro i hi
      have g := ((T.mem_live _).mp hi).play
      exact ⟨a.std.ww_ret g, a.std.mm_ret g, a.std.wings g, a.std.wings g,
        fun _ _ => ⟨(a.std.wpos g _).ne', a.std.soft g _, a.std.soft g _⟩⟩
  intro i hi j φ
  beta_reduce
  rw [a.std.cost_free T.pi hi, a.std.f_free T.pi hi]

theorem wing {s} (ψ) (hx : Band q x) (hy : Band q y) (h : Wing 1 s x y) :
    Wing 1 s (pluck p w ψ x) (pluck p w (ψ + K.pi) y) := by
  let z := s • mirror 1 (pluck p w ψ x)
  have hz := a.band ψ hx
  have hz' : Band q z :=
    ((clear_mirror 1 (ClearOn.const (s := Set.univ) hz)).band (0:K) trivial).const_smul s
  unfold Wing
  refine (a.unique hy hz' ?_).symm
  rw [(a.wing_fwd (s := s) (y := z) ψ hz.softZ rfl).eq, a.solves _ hx, h.eq]

end Sound
end

variable {P R : Type} [Reps P R]
variable {w : Word}

theorem off {p : Camp T} (hw : ¬p.Cue w) (ψ y) : pluck p w ψ y = 0 := ite_eq_right hw

theorem silent {p : Camp T} (a : p.Dressed d) (w ψ) : pluck p w ψ 0 = 0 := by
  by_cases h : p.Cue w
  · exact (Sound.unique ⟨a, h⟩ .zero .zero ((p.resonating _ _).map_zero)).symm
  · exact off h ..

section Show
variable {p : P → Camp T} {k : Spot P} (a : Show d k p) (hw : ∀ x, (p x).Cue w)
include a

private theorem gate {i} {f} (L : Lane d k i f) {j} (hj : T.Live j) :
    Gate k 0 (d.band i) d.coin f (fun x => (p x).width j) := by
  have le : 0 ≤ 2 * d.u := by rarith [d.U]
  have J := a.lane hj.play
  rw [hj.tag] at J
  refine ⟨_, _, L.belt le_rfl le, J.belt le_rfl le, ?_, d.nonneg _, ?_, fun g => (g a.rough).elim⟩
  · intro x ψ φ
    have e : d.w false = 0 := sub_self _
    kgrow [L.exact x ψ, J.exact x φ, d.geo i, e]
  · rw [a.rough, max_eq_right (d.nonneg _)]
    exact d.fee _

include hw

theorem toll : Gem k (d.coin ^ 12) (fun x => (p x).tollH w) := by
  unfold Camp.tollH
  have b : Gem k (d.coin ^ 2)
      (fun x => T.blend w (fun i _ ψ => (p x).f i ψ * (p x).cost i ψ)) := by
    refine (riff_const hw).blend fun i h _ => ?_
    have g := (hw k.eye).play h
    exact ((a.freq g).cheap.mul (a.cost g)).thin a.rough (by kgrow [T.pit_small i])
  exact (b.div (a.channel (piece_const hw)).rich).thin a.rough
    (by kgrow [d.cheap, d.lower (tagH w)])

theorem sound {A v} (h : Orb k (d.band (tagH w)) A v) :
    Orb k (d.band (tagH w)) (d.coin ^ 12 * A) (fun x ψ => (p x).resonator w ψ (v x ψ)) :=
  let L := (a.channel (piece_const hw)).width a.toShade (T.vox w)
  (h.smul (toll a hw)).sub
    ((a.field .nil (T.vox w) (fun _ => gate a L) h).thin a.rough
      (by kgrow [T.scale_small (T.opp (T.vox w))]))

end Show

section Joint
variable {p : P → Camp T} (a : Camp.Joint p)
include a

theorem lift_motif_wave {w : P → Word} (m : Motif p w) (x₀ : P) {ψ}
    (lψ : Lifts ψ) {y} (ly : Lifts (Function.uncurry y))
    (byd : ∀ x, Band 1 (y x)) :
    Lifts (fun t : P × Y => pluck (p t.1) (w t.1) (ψ t.1) (y t.1) t.2) := by
  let l := T.vox (w x₀)
  have z : Lifts (fun x => (gain (p x) l)⁻¹) :=
    (a.share _).neg.inv (fun x _ => neg_ne_zero.mpr ((a.std x).share_pos _).ne')
  let v x := (gain (p x) l)⁻¹ • y x
  have g := Hart.Theory.laws.joint_dye (b := l.2) (y := v)
    (a.pair l.1) (fun x _ => (a.std x).allowed _)
    (m.label l.1) lψ (((LiftsOn.id.fst.post z).smul ly).mono (Set.subset_univ _))
    (fun x _ => by unfold l; rw [← m.vox x x₀]; exact (a.std x).test (m.cue x) (ψ x))
    (fun x _ => (byd x).const_smul (gain (p x) l)⁻¹)
  refine (g.mono (fun _ _ => ⟨trivial, trivial⟩)).congr (fun t _ => ?_)
  rw [pluck, ite_eq_left (m.cue t.1), m.vox t.1 x₀]
  rfl

theorem lift_wave {U : Set P} {w : P → Word} (lw : LiftsOn w U)
    (iw : ∀ x ∈ U, IntWord (w x)) {ψ} (lψ : LiftsOn ψ U)
    {y} (ly : LiftsOn (Function.uncurry y) (U ×ˢ Set.univ)) (byd : ∀ x ∈ U, Band 1 (y x))
    {e} (le : LiftsOn e U) :
    LiftsOn (fun x => pluck (p x) (w x) (ψ x) (y x) (e x)) U := by
  refine lift_motif lw iw (fun x _ => a.std x)
    (fun i hi => (LiftsOn.id.pair (.const 0)).post (a.f hi)) ?_ (fun r m => ?_)
  · intro x _ n; rw [off n]; rfl
  · have km : Set.MapsTo r.app Set.univ U := fun _ _ => r.maps _
    have z := lift_motif_wave (a.comp r.lifts) m r.x (lψ.comp r.lifts km)
      (y := fun t => y (r.app t))
      (ly.comp ((LiftsOn.id.fst.post r.lifts).pair LiftsOn.id.snd)
        (fun _ _ => ⟨r.maps _, trivial⟩))
      (fun t => byd _ (r.maps t))
    exact (LiftsOn.id.pair (le.comp r.lifts km)).post z

end Joint

/-! ## Harmonic operators along picture arcs

Use both paths of the screen. Even on its left path (with reference
coefficients) we can keep a moving orbital test vector.
-/

open Camp

def smallScreen (d : Dress) (θ : K → K) :=
  screen θ (by kgrow [d.M.H_pos] : mon (d.M.H / 2) ≲ₖ[thin] 1)

structure Mount (d : Dress) (p : K → Camp T) (θ : K → K) : Prop where
  pic : Picture p d.M θ
  dressed : ∀ t ∈ delta, (p t).Dressed d

namespace Mount

variable {p : K → Camp T} {θ : K → K} (a : Mount d p θ)
local notation "q" => d.band (tagH w)
local notation "K₀" => smallScreen d θ

include a

theorem view : Show d K₀ (fun i => p (screenTime i)) :=
  Picture.show_screen a.pic a.dressed .rfl _

theorem cue (w : Word) {t} (ht : t ∈ delta) : (p t).Cue w ↔ (p 0).Cue w :=
  screen_cue a.view.toShade _ ht

variable (hw : (p 0).Cue w)
include hw

theorem ready {t} (ht : t ∈ delta) : Sound d (p t) w :=
  ⟨a.dressed _ ht, (a.cue w ht).mpr hw⟩

theorem forward {r} {x : K → Orbital} (ar : Arc x)
    (g : ∀ t ∈ delta, Band q (x t) ∧ Price r (x t)) :
    Orb K₀ q (d.coin ^ 12 * (mon r * d.coin ^ 6))
      (fun i ψ => (p (screenTime i)).resonator w ψ (x i.time)) := by
  apply sound a.view (fun i => (a.ready hw (screenTime_delta i)).cue)
  apply d.rough_orb a.view.rough _ (fun _ _ _ _ => rfl)
  · intro ψ y
    apply (rough_streak a.view.rough).mpr
    refine ⟨fun i => (ar.apply y).congr (fun t ht => congrArg (fun v => x v y)
      (ite_eq_left ht).symm), fun _ _ _ => price_money.mp ((g _ (Dial.mem _)).2 y), ?_⟩
    intro t _
    let u := ((K₀).see true t).time
    change Cart.size (x u y - x u y) ≲ₖ[thin] _
    rw [sub_self, Cart.size_zero]; exact .zero
  · apply ice_clear
    intro i
    have b := (g _ (Dial.mem i)).1
    exact ⟨fun _ _ _ => rfl, LiftsOn.id.snd.post b.lifts, fun _ => b⟩

def changeAt (p : K → Camp T) (θ : K → K) (w : Word) (ψ t : K) (x : Orbital) :=
  (p t).resonator w (ψ + θ t) x - (p 0).resonator w ψ x

theorem change_gain {r} {x : K → Orbital} (ar : Arc x)
    (g : ∀ t ∈ delta, Band q (x t) ∧ Price r (x t)) (ψ) :
    Arc (fun t => changeAt p θ w ψ t (x t)) ∧
      ∀ t ∈ delta, Price (r + 14 * d.u) (changeAt p θ w ψ t (x t)) := by
  have h y :
      Fog thin (K₀).n
        (mon (d.M.H / 2) * (d.coin ^ 12 * (mon r * d.coin ^ 6)))
        (fun t => changeAt p θ w ψ t (x t) y) := by
    refine (((a.forward hw ar g).eval y).streak ψ).diff.congr (fun t ht => ?_)
    simp [Spot.view, smallScreen, screen, screenTime, Dial.bit, Dial.time, ht, changeAt]
  refine ⟨fun y => (h y).arc, fun t ht y => ?_⟩
  exact price_money.mpr (((h y).bound ht).trans (by unfold Dress.coin tix; kgrow [d.U]))

theorem lace {v} (hv : Band q v) {t} (ht : t ∈ delta) :
    Laced q (fun ψ => (p t).resonator w ψ v) := by
  obtain ⟨r, e⟩ := hv.exists_price
  rw [← screenTime_right (θ := θ) (he := (show mon _ ≲ₖ[thin] 1 from (K₀).small)) ht]
  exact (a.forward hw (.const v) (r := r) (fun _ _ => ⟨hv, e⟩)).lace _

theorem per {Y : K → Orbital} (hY : PeriodicAngle Y) (b : ∀ ψ, Band q (Y ψ)) :
    PeriodicAngle (fun ψ => pluck (p 0) w ψ (Y ψ)) := by
  let s := a.ready hw zero_mem_delta
  intro ψ _ h
  symm
  exact s.unique (b _) (s.band ψ (b _))
    (((a.lace hw (s.band ψ (b _)) zero_mem_delta).periodic ψ h).trans
      ((s.solves ψ (b _)).trans (hY _ h).symm))

/-- Inversion on an arc. Interpolate a putative solution and estimate
the residual. In variation of the operator we gain enough from the
picture hypothesis to pay for the inverse loss. The constant-reference
part respects interpolation. -/
theorem arc {r} {y : K → Orbital} (ar : Arc y)
    (g : ∀ t ∈ delta, Band q (y t) ∧ Price r (y t)) (ψ) :
    Arc (fun t => pluck (p t) w (ψ + θ t) (y t)) := by
  let z t := pluck (p t) w (ψ + θ t) (y t)
  let A t := (p t).resonating w (ψ + θ t)
  let B := (p 0).resonating w ψ
  have zband t ht : Band q (z t) := (a.ready hw ht).band _ (g t ht).1
  have eq t ht : A t (z t) = y t := (a.ready hw ht).solves _ (g t ht).1
  let S : Submodule K Orbital :=
    ⟨⟨⟨Band q, PhaseBand.add⟩, PhaseBand.zero⟩, fun c _ h => PhaseBand.const_smul h c⟩
  let fog b : Screen Orbital := .all fun i => .cart (.proj i) (mon b)
  suffices h : (fog (r - 14 * d.u)).mist thin 0 z from fun i => (h i).arc
  refine Screen.solve_thin S _ (fog r) A B zband eq
    (fun i => Fog.of_thin (ar i) (fun t ht => price_money.mp ((g t ht).2 i))) ?_ ?_
  · intro t ht v hv k i
    let g := (a.lace hw hv ht).band (ψ + θ t)
    have b := (a.ready hw ht).price_loss (ψ + θ t) g (fun j => price_money.mpr (k j))
    rw [← (a.ready hw ht).unique g hv rfl] at b
    exact price_money.mp (b i)
  · intro x m k i
    have f := a.change_gain hw (fun j => (k j).arc)
      (fun t ht => ⟨m t, fun j => price_money.mpr ((k j).bound ht)⟩) ψ
    rw [sub_add_cancel] at f
    exact Fog.of_thin (f.1 i) (fun t ht => price_money.mp (f.2 t ht i))

end Mount

/-! ## Return on a rack -/

abbrev Pages := Word → Sheets

def listen (p : Camp T) (y : Pages) : Pages :=
  fun w j ψ => pluck p w ψ (y w j ψ)

def readout (p : Camp T) (z : Pages) : Pages :=
  fun w j ψ => p.resonator w ψ (z w j ψ)

structure Recital (d : Dress) (p : Camp T) (s : Seat) (y : Pages) : Prop where
  accord : p.Accord s d.M
  rack : Rack d s y

namespace Recital
variable {p : Camp T} {s : Seat} {y : Pages}

theorem rack_band (h : Rack d s y) (w j ψ) :
    Band (d.band (tagH w)) (y w j ψ) := ((h.harm w).web j).band _

theorem wide (h : Rack d s y) (w j ψ) :
    Band 1 (y w j ψ) :=
  (rack_band h w j ψ).mono (d.bandwidth _).2 (d.bandwidth _).2

theorem mute (a : Recital d p s y) (n : ¬p.Cue w) (j ψ) :
    y w j ψ = 0 := by
  have e : y w = 0 := by
    by_contra g
    obtain ⟨h, _, k, l⟩ := a.rack.shot g
    exact n (a.accord.toLayout.cue a.accord.sturdy.ell_pos.ne' h k l)
  rw [e]; rfl

theorem silent_listen (a : p.Dressed d) (e : y w = 0) : listen p y w = 0 := by
  funext j ψ; unfold listen; rw [e]; exact silent a w ψ

variable (a : Recital d p s y)
include a

theorem ready (hw : p.Cue w) : Sound d p w := ⟨a.accord.dressed, hw⟩

theorem mount {θ} (ar : Arc θ) (hi : ∀ t ∈ delta, High (beam d.M) (θ t)) :
    Mount d (fun _ => p) θ :=
  ⟨a.accord.picture ar hi, fun _ _ => a.accord.dressed⟩

theorem frozen : Mount d (fun _ => p) 0 :=
  a.mount (.const _) (fun _ _ => .zero)

theorem reg {r} (cost : Price r y) (w) :
    Sheets.Reg (d.span (tagH w)) (d.aperture (tagH w)) 1 (listen p y w) := by
  by_cases h : p.Cue w
  · let b := a.ready h
    have u := a.rack.harm w
    have g := rack_band a.rack w
    constructor
    · intro j
      obtain ⟨l, v⟩ := listen_weave.mp (u.web j)
      apply listen_weave.mpr
      refine ⟨⟨a.frozen.per h l.periodic (g j), ?_,
        fun ψ => b.band ψ (g j ψ)⟩, ?_⟩
      · exact lift_motif_wave (joint_const K _ a.accord.std) (motif_const (fun _ => h))
          0 LiftsOn.id l.lifts (fun ψ => wide a.rack w j ψ)
      · intro θ ar hi ψ
        exact (a.mount ar (fun t ht => (hi t ht).mono
          (d.beam.trans (d.span_le _)))).arc h (v θ ar hi ψ)
          (r := r) (fun _ _ => ⟨g j _, cost w j _⟩) ψ
    · exact fun j ψ => Wing.flip_iff.mp (b.wing ψ (g _ _) (g _ _) (wings_of_reg u j ψ))
  · rw [show listen p y w = 0 from funext fun _ => funext fun _ => off h ..]
    exact ⟨fun _ => .zero, fun _ _ _ => (smul_zero _).symm⟩

theorem output {r} (cost : Price r y) : Rack d s (listen p y) where
  shot g := a.rack.shot (mt (silent_listen (d := d) a.accord.dressed) g)
  harm := a.reg cost
  lifts j := by
    refine lift_wave (joint_const _ _ a.accord.std) LiftsOn.id.fst (fun _ h => h)
      LiftsOn.id.snd.fst (y := fun x => y x.1 j x.2.1) ?_
      (fun _ _ => wide a.rack ..) LiftsOn.id.snd.snd
    exact (a.rack.lifts j).comp
      (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd))
      (fun _ h => h.1)

theorem price_loss {r} (cost : Price r y) :
    Price (r - d.M.fee d.q) (listen p y) := by
  intro w j ψ
  by_cases h : p.Cue w
  · exact ((a.ready h).price_loss ψ (rack_band a.rack ..) (cost w j ψ)).mono
      (by price [d.M.losses d.q])
  · unfold listen; rw [off h]; exact .zero

theorem solves : readout p (listen p y) = y := by
  funext w j ψ
  unfold readout listen
  by_cases h : p.Cue w
  · exact (a.ready h).solves ψ (rack_band a.rack ..)
  · rw [off h, a.mute h]; exact (p.resonating ..).map_zero

theorem restore : listen p (readout p y) = y := by
  funext w j ψ
  unfold listen readout
  by_cases h : p.Cue w
  · have g := rack_band a.rack w j ψ
    exact ((a.ready h).unique ((a.frozen.lace h g zero_mem_delta).band ψ) g rfl).symm
  · rw [off h, a.mute h]

end Recital

theorem listen_zero {p : Camp T} (a : p.Dressed d) :
    listen p 0 = 0 :=
  funext (fun _ => Recital.silent_listen a rfl)

theorem joint_listen {p : P → Camp T} (a : Camp.Joint p)
    {U} {y : P → Vars} (h : Vars.Joint y U)
    {d : P → Dress} {s : P → Seat} (f : ∀ x ∈ U, Rack (d x) (s x) (y x).harm)
    (j) : LiftsOn (fun t : P × Word × K × Y =>
      listen (p t.1) (y t.1).harm t.2.1 j t.2.2.1 t.2.2.2)
      {t | t.1 ∈ U ∧ IntWord t.2.1} := by
  refine lift_wave (a.comp LiftsOn.id.fst)
    LiftsOn.id.snd.fst (fun _ m => m.2) LiftsOn.id.snd.snd.fst
    (y := fun t => (y t.1).harm t.2.1 j t.2.2.1) ?_
    (fun _ m => Recital.wide (f _ m.1) ..) LiftsOn.id.snd.snd.snd
  exact (h.harm j).comp
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair
      (LiftsOn.id.fst.snd.snd.fst.pair LiftsOn.id.snd))) (fun _ m => m.1)

theorem arc_listen {p : K → Camp T} (pic : Picture p d.M 0)
    {y : K → Pages} {s : K → Seat} {r} (ar : Arc y)
    (h : ∀ t ∈ delta, Recital d (p t) (s t) (y t) ∧ Price r (y t)) :
    Arc (fun t => listen (p t) (y t)) := by
  have a : Mount d p 0 := ⟨pic, fun t ht => (h t ht).1.accord.dressed⟩
  intro w j ψ
  unfold listen
  by_cases hw : (p 0).Cue w
  · exact (a.arc hw (r := r) (ar w j ψ) (fun t ht =>
      ⟨Recital.rack_band (h t ht).1.rack .., (h t ht).2 w j ψ⟩) ψ).congr
      (by intro; simp)
  · exact (Arc.const 0).congr (fun _ ht => (off ((a.cue w ht).not.mpr hw) _ _).symm)

end Harmonics

abbrev column (p : Camp T) (lock : Bool) := T.all.answer p lock

/-- What we need on the tray to supply kernel estimates. -/
structure ReturnTicket (d : Dress) (p : Camp T) (lock : Bool) (y : Vars) : Prop where
  answer : T.all.Answer p lock y (column p lock y)
  leaf : Leaf d T (column p lock y)
  rest : T.primary = true → y.Rest → (column p lock y).Rest
  light {r} : d.M.Load r y → d.M.Light (r - d.M.fee d.q) (column p lock y)
  bright {r} : d.M.Clear r y → d.M.Bright (r - d.M.fee d.q) (column p lock y)
  ball {r} : d.M.Box r y → d.M.Ball (r - d.M.fee d.q) (column p lock y)

section Carriers

/-!
## The rough venue, carriers

From the chamber bounds on money to the rough venue prices.
Keep the oscillator aperture (and treat carriers of the live tray
independently of the satellite). Spin estimate.

`money`, `bright`: a priori bounds via estimates on a single slide in
longitude. If zero slide we don't require the speed bound; this
is for the sup estimate. `fixed` preserves orbital width from
the data and gives lightness even if no speed bound is available.
-/

open Camp
variable [ChamberTheory]
variable {d : Dress} {U : Tray T} {p : Camp T} {l : Bool} {z y : Vars} {r : ℝ}

theorem room_one (h : U.Room d.band z) : U.Room 1 z :=
  h.widen (fun _ => (d.bandwidth _).2)

theorem market {P R : Type} [Reps P R] {s : Spot P} {p : P → Camp T} (a : Show d s p) :
    Market U s p d.band d.coin :=
  have gate i (hi : U.has i) : Access s p d.band d.coin i := by
    intro j hj
    have w := a.lane hj.play
    rw [hj.tag] at w
    exact (a.lane (U.play hi)).gate w (d.span_false _)
  { band := d.bandwidth
    fine := fun _ e => (e a.rough).elim
    unit := by rw [a.rough]; exact d.cheap
    sat := gate _
    low := by rw [a.rough]; kgrow [T.ledger 0]
    get := gate _
    freq := fun {i} hi => by
      rw [a.rough]
      kgrow [(a.dressed s.eye).F (U.play hi), d.upper (tag i), d.cheap] }

/-- Operators throughout a run on a venue. -/
structure Booth (d : Dress) (p : Camp T) (l : Bool) : Prop where
  licensed : ∃ s, p.Licensed s d.M
  open_lock : l ≤ !T.primary

theorem Booth.dressed (a : Booth d p l) : p.Dressed d :=
  a.licensed.choose_spec.toAccord.dressed

/-- Marking respects carrier band even without longitudinal
analyticity; important in angular interpolation. -/
theorem mark_room (a : p.Dressed d) (h : U.Room d.band z) (l : Bool) :
    U.Room d.band (U.mark p l z) := by
  obtain ⟨_, m⟩ := (h.dry_money a.eps_ne).exists
  have c := a.dry_scene
  have g := m.spend c rfl (fun _ => h.toHolds)
  exact (g.mark c.toShade (market (c.show_skid rfl (fun _ => a))) l).room
    (fun _ => ((room_one h).marked a.toStandard l).toTwist) 0

abbrev loss (d : Dress) := d.M.fee d.q

theorem loss_ok (d : Dress) :
    132 * d.u ≤ loss d ∧ 100 * loss d ≤ d.M.H :=
  by constructor <;> rarith [d.M.losses d.q]

variable {e : Slide thin}

abbrev skim (e : Slide thin) := e.test haze_le_thin

section

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem skim_gem {f : K → A} (g : e.Pays 1) (l : Lifts f) (w : PeriodicAngle f)
    (h : Price r f) (b : e.a ≠ 0 → Speed r f) :
    Gem (skim e) (mon r) (fun _ => f) :=
  have m ψ := price_money.mp (h ψ)
  gem_edge _ _ (LiftsOn.id.snd.post l) (fun _ => w) m m fun ψ => by
    by_cases n : e.a = 0
    · rw [n, add_zero, sub_self, Cart.size_zero]; exact .zero
    refine (move l (b n) _ _).trans ?_
    rw [add_sub_cancel_left, mul_comm]
    exact KBound.mul (by simpa [Slide.Pays] using g) .rfl

end

theorem skim_token {x : K} (h : Price r x) : Token (skim e) (mon r) (fun _ => x) :=
  skid_token (e.skid haze_le_thin) (.const _) (by change _ ≲ₖ[thin] _; kgrow [h])

theorem skim_money (g : e.Pays 1) (h : U.Room d.band y) (b : d.M.Load r y)
    (sp : e.a ≠ 0 → d.M.Clear r y) :
    Money U (skim e) d.band (mon r * d.coin ^ 6) (mon r)
      (mon (r + d.M.k)) (fun _ => y) := by
  obtain ⟨m, f, u, _, lb, o, _⟩ := b.price
  have more : mon r ≲ₖ[(skim e).b] mon r * d.coin ^ 6 := by
    change _ ≲ₖ[thin] _; kgrow [d.cheap]
  refine {
    m := fun {_} _ _ => skim_gem g (h.lm ..) (h.pm _ _) (m _ _) (fun t => (sp t).dm ..)
    f := fun {_} _ _ => skim_gem g (h.lf ..) (h.pf _ _) (f _ _) (fun t => (sp t).df ..)
    u := fun {i} _ j => ?_
    nu := fun _ => skim_token (b.nu _)
    b := (skim_token lb).mono more
    geo := fun _ _ => (skim_token (o ..)).mono more }
  have k := h.lace i j
  refine d.rough_orb rfl ((clearL k).comp (.snd .id) (fun _ _ => trivial))
    (fun _ => k.periodic) (fun ψ v => ?_)
  exact (skim_gem g (f := fun θ => y.u i j θ v)
    ((LiftsOn.id.pair (.const _)).post k.lifts) (fun x _ hs => congrFun (k.periodic x hs) _)
    (fun θ => u _ _ θ v) (fun t => (sp t).du ..)).streak ψ

namespace Booth
variable (a : Booth d p l)
include a

theorem money (sol : U.Answer p l y z)
    (h : U.Room d.band y) (b : d.M.Load r y) (g : e.Pays 1)
    (sp : e.a ≠ 0 → d.M.Clear r y) :
    Money U (skim e) d.band (mon (r - loss d)) (mon (r - loss d + d.M.k))
      (mon (r - loss d)) (fun _ => z) := by
  have lic := a.licensed.choose_spec
  obtain ⟨_, green⟩ := lic.green
  have m := skim_money g h b sp
  have sc := ((joint_const _ _ a.dressed.toStandard).skid (e.skid haze_le_thin)
    lic.pace g).show_skid rfl (fun _ => a.dressed)
  have move {A B C D E F : K}
      {w : K → Vars} (mw : Money U (skim e) d.band A B C w)
      (x : A ≲ₖ[thin] D) (y : B ≲ₖ[thin] E) (z : C ≲ₖ[thin] F) :
      Money U (skim e) d.band D E F w := mw.mono x y z
  have cheap := d.cheap
  have rate := lic.eps
  have v := ChamberTheory.fee lic.pace green a.open_lock g (market sc) sol
    (move m .rfl (by kgrow [cheap]) (by kgrow [cheap, rate]))
  have compare : (mon r * d.coin ^ 6) * d.coin ^ 60 ≲ₖ[thin] mon (r - loss d) := by
    unfold Dress.coin tix; kgrow [loss_ok d]
  exact move v compare (by kgrow [compare, rate]) compare

theorem fixed (sol : U.Answer p l y z)
    (h : U.Room d.band y) (b : d.M.Load r y) :
    U.Room d.band z ∧ d.M.Light (r - loss d) z := by
  have k := a.money sol h b flat_pays (fun n => (n rfl).elim)
  have g := fun _ : K => sol.room.toHolds
  have m : Price (r - loss d + d.M.k) z.m :=
    fun i j ψ => price_money.mpr ((k.m_all g i j).start ψ)
  have f : Price (r - loss d + d.M.k) z.f :=
    fun i j ψ => price_money.mpr ((k.f_all g i j).start ψ)
  refine ⟨k.room (fun _ => sol.room.toTwist) 0, ⟨?_, m, f⟩⟩
  have le := le_add_of_nonneg_right (a := r - loss d) d.k_nonneg
  refine ⟨m.mono le, f.mono le,
    fun i j ψ x => price_money.mpr (((k.u_all g i j).eval x).start ψ),
    fun i => price_money.mpr ((k.nu_all g i).start 0), price_money.mpr (k.b.start 0),
    fun i j => price_money.mpr ((k.geo_all g i j).start 0), ?_⟩
  change Price _ z.harm
  rw [sol.room.harm]; exact .zero

theorem light (sol : U.Answer p l y z)
    (h : U.Room d.band y) (b : d.M.Load r y) :
    d.M.Light (r - loss d) z := (a.fixed sol h b).2

omit a in
theorem via_slide {q} {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : K → A}
    (h : Ribbon q f) (s : Sliding haze_le_thin 1 (mon r) f) :
    Speed r f :=
  (speed_iff h).mpr fun x y => (s.sub _ _).trans (by rw [add_sub_cancel_left, one_mul, mul_comm])

theorem bright (sol : U.Answer p l y z)
    (h : U.Room d.band y) (b : d.M.Clear r y) (reg : Leaf d T z) :
    d.M.Bright (r - loss d) z :=
  let g := fun _ : K => sol.room.toHolds
  let k e ge := a.money sol h b.toLoad (e := e) ge (fun _ => b)
  ⟨a.light sol h b.toLoad,
    fun i j => via_slide ((reg.band i).m j) (fun e ge => (k e ge).m_all g i j),
    fun i j => via_slide ((reg.band i).f j) (fun e ge => (k e ge).f_all g i j),
    fun i j w => via_slide (web_ribbon ((reg.band i).u j) w) fun e ge =>
      ((k e ge).u_all g i j).eval w⟩

end Booth

/-! ## Spin

First read off the enhanced frequency control from the helicity
difference of the mass row. For the other differences, use that
exchanging sheets commutes with marking.
-/

theorem gap (a : p.Dressed d) {i} (hi : T.Play i) (ψ) :
    ExactPrice (-d.M.k) (p.raised i ψ) := by
  have g := a.raised hi ψ
  unfold Camp.gap at g
  kgrow [g, a.eps_price, T.ledger i]

def spinDiff (w : Vars) := exchange Fin.revPerm w - w

theorem spin_room (h : U.Room d.band y) : U.Room d.band (spinDiff y) :=
  h.swap.sub h

theorem spin_answer (sol : U.Answer p l y z) :
    U.Answer p l (spinDiff y) (spinDiff z) where
  room := sol.swap.room.sub sol.room
  eq := by rw [spinDiff, spinDiff, Tray.mark_sub, sol.swap.eq, sol.eq]

theorem both {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {g : Fin 2 → A}
    (h : Price r (g 1 - g 0)) (j : Fin 2) : Price r (g j.rev - g j) := by
  fin_cases j
  · exact h
  · exact neg_sub (g 1) (g 0) ▸ h.neg

theorem spin_load (h : U.Room d.band y) (b : d.M.Box r y) :
    d.M.Load (r + d.M.r) (spinDiff y) := by
  have n : (spinDiff y).nu = 0 := sub_self _
  refine ⟨?_, n.symm ▸ Price.zero⟩
  rw [Vars.price_iff, n, (spin_room h).harm,
    show (spinDiff y).b = 0 from sub_self _, show (spinDiff y).geo = 0 from sub_self _]
  exact ⟨fun i j => both ((b.spin_m i).mono (by price [d.good.ledger])) j,
    fun i j => both (b.spin_f i) j, fun i j => both (b.spin_u i) j,
    .zero, .zero, .zero, .zero⟩

theorem spin_eq (sol : U.Answer p l y z) {i} (hi : U.has i) (ψ) :
    helDiff y.m i ψ =
      helDiff z.f i ψ * p.raised i ψ / p.f i ψ := by
  rw [← sol.eq, helDiff, U.mark_m _ _ _ hi, Pi.sub_apply, massRow, massRow, helDiff, Pi.sub_apply]
  ring

theorem spin_f (a : p.Dressed d) (sol : U.Answer p l y z) (b : d.M.Box r y) :
    Price (r - loss d + (d.M.r + d.M.D + d.M.k - 6 * d.M.H)) (helDiff z.f) := by
  intro i ψ
  by_cases h : U.has i
  · have k := b.spin_m i ψ
    rw [spin_eq sol h] at k
    kgrow [k, gap a (U.play h) ψ, a.freq_exact (U.play h) ψ, d.geo (tag i), loss_ok d]
  rw [helDiff, (sol.room.off h).2.1, Pi.zero_apply, Pi.zero_apply, sub_self]
  exact .zero

theorem Booth.ball (a : Booth d p l) (sol : U.Answer p l y z)
    (h : U.Room d.band y) (b : d.M.Box r y) (reg : Leaf d T z) :
    d.M.Ball (r - loss d) z := by
  have s := a.light (spin_answer sol) (spin_room h) (spin_load h b)
  refine ⟨?_, ?_, ?_, ?_, spin_f a.dressed sol b, ?_⟩
  · rw [sub_add_eq_add_sub]; exact a.light sol h b.load
  · rw [sub_add_eq_add_sub]; exact a.bright sol h b.clear reg
  · rw [sol.room.harm]; exact .zero
  · rw [← add_assoc, sub_add_eq_add_sub]
    exact fun i => s.m i 0
  · rw [sub_add_eq_add_sub]
    exact fun i => s.price.2.2.1 i 0

/-! ## Existence -/

theorem reachable_of_clear (h : U.Room d.band y) (b : d.M.Clear r y) :
    Reachable U y := by
  refine ⟨room_one h, mon r * d.coin ^ 6, fun e g =>
    ((skim_money g h b.toLoad (fun _ => b)).mono .rfl ?_ ?_).widen
      (fun _ => (d.bandwidth _).2)⟩
  · change _ ≲ₖ[thin] _; kgrow [d.cheap]
  · change _ ≲ₖ[thin] _; kgrow [d.cheap, d.k_nonneg]

theorem some_clear {s} (a : p.Layout s) (h : Leaf d T y) :
    ∃ r, d.M.Clear r y := by
  have fit : (d.venue s).Fit y :=
    a.assemble (by rw [plain_eq h.harm]; exact h) (by rw [h.harm]; exact rack_zero)
  obtain ⟨r, b⟩ := fit.toShape.price_finite
  let n := max (d.span true) d.M.k
  have le := le_max_right (d.span true) d.M.k
  refine ⟨r - n, ⟨b.mono (sub_le_self _ (d.k_nonneg.trans le)),
    b.2.2.2.1.mono (by unfold n; rarith [le])⟩,
    fun i j => (((h.band i).m j).speed (b.1 i j)).mono ?_,
    fun i j => (((h.band i).f j).speed (b.2.1 i j)).mono ?_,
    fun i j w => ((web_ribbon ((h.band i).u j) w).speed
      (fun ψ => b.2.2.1 i j ψ w)).mono ?_⟩
  all_goals exact sub_le_sub_left ((d.span_true _).trans (le_max_left ..)) _

theorem reachable {s} (a : p.Layout s) (h : Leaf d T y) :
    Reachable T.all y :=
  (some_clear a h).elim fun _ => reachable_of_clear h.room

namespace Booth
variable (a : Booth d p l)
include a

theorem answer (h : Leaf d T y) : T.all.Answer p l y (column p l y) :=
  let v := a.licensed.choose_spec
  (reachable v.toLayout h).answer v.pace v.green.choose_spec a.open_lock

theorem unique (sol : U.Answer p l y z)
    {x} (sol' : U.Answer p l y x) : z = x :=
  let v := a.licensed.choose_spec
  ChamberTheory.unique v.pace v.green.choose_spec a.open_lock sol sol'

theorem rest (sol : U.Answer p l y z)
    (h : T.primary = true) (g : y.Rest) : z.Rest := by
  refine rest_of_fixed sol.room.harm fun t => ?_
  have k := a.dressed.toStandard
  have s := sol.shift k k (k.shifted h (-t))
  rw [neg_neg, g.turn] at s
  exact a.unique s sol

end Booth

/-! ## Arcs on carriers

For both parameter arcs and longitude regularity use varying-operator
interpolation. For the latter, conjugate by angular translation.
Prescribe fees in the Screen gauges. The key inputs in
`arc_pan` are the fixed estimates (below: `pan_cost`) and
the smallness of the change in the translated forward operator.

For that variation see `rewind_money` and `vary`: test on a
two-path spot with moving angles on one side. Arc arguments
along the spot, panned for compatibility, have exact agreement
in the tilting view; so applying the mark operator to them
gives a money estimate on both paths simultaneously, and
differencing we gain enough to pay all fees.
-/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Gauze A]
variable (e : Eye Vars A)

def lens (e : Eye Vars A) (r : ℝ) : Screen Vars :=
  .all fun i : Eye A K => .cart (i.comp e).linear (mon r)

theorem lens_ok : (lens e r).valid thin z ↔ Price r (e z) :=
  ⟨fun h => Gauze.price (fun i => price_money.mpr (h i)),
   fun h i => price_money.mp (i.price h)⟩

theorem lens_put {w : K → Vars} (a : Arc w) (h : ∀ t ∈ delta, Price r (e (w t))) :
    (lens e r).mist thin 0 w :=
  fun i => Fog.of_thin ((i.comp e).arc a)
    (fun t m => price_money.mp (i.price (h t m)))

theorem lens_arc {w : K → Vars} (k : (lens .ident r).mist thin 0 w) :
    Arc w := Gauze.arc fun i => (k i).arc

end

def row (d : Dress) (r : ℝ) :=
  (lens .ident r).and (lens Vars.eye_nu (r + d.M.k))

def seat (d : Dress) (r : ℝ) :=
  (lens .ident r).and
    ((lens Vars.eye_m (r + d.M.k)).and (lens Vars.eye_f (r + d.M.k)))

theorem row_ok : (row d r).valid thin y → d.M.Load r y :=
  fun h => ⟨(lens_ok _).mp h.1, (lens_ok _).mp h.2⟩

theorem seat_ok : (seat d r).valid thin z ↔ d.M.Light r z :=
  ⟨fun h => ⟨(lens_ok _).mp h.1, (lens_ok _).mp h.2.1, (lens_ok _).mp h.2.2⟩,
    fun h => ⟨(lens_ok _).mpr h.price, (lens_ok _).mpr h.m, (lens_ok _).mpr h.f⟩⟩

theorem row_put {w : K → Vars} (a : Arc w) (h : ∀ t ∈ delta, d.M.Load r (w t)) :
    (row d r).mist thin 0 w :=
  ⟨lens_put _ a (fun t m => (h t m).price), lens_put _ a (fun t m => (h t m).nu)⟩

/-- Translate all longitude arguments (no change in geometric slots). -/
def pan (α : K) : Vars →ₗ[K] Vars where
  toFun w := { ahead α w with geo := w.geo }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pan_pan (α β) (z) : pan α (pan β z) = pan (α + β) z := by
  apply Vars.ext <;> try rfl
  all_goals funext i j ψ; simp [pan, ahead, add_assoc]

theorem pan_zero (z) : pan 0 z = z := by
  apply Vars.ext <;> try rfl
  all_goals funext i j ψ; simp [pan, ahead]

theorem pan_back (α) (z) : pan (-α) (pan α z) = z := by
  rw [pan_pan, neg_add_cancel, pan_zero]

theorem pan_front (α) (z) : pan α (pan (-α) z) = z := by
  rw [pan_pan, add_neg_cancel, pan_zero]

theorem pan_room (h : U.Room d.band z) (α) :
    U.Room d.band (pan α z) :=
  { h.advance α with geo_off := h.geo_off }

theorem pan_price (b : Price r z) (α) : Price r (pan α z) :=
  match b with
  | ⟨m, f, u, n, k, g, h⟩ => ⟨fun _ _ _ => m .., fun _ _ _ => f .., fun _ _ _ => u _ _ _,
    n, k, g, fun _ _ _ => h _ _ _⟩

theorem pan_light {M : Meter} (b : M.Light r z) (α) : M.Light r (pan α z) :=
  ⟨pan_price b.price _, fun _ _ _ => b.m .., fun _ _ _ => b.f ..⟩

theorem pan_load {M : Meter} (b : M.Load r z) (α) : M.Load r (pan α z) :=
  ⟨pan_price b.price _, b.nu⟩

def scanning (U : Tray T) (p : Camp T) (l : Bool) (α : K) :=
  (pan α).comp ((U.marking p l).comp (pan (-α)))

theorem Booth.pan_cost (a : Booth d p l) (h : U.Room d.band z)
    {α} (b : d.M.Load r (scanning U p l α z)) :
    d.M.Light (r - loss d) z := by
  have g : d.M.Load r (U.mark p l (pan (-α) z)) := by
    rw [← pan_back α (U.mark ..)]
    exact pan_load b _
  have j := pan_room h (-α)
  exact pan_front α z ▸ pan_light
    (a.light ⟨room_one j, rfl⟩ (mark_room a.dressed j l) g) α

variable {θ : K → K}
local notation "k₀" => smallScreen d θ

def rewind (θ : K → K) (w : K → Vars) (x : Dial) :=
  pan (-(if x.bit then θ x.val.2 else 0)) (w x.val.2)

def see (k : Spot Dial) (v : Dial → Vars) (b : Bool) (t : K) :=
  pan (k.tilt b t) (v (k.see b t))

theorem see_rewind (w b t) : see k₀ (rewind θ w) b t = w t :=
  pan_front _ _

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem rewind_streak {w : K → Vars} (f : Vars → A) (ar : Arc fun t => f (w t))
    (g : ∀ t ∈ delta, Price r (f (w t))) :
    Streak k₀ (mon r) (fun b t => f (see k₀ (rewind θ w) b t)) := by
  simp only [see_rewind]
  apply (rough_streak (s := k₀) rfl).mpr
  exact ⟨fun _ => ar, fun _ t ht => price_money.mp (g t ht),
    fun _ _ => by rw [sub_self, Cart.size_zero]; exact .zero⟩

end

theorem rewind_money {w : K → Vars} (h : ∀ t, U.Room d.band (w t)) (ar : Arc w)
    (g : ∀ t ∈ delta, d.M.Light r (w t)) :
    Money U k₀ d.band (mon r * d.coin ^ 6) (mon (r + d.M.k)) (mon r) (rewind θ w) := by
  have j x : U.Room d.band (rewind θ w x) := pan_room (h _) _
  obtain ⟨m, f, u, n, k, o, _⟩ := ar
  have grow : mon r ≲ₖ[(k₀).b] mon r * d.coin ^ 6 := by
    change _ ≲ₖ[thin] _; kgrow [d.cheap]
  constructor
  · intro i _ l
    exact ice_gem (fun x => (j x).lm ..) (fun x => (j x).pm _ _)
      (fun ψ => rewind_streak (fun z => z.m i l ψ) (m _ _ _) (fun t ht => (g t ht).m ..))
  · intro i _ l
    exact ice_gem (fun x => (j x).lf ..) (fun x => (j x).pf _ _)
      (fun ψ => rewind_streak (fun z => z.f i l ψ) (f _ _ _) (fun t ht => (g t ht).f ..))
  · intro i _ l
    exact d.rough_orb rfl (ice_clear (fun x => (j x).lace i l))
      (fun x => ((j x).lace i l).periodic)
      (fun ψ v => rewind_streak (fun z => z.u i l ψ v) (u _ _ _ _)
        (fun t ht => (g t ht).price.2.2.1 ..))
  · intro i _
    exact ice_gem (fun _ => .const _) (fun _ => .const _)
      (fun _ => rewind_streak (fun z => z.nu i) (n _) (fun t ht => (g t ht).price.2.2.2.1 ..))
  · intro i _ l
    refine Gem.mono ?_ grow
    exact ice_gem (fun _ => .const _) (fun _ => .const _)
      (fun _ => rewind_streak (fun z => z.geo i l) (o _ _)
        (fun t ht => (g t ht).price.2.2.2.2.2.1 ..))
  · refine Gem.mono ?_ grow
    exact ice_gem (fun _ => .const _) (fun _ => .const _)
      (fun _ => rewind_streak (fun z => z.b) k (fun t ht => (g t ht).price.2.2.2.2.1))

theorem variation {v : Dial → Vars} {A B}
    (m : Money U k₀ d.band A A B v) (h : ∀ x, U.Holds (v x))
    (b : (k₀).cost * A ≲ₖ[thin] mon r) (n : (k₀).cost * B ≲ₖ[thin] mon (r + d.M.k)) :
    let diff t := see k₀ v true t - see k₀ v false t
    Arc diff ∧ ∀ t ∈ delta, d.M.Load r (diff t) := by
  intro diff
  have empty t : (diff t).harm = 0 := by simp [diff, see, pan, ahead, (h _).harm]
  have mass i j ψ := ((m.m_all h i j).streak ψ).diff
  have freq i j ψ := ((m.f_all h i j).streak ψ).diff
  have wave i j ψ x := (((m.u_all h i j).eval x).streak ψ).diff
  have det i := ((m.nu_all h i).streak 0).diff
  have geo i j := ((m.geo_all h i j).streak 0).diff
  have level := (m.b.streak 0).diff
  constructor
  · rw [Vars.arc_iff]
    exact ⟨fun _ _ _ => (mass ..).arc, fun _ _ _ => (freq ..).arc,
      fun _ _ _ _ => (wave ..).arc, fun _ => (det _).arc, level.arc, fun _ _ => (geo ..).arc,
      (Arc.const 0).congr fun _ _ => (empty _).symm⟩
  · intro t ht
    have p : Price (r + d.M.k) (diff t).nu :=
      fun _ => price_money.mpr (((det _).bound ht).trans n)
    refine ⟨?_, p⟩
    rw [Vars.price_iff, empty]
    exact ⟨fun _ _ _ => price_money.mpr (((mass ..).bound ht).trans b),
      fun _ _ _ => price_money.mpr (((freq ..).bound ht).trans b),
      fun _ _ _ _ => price_money.mpr (((wave ..).bound ht).trans b),
      p.mono (le_add_of_nonneg_right d.k_nonneg), price_money.mpr ((level.bound ht).trans b),
      fun _ _ => price_money.mpr (((geo ..).bound ht).trans b), .zero⟩

theorem vary {p : K → Camp T} (a : Mount d p θ) (l)
    (w : K → Vars) (h : ∀ t, U.Room d.band (w t))
    (mist : (seat d (r - loss d)).mist thin 0 w) :
    (row d r).mist thin 0 (fun t => scanning U (p t) l (θ t) (w t) - U.mark (p 0) l (w t)) := by
  let g : Dial → Camp T := fun x => p (screenTime x)
  have show' : Show d k₀ g := a.view
  have eps := (show'.dressed (k₀).eye).eps_price
  have valid t ht : d.M.Light (r - loss d) (w t) :=
    seat_ok.mp ((seat ..).at_node mist ht)
  have m : Spend U k₀ g d.band (mon (r - loss d) * d.coin ^ 6) (rewind θ w) :=
    Money.spend ((rewind_money h (lens_arc mist.1) valid).mono .rfl
      (by change _ ≲ₖ[thin] _; kgrow [eps, d.cheap])
      (by change _ ≲ₖ[thin] _; kgrow [d.cheap]))
      show'.toScene rfl (fun _ => (pan_room (h _) _).toHolds)
  let v x := U.mark (g x) l (rewind θ w x)
  obtain ⟨ar, b⟩ := variation (v := v) (r := r) (m.mark show'.toShade (market show') l)
    (fun _ => U.marked ..)
    (by change mon (d.M.H / 2) * _ ≲ₖ[thin] _; unfold Dress.coin tix; kgrow [d.U, loss_ok d])
    (by change mon (d.M.H / 2) * _ ≲ₖ[thin] _; unfold Dress.coin tix; kgrow [d.U, loss_ok d, eps])
  have eq (t) (ht : t ∈ delta) :
      see k₀ v true t - see k₀ v false t =
        scanning U (p t) l (θ t) (w t) - U.mark (p 0) l (w t) := by
    simp [see, v, g, screenTime, smallScreen, screen, rewind, Dial.bit, Dial.time, ht, pan_zero]
    rfl
  exact row_put (ar.congr eq) fun t ht => eq t ht ▸ b t ht

/-- Longitudes may be tested in varying frames. -/
theorem arc_pan {p : K → Camp T} (a : ∀ t ∈ delta, Booth d (p t) l)
    (pic : Picture p d.M θ) {y z : K → Vars}
    (ar : Arc fun t => pan (θ t) (y t))
    (sol : ∀ t ∈ delta,
      U.Answer (p t) l (y t) (z t) ∧ U.Room d.band (y t) ∧ d.M.Load r (y t)) :
    Arc fun t => pan (θ t) (z t) := by
  let S : Submodule K Vars :=
    ⟨⟨⟨U.Room d.band, Tray.Room.add⟩, .zero⟩, fun c _ h => Tray.Room.smul h c⟩
  let f t := pan (θ t) (z t)
  suffices h : (seat d (r - loss d)).mist thin 0 f from lens_arc h.1
  refine Screen.solve_thin S _ (row d r) (fun t => scanning U (p t) l (θ t))
    (U.marking (p 0) l) ?_ ?_
    (row_put ar fun t ht => pan_load (sol t ht).2.2 _)
    (fun t ht _ h b => seat_ok.mpr ((a t ht).pan_cost h (row_ok b)))
    (vary ⟨pic, fun t ht => (a t ht).dressed⟩ l)
  · intro t ht
    obtain ⟨b, h, g⟩ := sol t ht
    exact pan_room ((a t ht).fixed b h g).1 _
  · intro t ht
    change pan _ (U.mark _ _ (pan (-(θ t)) (pan (θ t) _))) = _
    rw [pan_back, (sol t ht).1.eq]

/-! ## Longitude

Work at a given target width, cropping the tray (autonomy of
live carriers) if apertures differ.
-/

section
variable (U : Tray T)

theorem crop_room {q} (h : T.all.Room q z) :
    U.Room q (U.clip z) :=
  let x i := if U.has i then z else 0
  have g i : T.all.Room q (x i) := by unfold x; split; exact h; exact .zero
  have m i : (U.clip z).m i = (x i).m i := by simp [Tray.clip, Tray.onLane, x]; split <;> rfl
  have f i : (U.clip z).f i = (x i).f i := by simp [Tray.clip, Tray.onLane, x]; split <;> rfl
  have u i : (U.clip z).u i = (x i).u i := by simp [Tray.clip, Tray.onLane, x]; split <;> rfl
  { toHolds := h.toHolds.clip U
    m := fun i => (m i).symm ▸ (g i).m i
    f := fun i => (f i).symm ▸ (g i).f i
    u := fun i => (u i).symm ▸ (g i).u i
    mean := fun i => (f i).symm ▸ (g i).mean i
    pm := fun i => (m i).symm ▸ (g i).pm i
    pf := fun i => (f i).symm ▸ (g i).pf i
    lm := fun i => (m i).symm ▸ (g i).lm i
    lf := fun i => (f i).symm ▸ (g i).lf i
    lace := fun i => (u i).symm ▸ (g i).lace i }

theorem crop_answer (sol : T.all.Answer p l y z) :
    U.Answer p l (U.clip y) (U.clip z) where
  room := crop_room U sol.room
  eq := by
    rw [Tray.mark_clip, Tray.mark, p.score_eq, Tray.clip_attach, sol.eq]

theorem crop_lane {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {f : Clr → A} (b : Price r f) : Price r (U.onLane f) := by
  intro i
  unfold Tray.onLane; split
  · exact b _
  · exact .zero

theorem crop_load {M : Meter} (b : M.Load r y) : M.Load r (U.clip y) :=
  match b.price with
  | ⟨m, f, u, n, k, g, _⟩ =>
    ⟨⟨crop_lane U m, crop_lane U f, crop_lane U u, crop_lane U n, k, g, .zero⟩, crop_lane U b.nu⟩

end

abbrev AtWidth (d : Dress) (z : Vars) (i : Clr) (s : ℝ) :=
  Reel.BandOK z i s (d.band (tag i))

theorem quiet {i} (h : U.Cut z) (n : ¬U.has i) (d s) : AtWidth d z i s := by
  obtain ⟨m, f, u, _⟩ := h.off n
  constructor
  · rw [m]; exact fun _ => .zero
  · rw [f]; exact fun _ => .zero
  · rw [u]; exact fun _ => .zero

theorem crop_width {s i} (hi : U.has i) :
    AtWidth d (U.clip z) i s ↔ AtWidth d z i s := by
  constructor
  · rintro ⟨m, f, u⟩
    rw [U.clip_m _ hi] at m; rw [U.clip_f _ hi] at f; rw [U.clip_u _ hi] at u
    exact ⟨m, f, u⟩
  · rintro ⟨m, f, u⟩
    constructor
    · rw [U.clip_m _ hi]; exact m
    · rw [U.clip_f _ hi]; exact f
    · rw [U.clip_u _ hi]; exact u

theorem width_iff (h : U.Room d.band z) (s) :
    (∀ i, AtWidth d z i s) ↔
      ∀ θ : K → K, Arc θ → (∀ t ∈ delta, High s (θ t)) →
        Arc (fun t => pan (θ t) z) := by
  constructor
  · intro g θ ar hi
    exact ⟨fun i j ψ => listen_iff.mpr ((g i).m j).hol θ ar hi ψ,
      fun i j ψ => listen_iff.mpr ((g i).f j).hol θ ar hi ψ,
      fun i j ψ => (listen_weave.mp ((g i).u j)).2 θ ar hi ψ,
      .const _, .const _, .const _, by
        change Arc fun t w j ψ => z.harm w j (ψ + θ t)
        rw [h.harm]; exact Arc.const (0 : Word → Sheets)⟩
  · intro g i
    exact ⟨fun j => ⟨h.pm i j, h.lm i j, listen_iff.mp (fun θ a b => (g θ a b).1 i j)⟩,
      fun j => ⟨h.pf i j, h.lf i j, listen_iff.mp (fun θ a b => (g θ a b).2.1 i j)⟩,
      fun j => listen_weave.mpr ⟨h.lace i j, fun θ a b => (g θ a b).2.2.1 i j⟩⟩

namespace Booth
variable (a : Booth d p l)
include a

theorem width_all (sol : U.Answer p l y z) (h : U.Room d.band y) (b : d.M.Load r y)
    {s} (le : beam d.M ≤ s) (w : ∀ i, AtWidth d y i s) :
    ∀ i, AtWidth d z i s := by
  refine (width_iff (a.fixed sol h b).1 _).mpr fun θ ar hi =>
    arc_pan (fun _ _ => a) (a.licensed.choose_spec.picture ar
      (fun t m => (hi t m).mono le))
      ((width_iff h _).mp w θ ar hi) (fun _ _ => ⟨sol, h, b⟩)

theorem page (h : Page d T y) : Page d T (column p l y) where
  toTwist := (a.answer h.leaf).room.toTwist
  band := by
    obtain ⟨_, b⟩ := some_clear a.licensed.choose_spec.toLayout h.leaf
    exact a.width_all (a.answer h.leaf) h.leaf.room b.toLoad le_rfl h.band

theorem leaf (h : Leaf d T y) : Leaf d T (column p l y) where
  toTwist := (a.answer h).room.toTwist
  band i := by
    have sol := a.answer h
    obtain ⟨_, b⟩ := some_clear a.licensed.choose_spec.toLayout h
    by_cases hi : T.Play i
    · let U : Tray T := {
        has := fun j => T.Play j ∧ d.span (tag j) ≤ d.span (tag i)
        play := And.left
        earn := fun j => ⟨j.play, by rw [j.tag]; exact d.span_false _⟩ }
      refine (crop_width (show U.has i from ⟨hi, le_rfl⟩)).mp
        (a.width_all (crop_answer U sol) (crop_room U h.room) (crop_load U b.toLoad)
          (d.beam.trans (d.span_le _)) (fun j => ?_) i)
      by_cases hj : U.has j
      · obtain ⟨m, f, u⟩ := h.band j
        exact (crop_width hj).mpr ⟨fun k => (m k).mono hj.2, fun k => (f k).mono hj.2,
          fun k => (u k).mono hj.2 le_rfl le_rfl⟩
      exact quiet (U.cut _) hj ..
    exact quiet sol.room.toCut hi ..

theorem pay (h : Leaf d T y) : ReturnTicket d p l y :=
  let s := a.answer h
  let f := a.leaf h
  ⟨s, f, a.rest s, a.light s h.room,
    fun b => a.bright s h.room b f, fun b => a.ball s h.room b f⟩

end Booth

end Carriers

/-! ## Full venue

Forward mapping properties from the nonlinear estimates.
-/

variable [ChamberTheory]

open Engine Camp
variable [OperaTheory]
variable {p : Camp T} {s : Seat} {z y : Vars} {d : Run T}
variable {M : Meter} {q : ℝ} {lock rest : Bool}

section
variable (a : p.Accord s d.M)
include a

theorem prelude : p.Prelude s d.M d.q d.lock d.rest :=
  OperaTheory.prelude a d.mode

theorem jac_pool (h : d.pool s z) : d.pool s (s.jac d.lock z) := by
  have e := license d a
  obtain ⟨_, v⟩ := License.finite h 0
  rw [Seat.jac, (e.has h).difZ]
  exact Receipt.pool (e.onBall.derivative Wallet.ball_self v)

theorem jac_add (h : d.pool s z) (k : d.pool s y) :
    s.jac d.lock (z + y) = s.jac d.lock z + s.jac d.lock y :=
  let e := prelude a
  by rw [e.jac ⟨h.1.add k.1, fun r => (h.2 r).add (k.2 r)⟩, e.jac h, e.jac k, score_add]

theorem jac_smul (h : d.pool s z) (b : K) :
    s.jac d.lock (b • z) = b • s.jac d.lock z :=
  let e := prelude a
  by rw [e.jac ⟨h.1.smul b, fun r => (h.2 r).smul b⟩, e.jac h, score_smul]

end

theorem dry : s.Splash M q lock 0 := ⟨.zero, fun ne => (ne rfl).elim⟩

theorem arc_jac {p : K → Camp T} {s : K → Seat} {z : K → Vars}
    (a : ∀ t ∈ delta, (p t).Accord (s t) d.M) (pic : Picture p d.M 0) (hz : Arc z)
    (h : ∀ t ∈ delta, d.pool (s t) (z t) ∧ d.M.Ball (-d.M.H) (z t)) :
    Arc fun t => (s t).jac d.lock (z t) := by
  refine Gauze.arc fun e => arc_of_hasDifZ
    (f := fun t x => e ((s t).j d.lock 0 x)) (x := fun _ => 0) (v := z)
    (fun t ht => e.hasDifZ ((license d (a t ht)).hasJac (h t ht).1))
    (eventually_nhdsZ_iff.mpr ⟨0, fun b hb => ?_⟩)
  rw [sub_zero] at hb
  simp only [zero_add]
  refine e.arc (OperaTheory.arc d.mode a pic (.const _) (.gsmul (.const _) hz) fun t ht => ?_)
  obtain ⟨⟨f, r⟩, B⟩ := h t ht
  exact ⟨dry, ⟨f.smul b, fun k => (r k).smul b⟩, (B.smul hb).mono (by rw [zero_add])⟩

theorem arc_rem {z : K → Vars} {lam : K → K} (a : p.Accord s d.M)
    (hl : Arc lam) (hz : Arc z)
    (h : ∀ t ∈ delta, s.Splash d.M d.q d.lock (lam t) ∧
      d.pool s (z t) ∧ d.M.Ball (-d.M.H) (z t)) :
    Arc fun t => s.rem d.lock (lam t) (z t) :=
  let pic : Picture (fun _ => p) d.M 0 := a.picture (θ := 0) (.const _) (fun _ _ => .zero)
  ((OperaTheory.arc d.mode (fun _ _ => a) pic hl hz h).gsub
    (arc_jac (fun _ _ => a) pic hz (fun t ht => (h t ht).2))).gsub (hl.gsmul (.const _))

theorem arc_dry {p : K → Camp T} {s : K → Seat} {z : K → Vars}
    (a : ∀ t ∈ delta, (p t).Accord (s t) d.M) (pic : Picture p d.M 0) (hz : Arc z)
    (h : ∀ t ∈ delta, d.pool (s t) (z t) ∧ d.M.Ball (-d.M.H) (z t)) :
    Arc fun t => (s t).rem d.lock 0 (z t) := by
  simp only [Seat.rem, zero_smul, sub_zero]
  exact (OperaTheory.arc d.mode a pic (.const _) hz (fun t ht => ⟨dry, h t ht⟩)).gsub
    (arc_jac a pic hz h)

/-! ## Top venue

The principal-system inverse is defined to choose its solution on
a wide venue. That venue's aperture definitions coincide with the
meter-based ones on slots that matter.
-/

open Venue

theorem no_sat (n : ¬s.Active 0) {r u v : ℝ}
    (h : (s.venue r u q).Fit z) :
    (s.venue r v q).Fit z := by
  let A := s.venue r u q
  let B := s.venue r v q
  have same (w : Word) (hw : w 0 = 0) :
      B.pw w = A.pw w ∧ B.ew w = A.ew w := by simp [pw, ew, hw, B, A, Seat.venue]
  have row i : Chirps.Reg (B.pc i) (z.m i) ∧ Chirps.Reg (B.pc i) (z.f i) ∧
      Sheets.Reg (B.pc i) (B.ec i) (B.sign i) (z.u i) := by
    by_cases e : i = 0
    · rw [e, (h.off n).1, (h.off n).2.1, (h.off n).2.2.1]
      exact ⟨.zero, .zero, .zero⟩
    obtain ⟨w, g⟩ := same (Stem.car i) (by simp [Stem.car, Ne.symm e])
    rw [pc, ec, w, g]
    exact ⟨h.m i, h.f i, h.u i⟩
  refine { h with
    m := fun i => (row i).1
    f := fun i => (row i).2.1
    u := fun i => (row i).2.2
    harm := fun w => ?_ }
  by_cases e : z.harm w = 0
  · rw [e]; exact .zero
  obtain ⟨_, _, ⟨⟨_, i, m, l, _⟩, _⟩, pure⟩ := h.shot e
  obtain ⟨b, c⟩ := same w (by by_contra a; exact n (fun f => l ((pure i 0 m a).trans f)))
  rw [b, c]; exact h.harm w

theorem wide_fit (a : s.Sturdy M) :
    s.wide.Fit z ↔ (s.venue M.r M.sat auxTop).Fit z := by
  rw [Seat.wide, exactPrice_iff_valZ.mp a.ell, EReal.toReal_coe]
  by_cases h : s.Active 0
  · rw [ite_eq_left h, exactPrice_iff_valZ.mp (a.scales 0 h), EReal.toReal_coe]
    rw [show -(-2 * (s.venue M.r M.sat M.r).ec 0) / 2 = M.sat by
      simp [ec, ew, Stem.car, Seat.venue]]
  exact ⟨no_sat h, no_sat h⟩

def top (d : Run T) : Run T :=
  run d.good { d.mode with width := d.good.top }

theorem up (h : d.pool s z) : (top d).pool s z :=
  ⟨h.1.mono d.mode.width.2, h.2⟩

private theorem prefer {X : Type} [Nonempty X] {Sol R : X → Prop} (h : ∃ x, Sol x) :
    let x := epsilon fun x => Sol x ∧ ((∃ v, Sol v ∧ R v) → R x)
    Sol x ∧ ((∃ v, Sol v ∧ R v) → R x) := by
  apply epsilon_spec (p := fun x => Sol x ∧ ((∃ v, Sol v ∧ R v) → R x))
  by_cases g : ∃ v, Sol v ∧ R v
  · obtain ⟨v, s, r⟩ := g; exact ⟨v, s, fun _ => r⟩
  · obtain ⟨v, s⟩ := h; exact ⟨v, s, fun p => (g p).elim⟩

theorem resolves (a : s.Sturdy d.M) (h : d.pool s z) :
    let x := s.resolvent d.lock (s.jac d.lock z)
    (top d).pool s x ∧ s.jac d.lock x = s.jac d.lock z := by
  let S v := s.wide.Fit v ∧ s.jac d.lock v = s.jac d.lock z
  have hz : S z := ⟨(wide_fit a).mpr (up h).1, rfl⟩
  obtain ⟨⟨g, e⟩, r⟩ := prefer (Sol := S) (R := Vars.Rest) ⟨z, hz⟩
  exact ⟨⟨(wide_fit a).mp g, fun b => r ⟨z, hz, h.2 b⟩⟩, e⟩

/-! ## Reduction to carriers -/

/-- Leading inverse by separation into carrier tray and individual harmonics. -/
def solution (p : Camp T) (lock : Bool) (y : Vars) :=
  attach (column p lock (plain y)) (listen p y.harm)

theorem score_plain (p : Camp T) (l : Bool) (z : Vars) :
    plain (p.score l z) = T.all.mark p l (plain z) := by
  have nest x w : plain (attach x w) = plain x := rfl
  rw [p.score_eq, nest, plain_eq (T.all.marked p l z).harm,
    ← T.all.mark_clip p l (plain z), plain, Tray.clip_attach, Tray.mark_clip]

theorem score_harm (p : Camp T) (l : Bool) (z : Vars) :
    (p.score l z).harm = readout p z.harm := rfl

theorem price_attach {r} (a : Price r z) {x} (b : Price r x) :
    Price r (attach z x) := by
  obtain ⟨m, f, u, n, k, g, _⟩ := a
  exact ⟨m, f, u, n, k, g, b⟩

theorem price_plain {r} (a : Price r z) : Price r (plain z) :=
  price_attach a .zero

theorem plain_load {r} (h : M.Load r y) : M.Load r (plain y) :=
  ⟨price_plain h.price, h.nu⟩

theorem plain_clear {r} (h : M.Clear r y) : M.Clear r (plain y) :=
  ⟨plain_load h.toLoad, h.dm, h.df, h.du⟩

theorem plain_box {r} (h : M.Box r y) : M.Box r (plain y) :=
  ⟨plain_load h.load, plain_clear h.clear, .zero, h.spin_m, h.spin_f, h.spin_u⟩

structure Reservation (d : Run T) (p : Camp T) (s : Seat) : Prop where
  accord : p.Accord s d.M
  pass : Booth d.toDress p d.lock

theorem recital (a : p.Accord s d.M) (h : d.pool s y) :
    Recital d.toDress p s y.harm :=
  ⟨a, fit_rack h.1⟩

theorem as_answer (a : p.Accord s d.M) (h : d.pool s z) :
    T.all.Answer p d.lock (plain (s.jac d.lock z)) (plain z) where
  room := (a.toLayout.leaf h.1).room.widen fun _ => (d.bandwidth _).2
  eq := by rw [(prelude a).jac h, score_plain]

theorem listen_jac (a : p.Accord s d.M) (h : d.pool s z) :
    listen p (s.jac d.lock z).harm = z.harm := by
  rw [(prelude a).jac h, score_harm]
  exact (recital a h).restore

theorem eq_rejoin {x z : Vars} (e : plain x = plain z) (h : x.harm = z.harm) : x = z :=
  show attach (plain x) x.harm = attach (plain z) z.harm from congrArg₂ attach e h

namespace Reservation
variable (a : Reservation d p s)
include a
local notation "l" => d.lock
local notation "F" => solution p d.lock

theorem inv_left (h : d.pool s z) : s.resolvent l (s.jac l z) = z := by
  let x := s.resolvent l (s.jac l z)
  obtain ⟨f, e⟩ : (top d).pool s x ∧ s.jac (top d).lock x = s.jac l z :=
    resolves a.accord.sturdy h
  have g := as_answer (d := top d) a.accord f
  have w := listen_jac (d := top d) a.accord f
  rw [e] at g w
  exact eq_rejoin (a.pass.unique g (as_answer a.accord h)) (w.symm.trans (listen_jac a.accord h))

theorem ticket (h : d.pool s y) : ReturnTicket d.toDress p l (plain y) :=
  a.pass.pay (a.accord.toLayout.leaf h.1)

theorem spine (h : d.pool s y) : plain (F y) = column p l (plain y) :=
  plain_eq (a.ticket h).leaf.harm

theorem pool (h : d.pool s y) : d.pool s (F y) := by
  obtain ⟨r, pr⟩ := h.1.toShape.price_finite
  constructor
  · refine a.accord.toLayout.assemble ?_
      ((recital a.accord h).output pr.2.2.2.2.2.2)
    rw [a.spine h]; exact (a.ticket h).leaf
  · intro b
    have t : T.primary = true := a.accord.primary.trans (d.mode.rest_le b)
    rw [← plain_eq (show (F y).harm = 0 from
      (congrArg (listen p) (h.2 b).harm).trans (listen_zero a.accord.dressed)),
      a.spine h]
    exact (a.ticket h).rest t (by rw [plain_eq (h.2 b).harm]; exact h.2 b)

theorem solves (h : d.pool s y) : s.jac l (F y) = y := by
  rw [(prelude a.accord).jac (a.pool h)]
  apply eq_rejoin
  · rw [score_plain, a.spine h]; exact (a.ticket h).answer.eq
  · exact (recital a.accord h).solves

theorem formula (h : d.pool s y) : s.resolvent l y = F y :=
  (congrArg (s.resolvent l) (a.solves h).symm).trans (a.inv_left (a.pool h))

variable {r : ℝ}

theorem light (h : d.pool s y) (g : d.M.Load r y) :
    d.M.Light (r - d.M.fee d.q) (F y) :=
  let b := (a.ticket h).light (plain_load g)
  ⟨price_attach b.price ((recital a.accord h).price_loss g.price.2.2.2.2.2.2), b.m, b.f⟩

theorem bright (h : d.pool s y) (g : d.M.Clear r y) :
    d.M.Bright (r - d.M.fee d.q) (F y) :=
  let b := (a.ticket h).bright (plain_clear g)
  ⟨a.light h g.toLoad, b.dm, b.df, b.du⟩

theorem ball (h : d.pool s y) (g : d.M.Box r y) :
    d.M.Ball (r - d.M.fee d.q) (F y) := by
  have b := (a.ticket h).ball (plain_box g)
  refine ⟨?_, ?_, ?_, b.spin_m, b.spin_f, b.spin_u⟩
  · rw [sub_add_eq_add_sub]; exact a.light h g.load
  · rw [sub_add_eq_add_sub]; exact a.bright h g.clear
  · rw [sub_add_eq_add_sub]; exact (recital a.accord h).price_loss g.harm

theorem kernel : s.Kernel d.M d.q l d.rest where
  jac_pool := jac_pool a.accord
  jac_add := jac_add a.accord
  jac_smul := jac_smul a.accord
  inv_pool h := by rw [a.formula h]; exact a.pool h
  inv_left := a.inv_left
  inv_right h := by rw [a.formula h]; exact a.solves h
  light h g := by rw [a.formula h]; exact a.light h g
  bright h g := by rw [a.formula h]; exact a.bright h g
  ball h g := by rw [a.formula h]; exact a.ball h g
  rem hl h g := (prelude a.accord).rem hl h g (jac_pool a.accord h)
  arc_rem := arc_rem a.accord

end Reservation

theorem lock_ok (a : p.Accord s d.M) : d.lock ≤ !T.primary :=
  a.primary.symm ▸ d.mode.lock_le

def useRun (a : p.Accord s M) (u : M.Use T.noise q lock rest) : Run T :=
  run a.sturdy.good
    ⟨u.width, u.lock_le, u.rest_le, fun h => (u.first h (a.primary.symm.trans (a.noise h))).1⟩

section

theorem reservation (a : p.Licensed s d.M) : Reservation d p s :=
  ⟨a.toAccord, ⟨⟨_, a⟩, lock_ok a.toAccord⟩⟩

theorem make_head (a : p.Licensed s M) : s.Head M T.noise where
  toSturdy := a.sturdy
  kernel u := (reservation (d := useRun a.toAccord u) a).kernel
  dose o h := (OperaTheory.overture a.toAccord o h).dose

theorem make_page {d : Dress} (a : p.Licensed s d.M) (n : T.noise = true)
    (l : lock ≤ !T.primary) (h : Page d T y) :
    Page d T (s.resolvent lock y) ∧ T.all.Answer p lock y (s.resolvent lock y) := by
  let run : Run T :=
    ⟨d, lock, false, ⟨d.width, a.primary ▸ l, by simp, fun b => n.symm.trans b |>.symm⟩⟩
  have g := reservation (d := run) a
  have pool : run.pool s y := ⟨h.fit a.toLayout, fun b => Bool.noConfusion b⟩
  have t := g.pass.pay h.leaf
  have eq : s.resolvent lock y = column p lock y :=
    (g.formula pool).trans (by
      rw [solution, plain_eq h.harm, h.harm, listen_zero a.toAccord.dressed]
      exact plain_eq t.leaf.harm)
  rw [eq]; exact ⟨g.pass.page h, t.answer⟩

end

/-! ## Joint lifts -/

section
variable {P R : Type} [Reps P R] {U : Set P} {y : P → Vars}

theorem joint_plain (h : Vars.Joint y U) : Vars.Joint (fun x => plain (y x)) U :=
  ⟨h.m, h.f, h.u, h.nu, h.b, h.geo, fun _ => .const _⟩

theorem joint_test (h : Vars.Joint y U) (g : Test U) :
    Vars.Joint (fun x => y (g.app x)) Set.univ where
  m i j := (h.m i j).comp ((LiftsOn.id.fst.post g.lifts).pair LiftsOn.id.snd) (fun _ _ => g.maps _)
  f i j := (h.f i j).comp ((LiftsOn.id.fst.post g.lifts).pair LiftsOn.id.snd) (fun _ _ => g.maps _)
  u i j := (h.u i j).comp ((LiftsOn.id.fst.post g.lifts).pair LiftsOn.id.snd) (fun _ _ => g.maps _)
  nu := g.single h.nu
  b := g.single h.b
  geo := g.single h.geo
  harm j := (h.harm j).comp ((LiftsOn.id.fst.post g.lifts).pair LiftsOn.id.snd)
    (fun _ hx => ⟨g.maps _, hx.2⟩)

private theorem via_test {A B D S : Type} [Reps A D] [Reps B S] [Nonempty B]
    {f : P × A → B}
    (h : ∀ g : Test U, LiftsOn (fun x : g.X × A => f (g.app x.1, x.2)) {x | x.1 ∈ Set.univ}) :
    LiftsOn f {x | x.1 ∈ U} :=
  (test_twin (fun g => (h g).mono (fun _ _ => trivial))).mono (fun _ m => ⟨m, trivial⟩)

theorem test_joint (h : ∀ g : Test U, Vars.Joint (fun x => y (g.app x)) Set.univ) :
    Vars.Joint y U where
  m i j := via_test fun g => (h g).m i j
  f i j := via_test fun g => (h g).f i j
  u i j := via_test fun g => (h g).u i j
  nu := test_single fun g => (h g).nu
  b := test_single fun g => (h g).b
  geo := test_single fun g => (h g).geo
  harm j := test_single fun g =>
    ((h ⟨_, _, g.x, _, g.lifts.fst, fun _ => (g.maps _).1⟩).harm j).comp
      (LiftsOn.id.pair g.lifts.snd) (fun _ _ => ⟨trivial, (g.maps _).2⟩)

theorem joint_univ {p : P → Camp T} {s : P → Seat} (d : P → Dress)
    (a : Camp.Joint p) (l : lock ≤ !T.primary) (g : Vars.Joint y Set.univ)
    {k} (h : ∀ x, (p x).Accord (s x) (d x).M ∧ (p x).RegularStatic k ∧
      ((d x).venue (s x)).Fit (y x)) :
    Vars.Joint (fun x => solution (p x) lock (y x)) Set.univ :=
  let b := (ChamberTheory.reach a (fun x => (h x).1.pace) (fun x => (h x).2.1)
    l (joint_plain g) (fun x =>
      reachable (h x).1.toLayout ((h x).1.toLayout.leaf (h x).2.2))).2
  ⟨b.m, b.f, b.u, b.nu, b.b, b.geo, joint_listen a g (fun x _ => fit_rack (h x).2.2)⟩

theorem make_joint {p : P → Camp T} {s : P → Seat} {M : P → Meter} {k}
    (a : ∀ x ∈ U, (p x).Accord (s x) (M x)) (b : ∀ x ∈ U, (p x).RegularStatic k)
    (e : Seat.Joint s U)
    (f : ∀ g : Test U, Camp.Joint (fun x => p (g.app x))) :
    Seat.HeadJoint s M U T.noise where
  head x m := make_head ⟨a x m, _, b x m⟩
  primary := ⟨_, fun x m => (a x m).primary.symm⟩
  joint := e
  resolvent {l _ _ y _} h v := by
    let d x m := useRun (a x m) (h x m).1
    refine Vars.Joint.congr (x := fun x => solution (p x) l (y x)) (test_joint fun g => ?_)
      (fun x m => ((reservation (d := d x m) ⟨a x m, _, b x m⟩).formula (h x m).2.1).symm)
    exact joint_univ (fun x => (d _ (g.maps x)).toDress) (f g)
      (lock_ok (d := d _ (g.maps g.x)) (a _ (g.maps g.x))) (joint_test v g)
      (fun x => ⟨a _ (g.maps x), b _ (g.maps x), (h _ (g.maps x)).2.1.1⟩)

end

/-! ## Arcs of solutions -/

theorem arc_plain {y : K → Vars} (h : Arc y) :
    Arc (fun t => plain (y t)) := by
  obtain ⟨m, f, u, n, b, g, _⟩ := h
  exact ⟨m, f, u, n, b, g, .const _⟩

theorem arc_resolve {p : K → Camp T} {s : K → Seat} {r} {y : K → Vars}
    (a : ∀ t ∈ delta, (p t).Licensed (s t) d.M)
    (pic : Picture p d.M 0) (v : Arc y)
    (h : ∀ t ∈ delta, d.pool (s t) (y t) ∧ d.M.Load r (y t)) :
    Arc (fun t => (s t).resolvent d.lock (y t)) := by
  refine Arc.congr (f := fun t => solution (p t) d.lock (y t)) ?_
    (fun t m => ((reservation (a t m)).formula (h t m).1).symm)
  let k t m := (reservation (d := d) (a t m)).pass
  let e t m := (a t m).toLayout.leaf (h t m).1.1
  have ac : Arc fun t => column (p t) d.lock (plain (y t)) := by
    have av : Arc fun t => pan 0 (plain (y t)) := by simpa only [pan_zero] using arc_plain v
    simpa only [Pi.zero_apply, pan_zero] using
      arc_pan k pic av (y := fun t => plain (y t)) (fun t m =>
        ⟨(k t m).answer (e t m), (e t m).room, plain_load (h t m).2⟩)
  obtain ⟨m, f, u, n, b, g, _⟩ := ac
  exact ⟨m, f, u, n, b, g, arc_listen pic v.2.2.2.2.2.2
    (fun t m => ⟨recital (a t m).toAccord (h t m).1, (h t m).2.price.2.2.2.2.2.2⟩)⟩

theorem make_arc {p : K → Camp T} {s} (g : Tour p s M) :
    Seat.HeadArc s M T.noise :=
  have a := (g.license 0 zero_mem_delta).toAccord
  let d := useRun a (lock := !M.primary) (rest := M.primary)
    ⟨a.sturdy.good.r, le_rfl, le_rfl, fun _ e => ⟨e, rfl⟩⟩
  have mul {u : K} (h : Price 0 u) {t} (m : t ∈ delta) : u * t ∈ delta :=
    mem_delta.mpr ((h.mul_high (mem_delta.mp m)).mono (by rw [zero_add]))
  { g with
    head := fun t m => make_head (g.license t m)
    resolvent := fun v w h => arc_resolve (d := d)
      (fun t m => g.license _ (mul v m)) (g.picture v) w
      (fun t m => ⟨(h t m).1, (h t m).2.load⟩)
    rem := fun v w h => arc_dry (d := d)
      (fun t m => (g.license _ (mul v m)).toAccord) (g.picture v) w
      (fun t m => ⟨(h t m).1, (h t m).2.mono (show -M.H ≤ -M.H / 10 by rarith [M.H_pos])⟩) }

theorem venue : VenueTheory where
  head := make_head
  arc := make_arc
  joint := make_joint
  page := make_page

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft.Balcony.venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Stagecraft.Balcony
