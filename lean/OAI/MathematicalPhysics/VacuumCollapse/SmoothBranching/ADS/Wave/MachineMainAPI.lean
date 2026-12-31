module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainSpan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainVacancy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Boat.Admit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuarticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Sync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Reassembly at the station (reflecting proof)

Main interface to the wave-side gradients computed via driven fillings.
Conventions of `Hub.Freight` (`Boat` packets **before** the overall
physical amplitude factor); `Helm` accommodates regular or screen
solver and controls.

* `Light`: amplitude deformation, quartic gradient `G4` via cubic drives,
  at general cost.
* `Port`: core domain of the regular map.
* `Admit`: domain including screens. Actual gradient `G` and its
  approximation properties. One moves freely between compatible
  strips (`Berth`) to read drives.
* Movement (`Joint` and `Move`), Green identities, vacancy covariances.

`HubTheory` is this theorem package, proved later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc Lab Echo Screen

variable [Request] [Design] [Block] [Loom] [OptNorm] [SecNorm] [Tidy] [Portal]

/-- A convenient regular continuation cost at station scales. -/
abbrev waist : ℝ := c 115

namespace Boat

/-- A sufficient cost for regular amplitude continuation. -/
abbrev cap (k : ℝ) : ℝ := 10^200 * k

def carry (v : Boat) (x : Bank) : Boat := { v with x := x }

/-- Match station problems under a phase correspondence. In particular
use a common strip from the first configuration, by e.g.
`Port.base_of` or `Port.skim_of` if applicable, and apply orbit lemmas
for regular or screened responses. -/
structure Related (v w : Boat) (r : Phase → Phase → Prop) : Prop where
  layout : Layout w.grid v.grid
  relation : Relation v.actual w.actual r
  target : AgreeW r v.target w.target

end Boat

open Boat

class HubTheory : Prop where
  -- Regular amplitude legs, quartic-level operator
  open_amp {v : Boat} {w C e p} (hv : v.Light w C e p) {k m l}
      (hw : w ≤ k) (h : v.Span C e p k m l)
      {u} (hu : cap k ≤ u) {a : K} (ha : Price u a) :
    OpenDoor k (u - 10^190 * k) (v.grid.plan C m p l) (dial v.speed a) (a • v.mom)
  free {v : Boat} {w C e p} (hv : v.Light w C e p) {k m l}
      (hw : w ≤ k) (h : v.Span C e p k m l) {u} (hu : cap k ≤ u) :
    FreeArc u v.speed v.wave (fun a => v.regAt a l)
  even {v : Boat} {w C e p} (hv : v.Light w C e p) (θ : Phase) :
    Pack.winvert (v.wave θ) = v.wave θ
  match_G4 {v : Boat} {w C e p} (hv : v.Light w C e p) : Bank.MatchGrid v.grid C e p v.G4
  price_G4 {v : Boat} {w C e p} (hv : v.Light w C e p) : Price (-(10^210 * w)) v.G4
  formula {v : Boat} {w C e p} (hv : v.Light w C e p) (θ : Phase) {y} (hy : Pack.Pos y) :
    Pack.kip2 y (v.grid.wave (v.grid.divU (v.G4 - v.kg)) θ) =
      Pack.B (v.wave θ) (v.wave θ) y (v.wave θ)

  -- Through the station screen
  target_price {v : Boat} {C e p} (hv : v.Port C e p) : Price (lumen/2 - c 113) v.target
  door {v : Boat} {C e p} (hv : v.Port C e p) {k m l} (hb : v.Berth C e p k m l) :
    BaseDoor k (v.grid.plan C m p l) v.actual v.target
  actual {X R : Type} [Reps X R] {V : X → Boat} {F : Family X} (h : Stage F V) :
    F.Item (lumen - c 113) (fun t => (V t).actual)
  useOpen {X R : Type} [Reps X R] {V : X → Boat} {F : Family X} (h : Stage F V) :
    UseOpen F (lumen/2 - c 113) (fun t => (V t).actual) (fun t => (V t).target)
  reg_close {v w : Boat} {C p} (hv : v.Port C false p) (hw : w.Port C false p)
      {r : ℝ} (hr : c 136 ≤ r) (hn : v.Near w r) : PriceT (r - c 137) (v.reg - w.reg)

  -- Main operator
  drive_eq {v : Boat} {d C e p} (hv : v.Admit d C e p) {k m l}
      (hb : v.Berth C e p k m l) : v.driveAt d l = v.driveAt d v.grid.skim
  drive_zero {v : Boat} {d C e p} (hv : v.Admit d C e p) {k m l}
      (hb : v.Berth C e p k m l) (h : v.G d = 0) :
    v.driveAt d l = 0
  match_G {v : Boat} {d C e p} (hv : v.Admit d C e p) : Bank.MatchGrid v.grid C e p (v.G d)
  price_G {v : Boat} {d C e p} (hv : v.Admit d C e p) : Price (-c 124 : ℝ) (v.G d)
  sub_G4 {v : Boat} {d C e p} (hv : v.Admit d C e p) : Price (0.49 * lumen) (v.G d - v.G4)
  sub_reg {v : Boat} {d C e p} (hv : v.Admit d C e p) : Price (life - c 124 * lumen)
      (v.G d - v.G .natural)
  sub_pair {v : Boat} {C e p} {q q'}
      (hv : v.Admit (.plain q) C e p) (hv' : v.Admit (.plain q') C e p) :
    Price (2 * life - c 124 * lumen)
      ((v.G (.plain q) - v.G .natural) -
        (q.mass / q'.mass) • (v.G (.plain q') - v.G .natural))
  G_plain {v : Boat} {d C e p} (hv : v.Admit d C e p) {q} (hq : d.pilot = some q)
      (hz : d.χ = 0) :
    v.G d = v.G (.plain q)
  stable {v : Boat} {d C e p} (hv : v.Admit d C e p) {y}
      (hy : Bank.Tight C e p y) (ha : ∀ i, v.grid.u i = 0 → y i = 0) (hp : Price life y) :
    (v.carry (v.x + y)).Admit d C e p

  -- Variation formulas
  ward_phase {v : Boat} {d C e p} (hv : v.Admit d C e p) (φ : Phase) :
    Bank.pair (v.G d) (Bank.rPhase φ v.x) = 0
  ward_time {v : Boat} {d C e p} (hv : v.Admit d C e p) :
    Bank.pair (v.G d) (Bank.rTime v.grid v.x) = 0
  ward_turn {v : Boat} {d C e p} (hv : v.Admit d C e p) {a} (ha : cross3 a v.speed.Ω = 0) :
    Bank.pair (v.G d) (Bank.rTurn a v.x) = 0
  green (v : Boat) {d C e p} {x y : K → Bank} (hx : Arc x) (hy : Arc y) (h : x 0 = y 0)
      (h₁ : ∀ t ∈ delta, (v.carry (x t)).Admit d C e p)
      (h₂ : ∀ t ∈ delta, (v.carry (y t)).Admit d C e p) :
    Bank.pair (difZ (fun t => (v.carry (x t)).G d) 0 1) (difZ y 0 1) =
      Bank.pair (difZ (fun t => (v.carry (y t)).G d) 0 1) (difZ x 0 1)
  insertion {v : Boat} {q μ C e p} {k m l} (hb : v.Berth C e p k m l)
      {x : K → Bank} (hx : Arc x) (h : x 0 = v.x) {κ : Signal}
      (h₁ : ∀ t ∈ delta, (v.carry (x t)).Admit (.play q μ 0) C e p)
      (h₂ : ∀ t ∈ delta, v.Admit (.play q μ (t • κ)) C e p)
      (hκ : μ.Sync (v.grid.plan C m p l) κ) (hp : Price PierceCost (controlFactor • κ)) :
    let r := fun t => reading q l v.actual (v.carry (x t)).target μ 0 κ
    Arc r ∧ Bank.pair (difZ (fun t : K => v.G (.play q μ (t • κ))) 0 1) (difZ x 0 1) =
      difZ r 0 1

  -- Liftability and analyticity
  Joint_G {X R : Type} [Reps X R] {V : X → Boat} {U} (h : Joint V U) {q M} {χ : X → Signal}
      (hχ : LiftsOn (Function.uncurry χ) (U ×ˢ Set.univ))
      (ha : ∀ t ∈ U, ∃ C e p, (V t).Admit ⟨q, M, χ t⟩ C e p) :
    Bank.Joint (fun t => (V t).G ⟨q, M, χ t⟩) U
  Move_G {V : K → Boat} (h : Move V) {q M C e p} {χ : K → Signal}
      (hχ : Arc χ)
      (ha : ∀ t ∈ delta, (V t).Admit ⟨q, M, χ t⟩ C e p)
      (hq : M ≠ none → Slow V) :
    Arc (fun t => (V t).G ⟨q, M, χ t⟩)

  -- Covariances
  phase {v : Boat} {C e p} (hv : v.Port C e p) (φ : Phase) :
    Related v (v.phase φ) (fun θ η => η + φ = θ)
  G_phase {v : Boat} {d C e p} (hv : v.Admit d C e p) {φ C' p'}
      (hw : (v.phase φ).Admit d C' e p') :
    (v.phase φ).G d = Bank.phase φ (v.G d)
  reindex {v : Boat} {C e p} (hv : v.Port C e p) {w : Boat} {C' p'} (hw : w.Port C' e p')
      {f} (h : Reindex f v w) :
    Related v w (fun θ η => ∀ i, η i = θ (f i))
  G_reindex {v : Boat} {d C e p} (hv : v.Admit d C e p) {w : Boat} {C' p'} (hw : w.Admit d C' e p')
      {f} (h : Reindex f v w) (i) :
    w.G d i = v.G d (f i)
  flux {v : Boat} {C e p} (hv : v.Port C e p) {w : Boat} {C' p'}
      (hw : w.Port C' e p') (h : Flux v w) :
    Related v w (fun θ η => ∀ i, w.grid.u i ≠ 0 → η i = θ i)
  G_flux {v : Boat} {d C e p} (hv : v.Admit d C e p) {w : Boat} {C' p'}
      (hw : w.Admit d C' e p') (h : Flux v w) :
    w.G d = v.G d
  G_rotate {v : Boat} {d C e p} (hv : v.Admit d C e p) (ha : v.Axial)
      (hw : ∀ θ, ∃ C' p', (v.rotate θ).Admit d C' e p') (θ : K) :
    (v.rotate θ).G d = Bank.rotate θ (v.G d)

namespace Boat

namespace Light
export HubTheory (open_amp free even match_G4 price_G4 formula)
end Light

namespace Port
export HubTheory (target_price door reg_close phase reindex flux)
end Port

namespace Stage
export HubTheory (actual useOpen)
end Stage

namespace Admit
export HubTheory (drive_eq drive_zero match_G price_G sub_G4 sub_reg sub_pair G_plain stable
  ward_phase ward_time ward_turn G_phase G_reindex G_flux G_rotate)
end Admit

export HubTheory (green insertion)

namespace Joint
alias G := HubTheory.Joint_G
end Joint

namespace Move
alias G := HubTheory.Move_G
end Move

end Boat

end

section

open ZoomCalc Lab Echo Screen

/-! ## Normalizations -/

variable [Request] [Design] [Block] [OptNorm]

theorem two_mul_opt_pos : 0 < 2 * K.real qOpt :=
  mul_pos (by norm_num) (by zprice +sign [OptNorm.pos])

theorem amp_pos : 0 < amp :=
  K.sqrt_pos.mpr (div_pos (mon_pos _) two_mul_opt_pos)

theorem amp_sq : amp ^ 2 = mon lumen / (2 * K.real qOpt) :=
  K.sq_sqrt (div_pos (mon_pos _) two_mul_opt_pos).le

theorem exact_amp : ExactPrice (lumen/2) amp := by
  zprice [amp_pos, amp_sq, two_mul_opt_pos, OptNorm.pos]

theorem speedFactor_amp : speedFactor amp = mon lumen / K.pi := by
  rw [speedFactor, amp_sq, div_mul_cancel₀ _ two_mul_opt_pos.ne']

theorem dial_amp [Loom] (σ : Speed) : dial σ amp = σ.actual := by
  change speedFactor amp • σ = _
  rw [speedFactor_amp]
  rfl

theorem Boat.regAt_amp [Loom] [Tidy] (v : Boat) (l) :
    v.regAt amp l = regular l v.actual v.target := by
  rw [regAt, dial_amp]
  rfl

variable [SecNorm]

theorem exact_reportFactor : ExactPrice (-(3*lumen/2)) reportFactor := by
  unfold reportFactor
  zprice [exact_amp, OptNorm.pos, SecNorm.ne]

theorem exact_controlFactor : ExactPrice (2*lumen) controlFactor := by
  unfold controlFactor
  zprice [exact_amp, OptNorm.pos, SecNorm.ne]

theorem report_mul_control : reportFactor * controlFactor = amp := by
  have hd : K.real qDrive ≠ 0 := (map_ne_zero _).mpr SecNorm.ne
  have ho : K.real qOpt ≠ 0 := (map_ne_zero _).mpr OptNorm.pos.ne'
  have ha := amp_pos.ne'
  unfold reportFactor controlFactor
  field_simp

end

namespace Boat

open ZoomCalc Lab Echo Screen

variable [Request] [Design] [Block] [Loom]
variable {v : Boat} {C : Tray} {e m : Bool} {p w k : ℝ} {l : Strip} {d : Helm}

theorem Port.actual_price (hv : v.Port C e p) :
    Price (lumen - c 113) v.actual := by
  have : Price lumen (mon lumen / K.pi) := by zprice []
  exact (this.smul hv.speed_price).mono (by zprice [])

theorem Berth.min' (hb : v.Berth C e p k m l) : c 112 ≤ k := by zprice [hb.min]

omit [Block] [Loom] in
theorem cap_le_waist : cap (c 114) ≤ waist := by zprice []

variable [OptNorm] [SecNorm] [Tidy]

theorem Port.natural (hv : v.Port C e p) : v.Admit .natural C e p :=
  ⟨hv, fun _ => rfl, fun h => nomatch h⟩

theorem Admit.extend [FitTheory] (hv : v.Admit d C e p) (he : e ≤ m) :
    v.Admit d C m p :=
  ⟨hv.toPort.extend he, hv.bare, fun h _ a b _ he' => hv.enabled h a b (he.trans he')⟩

theorem Admit.enable (hv : v.Admit d C e p) (hb : v.Berth C e p k m l)
    {q} (hq : d.pilot = some q) :
    Enabled q k (v.grid.plan C m p l) v.actual v.target d.marks d.effective :=
  hv.enabled hq hb.min hb.max hb.ext hb.valid

theorem Admit.plain (hv : v.Admit d C e p) {q} (hq : d.pilot = some q) :
    v.Admit (.plain q) C e p := by
  refine ⟨hv.toPort, fun h => (nomatch h), ?_⟩
  intro q' h _ a b _ he _ hm
  obtain rfl : q = q' := Option.some.inj h
  simpa [Helm.plain, Helm.effective] using (hv.enabled hq a b he hm).unmarked

theorem Admit.lifts [Box.MotionTheory] (hv : v.Admit d C e p) : Lifts d.χ := by
  cases hq : d.pilot with
  | none => rw [hv.bare hq]; exact LiftsOn.const 0
  | some q =>
    have h := (hv.enable hv.skim hq).lifts
    rw [← inv_smul_smul₀ exact_controlFactor.ne_zero d.χ]
    exact LiftsOn.smul (.const controlFactor⁻¹) h

variable [Portal] [HubTheory]

theorem Light.tight_G4 (hv : v.Light w C e p) :
    Bank.Tight C e p v.G4 :=
  hv.match_G4.tight

theorem Light.absent_G4 (hv : v.Light w C e p) (i) :
    v.grid.u i = 0 → v.G4 i = 0 :=
  hv.match_G4.absent i

theorem Port.open (hv : v.Port C e p) (hb : v.Berth C e p k m l) :
    OpenDoor k (lumen/2 - c 113) (v.grid.plan C m p l) v.actual v.target :=
  ⟨hb.valid, rfl, by zprice [hb.max], hv.actual_price.mono (by zprice []),
    (hv.door hb).face, (hv.door hb).signal, hv.target_price⟩

theorem Port.free (hv : v.Port C e p) (hb : v.Berth C e p k m l)
    {u} (hu : cap k ≤ u) :
    FreeArc u v.speed v.wave (fun a => v.regAt a l) :=
  hv.toLight.free hb.min' hb.toSpan hu

theorem Admit.tight_G (hv : v.Admit d C e p) : Bank.Tight C e p (v.G d) :=
  hv.match_G.tight

theorem Admit.absent_G (hv : v.Admit d C e p) (i) :
    v.grid.u i = 0 → v.G d i = 0 :=
  hv.match_G.absent i

theorem Admit.report (hv : v.Admit d C e p) (hb : v.Berth C e p k m l) :
    v.grid.report (v.driveAt d l) = v.G d := by
  rw [hv.drive_eq hb]
  rfl

theorem Move.G_const {V : K → Boat} (h : Move V)
    (ha : ∀ t ∈ delta, (V t).Admit d C e p)
    (hq : d.marks ≠ none → Slow V) :
    Arc (fun t => (V t).G d) :=
  h.G (.const d.χ) ha hq

theorem Joint.G_const [Box.MotionTheory] {X R : Type} [Reps X R] {V : X → Boat} {U}
    (h : Joint V U) (ha : ∀ t ∈ U, ∃ C e p, (V t).Admit d C e p) :
    Bank.Joint (fun t => (V t).G d) U := by
  refine h.G (χ := fun _ => d.χ) ?_ ha
  rcases U.eq_empty_or_nonempty with rfl|⟨t, ht⟩
  · rw [Set.empty_prod]
    exact ⟨0, fun _ h => h.elim⟩
  obtain ⟨_, _, _, ht⟩ := ha t ht
  exact ht.lifts.comp (.snd .id) (fun _ _ => Set.mem_univ _)

end Boat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
