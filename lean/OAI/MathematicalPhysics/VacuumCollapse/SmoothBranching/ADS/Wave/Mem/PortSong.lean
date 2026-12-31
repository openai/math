module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortCantor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Probe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolPulse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceAngularFlood

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Probing a solved cell

Reflecting proof. (ADS hcell.) Proofs common to primary and ordinary cells.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Transporting probe scores

High-price changes do not affect readings.
-/

section
open ZoomCalc

open Pack

open Pr Ultra Screen Piper
variable [Request] [Design] [Block] [Loom]

variable {C D : Canopy} {t : Tune}

theorem Tune.Fits.flag (h : t.Fits C) (e : C.flag = D.flag) : t.Fits D := by
  cases C; cases D; cases e; cases t <;> exact h

namespace Piper.Reed
variable {R : Reed} {v : Word} {g : GeoVec}

theorem Spaced.flag (h : R.Spaced C v) (e : C.flag = D.flag) : R.Spaced D v := by
  cases C; cases D; cases e
  exact { h with }

theorem Clear.flag (h : R.Clear C t v g) (e : C.flag = D.flag) : R.Clear D t v g := by
  cases C; cases D; cases e
  cases t <;> exact ⟨h.detuning, h.displacement⟩

theorem Clear.error {v' g'} (h : R.Clear C t v g)
    (a : ∀ i, C.Active i → High 0 (v' i - v i))
    (b : ∀ i, C.Pin i → ∀ k, High 0 (g' i k - g i k)) :
    R.Clear C t v' g' := by
  have small {x : K} (k : High 0 x) : x ≺ₖ[thin] 1 := by simpa using high_iff_kstrict.mp k
  constructor
  · intro i hi
    have d := h.detuning hi
    have e := a i hi
    cases t
    case tap => simpa using (small e).down.add d
    case sky =>
      have k : High 0 ((v' i - v i) * K.sqrt K.logSize) := by
        simpa using e.mul_price ExactPrice.logSize.price.sqrt
      rw [sub_mul] at k
      simpa using ((small k).mono haze_le_thin).bound.add d
    all_goals simpa using e.add d
  · intro i hi k
    have d := h.displacement hi k
    have e := b i hi k
    cases t
    case odd => simpa using (small e).down.add d
    all_goals simpa using e.add d

end Piper.Reed

end

/-!
## Exact probe forcing

Connecting physical and coordinate right hand sides.
-/

open ZoomCalc

open Pack

open Pr Ultra Screen Piper
variable [Request] [Design] [Block] [Loom]
variable [Through]

namespace Seat

/-- For sounding a solved cell. -/
structure Minstrel (s : Seat) (M : Meter) : Prop where
  head : s.Head M true
  gig : s.Gig M.primary M.r M.sat (s.solve M)

-- Internal diagram lemmas work over the same background theory throughout;
-- this keeps intermediate lemmas easy to add, reorder or extract.

set_option linter.unusedSectionVars false
variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [TubeTheory] [LinChangeTheory] [KIPTheory] [MomentTheory]
variable [RibbonTheory] [IntegrationTheory] [GenericTheory]
variable [FitKit.Sheaves] [ElemTheory] [CellarTheory]
variable [WardLaw] [HighCellarTheory] [ChaseTheory] [AFTheory]
variable [ArcTheory] [BarTheory]
variable [SingleTheory] [Degree.PairTheory]
variable [SolTheory] [Tide] [Chime] [PulseClearTheory] [FloodLaw]
variable {s : Seat} {M : Meter}
local notation "z" => s.solve M
local notation "E" => ember s M.primary z

namespace Minstrel
variable (h : s.Minstrel M)
include h

theorem concert : s.Concert M.primary M.r M.sat z M.r false :=
  h.gig.concert le_rfl h.gig.top_r (Bool.false_le _)

theorem flag : (E).can.flag = s.board.flag := by
  unfold ember
  generalize M.primary = u
  cases u <;> rfl

theorem blow {b} (g : s.Hum M.primary M.r z b) :
    Sheaf.Fits (E).can false M.r ((E).blow b) := by
  have f := h.concert.gusts g
  have k := f.2.1.fits.X
  have eq := ((BarTheory.quiet h.concert.ready).external g.fits.W b.y.b).2.2.2
  change (E).dG (billow b).y = _ at eq
  have c : (E).cols (billow b) = 0 := by
    rw [(E).port_rod rfl, show (billow b).geo = 0 from rfl, Stem.rod_eq]; simp
  rw [Aux.sub_y, Bud.sub_X, Stem.port_X, c, add_zero, eq] at k
  exact k

variable {t : Tune} {χ : Signal}
local notation "b" => t.kick E χ
local notation "a" => Stem.reply E M.primary t χ
local notation "y" => s.refrain M t χ
variable (p : t.Play (s.ember M.primary (s.solve M)).can M.r s.ell χ)
include p

theorem fits_board : t.Fits s.board := p.fits.flag h.flag

theorem kick_hum : s.Hum M.primary M.r z b := by
  have c := h.concert
  have nu : (b).y.nu = t.ears := by cases t <;> rfl
  have test :
      Sheaf.Fits (E).can false M.r (b).y.X ∧
      Carried (E).can (b).y.X ∧
      ∀ i, phaseTap 0 (b).y.X (E).X i = 0 := by
    by_cases v : t.vocal
    swap
    · rw [show (b).y.X = 0 by cases t <;> first | rfl | exact (v rfl).elim]
      exact ⟨.zero, .zero, fun _ => phaseTap_bilinear.zero_left _⟩
    rw [show (b).y.X = - testCol χ (E).X by cases t <;> first | rfl | cases v]
    have k := (p.broad v).test
    refine ⟨(FloodLaw.fits k c.bed c.ready.fits.X).neg, fun w nw => ?_, fun i => ?_⟩
    · have zero : testCol χ 0 = 0 := (testColB χ).map_zero
      have eq : Tide.op χ 0 = 0 := congrFun zero w
      rw [Pi.neg_apply, testCol, c.clear w nw, eq, neg_zero]
    · rw [phaseTap_bilinear.neg_left,
        FloodLaw.tap (k.mono c.start.panorama.ge) c.seed_plain, neg_zero]
  have l : (b).y.lam = 0 := by cases t <;> rfl
  refine {
    fits := ⟨fun e => (e l).elim, ?_, test.1⟩
    lam := l
    w := by cases t <;> rfl
    nu := fun {i} e => ?_
    geo := by cases t <;> rfl
    phase := by cases t <;> rfl
    pure := fun nz => ember_pure ▸ (test.2.1.pure _ nz)
    tap := test.2.2 }
  · cases t
    case sky => exact c.ready.fits.W
    all_goals exact .zero
  · rw [nu]
    cases t
    case shove =>
      have k := h.fits_board p
      have u : i ≠ 1 := by rintro rfl; exact e k.1
      have v : i ≠ 2 := by rintro rfl; exact e k.2
      simp [Tune.ears, u, v]
    all_goals rfl

theorem trill : s.Trill M.primary z a y := by
  have u := (h.gig.playbook.hum le_rfl h.gig.top_r (h.kick_hum p)).2.2
  rw [show (b).y.nu = t.ears by cases t <;> rfl] at u
  exact u

theorem lam : (a).y.lam = 0 := by
  have g := h.kick_hum p
  have k := h.gig.perfect.kit (Bool.false_le _) (Bool.false_le _) le_rfl h.gig.top_r
  rw [← (E).port_lam false, Stem.reply, k.out_back g.fits, g.lam]

theorem density : (E).dρ (a).y = (E).dρ (s.whiff z (0, y)) := by
  rw [(h.trill p).ρ, h.lam p]

theorem pulse (k : Price M.k t.ears) : s.Resounds M t χ :=
  PulseClearTheory.pulse h.head p k (h.blow (h.kick_hum p))

end Minstrel

/-!
## Probe responses

Transfer the principal-order scores.
-/

namespace Minstrel
variable (h : s.Minstrel M)
include h

theorem gain_gap (i) : Price M.H (s.gain z i - s.base.energy i) := by
  have c := h.concert
  rw [← sub_add_sub_cancel _ ((s.atZ z).energy i)]
  refine ((c.view.mass_approx i).mono (by price [h.head.good.ledger])).add ?_
  rw [Vars.energy, Vars.energy, ← Finset.sum_sub_distrib]
  refine Price.sum fun j _ => ?_
  rw [show (s.atZ z).m i j = fun ψ => s.base.m i j ψ + (z).m i j ψ from rfl,
    integralZ_add, add_sub_cancel_left]
  exact (price_circleZ (((c.normal.m i).ribbon j).lifts.restrict _) (fun _ _ =>
    h.head.resolution.near.light.price.1 i j _)).mono (by price [h.head.good.ledger])

variable {R : Reed} {table : Word} (u : R.Spaced s.board table)
include u

variable {t : Tune} {χ : Signal}
local notation "a" => Stem.reply E M.primary t χ
local notation "y" => s.refrain M t χ
local notation "d" => s.resolvent false (s.strike t)
variable (p : t.Play (s.ember M.primary (s.solve M)).can M.r s.ell χ)
include p

theorem score (k : Price M.k t.ears) (g : R.notes s t d) :
    R.sound (E).can s.ell t a := by
  have c := h.concert
  have m := h.trill p
  have r := h.pulse p k
  have l := r.leading.price
  refine (Reed.Clear.error g (fun i e => ?_) (fun i e j => ?_)).flag h.flag.symm
  · rw [m.nu, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero 2 c.ell.ne_zero),
      ← sub_div]
    exact ((l.2.2.2.1 i).div (u.freq e).2).high (by price [M.H_pos])
  · rw [Pi.smul_apply, m.geo, smul_smul, mul_div_cancel₀ _ c.ell.ne_zero,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ← sub_add_sub_cancel _ (s.base.energy i * (y).geo i j),
      ← sub_mul, ← mul_sub]
    have g' : Price 0 (s.base.energy i) := by
      rw [← sub_sub_self (s.gain z i) (s.base.energy i)]
      exact ((c.start.cost i).2).sub ((h.gain_gap i).mono M.H_pos.le)
    exact (((h.gain_gap i).mul (r.bright.price.2.2.2.2.2.1 i j)).high (by price [M.H_pos])).add
      ((g'.mul (l.2.2.2.2.2.1 i j)).high (by price [M.H_pos]))

omit p

theorem voice
    (g : ∀ t : Tune, t.Fits s.board → t.Probe →
      R.notes s t (s.resolvent false (s.strike t))) :
    (E).Voice M.primary M.r s.ell table R where
  spaced := u.flag h.flag.symm
  sound {t} _ e w := h.score u w
    (by cases t <;> first | exact Price.zero | cases e)
    (g _ (h.fits_board w) e)

end Minstrel
end Seat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
