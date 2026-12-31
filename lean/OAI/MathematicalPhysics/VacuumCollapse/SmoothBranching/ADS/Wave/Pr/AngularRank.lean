module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceAngularPanel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTies
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Solve at individual sites

Reflecting proof (ADS `iprice`).
Given the rank criterion at every site (`ReachLaw`),
we supply `LocalRank` for the leading fixed-increment model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Mem

variable [Request] [Design] [Block] [Loom]

namespace Console

/-- A target for the augmented KT system. These are the rows relevant for
local rank and angular synthesis requests. -/
def target (x : Sheaf) (lam b : K) (W : KS2 → K) (d : Word) : Aux :=
  { (0 : Aux) with y := ⟨lam, b, 0, W, d, x⟩ }

variable {A R : Type} [Reps A R] {U : Set A}

theorem joint_target {x : A → Sheaf} {lam b : A → K} {W : A → KS2 → K} {d : A → Word}
    (hx : Sheaf.Joint x U) (hl : LiftsOn lam U) (hb : LiftsOn b U)
    (hw : LiftsOn (Function.uncurry W) {a | a.1 ∈ U}) (hd : LiftsOn d U) :
    Aux.Joint (fun t => target (x t) (lam t) (b t) (W t) (d t)) U :=
  ⟨⟨hl, hb, .const _, hw, hd, hx⟩, .const _, .const _⟩

variable {r : Console} {e : Bool} {p q : ℝ}
variable {x : Sheaf} {lam b m : K} {W : KS2 → K} {d : Word}

theorem price_target (hx : Price q x) (hl : Price q lam) (hb : Price q b)
    (hw : Price q W) (hd : Price q d) :
    Price q (target x lam b W d) :=
  ⟨⟨hl, hb, .zero, hw, hd, hx⟩, .zero, .zero⟩

theorem fits_target {C : Canopy} (hx : Sheaf.Fits C e p x) (hl : C.Mobile p lam)
    (hw : EvenZ p W) :
    (target x lam b W d).Fits C e p :=
  ⟨hl, hw, hx⟩

theorem supported_target (hd : ∀ i, ¬r.s.Active i → d i = 0) :
    r.Supported (score (target x lam b W d)) := by
  rintro ⟨i, _ | k⟩ hi
  · exact hd i hi
  · rfl

/-- Put mass in color 1. -/
def reserve (m : K) : Word := Pi.single 1 m

theorem lifts_reserve {f : A → K} (hf : LiftsOn f U) :
    LiftsOn (fun t => reserve (f t)) U := by
  refine .pi fun i => ?_
  by_cases h : i = 1
  · exact hf.congr (fun _ _ => by rw [h, reserve, Pi.single_eq_same])
  · exact (LiftsOn.const 0).congr (fun _ _ => by rw [reserve, Pi.single_eq_of_ne h])

theorem price_reserve (hm : Price q m) : Price q (reserve m) := by
  intro i
  rw [reserve, Pi.single_apply]
  split
  · exact hm
  · exact .zero

variable [Through]

theorem OK.reserve (hr : r.OK p) (m : K) (i) (hi : ¬r.s.Active i) :
    Console.reserve m i = 0 :=
  Pi.single_eq_of_ne (fun e : i = 1 => hi (e.symm ▸ hr.perfect.pin_one.1)) _

variable [Tide] [CellarTheory]

theorem Paid.reserve_mass {z} (h : r.Paid z (target x lam b W (reserve m)))
    (hr : r.OK p) (he : e ≤ r.primary) (hz : z.1.Fits r.s.can e p) :
    r.face.σ (shift z) = m + lam * r.s.ears 0 := by
  classical
  rw [h.mass hr he hz]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [Finset.sum_eq_single_of_mem 1 (by simp; exact ((by decide : 1 < 8).trans_le Loom.nclr_ge).ne')]
  · rw [ite_eq_left hr.perfect.pin_one.1]
    exact Pi.single_eq_same _ _
  · intro i _ hn
    split
    · exact Pi.single_eq_of_ne hn _
    · rfl

end Console

private theorem joint_const {A R : Type} [Reps A R] {U : Set A}
    {z : Aux} {C : Canopy} {e p} (h : z.Fits C e p) :
    Aux.Joint (fun _ => z) U :=
  ⟨⟨.const _, .const _, .const _, h.W.reg.liftsOn.comp (.snd .id) (Set.mapsTo_univ ..),
    .const _, h.X.lifts.comp (.snd .id) fun _ ha => ha.2⟩, .const _, .const _⟩

open WGeo Console
variable [Loft] [Vapor] [Keys]

def console (i : Site) : Console :=
  ⟨Loft.stem i, decide (i = 0), Keys.probe i⟩

class ReachLaw [Through] [Tide] : Prop where
  site (i : Site) : (console i).Reach

variable [Book] [Through] [Prime] [Palette] [Script] [Lock.Foundry] [LoftLinks]

theorem console_face (i) : (console i).face = panel i := by
  rw [panel, LoftLinks.phCol]
  rfl

variable [Keys.OK]

theorem console_joint : Console.Joint console Set.univ :=
  ⟨LoftLinks.joint, fun k => (Keys.OK.lifts k).restrict _⟩

theorem console_ok {p} (hp : p ∈ acres) (i) : (console i).OK p :=
  ⟨LoftLinks.perfect hp i, fun k => (Keys.OK.broad i k).mono hp.1⟩

theorem console_bundle [Tide] [ReachLaw] : Console.Bundle console Set.univ where
  joint := console_joint
  ok i _ := (console_ok base_mem_acres i).full
  reach i _ := ReachLaw.site i
  back {a q} hj hp hf := by
    have h : Angle.Patch Set.univ (fun i : Site => i = 0) :=
      (Angle.Patch.eq Site.lifts_val (.const (0 : Site).val)
        (fun i _ => i.int) (fun _ _ => (0 : Site).int)).congr fun _ _ => Site.ext_iff.symm
    refine Aux.Joint.glue₂ h.1 h.2 (fun i _ => em _) ?_ ?_
    · exact (joint_const (((console_ok base_mem_acres 0).full.kit le_rfl).back
        (hf 0 (Set.mem_univ _)))).congr fun i hi => by rw [hi.2]
    · have e {i} (hi : i ≠ 0) : (console i).primary = false := decide_eq_false hi
      refine (LoftLinks.back_joint .id (hj.mono (Set.subset_univ _))
        (fun _ h => h.2) (fun i h => hp i h.1) ?_ false).congr ?_
      · intro i hi
        rw [← e hi.2]
        exact hf i hi.1
      · intro i hi
        dsimp only [Console.back]
        rw [e hi.2]
        rfl

theorem makeLocalRank [Tide] [ReachLaw] [FitTheory] [FloodLaw] [CellarTheory] :
    LocalRank where
  solve {ext r} hr {y ds b} hy hs hb py ps pb := by
    let a (i) := target (y i) 0 (b i) 0 (reserve (ds i))
    let e (i) := ext && (console i).primary
    let v := Ticket.stack (fun i => shift ((console i).augment (a i)))
    have ok := console_ok hr
    have ja : Aux.Joint a Set.univ :=
      joint_target (by simpa only [Sheaf.Joint, Set.mem_univ, true_and] using! hy.lifts)
        (.const _) hb (.const 0) (lifts_reserve hs)
    have pa (i) : Price (-(c 49 : ℝ)) (a i) :=
      price_target (py i) .zero (pb i) .zero (price_reserve (ps i))
    have fa (i) : (a i).Fits (console i).s.can (e i) r :=
      fits_target (hy.site i) .zero .zero
    have sa (i) : (console i).Supported (score (a i)) :=
      supported_target ((ok i).reserve _)
    have he (i) : e i ≤ (console i).primary := by cases ext <;> simp [e]
    have fz (i) := (ok i).fits_aug (he i) (fa i)
    have paid (i) := (ok i).paid (ReachLaw.site i) (he i) (fa i) (sa i)
    refine ⟨v, (Ticket.fits_iff ..).mpr ⟨fun i => fits_shift (fz i), ?_⟩, ?_, ?_, ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ := console_bundle.augment ja (fun i _ => pa i)
        (fun i _ => ((fa i).extend (he i)).mono (ok i).perfect.top)
      exact joint_shift h₁ h₂
    · exact Ticket.price_shift.mpr fun i => (price_shift ((ok i).price_aug
        (ReachLaw.site i) (he i) (fa i) (sa i) (pa i))).mono (by price [])
    · exact funext fun i => (paid i).lam
    · exact funext fun i => ((paid i).reserve_mass (ok i) (he i) (fz i)).trans
        (by rw [zero_mul, add_zero])
    · intro i
      rw [← console_face]
      exact (paid i).cell rfl rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.makeLocalRank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
