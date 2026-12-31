module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Geary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelAction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTravel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI

-- internal

/-!
# Profile estimates during flight

Rolling profiles on a time interval (`Sea`). Here we keep track of
the load -- what sizes, operations, etc. we can handle:

* `Rollable` suffices as a priori assumption on a profile.
* Estimate values (`Sized` or `Budget`); then renew the profile bounds.
* Apply weights, differentiate, apply packet operators, etc.

See `Geary`. Uses `Roll` and the packet calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform [Ladder] [Fact]

public section
noncomputable section

open scoped Dominance Est PD Price VPrice
open Packet PS Set
open scoped Accelerate FastAdditive

variable [Epoch]

variable {b : ℋ Birth} {I : ℋ (Set ℝ)} {t : ℋ ℝ} {x : ℋ (X 3)}

theorem Here.cons (ht : Ev (t ∈ I)) (hx : Ev (x ∈ b.parcel.box)) :
    Here b I (X.cons t x) := /-impl-/
  ⟨ht, hx⟩

variable [Ladder] [Fact (Source.Good cfg rates)]

/-! ## Size -/

/-- Moderate reciprocal weights. -/
theorem Sea.weight (hs : Sea b I) (w : ℝ) :
    ∃ a : ℝ, ∀ {t : ℋ ℝ}, Ev (t ∈ I) →
      K.Bd a (b.d t ^ w) ∧ K.Lo (-a) (b.d t ^ w) := /-impl-/ by
  refine ⟨|1.03*p*w|, ?_⟩
  intro t ht
  obtain ⟨hu, hl⟩ := hs.air ht
  have hp : Ev (0 < b.d t) := Ev.all (b.d_positive t)
  constructor <;> dominance only [hp, hu, hl]

section
variable {E : Type} [NormedAddCommGroup E] {f : ℋ (X 4 → E)}
variable {w r s : ℝ}

theorem Sized.mono (hf : Sized b I r f) (h : r ≤ s) : Sized b I s f := /-impl-/
  fun y hy => (hf y hy).mono h

theorem Budget.mono (hf : Budget b I w r f) (h : r ≤ s) : Budget b I w s f := /-impl-/
  fun y hy => (hf y hy).trans (.mul .refl ((K.pow_mag r).bd.mono h).dom)

theorem sized_iff : Sized b I r f ↔ Budget b I 0 r f := /-impl-/ by
  simp only [Sized, Budget, Real.rpow_zero, one_mul, Scale.bd_iff_dom]

theorem absent_iff : Absent b I f ↔ ∀ r, Sized b I r f := /-impl-/
  ⟨fun h r y hy => h y hy r, fun h y hy r => h r y hy⟩

theorem absent_iff_budget (hs : Sea b I) (w : ℝ) :
    Absent b I f ↔ ∀ r, Budget b I w r f := /-impl-/ by
  obtain ⟨a, ha⟩ := hs.weight w
  constructor
  · intro h r y hy
    exact (h y hy _).dom_of_lo ((ha hy.time).2.mul (K.pow_mag r).lo)
  · intro h y hy r
    exact (Scale.of_dom_bd (h (r-a) y hy) ((ha hy.time).1.mul (K.pow_mag _).bd)).mono (by price)

end

/-! ## Rollers -/

variable {E F A : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : ℋ (X 4 → E)} {w r : ℝ} {y : ℋ (X 4)}

theorem Roller.sized (hf : Roller b I r f) : Sized b I r f := /-impl-/ by
  intro y hy
  simpa only [X.cons_tail] using Scale.Bd.of_dom ((hf hy.time).slice.val hy.box)

theorem Roller.mono {s : ℝ} (hf : Roller b I r f) (h : r ≤ s) : Roller b I s f := /-impl-/
  fun _ ht => (hf ht).mono ((K.pow_mag r).bd.mono h).dom

theorem Roller.pt (hf : Roller b I r f) (hs : Sea b I) (i : Fin 4) :
    Roller b I (r + 1.04*p) (b.pt i f) := /-impl-/
  fun _ ht => ((hf ht).pt (hs.air ht) hs.shape i).mono
    ((K.pow_mag r).bd.mul ((hs.air ht).L_hi hs.shape)).dom

theorem Roller.tint (hf : Roller b I r f) (hs : Sea b I) (w : ℝ) (ht : Ev (t ∈ I)) :
    Roll b.parcel (tint b w f) t fastT (b.d t ^ w * K.val ^ r) := /-impl-/
  (hf ht).smul hs.shape ((Birth.sym_depth b t w).cost fun _ => by
    dominance only [fastT_mag])

namespace Rollable

theorem budget (hf : Rollable b I f) (hs : Sea b I) (w : ℝ) :
    ∃ r, Budget b I w r f := /-impl-/ by
  obtain ⟨r, hf⟩ := hf
  obtain ⟨a, ha⟩ := hs.weight w
  refine ⟨a+r, fun y hy => (hf.sized y hy).dom_of_lo ?_⟩
  exact ((ha hy.time).2.mul (K.pow_mag _).lo).mono (by price)

theorem ucat (hf : Rollable b I f) (hy : Here b I y) :
    UCAt ⊤ f y := /-impl-/ by
  obtain ⟨_, hf⟩ := hf
  simpa only [X.cons_tail] using (hf hy.time).loc _ hy.box

theorem modt (hf : Rollable b I f) (hy : Here b I y) :
    K.Modt (f y) := /-impl-/
  hf.elim fun _ h => (h.sized y hy).modt

@[est] theorem zero : Rollable b I (fun _ => (0 : E)) := /-impl-/
  ⟨0, fun _ _ => .zero⟩

@[est] theorem add (hf : Rollable b I f) (hg : Rollable b I g) (hs : Sea b I) :
    Rollable b I (f + g) := /-impl-/ by
  obtain ⟨r, hf⟩ := hf
  obtain ⟨s, hg⟩ := hg
  exact ⟨max r s, fun _ ht =>
    (hf.mono (le_max_left ..) ht).add (hg.mono (le_max_right ..) ht) hs.shape⟩

@[est] theorem sub (hf : Rollable b I f) (hg : Rollable b I g) (hs : Sea b I) :
    Rollable b I (f - g) := /-impl-/ by
  obtain ⟨r, hf⟩ := hf
  obtain ⟨s, hg⟩ := hg
  exact ⟨max r s, fun _ ht =>
    (hf.mono (le_max_left ..) ht).sub (hg.mono (le_max_right ..) ht) hs.shape⟩

@[est] theorem time (hf : Rollable b I f) : Rollable b I (pd 0 f) := /-impl-/ by
  obtain ⟨r, hf⟩ := hf
  exact ⟨r + 3*z, fun _ ht => (hf ht).time.mono ((K.pow_mag r).bd.mul fastT_mag.bd).dom⟩

@[est] theorem pt (hf : Rollable b I f) (hs : Sea b I) (i : Fin 4) :
    Rollable b I (b.pt i f) := /-impl-/
  hf.elim fun _ h => ⟨_, h.pt hs i⟩

@[est] theorem on_tint (hf : Rollable b I f) (hs : Sea b I) (w : ℝ) :
    Rollable b I (tint b w f) := /-impl-/ by
  obtain ⟨r, hf⟩ := hf
  obtain ⟨a, ha⟩ := hs.weight w
  exact ⟨a+r, fun _ ht => (hf.tint hs w ht).mono ((ha ht).1.mul (K.pow_mag r).bd).dom⟩

/-! ## Renewal and consequences -/

/-- Renew after size improvement. -/
theorem renew (hf : Rollable b I f) (hs : Sea b I) (h : Sized b I r f) :
    Roller b I r f := /-impl-/ by
  obtain ⟨s, hf⟩ := hf
  intro t ht
  exact Roll.renew hs.shape hs.thick hf
    ⟨s-r, by dominance only⟩ (fun _ hu _ hx => (h _ (.cons hu hx)).dom) ht

/-- With a depth weight (reduce to constant size by removing the weight). -/
theorem renew_budget (hf : Rollable b I f) (hs : Sea b I)
    (h : Budget b I w r f) (ht : Ev (t ∈ I)) :
    Roll b.parcel f t fastT (b.d t ^ w * K.val ^ r) := /-impl-/ by
  have hneg : Roller b I r (tint b (-w) f) := by
    apply (hf.on_tint hs (-w)).renew hs
    intro y hy
    unfold tint
    have hp : Ev (0 < b.d (y 0)) := Ev.all (b.d_positive _)
    dominance! only [hp, h y hy]
  have e : ∀ [Cur], tint b w (tint b (-w) f) = f := by
    intro m
    funext y
    unfold tint
    rw [smul_smul, ← Real.rpow_add (b.d_positive _), add_neg_cancel, Real.rpow_zero, one_smul]
  simpa only [e] using hneg.tint hs w ht

theorem absent_pt (hf : Rollable b I f) (hs : Sea b I) (h : Absent b I f)
    (i : Fin 4) :
    Absent b I (b.pt i f) := /-impl-/ by
  rw [absent_iff] at h ⊢
  intro s
  exact ((hf.renew hs (h (s - 1.04*p))).pt hs i).sized.mono (by price)

end Rollable

theorem here_tint (hf : Rollable b I f) (hy : Here b I y) (w : ℝ) :
    Ev (b.pt 0 (tint b w f) y =
      b.d (y 0) ^ w • (b.pt 0 f y + (rates.κ * w) • f y)) := /-impl-/ by
  evt [(hf.ucat hy).diff le_top] with h
  let a (x : X 4) := b.d (x 0) ^ w
  let x := b.com y
  have e : CAt 1 a x := by
    simp only [a, Birth.d, Wedge.depth_rpow]
    est
  have hpd : pd 0 a x = rates.κ * w * a x := by
    simp only [a, Birth.d, Wedge.depth_rpow]
    pdiff
    rw [show axis (X 4) 0 0 = 1 by simp [axis_apply]]
    price only
  have hfu : DifferentiableAt ℝ (f ∘ b.uncom) x := by
    have hu : CAt ⊤ b.uncom x := Wedge.uncom_reg _ _ _ _
    exact DifferentiableAt.comp x (by simpa only [x, b.uncom_com] using h) (hu.diff le_top)
  change pd 0 (fun z => a z • (f ∘ b.uncom) z) x =
    a x • (pd 0 (f ∘ b.uncom) x + _)
  rw [pd_smul _ (e.diff le_rfl) hfu, hpd,
    show (f ∘ b.uncom) x = f y by simp only [x, Function.comp_apply, b.uncom_com]]
  vprice only

/-! ## Packet operators -/

variable [NormedAddCommGroup A] [NormedSpace ℂ A] [Join A E F] [Join.OK A E F]
    {a : ℋ (Z4 → A)}

namespace Rollable

theorem cp (hf : Rollable b I f) (hs : Sea b I)
    (ha : ∀ t : ℋ ℝ, Ev (t ∈ I) → FlightOK b t a r) :
    Rollable b I (cpOpT b a f) := /-impl-/ by
  obtain ⟨s, hf⟩ := hf
  refine ⟨r+s+18*Ep.a, fun _ ht => (Roll.cp hs.thick hf
    hs.shape (fun _ => hs.air) ha ht).mono ?_⟩
  dominance only

@[est] theorem cp_one (hf : Rollable b I f) (hs : Sea b I)
    (ha : ∀ t : ℋ ℝ, Ev (t ∈ I) → FlightOK b t a 1) :
    Rollable b I (cpOpT b a f) := /-impl-/
  hf.cp hs ha

end Rollable

theorem Sail.op_mode
    (hs : Sail b t) {g : ℋ (X 3 → E)} {A₁ A₂ : ℋ ℝ}
    (hg : Packed b.parcel g A₁)
    (ha : ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
      K.g.Dom (a (mode b t x k)) A₂) :
    K.g.Dom (cpOp b t (fun z => a (X.cons t z.1, z.2)) g x) (A₂ * (A₁ * H.val ^ 18)) := /-impl-/
  hg.cp_bound hs.shape ha

/-- Cost in depth weights and powers. Uses renewal to bound
the operator on packed profiles; see also `LiftNet` for
a version needing just values on input. -/
theorem Sea.cp_cost
    (hs : Sea b I) (hf : Rollable b I f)
    {w₁ w₂ r s : ℝ}
    (hb : Budget b I w₁ r f)
    (ha : ∀ t : ℋ ℝ, Ev (t ∈ I) →
      ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) →
        ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
          K.g.Dom (a (mode b t x k)) (b.d t ^ w₂ * K.val ^ s)) :
    Budget b I (w₁ + w₂) (r + s + 18*Ep.a) (cpOpT b a f) := /-impl-/ by
  intro y hy
  apply ((hs.sail hy.time).op_mode (a := a)
    (hf.renew_budget hs hb hy.time).slice (ha _ hy.time _ hy.box)).trans
  have hp : Ev (0 < b.d (y 0)) := Ev.all (b.d_positive _)
  dominance! only [hp]

theorem Sea.cp_negl
    (hs : Sea b I)
    (hb : Absent b I f)
    (ha : ∀ t : ℋ ℝ, Ev (t ∈ I) →
      ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) →
        ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
          K.Modt (a (mode b t x k))) :
    Absent b I (cpOpT b a f) := /-impl-/ by
  intro y hy
  have hh : Dust (cpOpT b a f y) 1 := by
    apply cp_right_dust (a := fun z => a (X.cons (y 0) z.1, z.2)) hs.shape (ha _ hy.time _ hy.box)
    intro x hx r
    simpa only [one_mul] using (hb _ (.cons hy.time hx) r).dom
  intro r
  apply Scale.Bd.of_dom
  simpa only [one_mul] using hh r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight
