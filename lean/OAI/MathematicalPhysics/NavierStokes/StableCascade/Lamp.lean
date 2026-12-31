module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CabinSolver
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Caps
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Feedback
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Recipe
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Atlas
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Real
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Board.EstimatesAndOperations

/-!
# Chamber wires and lighting minus

* Common packet translations: weight, cargo, cells.
* Minus: activating pair of scores at both the raw and model levels.
-/

open OAI.Analysis.Calculus.JetBounds

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Consigning cargo

Given a real packet weight at the board in the periodic chamber, identify
its actual compact cargo. A pointwise relation suffices, hence no separate
smoothness check is needed here. Also recover reality of the entire weight.
-/

namespace StableCascade

open LocalizedVorticity Set Metric Analysis.AsymptoticField
open scoped FastNormed FastVector ContDiff

namespace Packet.Board

open Helm.Cargo

variable {ι : Type} [Fintype ι]

/-- Cargo in chamber coordinates, before periodizing. -/
def actual (A : LocalizedVorticity.Board ι) (x : ι → LocalizedVorticity.VF) : R3 → R3 :=
  ∑ i, plant (A.fee i) (A.port i).h (A.port i).center (LocalizedVorticity.reVF (x i))

structure Receipt (A : LocalizedVorticity.Board ι) (c : LocalizedVorticity.Caps)
    (x : ι → LocalizedVorticity.VF) (S : Set R3) : Prop where
  support : Function.support (actual A x) ⊆ S
  box : ∀ y ∈ perBox c.L, A.weight c x y = ofRealVec ℂ (actual A x y)
  real : LocalizedVorticity.RealVF (A.weight c x)

open scoped Finance

variable {A : LocalizedVorticity.Board ι}
  {c : LocalizedVorticity.Caps} [c.Funds] {x : ι → VF} {S : Set R3}

theorem Loose.receipt (l : A.Loose c) (hx : A.Has x) (hr : ∀ i, LocalizedVorticity.RealVF (x i))
    (hs : A.Within S) :
    (Receipt A) c x S := by
  have box (y) (hy : y ∈ perBox c.L) :
      A.weight c x y = ofRealVec ℂ (actual A x y) := by
    rw [Board.weight, Board.load_eq,
      Finset.sum_apply, actual, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.one_apply, one_mul, Pi.smul_apply, Complex.coe_smul]
    rw [plant, map_smul]
    congr 1
    have h := (l.fits i).pack_box (hx i).supp hy
    exact h.trans (congrFun (hr i).reVF _).symm
  refine ⟨?_, box, ?_⟩
  · intro y hy
    by_contra yo
    apply hy
    rw [actual, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have e : x i ((A.port i).h⁻¹ • (y - (A.port i).center)) = 0 := by
      refine Port.raw_zero (l.h_pos i) (hx i).supp ?_
      rw [mul_comm]
      exact not_le.mp (fun h => yo (hs i h))
    rw [plant, reVF, e, map_zero, smul_zero]
  · intro y
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox (show 0 < c.L by pay) y
    have well : WellField c.L (A.weight c x) := l.well hx 1
    rw [← well.per.perShift y k, box _ hk, imVec_ofRealVec]

end Packet.Board

/-! ### Packet cells through the real noded devices -/

namespace Pkt

variable {m : ℕ} {r : ℝ}

open Chamber

theorem cell (f : Pkt m r) :
    _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.IsPacket r
    (complexify f) where
  toSol := sol_complexify f.contDiff f.divg_eq_zero
  supp y h := by simp [complexify, f.vanishes h]

variable {f : LocalizedVorticity.VF}

/-- Through the real noded devices. Total for definition of replies. -/
def serve (m : ℕ) (r : ℝ) (f : LocalizedVorticity.VF) : Pkt m r :=
  Classical.epsilon (fun g : Pkt m r => complexify g = f)

theorem serve_cell (hf :
    _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.IsPacket
    r f) (hr : LocalizedVorticity.RealVF f) :
    complexify (serve m r f) = f := by
  have g (k : ℕ) : BoundedContDiff k (LocalizedVorticity.reVF f) :=
    contDiff_bc (((reVec ℂ).contDiff.comp hf.smooth).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
      (hf.compact.comp_left (map_zero _))
  apply Classical.epsilon_spec (p := fun g : Pkt m r => complexify g = f)
  refine ⟨mk (.mk (reVF f) g) (reVF_divg hf.smooth hf.div) ?_, hr.reVF⟩
  intro y hy
  suffices ‖y‖ ≤ r by simpa
  exact not_lt.mp fun h => hy (show reVF f y = 0 by rw [reVF, hf.supp h, map_zero])

end Pkt
end StableCascade

namespace StableCascade

open Set Packet MemoryGeometry Analysis.AsymptoticField
open scoped FastVector

/-- Basic currency conversion, for both halls. -/
lemma MemoryGeometry.Rental.currency [Scale] [p : Params] [Rental] (a i j) :
    (Rental.caps a i).u j = Real.exp (scalePower (p.S 265 * (j / 10000 : ℝ)) i) :=
  congrArg Real.exp (Real.rpow_mul (Scale.pos i).le _ _).symm

namespace Fuse

/-!
## Minus chamber activation witness

This is the condition to light the chamber at actual input
packets and actual weather, on the literal trajectory, in two halves
(mapping to pre-edit packets and then to departing packets).

It couples the payload's packet *units* on the wires, and the emitted
vorticities on which its feedback is calculated. As in the shadow
interface, it's not part of this witness that the wires have been
calculated via the firmware.
-/

section

open LocalizedVorticity.Bridge

variable {d : Dim}

structure Pair where
  pre : LocalizedVorticity.MotionSchedule
  post : LocalizedVorticity.MotionSchedule

/-- Layout and chamber waves, pinned before firmware. -/
structure Fixed (T : Studio d) (s : Pair) : Prop where
  begin : s.pre.a = 0.020
  split : s.pre.b = 0.027
  edit : s.post.a = 0.027
  finish : s.post.b = 0.055
  pre : s.pre.Performs (T.caps .late).pay
  post : s.post.Performs ((T.caps .late).seated T.x.afterSeat)
  afield : Afield (T.caps .late) T.slip
  clear : Clear (T.caps .late) T.exit

section
variable (T : Studio d)
local notation "c" => T.caps ResponseSwitch.Phase.late

/-- Regularity precondition for the hot (higher spatial order)
through-fee. -/
abbrev Hot (k : ℕ) (e : LocalizedVorticity.Env) := LocalizedVorticity.Pace univ k (T.x.high 891) e.w

/-- Full witness at service units.
Use actual weather even beyond the chamber here. -/
structure Active (s : Pair) (e : LocalizedVorticity.Env)
    (x : d.Port .late → LocalizedVorticity.VF) (y : d.Husk → LocalizedVorticity.VF)
      (J K : ℝ → LocalizedVorticity.VF) : Prop where
  mild : (c).Mild T.x.Em univ e
  pace : Hot T 1000000 e
  arrival : ∀ i, LocalizedVorticity.Jets 1000000 (T.x.high 946) (x i)
  hot (k) : k ∈ Set.Icc 2 1000011 → Hot T k e →
    ∀ i, LocalizedVorticity.Silky k 0.6 (T.x.high 929.1) (y i)
  pre : LocalizedVorticity.Radiant c T.x.Em s.pre e J
  post : LocalizedVorticity.Radiant c T.x.Em s.post e K
  anchor : ∃ z : T.Pad → LocalizedVorticity.VF,
    Claim c T.slip s.pre e x z J ∧
    LocalizedVorticity.Shadow c s.post (T.pad.grow 4) T.exit e z y K ((c).u 9900)
      ((c).u 100000) (LocalizedVorticity.Dress c s.post)

end

end

/-!
## Lighting minus from the chamber model

Given a qualifying model Minus run (in particular, a fixed setting),
take any representatives of its actual arrivals and weather with
exact raw visibility. `Acts` guarantees representatives of the outputs
whose reports are explicitly emitted by some pair of trajectories;
furthermore the raw `Active` condition holds with them. No knowledge
of internal controls is required to use this.
-/

open Analysis.AsymptoticField RegularStages CapsuleExposure CascadeTransport

class Halves where
  pair : RepresentativeSequence Pair

variable [Scale] [Params] [Width]

/-- Packet batches indexed by arrival and departure. -/
abbrev Inbox (i) := CascadeTransport.Cell .late i → capsule .accept i
abbrev Outbox (i) := (Width.table i).Husk → capsule .send i

abbrev Depart := Boarding .late .send ×ₚ Boarding .early .send

open Arrow.RawVS

abbrev arrive (i) : Inbox i ≃ₗᵢ[ℝ] (Boarding .late .accept).raw i :=
  Boarding.ship .late .accept i

def split {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty C]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (A ⊕ B ⊕ C → E) ≃ₗᵢ[ℝ] (A ⊕ B → E) × (C → E) where
  toFun f := (fun x => f (x.elim .inl (.inr ∘ .inl)), fun x => f (.inr (.inr x)))
  invFun p := Sum.elim (p.1 ∘ .inl) (Sum.elim (p.1 ∘ .inr) p.2)
  left_inv _ := by funext x; rcases x with _ | (_ | _) <;> rfl
  right_inv _ := Prod.ext (funext fun x => by cases x <;> rfl) rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    apply eq_of_forall_ge_iff
    intro r
    simp only [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonempty, Sum.forall]
    exact and_assoc

def bothIso {A B C D : Type}
    [SeminormedAddCommGroup A] [SeminormedAddCommGroup B]
    [SeminormedAddCommGroup C] [SeminormedAddCommGroup D]
    [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ C] [NormedSpace ℝ D]
    (f : A ≃ₗᵢ[ℝ] C) (g : B ≃ₗᵢ[ℝ] D) : A × B ≃ₗᵢ[ℝ] C × D where
  toLinearEquiv := f.toLinearEquiv.prodCongr g.toLinearEquiv
  norm_map' x := by
    change max ‖f x.1‖ ‖g x.2‖ = max _ _
    rw [f.norm_map, g.norm_map]

def depart (i) : Outbox i ≃ₗᵢ[ℝ] Depart.raw i :=
  split.trans (bothIso (Boarding.ship .late .send i) (Boarding.ship .early .send i))

variable {i : ℕ}

lemma depart_apply (x : Outbox i) :
    depart i x =
      (Boarding.ship .late .send i (fun j => x (j.elim .inl (.inr ∘ .inl))),
       Boarding.ship .early .send i (fun j => x (.inr (.inr j)))) := rfl

/-- Raw Bake inlet. Visibility exactly the chamber visibility. -/
def inlet (b : Bell.raw i) (x : Inbox i) : ControllerOperation.Minus.Inp.raw i :=
  ((b, (Root.system i).τ), arrive i x)

abbrev showWire {ι : Type} {d : CapsuleExposure.Dock}
    (x : ι → capsule d i) : ι → LocalizedVorticity.VF :=
  fun j z => ofRealVec ℂ (x j z)

omit [Width] in
lemma showWire_linear {ι : Type} {d : CapsuleExposure.Dock} :
    IsLinearMap ℝ (showWire : (ι → capsule d i) → _) :=
  ⟨fun x y => funext fun j => funext fun z => map_add (ofRealVec ℂ) (x j z) (y j z),
   fun r x => funext fun j => funext fun z => map_smul (ofRealVec ℂ) r (x j z)⟩

variable [Rental]

def weather (b : Bell.raw i) : LocalizedVorticity.Env :=
  Aura.still b

def result (s : Pair) (y : Outbox i) (J K : ℝ → LocalizedVorticity.VF) :
    ControllerOperation.Minus.Out.raw i :=
  let c := Rental.caps .late i
  (Feedback.send c s.pre J + Feedback.send c s.post K, depart i y)

variable [Roster] [MemoryGeometry.Fleet] [Halves]

class Acts [Overture] [Gates] : Prop where
  fixed : Ev i, Fixed (Studio.current i) (Halves.pair i)
  wave : Ev i,
    EqOn (Overture.minus i).H (Halves.pair i).pre.H (Halves.pair i).pre.J ∧
    EqOn (Overture.minus i).H (Halves.pair i).post.H (Halves.pair i).post.J
  light {s a o} {b : ∀ i, Bell.raw i} {x : ∀ i, Inbox i} :
    ControllerOperation.Minus.Bake s a o → Represents (fun i => inlet (b i) (x i)) a →
    ∃ (y : ∀ i, Outbox i) (J K : RepresentativeSequence (ℝ → LocalizedVorticity.VF)),
      Represents (fun i => result (Halves.pair i) (y i) (J i) (K i)) o ∧
      Ev i, Active (Studio.current i) (Halves.pair i)
        (weather (b i)) (showWire (x i)) (showWire (y i)) (J i) (K i)

end Fuse
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
