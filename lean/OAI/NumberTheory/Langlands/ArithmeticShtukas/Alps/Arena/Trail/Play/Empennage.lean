module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Bearings
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Play.Cruiser
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Cinder
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Delta

/-! Provisioning EP gimbal actuators from mirror fares. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Jetstream
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι} {n : ℕ}


namespace Arena.Trail
variable (k : a.Trail)


namespace Play

open Cube
open scoped _root_.Topology
variable {k} {q : Motion a.engine n}
variable {width : Vtx n → Qty} {yaw : Vtx n → D} {midx : ℕ}
variable (b : k.Play q) (h : k.Bearings)


theorem weighted
    (rank : ∀ᶠ i in U.f, (a.engine.bench i).rank (q i).ped = 1) :
    Tendsto (fun i => (k.engine.bench i).rank (b.motion i).ped)
      (x.burst U).f (𝓝 1) := by
  have d : Tendsto (fun i => (a.engine.bench i).rank (q i).ped) U.f (𝓝 1) :=
    tendsto_const_nhds.congr' (rank.mono fun _ => Eq.symm)
  exact (delta U (fun i => (k.twins i).fleet.U)
    (y := fun i => (k.engine.bench i).rank (b.motion i).ped)
    (fun i => (k.twins i).fleet.rk_rows (a.j.level i) (q i).ped) _).mpr d

variable {base : I → Grade} {μ : I → Marker} {A : Vtx n → I → Tokens}
include h


theorem badge
    (d : BadgeCube a.old.st width q base μ A) :
    BadgeCube k.edict.st width b.motion (base ∘ Sigma.fst)
      (μ ∘ Sigma.fst) (fun v => A v ∘ Sigma.fst) where
  open_ v := h.open_ (d.open_ v)
  foot v := h.foot (d.foot v)
  anchored :=
    ((x.cabin.fstBurst U).eventually_iff
      (P := fun i => ∀ v, deg (A v i) = base i + (q i).gain v)).mpr d.anchored

theorem stock
    (rank : ∀ᶠ i in U.f, (a.engine.bench i).rank (q i).ped = 1)
    (d : BadgeCube a.old.st width q base μ A)
    (live : ∀ v : Layer n midx, a.old.head.live (width v) (yaw v))
    (fare : Fare k.office k.edict.st width yaw b.motion midx) :
    Tendsto (fun i => (a.wind μ).scale i.1 *
      (pod k.office (b.motion i) (base i.1) yaw).cost (len _) midx)
      (x.burst U).f (𝓝 0) := by
  have e := b.badge h d
  refine (fare.charge e ?_).congr' ?_
  · intro v
    obtain ⟨m,r⟩ := h.files (live v) (e.foot v)
    exact cinder (k.office.duo.lo (yaw v))
      (fun i => seat (b.motion i) (base i.1) v) m (e.open_ v)
      (e.anchored.mono fun _ j => j v)
      r h.good (h.roast (live v)) (b.weighted rank)
  · exact (h.units (d.foot ⊥)).mono fun i e => by
      dsimp only
      rw [e, mul_div_right_comm]
      rfl

theorem supply
    (rank : ∀ᶠ i in U.f, (a.engine.bench i).rank (q i).ped = 1)
    (d : BadgeCube a.old.st width q base μ A)
    (live : ∀ v : Layer n midx, a.old.head.live (width v) (yaw v))
    (fare : Fare k.office k.edict.st width yaw b.motion midx) :
    (a.wind μ).Dies (fun i => (b.quay i (base i) yaw).after.cost (len _) midx) := by
  refine (delta U (fun i => (k.twins i).fleet.U) ?_ _).mp (b.stock h rank d live fare)
  exact fun i => (b.unload i (base i) yaw midx).const_mul _

end Play
end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
