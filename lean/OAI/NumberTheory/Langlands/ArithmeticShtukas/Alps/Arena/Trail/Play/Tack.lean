module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Bearings
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Play.Empennage
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Buoy

/-! Transfer from a mirror to the earnings restriction. -/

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

include h

theorem plays (m : b.Mirrors)
    (rank : ∀ᶠ i in U.f, (a.engine.bench i).rank (q i).ped = 1)
    (live : ∀ v, Ringed midx v → a.old.head.live (width v) (yaw v))
    (fare : Fare k.office k.edict.st width yaw b.motion midx) :
    k.dose.Plays a.old.st width yaw q midx := by
  refine ⟨m.resonates.mono (fun i => b.ok i), ?_⟩
  intro base μ A d
  let p i := k.gimbal.panel (q i) (base i) yaw
  let z i := (b.quay i (base i) yaw).after
  let u i v := seat (q i) (base i) v
  have supply := b.supply h rank d (fun v => live _ (Runway.mid.src_near midx v)) fare
  have track (v) (r : Ringed midx v) :=
    h.tracks (live v r) (d.foot v) (d.open_ v)
      (fun i => u i v) (d.anchored.mono (fun _ e => e v)) rank

  have t : (a.wind μ).Dies (fun i => (p i).cost (len _) midx) := by
    refine Jetstream.Arena.drift p (fun i => (z i).edge) (fun i => (z i).hi) (fun i => (z i).lo)
      (fun i v => (k.twins i).fleet.J (a.j.level i) (q i).ped (u i v).g) midx
      (fun v r => track v r false) (fun v r => track v r true) ?_
      (m.resonates.mono fun i => b.jitters i (base i) yaw) supply
    exact fun v r =>
      (track v r true).mono (fun _ => gap_nonneg ..) (.of_forall fun i =>
        k.flag_ash i (a.office.duo.lo (yaw v)) (k.office.duo.lo (yaw v)) (u i v))
  unfold Wind.Dies at t
  exact t.congr fun i =>
    (mul_div_right_comm (a.j.factor i) ((p i).cost (len _) midx) (a.old.st.unit μ i)).symm

end Play
end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
