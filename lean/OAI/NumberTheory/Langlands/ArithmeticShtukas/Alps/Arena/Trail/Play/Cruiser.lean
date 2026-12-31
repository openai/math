module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Axes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Quay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Mess

/-! Lading the cabin-year assay at a trail. -/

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


open Cube

namespace Play

variable {k} {q : Motion a.engine n}
variable (b : k.Play q) (i : I) (base : Grade)


abbrev blade (v w) (g : Edge v w) :
    (k.twins i).fleet.ACar ((seat (q i) base w).g - (seat (q i) base v).g)
      (q i).ped (q i).ped :=
  fun j => leg (b.motion ⟨i,j⟩) base (k.office.mask _) v w g

def Resonates : Prop :=
  ∀ base v w (g : Edge v w), (k.twins i).fleet.Echo (a.j.level i)
    (leg (q i) base (a.office.mask i) v w g) (b.blade i base v w g)

theorem Mirrors.resonates {b : k.Play q} (h : b.Mirrors) :
    ∀ᶠ i in U.f, b.Resonates i :=
  h.mono fun _ r _ v w g => (r v w g).regrade (add_sub_add_left_eq_sub ..).symm

theorem ok (h : b.Resonates i) : k.gimbal.Ok (q i) := by
  intro base v w g
  obtain ⟨c,_,d,_⟩ := h base v w g
  exact ⟨_,(k.takes i _ _).mpr (((k.twins i).fleet.taking_iff ..).mpr ⟨c,d,rfl⟩)⟩



def vane (v w) (g : Edge v w) :=
  ((k.twins i).fleet.hasA (a.j.level i) _ _ (b.blade i base v w g)).choose

lemma vane_lift (v w) (g : Edge v w) :
    (k.twins i).fleet.LiftA (a.j.level i) (b.blade i base v w g) (b.vane i base v w g) :=
  ((k.twins i).fleet.hasA ..).choose_spec

variable (yaw : Vtx n → D)

@[instance_reducible]
def quay : Quay (fun v => (k.twins i).fleet.plate (a.j.level i) (q i).ped (seat (q i) base v).g) where
  hi v j := (pod k.office (b.motion ⟨i,j⟩) base yaw).hi v
  lo v j := (pod k.office (b.motion ⟨i,j⟩) base yaw).lo v
  here v w g j := (pod k.office (b.motion ⟨i,j⟩) base yaw).edge v w g
  there v w g := (b.vane i base v w g).act (add_sub_cancel ..)
  reads v w g := (b.vane_lift i base v w g).reads _

open scoped _root_.Topology in
theorem unload (n : ℕ) :
    Tendsto (fun j => (pod k.office (b.motion ⟨i,j⟩) base yaw).cost (len _) n)
      (k.twins i).fleet.U.f (𝓝 ((b.quay i base yaw).after.cost (len _) n)) :=
  (b.quay i base yaw).unload _

theorem jitters (h : b.Resonates i)
    (v w) (g : Edge v w)
    (z : El ((k.twins i).fleet.Room (a.j.level i) (q i).ped (seat (q i) base v).g)) :
    let u : El ((k.twins i).fleet.Room (a.j.level i) (q i).ped (seat (q i) base w).g) :=
      (b.quay i base yaw).after.edge v w g z
    let s : El ((k.twins i).fleet.Room (a.j.level i) (q i).ped (seat (q i) base w).g) :=
      (k.gimbal.panel (q i) base yaw).edge v w g z
    u - s ∈ (k.twins i).fleet.J (a.j.level i) (q i).ped (seat (q i) base w).g := by
  intro u s
  rw [← neg_sub s u]
  exact Sb.neg_mem _ (((k.takes i _ _).mp
    (k.gimbal.choose_flies (b.ok i h) base v w g)).echo
    (h base v w g) (b.vane_lift i base v w g) z)

end Play
end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
