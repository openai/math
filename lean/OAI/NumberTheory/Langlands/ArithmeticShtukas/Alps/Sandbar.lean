module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prairie
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.Ebb
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Silt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Maze.Draught

/-!
# Narrowing across a sandbar
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Wall Mitten Lander Teller Custodian

variable {Flt : Fleet B.rates p} {d : Deck U}
variable {μ : Mist l y t}
variable {c : t.DayRights s l y Flt} {w : m.Warranty s l Flt}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

open Rise Rise.Season


namespace Maze
open Podium


abbrev Floor.lower (k : Floor z U) (H : I → ℝ) : Floor z U := {k with H := H}

variable (M : Maze t w z L Q)
variable {k : Floor z U} {r : k.x.Forms t}
variable {H : I → ℝ} (e : (k.lower H).paid.level ≤ k.paid.level)

abbrev spare : Chest (k.lower H) t s L :=
  M.chief.narrow s k.c H (width z) k.H e

variable (d : Q.Yaw) (b : Bool) (i : I)
variable (h : M.Earns k r v)
include h

lemma shallow_dye_spare (a) :
    (k.x.shell t i).Shallow (e i) _
      (M.dye k (M.sales k) d b i a)
      (M.dye (k.lower H) (M.spare e) d b i a) :=
  Podium.shallow_dye (k.back t) (Cloud.normalize (width z))
    (M.chilled_sales d b i h) (e i) a

lemma silt_spare :
    Silt e (M.plates k r d b) (M.docket (k.lower H) r (M.spare e) d b) := by
  intro i A
  exact Issuer.shallow_stamp s (k.issuer t) (r i) (M.shallow_dye_spare e d b i h) A

omit h
omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit]
lemma deep (h : High k) : k.paid.Deep U := by
  intro n
  filter_upwards [h.deep.eventually (eventually_ge_atTop ((n:ℝ) * (Cloud.normalize (width z)).val))]
    with i hi
  change (n:ℝ) * _ ≤ (Cloud.normalize (k.H i)).val
  rw [Cloud.normalize_pos ((k.x.base.width_pos i).trans_le (h.tall i))]
  exact hi

end Maze

namespace Prairie

variable [JacketKit]
variable (P : Prairie μ c)
variable {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid)
    {k : Maze.Floor z U} {r : k.x.Forms t} (h : k.Tower μ f r)
variable {H : I → ℝ} (h' : (k.lower H).Tower μ f r)
variable (e : (k.lower H).paid.level ≤ k.paid.level)
variable (u : k.x.Reads)
include P

lemma ebb : Vase.Ebb (pay.paid k h).vase (pay.paid _ h').vase
    (pay.paid k h).rd (k.x.pose c.amber.valid u) e := by
  have a := P.plates pay h
  have b := P.docket pay h' (M.spare e)
    ((pay.earns h'.toStatus h'.high).narrow h.high _)
  refine ⟨rfl,⟨_,b⟩,?_,fun v => (P.paid pay h).calm u _ v _⟩
  intro p v d
  apply Vase.reach_price _ _ e (Maze.deep h'.high)
  exact Vase.compress_silt (pay.paid k h).rd a b e
    (fun y c => M.silt_spare e y c (pay.earns h.toStatus h.high)) v v d

include e in
theorem narrow :
    (pay.paid k h).Posts (pay.paid _ h') (k.x.selfBridge s r U) u u :=
  (P.ebb pay h h' e u).jetty.post
    (P.paid pay h).buoyant (P.paid pay h').buoyant
    (by change U.f.NeBot; infer_instance) (fun _ => rfl)

end Prairie
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
