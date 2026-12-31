module

public import OAI.NumberTheory.Langlands.JetstreamFan
public import OAI.NumberTheory.Langlands.Seat

/-!
# A full skyline

Re-seat the mulberry Square of P/Kiln. Rims from Vitrification.
Actuators through the fan into a spindle.
-/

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


abbrev hangar (p : Batch a.engine.N) :=
  k.furnace.obj fun i => k.gimbal.bay (p i)

abbrev jetty (p : Batch a.engine.N) : IsoA (k.hangar p) (k.kiln p) :=
  k.furnace.plan.iso _ _ fun i => (k.rack i (p i)).frame

abbrev panorama (x : Sheet a.engine.N D) :=
  (k.mulberry x).reseat (k.jetty x.box).hom_epic

variable (cert : a.Vitrified)
include cert

theorem panorama_rim {x} (h : Lit a.old.st a.old.head x) (b : Bool) :
    (k.panorama x).rim b = k.furnace.plan.sub _
      (fun i => k.shroud i (x.box i) x.tag.yaw b) := by
  unfold panorama
  rw [Sq.reseat_rim, cert.chargeD k (cert.valuable h)]
  refine (k.furnace.plan.sub_pull (k.hangar x.box) (k.kiln x.box)
    (fun i => (k.rack i (x.box i)).frame.hom)
    (fun i => k.glazeD x.tag.yaw b i (x.box i))).symm.trans ?_
  exact congrArg _ (funext fun i => k.shroud_eq i _ _ _)

theorem panorama_square {x y : Sheet a.engine.N D}
    (hx : Lit a.old.st a.old.head x) (hy : Lit a.old.st a.old.head y)
    (g : MX a.engine x.box y.box)
    (pass : (a.office.lease a.old.st).pass false x y g)
    (f : ∀ i, Mor (k.gimbal.bay (x.box i)) (k.gimbal.bay (y.box i)))
    (h : ∀ᶠ i in U.f, k.gimbal.Takes (g i (k.gimbal.mask i)) (f i)) :
    (k.panorama x).Square (k.panorama y) (k.furnace.thread f)
      (k.displayCase.map (k.left.map x y g)) := by
  let u : k.Wheel x.box y.box :=
    fun i => (k.rack i _).rehang (k.rack i _) (f i)
  have s : k.Spindle g u :=
    h.mono fun i take => k.fan i take
  refine (s.leased cert (cert.valuable hx) (cert.valuable hy) pass).reseat ?_
  let map := fun (p : Batch a.engine.N) i => (k.rack i (p i)).frame.hom
  refine (k.furnace.thread_seq f (map y.box)).trans
    (Eq.trans ?_ (k.furnace.thread_seq (map x.box) u).symm)
  exact congrArg _ (funext fun i => Cable.frame_rehang ..)

def skyline (cert : a.Vitrified) (β : a.Ballot) :
    k.gimbal.Skyline (a.edict β) (a.office.lease a.old.st) k.furnace k.left where
  F := k.displayCase
  exactF := k.fare.exact
  length := k.fare.size
  pic x _ := k.panorama x
  high x h := by
    refine (k.panorama_rim cert h false).trans ?_
    exact congrArg _ (funext fun _ => k.shroud_high ..)
  low x h := by
    refine (k.panorama_rim cert h true).trans ?_
    exact congrArg _ (funext fun _ => k.shroud_low ..)
  actuator _ _ hx hy g pass _ := k.panorama_square cert hx hy g pass

end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
