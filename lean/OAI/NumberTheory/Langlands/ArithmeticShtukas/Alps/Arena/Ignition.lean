module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Common
import OAI.NumberTheory.Langlands.ArithmeticShtukas.GyroSpindle
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Turning pollen when projection expenses vanish
-/

-- Proof of `Arena.gyroscopy`
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT Gyro Yard
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable (a : Arena x t s U f D ι)

section
omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit]

private lemma flake_of_bud {s : PIT.Station I} {x Y m}
    (pad : 0 ≤ s.pad) (h : Bud s x Y m) : Flake s Y m := by
  obtain ⟨R,e⟩ := (Near.from_approach h.width pad).bounded
  refine ⟨R,?_⟩
  filter_upwards [h.width.le, h.width.current, e, h.allowed.valid, h.allowed.fits, h.marked]
    with i k s e v f ⟨m,n⟩
  exact ⟨⟨v,f,s,h.white.nonneg.trans k,fun c => Rat.cast_le.mpr (e c)⟩,m,n⟩

private lemma supported {b : Bench} (e : Socket b) {X Y : b.N} {v : b.Arr X Y}
    {r} (h : b.s.Supports r v) : e.ctrl.Supports r (e.eye.map v).range := by
  rw [← Mor.push_top]
  intro m n hm
  change (e.ctrl.run m).wireSb ((e.eye.map v).push ⊤) =
    (e.ctrl.run n).wireSb ((e.eye.map v).push ⊤)
  simp only [RawPP.Hom.wireSb_push, RawPP.Hom.wireSb_top]
  change (e.fit.ctrl.stored.move m (e.eye.map v)).push ⊤ =
    (e.fit.ctrl.stored.move n (e.eye.map v)).push ⊤
  rw [e.fit.move, e.fit.move, ← e.eye.map_move, ← e.eye.map_move, h hm]

end

variable {a} {G : I → ℝ}

def striker : CommonIssuer m :=
  ⟨fun _ _ _ => Desk.struck⟩

namespace Trigger
variable (b : a.Trigger G) (w : a.Wider G)

def dues : a.Fees := fun i =>
  Desk.levy (d := a.dial i) (w i) (b.cut i) (b.h i)
    (Desk.cap (d := a.dial i) (a.cloak i) (a.j.level i) (deg (b.Y i)))

lemma dues_thrifty (lit : b.Lit w) : a.Thrifty b.m (b.dues w) :=
  (lit.spec :)

lemma supported_cut {i} (fits : b.Fits i) :
    ((a.dial i).D.ctrl (Cloud.normalize (G i))).Supports (b.r i) (b.cut i) := by
  obtain ⟨_,_,h,eq⟩ := fits.2.2.1
  rw [← eq]
  exact supported _ h

lemma year_issue (h : a.Mandrel)
    {i} (hb : (a.engine.bench i).S.Bank (b.r i)) (fits : b.Fits i) :
    let u := striker.column b i
    Desk.Shot (d := a.dial i) (w := Cloud.normalize (G i)) (b.cut i) (b.r i) u ∧
      Desk.Pose (d := a.dial i) (k := deg (b.Y i))
        (a.cloak i) (a.j.level i) (u ≫ₐ b.pr i) (b.dues w i) :=
  (Desk.Tickets.pose (d := a.dial i) (Γ := b.cut i) (w := Cloud.normalize (G i)) (h.tickets i)
    (c := a.cloak i) (k := deg (b.Y i)) h.material hb
    (b.supported_cut fits) (w i) (b.h i) (fits.2.1 :) (fits.2.2.2 :) :)

def wax (u : b.Column) : a.Waxes b.Y := fun i => u i ≫ₐ b.pr i

lemma payload_eq (u : b.Column) : b.payload u = a.imprint (b.wax u) := by
  funext i j
  exact (Mor.seq_assoc ..).symm

end Trigger

lemma Mandrel.solenoid (h : a.Mandrel) (w : a.Wider G) (b : a.Trigger G) (lit : b.Lit w) :
    let u := striker.column b
    b.Clear u ∧ a.pollen b.m b.Y (b.payload u) := by
  have good := fun i => b.year_issue w h (i := i)
  have ae := lit.bank.and lit.fits
  constructor
  · filter_upwards [ae] with i ⟨hb,fits⟩
    have shot := (good i hb fits).1
    exact ⟨shot.support,shot.ok,shot.range⟩
  · rw [b.payload_eq]
    exact h.pollen (ae.mono fun i j => (good i j.1 j.2).2) (b.dues_thrifty w lit)

lemma Mandrel.works (h : a.Mandrel) (w : a.Wider G) (pass : a.Passes G) :
    striker.Works a G := by
  refine ⟨h.solenoid,?_⟩
  intro r hr z Y mark b
  exact (h.wind w hr (Y := Y) mark (pass w Y mark (flake_of_bud h.aboard.pad b) :) :)

variable (a)

public theorem hasCommonIssuer : HasCommonIssuer x t s U :=
  ⟨striker,fun _ _ material ab hf => Mandrel.works ⟨material,ab,hf⟩⟩

public theorem gyroscopy (material : Material t)
    (ab : Aboard a.old.st a.office.lamp)
    (hf : unitFloor a.old.st a.office.lamp)
    (w : a.Wider G) (pass : a.Passes G) :
    a.Solenoid G a.pollen ∧ Booster a.old.st (a.rd.guard a.v G) a.pollen := by
  obtain ⟨_,ok⟩ := (hasCommonIssuer : HasCommonIssuer x t s U)
  have h := ok a material ab hf w pass
  exact ⟨fun _ _ lit => ⟨_,h.solenoid _ _ lit⟩,fun r bank => ⟨_,h.booster r bank⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
