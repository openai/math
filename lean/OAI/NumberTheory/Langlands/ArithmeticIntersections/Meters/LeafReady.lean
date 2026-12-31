module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafTrials
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pan.LeafSurface
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pan.SurfaceEqual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SparkKick

/-!
# Ordinary album passes all tests and additional shear tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open ArithmeticGeometry.Langlands

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal

namespace Pan

variable {T : PlaceTower} {o : OrdFrame} {p : Nat.Primes} {A B : Lab o.kit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable (r : Pan o p)

open First
open Ordinary

abbrev name : Ordinary.Name o p := ⟨r.label,r.lattice⟩
abbrev gate := EN.shear r.label.obj (readMap r.c.F r.c.m r.c.W r.gauge)

variable [VerticalSystem] [PeriodAPI] [PacketAPI] [Digit.RowAPI] [ReadingGlow] [BoxBranchAPI]
variable {l : Look T o.U p} {t : PosReal} (w : Preview (album o T sch E).tailor l t)

theorem checked (hp : p ∈ E) (hc : Boxable E r.c)
    (hi : ∀ᶠ j in l.f, ∀ᶠ s in haze.f, (j.ear.e s).ang r.c.F = r.ι) :
    let x := w.P.tens (w.P.shot ⟨r.c,hc⟩ r.height) (w.P.sample r.name)
    w.dist _ (w.P.push r.gate x) x ^ 2 = t.val * 0 := by
  have : ∀ n, PPower p (r.label.seq n) := r.power
  apply shear r.label _ r.f (fun _ => rfl)
    (funded.camera hp w ⟨r.c,hc⟩ _) (print hp r.lattice_valid r.surface_valid r.leaf r.soft r.eq)
  filter_upwards [((sky_n _ p).mono_left l.sky).eventually r.exposed,hi] with j hj kj
  exact kj.mono fun _ ks _ => r.aim _ _ _ hj ks

end Pan

namespace Ordinary
open First

variable {T : PlaceTower} {o : OrdFrame} {E : Finset Nat.Primes} {sch : Story.Schedule}

variable [VerticalSystem] [PeriodAPI] [PacketAPI] [Digit.RowAPI] [ReadingGlow] [BoxBranchAPI]


theorem trials : (album o T sch E).Trials T E := by
  intro p hp l t w A e x y r h he
  rcases h with ⟨-,h⟩|h
  · exact checked w hp h
  cases h with
  | low i H _ =>
    apply shear (vecRep i.val.F i.val.m i.val.W) (.id _) (fun _ => id)
      (fun _ => rfl) (funded.camera hp w i H) (w.fervor _ 0)
    exact .of_forall fun _ => .of_forall fun _ _ => low i.val H ..
  | aim i H hH inc v =>
    have ha : i.val.b.precision p H < (i.val.gauge p H).w :=
      lt_max_of_lt_left (lt_add_of_pos_right _ zero_lt_one)
    let r : Pan o p := ⟨i.val,through T inc v,H,hH,i.val.gauge p H,o.ppow_pure p _,ha⟩
    exact r.checked w hp i.2 (l.region inc v he)

theorem ready : (album o T sch E).tailor.Ready T E sch :=
  funded.ready trials

end Ordinary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
