module
public import OAI.NumberTheory.EllipticRank.Bisq.Plate
public import OAI.NumberTheory.RankCircuits.Tunnel.Printer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E : EC.Env}

variable {I : NSA.Obj.{0}}

namespace Pad

variable (p : Pad z I)

theorem d_show (x y) :
    (p.showreel x).d (p.showreel y) ^ 2 =
      ravg fun i => (p.value (x i)).d (p.value (y i)) ^ 2 := Pile.d _ _

theorem tail_show (x y a) :
    (p.showreel x).tail (p.showreel y) a ^ 2 =
      ravg fun i => (p.value (x i)).tail (p.value (y i)) a ^ 2 := Pile.tail _ _ _

theorem pair_show (x y) :
    (p.showreel x).pair (p.showreel y) =
      ravg fun i => (p.value (x i)).pair (p.value (y i)) := Pile.pair _ _

theorem tail_dab (x y a) :
    (p.dab x).tail (p.dab y) a ^ 2 =
      ravg fun i => (p.value (x i)).tail (p.value (y i)) a ^ 2 := Spot.tail _ _ _

theorem pair_dab (x y) :
    (p.dab x).pair (p.dab y) =
      ravg fun i => (p.value (x i)).pair (p.value (y i)) := Spot.pair _ _

end Pad

@[internal] def printFilm (x : Actor E ⟶ᵢ I) : Film E I :=
  ★(fun i => x i.2)

@[simp] theorem print_eval (x : Actor E ⟶ᵢ I) (i) :
    printFilm x i = x (isnd i) := by standardize; rfl

theorem uniform_print (x : Actor E ⟶ᵢ I) : Uniform (printFilm x) := by
  intro i j e; rw [print_eval,print_eval,e]

namespace Plate

variable (p : Plate z)

theorem show_box (v) : (p.pad.showreel v).box visor :=
  Pile.plant_box _ 999 (by decide) fun i => p.box (v i)

theorem show_gobo {J : NSA.Obj.{0}} (v : Film z.E (Ramp.Ink z.E)) (tag : Span z.E ⟶ᵢ J)
    (h : ∀ i j, tag i = tag j → v i = v j) :
    z.Gobo tag (p.pad.showreel v) :=
  (p.pad.pile v).gobo tag
    (fun i j e => by rw [Pad.grain,Pad.grain,h i j e]) fun i => p.box (v i)

theorem d_print (x y) :
    (p.pad.showreel (printFilm x)).d (p.pad.showreel (printFilm y)) ^ 2 =
      ravg fun a => (p.pad.value (x a)).d (p.pad.value (y a)) ^ 2 := by
  rw [Pad.d_show,ravg_prod (by legal)]
  simp
