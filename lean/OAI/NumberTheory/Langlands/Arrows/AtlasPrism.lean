module

public import OAI.NumberTheory.Langlands.Arrows.Atlas
public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators.Pack
public import OAI.NumberTheory.Langlands.ReadLocal
public import OAI.NumberTheory.Langlands.AR.Room.Prism

/-!
# Specialization and charge compatibility

Compare solar maps on scenes to prism specializations on the
resulting arithmetic rooms, taking generic score coordinates and
passing to completion on the local side.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Arrows

open Geometry.Langlands

class AtlasPrismTheorem : Prop where
  spec {I : Type} {n : I → ℝ} {C : Ac.{0}} [AtlasTheorem] [RecognitionAPI.{0}]
    (A : Atlas n C) (g : A.gen.Indicators) (w : ∀ v, (A.loc v).Windows)
    {v : I} {X : C} (Q : (A.present g w).Room (A.station g w) v X) (x : A.gen.P X) :
    Q.prism.Sends (g.pack x) ((w v).readLocal Q (A.sun v x)) ∧
    Q.prism.send (g.pack x) = (w v).readLocal Q (A.sun v x)
  continuous {I : Type} {n : I → ℝ} {C : Ac.{0}} [AtlasTheorem]
    (A : Atlas n C) (g : A.gen.Indicators) (w : ∀ v, (A.loc v).Windows)
    {v : I} {X : C} (Q : (A.present g w).Room (A.station g w) v X) :
    Continuous (fun x : Score2 (Sb (g.gen X)) => Q.prism.send x) ∧
    Continuous (fun p : Score2 (Sb (g.gen X)) × Q => Q.prism.J p.1 p.2)

namespace Atlas

variable {I : Type} {n : I → ℝ} {C : Ac.{0}} [AtlasTheorem]
variable (A : Atlas n C)
variable {g : A.gen.Indicators} {w : ∀ v, (A.loc v).Windows}
variable {v : I} {X : C}
variable (Q : (A.present g w).Room (A.station g w) v X)

theorem strip_eq (u : Sb (g.gen X)) (a b : ℝ) :
    Q.prism.strip a b u =
      shift ((w v).readLocal Q (A.sun v (dilate (b - a) (g.lens.read u)))) a := by
  rw [Q.prism_strip, ← (w v).readLocal_read Q, A.read_sp, (w v).readLocal_shift]

variable [RecognitionAPI.{0}] [AtlasPrismTheorem]

theorem sends_pack (x : A.gen.P X) :
    Q.prism.Sends (g.pack x) ((w v).readLocal Q (A.sun v x)) :=
  (AtlasPrismTheorem.spec A g w Q x).1

theorem send_pack (x : A.gen.P X) :
    Q.prism.send (g.pack x) = (w v).readLocal Q (A.sun v x) :=
  (AtlasPrismTheorem.spec A g w Q x).2

theorem j_pack (x : A.gen.P X) (y : (A.loc v).P X) :
    Q.prism.J (g.pack x) ((w v).readLocal Q y) = (A.sun v).J x y := by
  rw [Prism.J, Scene.Solar.J]
  congr 1
  funext s
  rw [← Score2.toScore_scale, ← g.pack_dilate, A.send_pack, ← dist_eq_d₂,
    (w v).dist_readLocal, ← Score2.toScore_zero, ← Score2.dist_eq,
    ← g.pack_zero (X := X), g.dist_pack]

example (Q₀ : A.ar.Room A.stationary v X) (x : A.gen.P X) :
    Q₀.prism.send (A.gen.indicators.pack x) =
      (A.loc v).windows.readLocal Q₀ (A.sun v x) :=
  A.send_pack Q₀ x

end Atlas
end OAI.NumberTheory.Langlands.Arrows
