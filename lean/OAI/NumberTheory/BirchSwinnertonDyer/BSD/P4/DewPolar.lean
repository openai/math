module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Polar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Brume.Dew
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Precip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Bears
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsMacro

/-!
# Polarization reads

Integral Galois maps relating pair tensors to single coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Brume WOp

variable {I : Type} (p : Nat.Primes) (X Y Z : Primary)

lemma WOp.polar_avail (j : I) (c : ℝ) (f : X.obj.tensor Y.obj ⟶ Z.obj) :
    (polar X Y Z j c f).Avail :=
  geo_avail (WW.atom (.plus X) () * WW.atom (.plus Y) () : WW Unit) (WW.atom (.plus Z) ()) j c f.geo

def Brume.polar (c : ℝ) (f : X.obj.tensor Y.obj ⟶ Z.obj) :
    Matrix Z.obj.ι (X.obj.ι × Y.obj.ι) (Brume p) :=
  wash p (Wrd.ins (.plus X) () c * Wrd.ins (.plus Y) () c)
    (Wrd.ins (.plus Z) () c) f.matrix

lemma Brume.dew_polar (c : ℝ) (f : X.obj.tensor Y.obj ⟶ Z.obj) (j : I) :
    Dew p (Wrd.ins (.plus X) j c * Wrd.ins (.plus Y) j c)
      (Wrd.ins (.plus Z) j c) f.matrix (polar p X Y Z c f) :=
  (Dew.wash_of_keeps (Keeps.geo p (WW.atom (.plus X) () * WW.atom (.plus Y) () : WW Unit)
    (WW.atom (.plus Z) ()) () c f.geo)
    () (WW.focused_axes_here ..) (WW.focused_axes_here ..)).reaxis (fun _ => j)

lemma WOp.copolar_avail (j : I) (c : ℝ) (f : Z.obj ⟶ X.obj.tensor Y.obj) :
    (copolar X Y Z j c f).Avail :=
  geo_avail (WW.atom (.plus Z) ()) (WW.atom (.plus X) () * WW.atom (.plus Y) () : WW Unit) j c f.geo

def Brume.copolar (c : ℝ) (f : Z.obj ⟶ X.obj.tensor Y.obj) :
    Matrix (X.obj.ι × Y.obj.ι) Z.obj.ι (Brume p) :=
  wash p (Wrd.ins (.plus Z) () c)
    (Wrd.ins (.plus X) () c * Wrd.ins (.plus Y) () c) f.matrix

lemma Brume.dew_copolar (c : ℝ) (f : Z.obj ⟶ X.obj.tensor Y.obj) (j : I) :
    Dew p (Wrd.ins (.plus Z) j c)
      (Wrd.ins (.plus X) j c * Wrd.ins (.plus Y) j c) f.matrix (copolar p X Y Z c f) :=
  (Dew.wash_of_keeps (Keeps.geo p (WW.atom (.plus Z) ())
    (WW.atom (.plus X) () * WW.atom (.plus Y) () : WW Unit) () c f.geo)
    () (WW.focused_axes_here ..) (WW.focused_axes_here ..)).reaxis (fun _ => j)

namespace Vapor
open Common.Hodge
variable {p}

def colProduct (a b : ℝ) (τ : ℕ) (c : ℝ) (u : X.dR p) (v : Y.dR p) :
    Matrix (X.obj.ι × Y.obj.ι) Unit (Vapor p a b τ) :=
  .of fun i _ => col X a b τ c u i.1 () * col Y a b τ c v i.2 ()

variable {a b c : ℝ} {τ : ℕ}

private lemma pairBears (hb : b ≤ c) (u : X.dR p) (v : Y.dR p) :
    Bears (Wrd.ins (.plus X) () c * Wrd.ins (.plus Y) () c)
      (.of fun i _ => Polar.product X Y p u v i)
      (colProduct X Y a b τ c u v) :=
  ((Bears.single X hb u ()).tensor (Bears.single Y hb v ())).submatrix (fun _ => ((),()))

lemma col_polar (hb : b ≤ c) (f : X.obj.tensor Y.obj ⟶ Z.obj)
    {u : X.dR p} {v : Y.dR p} {w : Z.dR p}
    (h : Polar.Combines X Y Z p f u v w) :
    (Brume.polar p X Y Z c f).map (of p a b τ) * colProduct X Y a b τ c u v =
      col Z a b τ c w := by
  have e : f.matrix.castInt (BDR p) * Matrix.of (fun i (_ : Unit) => Polar.product X Y p u v i) =
      Z.periodCol w := Matrix.ext fun i _ => congrFun h i
  refine ((pairBears X Y hb u v).map (y := .ins (.plus Z) () c) f
    (dew_polar p X Y Z c f ())).unique ?_
  erw [e]
  exact Bears.single Z hb w ()

lemma col_copolar (hb : b ≤ c) (f : Z.obj ⟶ X.obj.tensor Y.obj)
    {K : Type*} [Fintype K] {w : Z.dR p} {u : K → X.dR p} {v : K → Y.dR p}
    (h : Polar.Disperses X Y Z p f w u v) :
    (Brume.copolar p X Y Z c f).map (of p a b τ) * col Z a b τ c w =
      ∑ k, colProduct X Y a b τ c (u k) (v k) := by
  have e : f.matrix.castInt (BDR p) * Z.periodCol w =
      ∑ k, Matrix.of (fun i (_ : Unit) => Polar.product X Y p (u k) (v k) i) := by
    refine Matrix.ext fun i _ => (congrFun h i).trans ?_
    rw [Finset.sum_apply,Matrix.sum_apply]
    rfl
  refine ((Bears.single Z hb w ()).map (y := Wrd.ins (.plus X) () c * Wrd.ins (.plus Y) () c) f
    (dew_copolar p X Y Z c f ())).unique ?_
  erw [e]
  exact Bears.sum _ (fun k => pairBears X Y hb (u k) (v k))

end Vapor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
