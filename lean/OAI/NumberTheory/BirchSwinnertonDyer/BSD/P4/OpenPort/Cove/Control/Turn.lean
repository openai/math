module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortWave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Padding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortBeacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Wavelet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Transport

/-!
# A turn at any center
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

open _root_.CategoryTheory CategoryTheory Slice P3.Vol Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {B : Basin} {I : Type} {u v : I → ℝ} {c : I → Cove B}

theorem Cove.Control.turnL
    (hc : Cove.Control v c) (hp : Poly u v) (he : ExpLin v u)
    (Y : Primary) {p : I → Place ℚ} (h : ExpLin v fun i => (p i).size)
    {a b : ∀ i, (c i).Test}
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (e : ∀ i, (c i).Step (a i) (b i)) (hs : ∀ i, (e i).Simple)
    {η : ℝ} (hη : 0 < η) :
    Wavelet u v (fun i => (e i).lo) (fun i => (e i).upper) η (fun i =>
      ((beam _).map (((c i).pmL Y (p i)).step (e i))).mat) := by
  exact hc.turnL_impl hp he Y h ha hb e hs hη

theorem Cove.Control.turnY
    (hc : Cove.Control v c) (hp : Poly u v) (he : ExpLin v u)
    {Y : Primary} (y : ∀ i, Entry (c i).S Y)
    {a b : ∀ i, (c i).Test}
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (e : ∀ i, (c i).Step (a i) (b i)) (hs : ∀ i, (e i).Simple)
    {η : ℝ} (hη : 0 < η) :
    Wavelet u v (fun i => (e i).lo) (fun i => (e i).upper) η (fun i =>
      ((beam _).map (((c i).pmY ⟨Y,y i⟩).step (e i))).mat) := by
  exact hc.turnY_impl hp he y ha hb e hs hη


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
