module

public import OAI.NumberTheory.BSD.C11.C.Inputs.Row
public import OAI.NumberTheory.BSD.C06.XP.Defs

/-!
# Powers of gauges

An external-product identification compatible with all gauge isos.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.Gauge

open AG AuxGeom ShaFiniteness Stage

variable {C : Stage} [C.Tensor] {W : C.Obj}
  {ι : Type} [Fintype ι] {J : Type} [Fintype J]

structure Power (G : Gauge W ι)
    (P : Gauge (Obj.tensor (fun _ : J => W)) (J × ι)) extends
    LexMod.XP (fun j => (rowMap j).hom) (fun _ => G.F) P.F where
  gauges_nat (t : J × ι → Tors) {U : J → VB (pow ι).sp}
    (f : ∀ j, U j ⟶ᵥ (taut (atRow t j)).vb)
    (h : (VB.prodTensor fun j => (U j).pull (rowMap j).hom) ⟶ᵥ (taut t).vb)
    (hh : ∀ y (x : ∀ j, Fib (U j)), fib h y (AG.Tensor.vec x) () =
      ∏ j, fib (f j) (atRow y j) (x j) ()) :
    (P.gauge t).hom ∘ₒ P.F.hom h =
      Obj.Hom.tensor (fun j => (G.gauge _).hom ∘ₒ G.F.hom (f j)) ∘ₒ
      (iso fun j => .ofVB (U j)).hom

end OAI.NumberTheory.BSD.C11.Gauge

namespace OAI.NumberTheory.BSD.C11

open AuxGeom ShaFiniteness Stage

/-- APIs for gauge powers used in constructing matched words. -/
class PowerAPI : Prop where
  exists_power {C : Stage} [C.Tensor] [C.TensorFlat] {W : C.Obj}
    {ι : Type} [Fintype ι] {G : Gauge W ι}
    (k : C.KLin Kalg) (h : G.Good k.toScalars)
    (J : Type) [Fintype J] [Nonempty J] :
    ∃ P : Gauge (Obj.tensor (fun _ : J => W)) (J × ι),
      P.Good k.toScalars ∧ Nonempty (G.Power P)
  acts {C : Stage} [C.Tensor] {W : C.Obj}
    {ι J : Type} [Fintype ι] [Fintype J] [Nonempty J]
    {G : Gauge W ι} {P : Gauge (Obj.tensor (fun _ : J => W)) (J × ι)}
    (x : G.Power P) {a : J → W.End} (ha : ∀ j, G.Acts (a j)) :
    P.Acts (Obj.Hom.tensor a)
  valid {ι ℓ : Type} {O : Offset ι ℓ} (h : O.Valid)
    (J : Type) [Fintype J] :
    (O.power J).Valid
  centered {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol] {W : C.Obj}
    {ι ℓ : Type} [Finite ℓ] {e : ℓ → W.End} {O : Offset ι ℓ}
    (h : O.Centered e) (J : Type) [Fintype J] [Nonempty J] :
    (O.power J).Centered (tensorProj J e)
  diag {C : Stage} [C.Tensor] {W : C.Obj} {ℓ : Type} [Finite ℓ]
    {e : ℓ → W.End} (h : Diag e) (J : Type) [Fintype J] :
    Diag (tensorProj J e)

end OAI.NumberTheory.BSD.C11
