module

public import OAI.NumberTheory.BSD.C11.C.Inputs.Power
public import OAI.NumberTheory.BSD.C11.C.GrLim.Tensor

/-!
# Product matching

Matching propagates to compatible word gauges, assuming degeneration on the word
is tensor-compatible and stable under label-list projections.
-/

public section
namespace OAI.NumberTheory.BSD.C11

open AuxGeom ShaFiniteness Stage

class WordMatching : Prop where
  word
    {C₀ : ℕ → Stage} [∀ n, (C₀ n).Tensor] [∀ n, (C₀ n).Strict]
    {W₀ : ∀ n, (C₀ n).Obj}
    {C : Stage} [C.Tensor] [C.Strict] [C.TensorFlat] [C.TensorVol]
    {W : C.Obj} {ℓ : Type} [Finite ℓ]
    {k : C.Scalars Kalg} {k₀ : ∀ n, (C₀ n).Scalars Kalg} {u : Ultrafilter ℕ}
    {g : GrLim W₀ W} {O : Offset (Fin 2) ℓ} {e : ℓ → W.End}
    {G : Gauge W (Fin 2)} {G₀ : ∀ n, Gauge (W₀ n) (Fin 2)}
    {J : Type} [Fintype J] [Nonempty J]
    {P : Gauge (Obj.tensor (fun _ : J => W)) (J × Fin 2)}
    {P₀ : ∀ n, Gauge (Obj.tensor (fun _ : J => W₀ n)) (J × Fin 2)}
    {s : GrLim (fun n => Obj.tensor (fun _ : J => W₀ n)) (Obj.tensor (fun _ : J => W))}
    (hl : G.Letter k k₀ u g G₀ O e)
    (x : G.Power P) (x₀ : ∀ n, (G₀ n).Power (P₀ n))
    (hp : P.Good k) (hp₀ : ∀ n, (P₀ n).Good (k₀ n))
    (hs : s.Good u k₀ k) (ht : g.Tensor J s) (he : ∀ l, s.Stable (tensorProj J e l)) :
      P.Word k k₀ u s P₀ (O.power J) (tensorProj J e)

end OAI.NumberTheory.BSD.C11
