module

public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Cat.Ultra.Exists
import OAI.NumberTheory.BSD.Cat.Ultra.TensorDesc

/-!
Convenience packaging of rank ultraproduct existence in the common
setup with tensor, exactness, volume, and optionally scalars.
-/

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

variable {ι : Type*} [Small.{1} ι]
    (C : ι → Stage)
    [∀ i, (C i).Bounded] [∀ i, (C i).Tensor]
    [∀ i, (C i).TensorFlat] [∀ i, (C i).TensorVol]
    (u : Ultrafilter ι) [BSD.UFree u]

public theorem exists_ultra_full :
    ∃ (D : Stage) (_ : D.Full) (_ : D.Bounded)
        (_ : D.Tensor) (_ : D.TensorFlat) (_ : D.TensorVol)
        (P : Transport C D) (_ : P.Exact) (_ : P.Monoidal),
      P.Ultra u := by
  obtain ⟨D, hb, _, P, he, hu⟩ := exists_ultra C u
  obtain ⟨ht, ⟨hm⟩, hv⟩ := hu.exists_tensor
  exact ⟨D, hu.full, hb, ht, hu.presents.tensorFlat, hv, P, he, hm, hu⟩

public theorem exists_ultra_linear {K : Type*} [Semiring K] (k : ∀ i, (C i).KLin K) :
    ∃ (D : Stage) (_ : D.Full) (_ : D.Bounded)
        (_ : D.Tensor) (_ : D.TensorFlat) (_ : D.TensorVol)
        (r : D.KLin K)
        (P : Transport C D) (_ : P.Exact) (_ : P.Monoidal),
      P.Ultra u ∧ P.Linear (fun i => (k i).toScalars) r.toScalars := by
  obtain ⟨D, hf, hb, ht, ha, hv, P, he, hm, hu⟩ := exists_ultra_full C u
  exact ⟨D, hf, hb, ht, ha, hv, P.pushKLin k, P, he, hm, hu, P.linear_pushKLin k⟩

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
