module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shuttle.ShuttleLength
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Alignment via descending reconstructed generic transformations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Shuttle

open ED
open scoped Ac

open ArithmeticIntersections Torsion Code

variable [Division] [TorsionData] [Phases]
  {T : Arith} {s : Scalar T}
  {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] {g : TFun T.G C}
  {d e : Type} [Fintype d] [Fintype e]

variable [PencilExtension.{0}] [TorsionLaws] [InfiniteLaws] [RatioLaws]
  (hs : s.Valid) (tight : g.toAF.Scales 1)
  {A B : Diagram d T.B}
  (hA : s.Horizontal A) (hB : s.Horizontal B)
  {X : C} {F : d → P → Mor X X} {u v}
  (hu : Beacon (A.post (fiber g)) u F)
  (hv : Beacon (B.post (fiber g)) v F)
  (mono : v.Monic)
include hs tight hA hB hu hv mono

lemma extend (f : Mor (A 0) (B 0)) (hf : (fiber g).map f ≫ₐ v = u) :
    ∃ a, A.Natural B Set.univ a ∧ a 0 = f := by
  classical
  obtain ⟨b, hb, e⟩ := (RatioLaws.axis_reconstruction (effective hs g)
    (carries hs tight hA) (carries hs tight hB)
    (fun i => denominators hs tight hA (hu i))
    (fun i => denominators hs tight hB (hv i))
    ((fiber g).map f)
    (fun i t => mono.cancel.mp (by
      rw [Mor.seq_assoc, hf, (hu i).ratio, Mor.seq_assoc, (hv i).ratio, ← Mor.seq_assoc, hf]))).exists
  exact descend_fiber hs tight hA hB hb e.symm

lemma align (i : IsoA (A 0) (B 0)) (hi : (fiber g).map i.hom ≫ₐ v = u) :
    ∃ k : ∀ W, IsoA (A W) (B W),
      A.Natural B Set.univ (fun W => (k W).hom) ∧ k 0 = i := by
  have mono' : u.Monic := hi ▸ ((fiber g).iso i).hom_monic.seq mono
  obtain ⟨a, ha, ea⟩ := extend hs tight hA hB hu hv mono i.hom hi
  obtain ⟨b, hb, eb⟩ := extend hs tight hB hA hv hu mono' i.inv
    (by rw [← hi, ← Mor.seq_assoc, ← AF.map_seq]; simp)
  have ab := hA.determined hs (ha.seq hb) .aid (by rw [ea, eb, i.hom_inv])
  have ba := hB.determined hs (hb.seq ha) .aid (by rw [ea, eb, i.inv_hom])
  exact ⟨fun W => ⟨a W, b W, congrFun ab W, congrFun ba W⟩, ha, IsoA.ext ea⟩

end Shuttle
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
