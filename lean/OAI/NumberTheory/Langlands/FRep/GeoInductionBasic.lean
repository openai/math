module

public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic
public import OAI.NumberTheory.Langlands.RingHom.Explicit

import OAI.NumberTheory.Langlands.FRep.InductionRestriction
import OAI.NumberTheory.Langlands.FRep.Continuity
import OAI.NumberTheory.Langlands.ClosureHom.Split

/-!
# Basic properties of induction along closure homomorphisms
-/

public section

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands
open Langlands

open Topology

variable {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
variable (X : FRep k (AbsGal L)) (f : ClosureHom K L)
  [f.galMap.toMonoidHom.range.FiniteIndex]

theorem galInd_id [(ClosureHom.id L).galMap.toMonoidHom.range.FiniteIndex] :
    (X.galInd (.id L)).Iso X :=
  (X.ind_conj (f' := MonoidHom.id _) 1 fun z => by
    simp only [one_mul, mul_one]
    exact (ClosureHom.id_galMap_apply _).symm).trans X.ind_id

theorem galInd_trans (g : ClosureHom M K) [g.galMap.toMonoidHom.range.FiniteIndex]
    [(f.comp g).galMap.toMonoidHom.range.FiniteIndex] :
    ((X.galInd f).galInd g).Iso (X.galInd (f.comp g)) :=
  (X.ind_trans ..).trans (X.ind_conj 1 fun z => by
    simp only [one_mul, mul_one]
    exact ClosureHom.comp_galMap_apply ..)

theorem Iso.galInd {X Y : FRep k (AbsGal L)} (e : X.Iso Y) :
    (X.galInd f).Iso (Y.galInd f) := e.ind _

theorem galInd_iso_of_base {f g : ClosureHom K L}
    [f.galMap.toMonoidHom.range.FiniteIndex] [g.galMap.toMonoidHom.range.FiniteIndex]
    (h : f.base = g.base) : (X.galInd f).Iso (X.galInd g) := by
  obtain ⟨r,hr⟩ := g.exists_auto f h.symm
  refine X.ind_conj r (fun z => ?_)
  change g.galMap z * r = r * f.galMap z
  rw [← hr, ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply]
  group

theorem isContinuous_galInd_iff [PerfectField L] [TopologicalSpace k] [ContinuousAdd k]
    (hf : f.base.Finite) : (X.galInd f).IsContinuous ↔ X.IsContinuous :=
  isContinuous_ind_iff ⟨(f.galMap.continuous.isClosedEmbedding (f.injective_galMap hf)).isEmbedding,
    f.isOpen_range hf⟩

variable [PerfectField K]

theorem dim_galInd (hf : f.base.Finite) :
    (X.galInd f).dim = f.base.degree * X.dim := by
  rw [galInd, dim_ind _ (f.injective_galMap hf), ← f.index_range hf]

/-- Restriction of induction to a splitting field via a family of lifts of embeddings. -/
theorem galInd_split (hf : f.base.Finite) (g : ClosureHom K M)
    {ι : Type} [Finite ι] (t : ι → ClosureHom L M)
    (ht : ∀ i, (t i).base.comp f.base = g.base)
    (hi : Function.Injective (fun i => (t i).base))
    (hc : Nat.card ι = f.base.degree) :
    ((X.galInd f).galRes g).Iso (pi fun i => X.galRes (t i)) := by
  obtain ⟨r,hr,comm,_⟩ := f.exists_split_reps g hf t ht hi hc
  exact X.ind_split (f.injective_galMap hf) _ r hr comm

theorem galInd_split_galois (hf : f.base.Finite) (h : f.base.IsGalois) :
    letI := hf.gal
    ((X.galInd f).galRes f).Iso
      (pi fun i : f.base.Gal => X.galRes (.of i.toRingHom)) :=
  letI := hf.gal
  X.galInd_split f hf f (fun i : f.base.Gal => .of i.toRingHom)
    (fun i => RingHom.ext i.fix)
    (fun _ _ e => RingHom.Gal.ext fun _ => RingHom.ext_iff.mp e _)
    (h.card_gal hf)

end OAI.NumberTheory.Langlands.FRep
