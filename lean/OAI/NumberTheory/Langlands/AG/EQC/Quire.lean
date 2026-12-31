module

public import OAI.NumberTheory.Langlands.AG.QC.QSum
public import OAI.NumberTheory.Langlands.AG.EQC.Tensor

/-!
# Equivariant finite product
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {G : GD X} {ι : Type} [Finite ι]

abbrev EQC.quire (M : ι → EQC G) : EQC G where
  val := QC.qsum fun i => (M i).val
  act e := LinearMap.pi fun i => ((M i).act e).comp (LinearMap.proj i)
  act_bij e := (LinearEquiv.piCongrRight fun i => (M i).actEquiv e).bijective
  act_act e f g h v := funext fun i => (M i).act_act e f g h (v i)
  map_act φ e f a b c v := funext fun i => (M i).map_act φ e f a b c (v i)

end OAI.NumberTheory.Langlands.AG
