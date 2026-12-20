module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Mechanism
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Dense
import OAI.NumberTheory.BSD.RADCOM.EC.AG.DenseBundle

public section

namespace OAI.NumberTheory.BSD.RADCOM.UnaryAux
open AG AG.Space

variable [UnaryCover] (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]

private lemma dense_curve : (E.X F).Dense Set.univ := by
  have := UnaryCover.infinite E F
  have := Infinite.of_injective _ (E.points F).injective
  exact Curve.dense_of_infinite Set.infinite_univ

lemma detect_curve : Detect (E.X F) := by
  intro _ _ _ _ _ _ hs ht e
  exact (dense_curve E F).eq_hom_value hs ht (fun _ _ => e _)

variable {ι : Type}

lemma detect_pi (E : ι → Curve) [∀ i, (E i).Smooth F] :
    Detect (pi fun i => (E i).X F) := by
  intro _ _ _ _ _ _ hs ht e
  exact (Dense.pi (fun i => dense_curve (E i) F)).eq_hom_value hs ht (fun _ _ => e _)

end OAI.NumberTheory.BSD.RADCOM.UnaryAux
