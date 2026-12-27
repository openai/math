module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.BoxRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Rep.Biproduct

/-!
Ranks of fixed finite matrices pass through rank ultralimits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def
open Filter Topology
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I J K : Type} {ι : Type*} {C : ι → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
    {U : Ultra C}


/-- Endomorphisms assembled componentwise. -/
def endArrow (X : U.UL) : (∀ i, End (X.rep i)) →+* End X where
  toFun f := End.coeEnd (U.arrow X X (fun i => (f i).coeHom))
  map_zero' := U.arrow_zero X X
  map_one' := U.arrow_id X
  map_add' f g := U.arrow_add X X (fun i => (f i).coeHom) (fun i => (g i).coeHom)
  map_mul' f g :=
    (U.arrow_comp_arrow X X X (fun i => (g i).coeHom) (fun i => (f i).coeHom)).symm

lemma coeHom_endArrow (X : U.UL) (f) :
    (endArrow X f).coeHom = U.arrow X X (fun i => (f i).coeHom) := rfl

lemma endArrow_congr (X : U.UL) {f g : ∀ i, End (X.rep i)} (h : ∀ᶠ i in U.u, f i = g i) :
    endArrow X f = endArrow X g := by
  apply End.coeHom_injective
  rw [coeHom_endArrow, coeHom_endArrow]
  exact U.arrow_congr _ _ (h.mono (fun _ => congrArg End.coeHom))

variable [Finite I] [Finite J] [∀ i, Length (C i)]
  {w : ι → ℝ} {p : Ultrafilter ι}


lemma weighted_tendsto_matrixRank (hw : U.ScaledBy w) (X : U.UL)
    (M : ∀ i, Matrix I J (End (X.rep i))) (N : Matrix I J (End X))
    (h : ∀ j k, N j k = endArrow X (fun i => M i j k)) :
    Tendsto (fun i => w i * matrixRank len (M i)) U.u (𝓝 (matrixRank len N)) := by
  have H := Transport.Rep.matrix (x := fun _ => U.refl X) (z := fun _ => U.refl X)
    (f := fun j k i => (M i k j).coeHom) (b := fun j k => (N k j).coeHom)
    (fun j k => by rw [h, coeHom_endArrow]; apply U.hom_arrow)
  exact H.weighted_tendsto_rk hw

lemma scaled_tendsto_matrixRank (hw : ∀ᶠ i in p, 0 ≤ w i) (X : (Ultra.scaled C p w).UL)
    (M : ∀ i, Matrix I J (End (X.rep i))) (N : Matrix I J (End X))
    (h : ∀ j k, N j k = endArrow X (fun i => M i j k)) :
    Tendsto (fun i => w i * matrixRank len (M i)) p (𝓝 (matrixRank len N)) :=
  weighted_tendsto_matrixRank (Ultra.scaled_scaledBy hw) X M N h

lemma std_tendsto_matrixRank (X : (Ultra.std C p).UL)
    (M : ∀ i, Matrix I J (End (X.rep i))) (N : Matrix I J (End X))
    (h : ∀ j k, N j k = endArrow X (fun i => M i j k)) :
    Tendsto (fun i => matrixRank len (M i)) p (𝓝 (matrixRank len N)) := by
  simpa only [one_mul] using! weighted_tendsto_matrixRank Ultra.std_scaledBy X M N h

lemma weighted_tendsto_boxRank (hw : U.ScaledBy w) (X : U.UL)
    (M : ∀ i, LM K (End (X.rep i))) (N : LM K (End X))
    (h : ∀ j k, N.entry j k = endArrow X (fun i => (M i).entry j k)) (S T : Finset (Cell K)) :
    Tendsto (fun i => w i * (M i).boxRank S T) U.u (𝓝 (N.boxRank S T)) :=
  weighted_tendsto_matrixRank hw X (fun i => (M i).box S T) (N.box S T)
    (fun j k => h j k)

lemma scaled_tendsto_boxRank (hw : ∀ᶠ i in p, 0 ≤ w i) (X : (Ultra.scaled C p w).UL)
    (M : ∀ i, LM K (End (X.rep i))) (N : LM K (End X))
    (h : ∀ j k, N.entry j k = endArrow X (fun i => (M i).entry j k)) (S T : Finset (Cell K)) :
    Tendsto (fun i => w i * (M i).boxRank S T) p (𝓝 (N.boxRank S T)) :=
  weighted_tendsto_boxRank (Ultra.scaled_scaledBy hw) X M N h S T

lemma std_tendsto_boxRank (X : (Ultra.std C p).UL)
    (M : ∀ i, LM K (End (X.rep i))) (N : LM K (End X))
    (h : ∀ j k, N.entry j k = endArrow X (fun i => (M i).entry j k)) (S T : Finset (Cell K)) :
    Tendsto (fun i => (M i).boxRank S T) p (𝓝 (N.boxRank S T)) :=
  std_tendsto_matrixRank X (fun i => (M i).box S T) (N.box S T) (fun j k => h j k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
