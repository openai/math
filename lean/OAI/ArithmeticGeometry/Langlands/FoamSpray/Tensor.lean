module

public import OAI.ArithmeticGeometry.Langlands.FoamSpray.FoamBasic
public import OAI.NumberTheory.Langlands.WireSys.Flag
public import OAI.NumberTheory.Langlands.DiffLaw
import OAI.ArithmeticGeometry.Langlands.FoamSpray.Pair
import OAI.ArithmeticGeometry.Langlands.FoamSpray.Split
import OAI.NumberTheory.Langlands.WireSys.FlagOps
import OAI.NumberTheory.Langlands.IndepPair.TensorPolarization
import OAI.NumberTheory.Langlands.Score2.Gaussian
import OAI.NumberTheory.Langlands.GaussianPair

/-!
# Tensor stability of Foam flags
-/

public section

open scoped OAI.NumberTheory.Langlands.Ac OAI.NumberTheory.Langlands.SG
open ProbabilityTheory

namespace OAI.ArithmeticGeometry.Langlands.FoamSpray

open NumberTheory.Langlands

section
variable {C : Ac} [Tensor C] {S : WireSys C} [S.Complete] {X Y Z W : C.core}
  (x : S.Flag X) (y : S.Flag Y) (z : S.Flag Z) (w : S.Flag W)

private lemma seq (g : GA X Y) (h : GA Y Z) :
    S.trans (g ≫₉ h) x = S.trans h (S.trans g x) :=
  S.trans_trans ..

private lemma identity :
    S.trans (GA.id X) x = x := S.trans_refl _

private lemma transLaw (e : GA X Y) :
    (S.trans e x).law = x.law := by simp [WireSys.trans]

private lemma transPair (x' : S.Flag X) (e : GA X Y) :
    pairing (S.trans e x) (S.trans e x') = pairing x x' := by
  simp [WireSys.trans, Score2.pairing_eq]

variable [S.Independent]

private lemma tensor (g : GA X Z) (h : GA Y W) :
    S.trans (g ⊗₉ h) (S.tensor x y) = S.tensor (S.trans g x) (S.trans h y) :=
  S.tensor_nat ..

private lemma assoc :
    S.trans (GA.assoc X Y Z) (S.tensor (S.tensor x y) z) = S.tensor x (S.tensor y z) :=
  S.tensor_assoc ..

private lemma assocInv :
    S.trans (GA.assoc X Y Z).inv (S.tensor x (S.tensor y z)) =
      S.tensor (S.tensor x y) z := by
  rw [← assoc, ← seq, GA.seq_inv, identity]

private lemma braid :
    S.trans (GA.braid X Y) (S.tensor x y) = S.tensor y x :=
  S.tensor_braid ..

private lemma mix :
    S.trans (GA.mix4 X Y Z W) (S.tensor (S.tensor x y) (S.tensor z w)) =
      S.tensor (S.tensor x z) (S.tensor y w) := by
  simp only [GA.mix4, GA.rotate, seq, tensor, assoc, assocInv, braid, identity]

end

variable {Γ : SG} {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
  {F : FoamSpray Γ C} {S : WireSys C} [S.Complete] [S.Independent] {A B : Γ}

theorem Square.act {x} (hx : F.Square S (A := A) x) (g : GA A B) :
    F.Square S (fun n => S.trans ((F.rep n).map g) (x n)) := by
  intro n
  change S.trans ((F.square n).app B) (S.tensor (S.trans _ _) (S.trans _ _)) = _
  rw [← tensor, ← seq, (F.square n).natural, seq]
  exact congrArg _ (hx n)

theorem Square.mul {x y} (hx : F.Square S (A := A) x) (hy : F.Square S (A := B) y) :
    F.Square S (fun n => S.trans ((F.rep n).mul A B) (S.tensor (x n) (y n))) := by
  intro n
  change S.trans ((F.square n).app _) (S.tensor (S.trans _ _) (S.trans _ _)) = _
  rw [← tensor, ← seq, (F.square n).mul, seq, seq, mix, tensor]
  exact congrArg _ (congrArg₂ S.tensor (hx n) (hy n))

variable {x : S.Flag (F.rep 0 A)}

theorem Foam.diffLaw {y} (hx : F.Foam S x) (hy : F.Foam S y) :
    x.diffLaw y = gaussianReal 0 (dist x y ^ 2).toNNReal := by
  rw [Score.diffLaw, dist_sq_eq]
  simpa [sub_eq_add_neg] using (hx.pairLaw hy).map_linear 1 (-1)

variable {y : S.Flag (F.rep 0 B)}

private theorem paired (hx : F.Foam S x) (hy : F.Foam S y)
    (x' : S.Flag (F.rep 0 A)) (y' : S.Flag (F.rep 0 B)) :
    pairing (S.tensor x' y') (S.tensor x y) = pairing x' x + pairing y' y := by
  rw [Score2.pairing_eq, S.score_tensor, S.score_tensor,
    IndepPair.pair_tensor _ x'.l2 y'.l2 x.l2 y.l2]
  simp [Score2.pairing_eq, hx.mass, hy.mass, hx.mean, hy.mean]

variable (hS : S.mass = len C)
include hS

theorem Foam.act (hx : F.Foam S x) (g : GA A B) :
    F.Foam S (S.trans ((F.rep 0).map g) x) where
  roots := by
    obtain ⟨_, rfl, hx'⟩ := hx.roots
    exact ⟨_, rfl, hx'.act g⟩
  gauss := Score2.law_eq_gaussian
    (by rw [transLaw, hx.gauss]; infer_instance) (by rw [Score.mean, transLaw]; exact hx.mean)
  split := by
    rw [F.split_iff_pairing S hS, ← F.pos_natural S hS g, ← F.neg_natural S hS g]
    change pairing (S.trans _ _) _ + pairing (S.trans _ _) _ = _
    rw [transPair, transPair, ← F.split_iff_pairing]
    exact hx.split

theorem Foam.mul (hx : F.Foam S x) (hy : F.Foam S y) :
    F.Foam S (S.trans ((F.rep 0).mul A B) (S.tensor x y)) where
  roots := by
    obtain ⟨_, rfl, hx'⟩ := hx.roots
    obtain ⟨_, rfl, hy'⟩ := hy.roots
    exact ⟨_, rfl, hx'.mul hy'⟩
  gauss := by
    have h : (S.tensor x y).law = MeasureTheory.Measure.conv x.law y.law :=
      IndepPair.law_tensor _ _ _
    rw [hx.gauss, hy.gauss, gaussianReal_conv_gaussianReal, add_zero] at h
    exact Score2.law_eq_gaussian (by rw [transLaw, h]; infer_instance)
      (by rw [Score.mean, transLaw, h]; simp)
  split := by
    rw [F.split_iff_pairing S hS, F.pos_mul S hS, F.neg_mul S hS]
    change pairing (S.trans _ (S.tensor _ _)) _ + pairing (S.trans _ (S.tensor _ _)) _ = _
    rw [transPair, transPair, paired hx hy, paired hx hy, add_add_add_comm]
    rw [(F.split_iff_pairing S hS x).mp hx.split, (F.split_iff_pairing S hS y).mp hy.split,
      add_zero]

end OAI.ArithmeticGeometry.Langlands.FoamSpray
