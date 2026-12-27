module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TintsAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Brume.Dew

/-! # Integral matrix formulas on moored slots -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped Kronecker
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (STw p I))}

variable {i : I} {x y : Wrd I} {F : Matrix y.ι x.ι ℤ}
variable {M : Matrix y.ι x.ι (Brume p)}

section
omit [R.World] [Finite I] [LinearOrder I]

lemma dyed_dew (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i})
    (h : Brume.Dew p x y F M) : S.Dyed i x y F M := by
  unfold Dyed
  rw [S.basis_unary _ _ hx, S.basis_unary _ _ hy, h.red_loc]
  rw [Matrix.mul_assoc _ _ (x.phaseEt ..).val]
  exact MIso.val_inv_mul (y.phaseEt ..) _

lemma dyed_uniform (i : I) (h : WW.Uniform x y F) :
    S.Dyed i x y F (F.castInt _) := by
  unfold Dyed
  have he : ((F.castInt (Brume p)).map (Brume.red p S.n)).map S.per.incl =
      F.castInt S.per.L := by ext; simp
  rw [he]
  exact (h.act _).symm

lemma dyed_one (i : I) (x : Wrd I) :
    S.Dyed i x x 1 1 := by
  simpa using S.dyed_uniform i (.one x)

variable {S}

lemma Dyed.prod {x' y' : Wrd I} {F' M'} (h : S.Dyed i x y F M) (h' : S.Dyed i x' y' F' M') :
    S.Dyed i (x*x') (y*y') (F ⊗ₖ F') (M ⊗ₖ M') := by
  unfold Dyed
  have he : ((M ⊗ₖ M').map (Brume.red p S.n)).map S.per.incl =
      (M.map (Brume.red p S.n)).map S.per.incl ⊗ₖ (M'.map (Brume.red p S.n)).map S.per.incl := by
    ext; simp
  rw [basis_mul, basis_mul, Grid.val_tensor, Grid.val_tensor, Matrix.castInt_kronecker,
    he]
  exact (Matrix.mul_kronecker_mul ..).symm.trans
    ((congrArg₂ (· ⊗ₖ ·) h h').trans (Matrix.mul_kronecker_mul ..))

lemma Dyed.right (h : S.Dyed i x y F M) (bg : Option (Wrd I)) :
    S.Dyed i (x.onRight bg) (y.onRight bg) (WW.rightMat x y bg F) (WW.rightMat x y bg M) := by
  cases bg
  · exact h
  · exact h.prod (S.dyed_one _ _)

end

namespace Tints
variable {S}

@[reassoc]
lemma comm {f : S.slot x ps ⟶ S.slot y ps}
    (hf : S.Tints i f M) (m : S.Moored ps i) (a) :
    S.brume x m a ≫ f = f ≫ S.brume y m a :=
  (hf.brume_pre m a).unique (hf.brume_post m a) m

@[reassoc]
lemma entry_right {bg}
    {f : S.slot (x.onRight bg) ps ⟶ S.slot (y.onRight bg) ps}
    (hf : S.Tints i f (WW.rightMat x y bg M))
    (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) (m : S.Moored ps i) (a b) :
    (S.white x bg hx m).ι a ≫ f ≫ (S.white y bg hy m).π b =
      S.brume (bg.getD 1) m (M b a) :=
  ((ι.comp (hf.comp π)).congr (WW.take_rightMat_put ..)).unique brume m

@[reassoc]
lemma entry {f : S.slot x ps ⟶ S.slot y ps}
    (hf : S.Tints i f M)
    (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) (m : S.Moored ps i) (a b) :
    (S.white x none hx m).ι a ≫ f ≫ (S.white y none hy m).π b =
      S.brume 1 m (M b a) :=
  entry_right (x := x) (y := y) (bg := none) hf hx hy m a b

end Tints

lemma white_unit_ι (m : S.Moored ps i) :
    (S.white 1 none (by simp) m).ι () = 𝟙 _ := by
  refine Tints.ι.unique (.congr .id ?_) m
  ext a b
  cases a; cases b
  rfl

lemma white_unit_π (m : S.Moored ps i) :
    (S.white 1 none (by simp) m).π () = 𝟙 _ := by
  simpa only [white_unit_ι, Category.id_comp] using! (S.white 1 none (by simp) m).ι_π ()

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
