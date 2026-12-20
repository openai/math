module
public import OAI.NumberTheory.HeckeWeil.AR.Height
public import OAI.NumberTheory.HeckeWeil.G.Beam
public import OAI.NumberTheory.HeckeWeil.G.Embed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Manipulating stage heights -/

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ}

namespace Stage

variable (S : Stage ν) {A B : S.F}

lemma h_nonneg (x : S.X A) : 0 ≤ S.h x := S.arith.nonneg _

lemma h_zero : S.h (S.X.o A) = 0 := S.arith.zero

lemma h_anchor (t) : S.h (anchor t : S.X A) = 0 := S.arith.anchor _

lemma h_dil {t : ℝ} (ht : 0 ≤ t) (x : S.X A) :
    S.h (dil t x) = ↑t * S.h x := S.arith.homog ht _

lemma h_shift (x : S.X A) (t : ℝ) : S.h (shift x t) = S.h x := S.arith.shift_eq ..

lemma h_dev (x : S.X A) : S.h (dev x) = S.h x := S.h_shift ..

lemma h_cadd (x y : S.X A) : S.h (cadd x y) ≤ S.h x + S.h y := S.arith.cadd_le ..

lemma h_submod : Submod (S.h (A := A)) := by
  rw [← aug_empty ν S.R S.h 0]
  exact S.arith.aug_submod ∅ 0

lemma h_act (g : A ⟶ᵍ B) (x : S.X A) : S.h (g ▷ᵍ x) = S.h x := S.isHeight.h_act ..

lemma h_ten (x : S.X A) (y : S.X B) :
    S.h (x ⊗ᵍ y) = S.h x + S.h y := S.isHeight.h_ten ..

lemma h_stack (I : Slots) (x : I → S.X A) :
    S.h (stack I x) = ↑((Fintype.card I : ℝ)⁻¹) * ∑ i, S.h (x i) := S.isHeight.h_stack ..

lemma h_mix (I : Slots) (g : I.GLQ) (x : S.X (S.F.copy I ▣ A)) :
    S.h (mix I g x) = S.h x := S.isHeight.h_mix ..

lemma h_powPt (x : S.X A) (n : ℕ) :
    S.h (powPt x n) = n • S.h x := by
  induction n with
  | zero => rw [zero_smul]; exact S.h_zero
  | succ n ih => rw [powPt_succ, S.h_ten, ih, succ_nsmul']

end Stage

namespace Bare

variable (S : Bare ν) (g : ∀ A, Set (S.X A))
    [∀ A, Region.Pointed (g A)] [Subweb g] [Subweb.ArrayClosed g]
    [∀ A, Region.Geo (g A)] [∀ A, Region.Lat (g A)]
    [∀ A, Region.ShiftClosed (g A)] [∀ A, Region.DilClosed (g A)]

@[implicit_reducible] def sub : Bare ν where
  F := S.F
  pos := S.pos
  X := S.X.sub g
  Y := S.Y
  R v x := S.R v x.val
  solar v := ⟨⟨fun _ => S.size_R v _, fun _ _ => (S.solar v).dist_le ..⟩,
    fun _ _ => S.R_shift ..⟩
  R_act v g x := S.R_act v g x.val
  R_ten v x y := S.R_ten v x.val y.val
  R_stack v I x := S.R_stack v I fun i => (x i).val
  R_mix v I g x := S.R_mix v I g x.val

end Bare

namespace Stage

variable (S : Stage ν) (g : ∀ A, Set (S.X A))
    [∀ A, Region.Pointed (g A)] [Subweb g] [Subweb.ArrayClosed g]
    [∀ A, Region.Geo (g A)] [∀ A, Region.Lat (g A)]
    [∀ A, Region.ShiftClosed (g A)] [∀ A, Region.DilClosed (g A)]
    {A : S.F}

lemma subArith :
    Arithmetic ν ((S.toBare.sub g).R (A := A)) (fun x => S.h x.val) where
  weights v := (S.pos v).le
  solar := (S.toBare.sub g).solar
  nonneg x := S.h_nonneg x.val
  anchor _ := S.h_anchor _
  homog _ ht x := S.h_dil ht x.val
  lsc := S.arith.lsc.comp (Emb.sub S.X g).continuous
  mono := (S.toBare.sub g).mono
  aug_submod s z x y := S.arith.aug_submod s z x.val y.val
  aug_convex s z x y t := by
    change aug ν S.R S.h s z 0 (chord x y t).val ≤ _
    rw [Subweb.val_chord]
    exact S.arith.aug_convex s z x.val y.val t

/-- Restricting the generic web to a subweb. -/
@[implicit_reducible] def sub : Stage ν where
  toBare := S.toBare.sub g
  h x := S.h x.val
  isHeight := {
    arith := S.subArith g
    h_act := fun g x => S.h_act g x.val
    h_ten := fun x y => S.h_ten x.val y.val
    h_stack := fun I x => S.h_stack I (fun i => (x i).val)
    h_mix := fun I g x => S.h_mix I g x.val
  }

end Stage

end OAI.NumberTheory.HeckeWeil.G
