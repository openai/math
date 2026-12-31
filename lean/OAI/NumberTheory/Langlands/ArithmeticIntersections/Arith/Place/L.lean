module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormalF
public import OAI.NumberTheory.Langlands.BF.BFBound
public import OAI.NumberTheory.Langlands.AF.Image

/-!
# Arithmetic bundles and bounded arrows at one place

`v.L` has the same objects as `R.B` (arithmetical bundles). Arrows
are bounded arrows between formal completions.

`v.atL` localization functor on integral arrows; `v.bounded`
functor to bounded formal category; `v.HasBound f t` means
`f` integral after paying t units of parameter order.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) [v.Central]

@[instance_reducible] def formalBd : AF R.B (BF v.Tors) :=
  v.formalF.seq (bd _)

@[instance_reducible] def L : Ac := v.formalBd.Image

@[instance_reducible] def atL : AF R.B v.L := v.formalBd.toImage

@[instance_reducible] def bounded : AF v.L (BF v.Tors) := v.formalBd.fromImage

@[instance_reducible] def ofL (X : v.L) : R.B := X

@[simp] theorem at_ofL (X : v.L) : v.atL (v.ofL X) = X := rfl
@[simp] theorem of_atL (X : R.B) : v.ofL (v.atL X) = X := rfl

instance : Tau v.L where
  tau t X := tau t (v.bounded X)
  tau_nonpos ht X := tau_nonpos ht (v.bounded X)
  tau_add hs ht X := tau_add hs ht (v.bounded X)
  tau_nat t _ _ f := tau_nat t (v.bounded.map f)

instance : TauInvertible v.L where
  tau_isIso t X := by
    obtain ⟨f,h,k⟩ := TauInvertible.tau_isIso t (v.bounded X)
    exact ⟨f,h,k⟩

instance : QLinear v.L where
  isIso_nsmul_aid X n hn := by
    have e : v.atL.map (n • aid (v.ofL X)) = n • aid X :=
      (map_nsmul (v.atL.mapHom _ _) n _).trans
        (congrArg (n • ·) (v.atL.map_aid _))
    rw [← e]
    exact v.atL.map_isIso (QLinear.isIso_nsmul_aid _ _ hn)

variable {X Y Z : v.L} {s t : ℝ}

def HasBound (f : Mor X Y) (t : ℝ) : Prop :=
  BF.Bound (A := v.formalF (v.ofL X)) (B := v.formalF (v.ofL Y)) (v.bounded.map f) t

theorem exists_hasBound (f : Mor X Y) : ∃ t, v.HasBound f t := BF.exists_bound _

theorem hasBound_atL {X Y : R.B} (f : Mor X Y) : v.HasBound (v.atL.map f) 0 :=
  BF.bound_bd (v.formalF.map f)

theorem hasBound_aid (X : v.L) : v.HasBound (aid X) 0 := BF.bound_aid _

theorem hasBound_zero (X Y : v.L) (t : ℝ) : v.HasBound (0 : Mor X Y) t := BF.bound_zero ..

variable {v} {f g : Mor X Y}

theorem HasBound.mono (hf : v.HasBound f s) (h : s ≤ t) : v.HasBound f t :=
  BF.Bound.mono hf h

theorem HasBound.add (hf : v.HasBound f t) (hg : v.HasBound g t) :
    v.HasBound (f + g) t :=
  BF.Bound.add hf hg

theorem HasBound.neg (hf : v.HasBound f t) : v.HasBound (-f) t :=
  BF.Bound.neg hf

theorem HasBound.seq {g : Mor Y Z} (hf : v.HasBound f s) (hg : v.HasBound g t) :
    v.HasBound (f ≫ₐ g) (s+t) :=
  BF.Bound.seq hf hg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
