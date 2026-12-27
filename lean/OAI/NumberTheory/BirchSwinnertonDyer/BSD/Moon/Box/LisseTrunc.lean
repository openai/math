module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseDerived
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Layer

/-!
# Truncation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

open Plate

variable {X : Land} {A B C : Box X} {p : Nat.Primes}
  {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A} {i : ℤ}

theorem val_fly_slice {x y : X.Pt} (t : Jet x y) (a) :
    ((A.slice i).fly t a).val = A.fly t a.val :=
  ((A.sliceIn i).fly t a).symm

theorem Lives.slice (a : A.Lives) (i : ℤ) : (A.slice i).Lives :=
  .image (A.epic_sliceProj i) (A.monic_sliceIn i) a a

theorem lives_iff_slice : A.Lives ↔ ∀ i, (A.slice i).Lives := by
  refine ⟨Lives.slice, fun h x y t => (A.fly t).bijective_iff_slice.mpr fun i => ?_⟩
  have e : ⇑((A.slice i).fly t) = (A.fly t).slice i :=
    funext fun a => Subtype.ext (val_fly_slice t a)
  rw [← e]
  exact h i t

theorem val_fly_Hi {x y : X.Pt} (t : Jet x y) (a) :
    ((A.Hi i).fly t a).val = (A.fly t).H a.val := by
  rw [val_fly_slice, fly_H]
  rfl

theorem lisse_iff_Hi : A.Lisse ↔ ∀ i, (A.Hi i).Lives :=
  lisse_iff.trans lives_iff_slice

theorem Lisse.lives_Hi (a : A.Lisse) (i : ℤ) : (A.Hi i).Lives :=
  lisse_iff_Hi.mp a i

theorem Lisse.Hi (a : A.Lisse) (i : ℤ) : (A.Hi i).Lisse :=
  (a.lives_Hi i).lisse

theorem StratLisse.Hi (a : A.StratLisse) (i : ℤ) : (A.Hi i).StratLisse :=
  a.imp fun _ _ b => b.Hi i

theorem Adic.Hi (a : Adic p A) (i : ℤ) : Adic p (A.Hi i) :=
  ⟨fun x => ((a.cofin x).of_injective (A.H.monic_sliceIn i x)).of_surjective
    ((A.zeroD_Hi i).bij_classIso x).2, a.strat.Hi i⟩

theorem Vanishes.lives_Hi (a : A.Vanishes i) : (A.Hi i).Lives := by
  have := vanishes_iff_Hi.mp a
  exact fun _ _ _ => ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩

namespace Cut

variable (s : Cut i f g h)

include s

private theorem lisseLP ⦃Y : Land⦄ (q : Y ⟶ X) (b : (pull q B).Lisse) :
    (pull q A).Lisse := by
  refine lisse_iff_Hi.mpr fun j => ?_
  rcases le_or_gt j i with e | e
  · exact ((s.bijL e).rp q).lives_iff.mpr (b.lives_Hi j)
  · exact ((s.boundL.pull q).vanishes e).lives_Hi

theorem lisseL (b : B.Lisse) : A.Lisse := lisseLP s (𝟙 _) b

theorem stratL (b : B.StratLisse) : A.StratLisse := b.imp (lisseLP s)

theorem adicL (b : Adic p B) : Adic p A :=
  ⟨fun x => (b.cofin x).of_injective (s.monic x), s.stratL b.strat⟩

theorem lisseR (b : B.Lisse) : C.Lisse := s.lisse_right (s.lisseL b) b

theorem stratR (b : B.StratLisse) : C.StratLisse := s.strat_right (s.stratL b) b

theorem adicR (b : Adic p B) : Adic p C := s.adic_right (s.adicL b) b

end Cut

theorem Lisse.τle (a : Lisse A) (i : ℤ) : Lisse (τle i A) :=
  (τcut i A).lisseL a

theorem Lisse.τgt (a : Lisse A) (i : ℤ) : Lisse (τgt i A) :=
  (τcut i A).lisseR a

theorem Lisse.τge (a : Lisse A) (i : ℤ) : Lisse (τge i A) :=
  (lowCut i A).lisseR a

theorem StratLisse.τle (a : StratLisse A) (i : ℤ) : StratLisse (τle i A) :=
  (τcut i A).stratL a

theorem StratLisse.τgt (a : StratLisse A) (i : ℤ) : StratLisse (τgt i A) :=
  (τcut i A).stratR a

theorem StratLisse.τge (a : StratLisse A) (i : ℤ) : StratLisse (τge i A) :=
  (lowCut i A).stratR a

theorem Adic.τle (a : Adic p A) (i : ℤ) : Adic p (τle i A) :=
  (τcut i A).adicL a

theorem Adic.τgt (a : Adic p A) (i : ℤ) : Adic p (τgt i A) :=
  (τcut i A).adicR a

theorem Adic.τge (a : Adic p A) (i : ℤ) : Adic p (τge i A) :=
  (lowCut i A).adicR a

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
