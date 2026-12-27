module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeFr
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RowSES
public import Mathlib.Basic.Real.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Beacon
open SharedCat
variable {J : Finset ℝ}

variable {A : Type*} [Category* A] [Abelian A]
variable {X Y Z : Subsets J ⥤ A}

abbrev H (n : ℤ) : (Subsets J ⥤ A) ⥤ A :=
  (cubeFr J).cochainFunctor ⋙ HomologicalComplex.homologyFunctor _ _ n

def Signal (X : Subsets J ⥤ A) : Prop :=
  ∀ n : ℤ, n < J.card → IsZero ((H n).obj X)

def Detect (f : X ⟶ Y) : Prop :=
  Mono ((H J.card).map f)

lemma Signal.exact (h : Signal X) (n : ℤ) (hn : n < J.card) :
    ((cubeFr J).cochain X).ExactAt n :=
  ((cubeFr J).cochain X).exactAt_iff_isZero_homology n |>.mpr (h n hn)

lemma Signal.iso (e : X ≅ Y) (h : Signal Y) : Signal X :=
  fun n hn => (h n hn).of_iso ((H n).mapIso e)

lemma Detect.of_comp (f : X ⟶ Y) (g : Y ⟶ Z) (h : Detect (f ≫ g)) :
    Detect f := by
  unfold Detect at *
  rw [Functor.map_comp] at h
  exact mono_of_mono _ ((H J.card).map g)

section
variable {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g)
include s

lemma middle (x : Signal X) (z : Signal Z) : Signal Y :=
  fun n hn => ((s.map (cubeFr J).cochainFunctor).exact₂ n).isZero (x n hn) (z n hn)

lemma left (y : Signal Y) (z : Signal Z) : Signal X :=
  fun n hn =>
    ((s.map (cubeFr J).cochainFunctor).exact₁' (n-1) n (by omega)).isZero
      (z (n-1) (by omega)) (y n hn)

lemma right (x : Signal X) (y : Signal Y) (d : Detect f) : Signal Z := by
  intro n hn
  have t := s.map (cubeFr J).cochainFunctor
  have m : Mono ((H (n+1)).map f) := by
    rcases lt_or_eq_of_le (show n+1 ≤ J.card by omega) with h|h
    · exact (x _ h).mono _
    · rw [h]; exact d
  exact (t.exact₃ n).isZero_iff.mpr ⟨(y _ hn).eq_of_src ..,
    (cancel_mono ((H (n+1)).map f)).mp ((t.exact₁ n).zero.trans (zero_comp ..).symm)⟩

end

lemma row {I : Type*} [Finite I] [Nonempty I] {W : I → (Subsets J ⥤ A)}
    {f : ∀ i, X ⟶ W i} {g : ∀ i, W i ⟶ Z}
    (s : RowSES f g)
    (x : Signal X) (w : ∀ i, Signal (W i)) (d : ∀ i, Detect (f i)) :
    Signal Z := by
  let p := Parts.pi W
  let i := Classical.ofNonempty (α := I)
  exact right (s p) x (fun n hn =>
    (p.map (H n)).isZero_iff.mpr (fun j => w j n hn))
    (Detect.of_comp _ (p.π i) (by rw [p.lift_π]; exact d i))

variable {B : Type*} [Category* B] [Abelian B] (F : A ⥤ B)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

open _root_.HomologicalComplex HomologicalComplex Functor

def transmit (n : ℤ) :
    (whiskeringRight (Subsets J) A B).obj F ⋙ H n ≅ H n ⋙ F :=
  (isoWhiskerRight ((cubeFr J).cochainNatIso F).symm (homologyFunctor _ _ n)).trans
    (NatIso.ofComponents
      (fun X => ((cubeFr J).cochain X).mapHomologyIso F n)
      (fun f => mapHomologyIso_hom_naturality F n ((cubeFr J).cochainMap f)))

lemma Signal.map (h : Signal X) : Signal (X ⋙ F) :=
  fun n hn => (F.map_isZero (h n hn)).of_iso ((transmit F n).app X)

lemma Detect.map {f : X ⟶ Y} (h : Detect f) : Detect (whiskerRight f F) := by
  have : Mono ((H J.card ⋙ F).map f) :=
    @Functor.map_mono _ _ _ _ F _ _ _ _ h
  have a := (congrArg Mono ((transmit F J.card).hom.naturality f)).mpr inferInstance
  exact @mono_of_mono _ _ _ _ _ _ _ a

end BSD.P3.Raw.Beacon

end OAI.NumberTheory.BirchSwinnertonDyer
